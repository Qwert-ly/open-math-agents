import OMAStatements.S_oeis_a355148

/-!
# Infinitely many terms with exactly two unordered decompositions

Source: https://oeis.org/A355148
Background: desk notes 2565916 and 2574502 on https://lefttosolve.com/p/oeis-a355148
(the 3003 block, cofactor allocation and counting simultaneous prefixes).
Credit: @Qwert-ly

## Guide to the proof

For d = 32n + 20 use B = 9009 (10^d - 1) / 9999 and p = B / 3. The other
factor q is a fixed palindrome plus 101 times a symmetric sum of decimal
powers with independent small coefficients. This gives palindromes q, 3q
and both halves of N = Bq = p(3q). To discard all unwanted pairs, orient
each so that x/q = a/c in lowest terms has a dividing B and a^2 ≤ B.

* For small a, fixing a and c > 1 forbids a pair of assignments on at
  most 32 bit positions after every common past. A signed digit response
  uses both ends of x to prove this. A packing and counting argument gives
  an exponential saving on the independent binary choices.
* For large a, simultaneous prefix and reversed suffix tests bound the
  number of possible prefixes of y = Bc/a. Each prefix determines c. Once
  c and the outer input digits are fixed, divisibility of q by c fixes the
  inner inputs. The extra ternary choices here give an exponential saving
  over the prefix count, sufficient even after summing over divisors of B.
* The remaining case c = 1 gives just the two displayed pairs. The last
  section identifies the original filtered finset and proves unboundedness.

Both finite prefix tests are checked by kernel reduction.
-/

/-! ## A signed digit response to a single unit change -/

namespace Pal355148
open Finset

/-! Sparse obstruction to multiplying palindromes by a fixed rational.
For a single input digit the multiplier at the high end is 101a/(100c),
and at the low end it is 101a/c. Store scaled discrepancies at both ends. -/
structure Response (a c : ℕ) where
  e : ℕ → ℤ
  R : ℕ → ℤ
  b : ℕ → ℤ
  low0 : b 0 = 101 * a
  low : ∀ j, b j = c * e j + 10 * b (j + 1)
  high0 : R 0 = 101 * a - 100 * (c : ℤ) * e 0
  high : ∀ j, R (j+1) = 10 * R j - 100 * (c : ℤ) * e (j+1)
  small : ∀ j, |R j| ≤ 500 * (c : ℤ)

private theorem response_step {c : ℕ} (hc : 0 < c) (h10 : c.Coprime 10) (u v : ℤ) :
    ∃ e b : ℤ, v = c * e + 10 * b ∧ |u - 100 * (c : ℤ) * e| ≤ 500 * (c : ℤ) := by
  obtain ⟨y, hy⟩ := Int.mod_coprime h10
  have hy' := (hy.mul_right v).dvd
  rw [one_mul, mul_assoc] at hy'
  obtain ⟨b, hb⟩ := hy'
  let z := u - 100 * (c : ℤ) * (y * v) + 500 * c
  let w := 1000 * (c : ℤ)
  have hw : 0 < w := by unfold w; omega
  let t := z / w
  refine ⟨y * v + 10 * t, b - c * t, ?_, ?_⟩
  · push_cast at hb
    linear_combination hb
  · have hz0 := Int.emod_nonneg z hw.ne'
    have hz1 := Int.emod_lt_of_pos z hw
    have he : u - 100 * (c : ℤ) * (y * v + 10 * t) = z % w - 500 * c := by
      have heq : z % w + w * t = z := Int.emod_add_mul_ediv z w
      dsimp only [w, z] at heq
      linear_combination -heq
    rw [he, abs_le]
    change z % w < 1000 * (c : ℤ) at hz1
    omega

theorem response_exists {a c : ℕ} (hc : 0 < c) (h10 : c.Coprime 10) :
    Nonempty (Response a c) := by
  choose digit nextCarry h using response_step hc h10
  let step (z : ℤ × ℤ) :=
    (10 * (z.1 - 100 * (c : ℤ) * digit z.1 z.2), nextCarry z.1 z.2)
  let state : ℕ → ℤ × ℤ := Nat.rec (101 * (a : ℤ), 101 * (a : ℤ)) (fun _ z => step z)
  let e := fun j => digit (state j).1 (state j).2
  let R := fun j => (state j).1 - 100 * (c : ℤ) * e j
  refine ⟨⟨e, R, (fun i => (state i).2), rfl, ?_, rfl, fun _ => rfl, ?_⟩⟩
  · intro j
    exact (h (state j).1 (state j).2).1
  · intro j
    exact (h (state j).1 (state j).2).2

namespace Response
variable {a c : ℕ} (r : Response a c)
theorem nonzero (hc : 1 < c) (hcop : c.Coprime (101*a)) (h10 : c.Coprime 10) (i : ℕ) :
    r.R i ≠ 0 := by
  have hd : (c : ℤ) ∣ (101 * (a : ℤ) * 10^i - r.R i) := by
    induction i with
    | zero =>
      rw [r.high0]
      exact ⟨100*r.e 0, by ring⟩
    | succ i ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨10 * w + 100 * r.e (i+1), ?_⟩
      rw [r.high, pow_succ]
      linear_combination 10 * hw
  intro he
  rw [he, sub_zero] at hd
  have hn : c ∣ 101 * a * 10^i := by exact_mod_cast hd
  have h1 := (hcop.mul_right (h10.pow_right i)).dvd_of_dvd_mul_left (n := 1) (by simpa using hn)
  have := Nat.eq_one_of_dvd_one h1
  omega

end Response
end Pal355148

namespace Pal355148
open Finset
namespace Response
variable {a c : ℕ} (r : Response a c)

def weight (n : ℕ) : ℤ := ∑ j ∈ range n, |r.e j|
def mass (n : ℕ) : ℤ := ∑ j ∈ range n, |r.R j|

theorem weight_succ (n : ℕ) : r.weight (n+1) = r.weight n + |r.e n| :=
  sum_range_succ _ _
theorem mass_succ (n : ℕ) : r.mass (n+1) = r.mass n + |r.R n| :=
  sum_range_succ _ _

theorem weight_mono : Monotone r.weight :=
  monotone_nat_of_le_succ fun i => by rw [r.weight_succ]; exact le_add_of_nonneg_right (abs_nonneg _)
theorem mass_mono : Monotone r.mass :=
  monotone_nat_of_le_succ fun i => by rw [r.mass_succ]; exact le_add_of_nonneg_right (abs_nonneg _)

theorem grow_on_interval (hR : ∀ i, r.R i ≠ 0)
    {J : ℕ} (hJ : 500 * (c : ℤ) < 10^J) (k : ℕ) :
    r.weight (k+1) < r.weight (k+J+1) := by
  by_contra! hw
  have he : ∀ j, j < J → r.e (k+j+1) = 0 := by
    intro j hj
    have h1 := r.weight_mono (show k+1 ≤ k+j+1 by omega)
    have h2 := r.weight_mono (show k+j+1+1 ≤ k+J+1 by omega)
    rw [r.weight_succ (k+j+1)] at h2
    exact abs_nonpos_iff.mp (by omega)
  have hh : ∀ j ≤ J, (10:ℤ)^j ≤ |r.R (k+j)| := by
    intro j
    induction j with
    | zero =>
      have := hR k
      rw [pow_zero, Nat.add_zero]
      have := abs_pos.mpr this
      omega
    | succ i ih =>
      intro hi
      specialize ih (by omega)
      rw [← Nat.add_assoc, r.high, he i hi, mul_zero, sub_zero, abs_mul,
        abs_of_nonneg (by decide : (0:ℤ) ≤ 10), pow_succ]
      omega
  exact hJ.not_ge ((hh J le_rfl).trans (r.small _))

theorem time_bound {w : ℕ} (hw : 1 ≤ w) (hca : c < 10*a)
    (ha : a < 10^(8*w+8)) (hR : ∀ i, r.R i ≠ 0) :
    10 ≤ r.weight (1000*w+1) := by
  let J := 8*w + 12
  have hJ : 500 * (c : ℤ) < 10^J := by
    have hx : 10^J = 10^(8*w+8) * (10000:ℕ) := by
      rw [show J = (8*w+8)+4 by omega, pow_add]
      rfl
    exact_mod_cast (show 500*c < 10^J by rw [hx]; omega)
  have ht : ∀ i : ℕ, (i : ℤ) ≤ r.weight (i*J + 1) := by
    intro i
    induction i with
    | zero =>
      simp [weight]
    | succ i ih =>
      have hg := r.grow_on_interval hR hJ (i*J)
      rw [Nat.succ_mul]
      omega
  exact (ht 10).trans (r.weight_mono (by unfold J; omega))

theorem first_stop {w : ℕ} (hw : 1 ≤ w) (hca : c < 10*a)
    (ha : a < 10^(8*w+8)) (hR : ∀ i, r.R i ≠ 0) :
    ∃ m ≤ 1000*w, r.weight m ≤ 9 ∧ (∀ j < m, |r.R j| ≤ 200 * (c : ℤ)) ∧
      (10 ≤ r.weight (m+1) ∨ 200 * (c : ℤ) < |r.R m|) := by
  let p (i : ℕ) := 10 ≤ r.weight (i+1) ∨ 200 * (c : ℤ) < |r.R i|
  have ht : p (1000*w) := Or.inl (r.time_bound hw hca ha hR)
  have h : ∃ i, p i := ⟨_, ht⟩
  let m := Nat.find h
  have hn : ∀ j < m, ¬ p j := fun j hj => Nat.find_min h hj
  refine ⟨m, Nat.find_min' h ht, ?_, ?_, Nat.find_spec h⟩
  · cases hm : m with
    | zero => simp [weight]
    | succ j =>
      have := hn j (by omega)
      dsimp [p] at this
      omega
  · intro j hj
    have := hn j hj
    dsimp [p] at this
    omega

theorem mass_weight (k : ℕ) :
    9*r.mass (k+1) + 100*(c:ℤ)*|r.e 0| ≤
      10*|r.R k| + 100*(c:ℤ)*r.weight (k+1) := by
  induction k with
  | zero =>
    simp only [weight, mass, Nat.zero_add, sum_range_one]
    have := abs_nonneg (r.R 0)
    omega
  | succ j ih =>
    have step : 10 * |r.R j| ≤ |r.R (j+1)| + 100*(c:ℤ)*|r.e (j+1)| := by
      have h := abs_add_le (r.R (j+1)) (100 * (c:ℤ) * r.e (j+1))
      rw [show r.R (j+1) + 100 * (c:ℤ) * r.e (j+1) = 10 * r.R j by rw [r.high]; ring,
        abs_mul, abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 10),
        abs_of_nonneg (show (0:ℤ) ≤ 100 * c by positivity)] at h
      exact h
    rw [r.mass_succ (j+1), r.weight_succ (j+1), mul_add (100 * (c:ℤ))]
    omega

theorem mass_bound (hc : 0 < c) (ha : a < 8*c) {m : ℕ} (hw : r.weight m ≤ 9)
    (hR : ∀ j < m, |r.R j| ≤ 200 * (c:ℤ)) :
    r.mass (m+1) + 100 * (c:ℤ) + 12 * a < 1000 * (c:ℤ) := by
  rw [r.mass_succ]
  have hs := r.small m
  cases m with
  | zero =>
    have hm : r.mass 0 = 0 := by simp [mass]
    omega
  | succ j =>
    have h1 := r.mass_weight j
    have h2 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 100 * (c:ℤ) by positivity)
    have h3 := hR j (by omega)
    have hp : (0:ℤ) ≤ 100 * c * |r.e 0| := by positivity
    have h4 := hR 0 (by omega)
    rw [r.high0, abs_le] at h4
    have h5 : 100 * (c:ℤ) * r.e 0 ≤ 100 * (c:ℤ) * |r.e 0| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    omega

end Response
end Pal355148

namespace Pal355148
open Finset

/-- Two-end conditions on the digit differences for a pair of binary inputs. -/
def Possible (a c m : ℕ) (δ : ℕ → ℤ) : Prop :=
  ∃ z B G : ℕ → ℤ, B 0 = 0 ∧ G 0 = 0 ∧
    ∀ j ≤ m, |z j| ≤ 9 ∧
      B j + 101 * (a : ℤ) * δ j = c * z j + 10 * B (j+1) ∧
      G (j+1) = 10 * G j + 101 * (a : ℤ) * δ j - 100 * (c : ℤ) * z j ∧
      |G (j+1)| < 100 * (c : ℤ) + 12 * a

def responseSum (f δ : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ range k, f j * δ (k - 1 - j)

theorem responseSum_step (f δ : ℕ → ℤ) (k : ℕ) :
    responseSum f δ (k+1) = f 0 * δ k + responseSum (fun j => f (j+1)) δ k := by
  unfold responseSum
  rw [sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, ← Nat.sub_sub]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show k - j - 1 = k - 1 - j by omega]

namespace Response
variable {a c : ℕ} (r : Response a c)
theorem low_sum (δ : ℕ → ℤ) (k : ℕ) :
    responseSum (fun j => r.b (j+1)) δ k + 101 * (a : ℤ) * δ k =
    c * responseSum r.e δ (k+1) + 10 * responseSum (fun j => r.b (j+1)) δ (k+1) := by
  rw [add_comm, ← r.low0, ← responseSum_step]
  unfold responseSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [r.low j]
  ring

theorem high_sum (δ : ℕ → ℤ) (k : ℕ) :
    responseSum r.R δ (k+1) = 10 * responseSum r.R δ k + 101 * (a : ℤ) * δ k -
      100 * (c : ℤ) * responseSum r.e δ (k+1) := by
  rw [responseSum_step, responseSum_step r.e, r.high0]
  have hs : responseSum (fun j => r.R (j+1)) δ k =
      10 * responseSum r.R δ k - 100 * (c:ℤ) * responseSum (fun j => r.e (j+1)) δ k := by
    unfold responseSum
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only
    rw [r.high]
    ring
  rw [hs]
  ring

theorem responseSum_le {δ : ℕ → ℤ} (hδ : ∀ j, |δ j| ≤ 1) (k : ℕ) :
    |responseSum r.R δ k| ≤ r.mass k := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hδ _)

private theorem cancel_ten {z : ℤ} (h10 : c.Coprime 10) (hd : (10:ℤ) ∣ c * z) :
    (10:ℤ) ∣ z := by
  obtain ⟨w, hw⟩ := Int.mod_coprime h10
  have hv := (hw.mul_right z).dvd
  rw [one_mul, mul_right_comm] at hv
  have ht : (10:ℤ) ∣ z - ↑c * z * w := hv
  simpa using dvd_add ht (dvd_mul_of_dvd_left hd w)

theorem exact_response {δ : ℕ → ℤ} {m : ℕ} (hc : 0 < c) (h10 : c.Coprime 10)
    (ht : r.mass (m+1) + 100 * (c:ℤ) + 12 * a < 1000 * (c:ℤ))
    (hδ : ∀ j, |δ j| ≤ 1) (hp : Possible a c m δ) :
    |responseSum r.e δ (m+1)| ≤ 9 ∧
    |responseSum r.R δ (m+1)| < 100 * (c:ℤ) + 12 * a := by
  obtain ⟨z, B, G, hB, hG, hz⟩ := hp
  have step (i : ℕ) (hi : i ≤ m)
      (hb : B i = responseSum (fun j => r.b (j+1)) δ i)
      (hg : G i = responseSum r.R δ i) :
      z i = responseSum r.e δ (i+1) ∧
      B (i+1) = responseSum (fun j => r.b (j+1)) δ (i+1) ∧
      G (i+1) = responseSum r.R δ (i+1) := by
    obtain ⟨_, hlow, hhigh, hbound⟩ := hz i hi
    rw [hb] at hlow
    rw [hg] at hhigh
    have hd : (10 : ℤ) ∣ c * (z i - responseSum r.e δ (i+1)) := by
      refine ⟨responseSum (fun j => r.b (j+1)) δ (i+1) - B (i+1), ?_⟩
      linear_combination r.low_sum δ i - hlow
    obtain ⟨w, hw⟩ := cancel_ten h10 hd
    have hdiff : responseSum r.R δ (i+1) - G (i+1) = 1000 * (c:ℤ) * w := by
      linear_combination r.high_sum δ i - hhigh + 100 * (c:ℤ) * hw
    have hb1 := (r.responseSum_le hδ (i+1)).trans (r.mass_mono (show i+1 ≤ m+1 by omega))
    have hwm : |1000 * (c:ℤ) * w| < 1000 * (c:ℤ) := by
      rw [← hdiff]
      exact (abs_sub _ _).trans_lt (by omega)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1000 * (c:ℤ) by positivity)] at hwm
    have hw0 : w = 0 := by
      by_contra hne
      have hpos := abs_pos.mpr hne
      exact hwm.not_ge (le_mul_of_one_le_right (by positivity) (by omega))
    rw [hw0, mul_zero] at hdiff hw
    have hEq := sub_eq_zero.mp hw
    rw [hEq] at hlow
    refine ⟨hEq, ?_, (sub_eq_zero.mp hdiff).symm⟩
    have hl := r.low_sum δ i
    omega
  have state : ∀ i ≤ m, B i = responseSum (fun j => r.b (j+1)) δ i ∧
      G i = responseSum r.R δ i := by
    intro i
    induction i with
    | zero => simp [responseSum, hB, hG]
    | succ i ih =>
      intro hi
      obtain ⟨hb,hg⟩ := ih (by omega)
      exact (step i (by omega) hb hg).2
  obtain ⟨hb,hg⟩ := state _ le_rfl
  obtain ⟨he,_,hr⟩ := step _ le_rfl hb hg
  rw [← he, ← hr]
  exact ⟨(hz m le_rfl).1,(hz m le_rfl).2.2.2⟩

end Response
end Pal355148

namespace Pal355148
open Finset
namespace Response
variable {a c : ℕ} (r : Response a c)

def taps (n : ℕ) : Finset ℕ := (range n).filter (fun j => r.e j ≠ 0)
theorem card_taps (n : ℕ) : ((r.taps n).card : ℤ) ≤ r.weight n := by
  have h : ((r.taps n).card : ℤ) = ∑ _j ∈ r.taps n, (1:ℤ) := by simp
  rw [h]
  unfold taps weight
  rw [sum_filter]
  apply sum_le_sum
  intro j _
  by_cases he : r.e j = 0
  · simp [he]
  · rw [if_pos he]
    have := abs_pos.mpr he
    omega

/-- Large total variation, detected using the signs of the nonzero taps. -/
theorem forbid_digit {m : ℕ} (h : r.weight m ≤ 9) (ht : 10 ≤ r.weight (m+1)) :
    ∃ S : Finset ℕ, ∃ f g : ℕ → Bool, S.card ≤ 32 ∧ (∀ u ∈ S, u ≤ m) ∧
      ∀ δ : ℕ → ℤ, (∀ u ∈ S, δ u = (if f u then (1:ℤ) else 0) -
        (if g u then (1:ℤ) else 0)) → 10 ≤ |responseSum r.e δ (m+1)| := by
  let S := (r.taps (m+1)).image fun j => m-j
  let f := fun u => decide (0 < r.e (m-u))
  let g := fun u => decide (r.e (m-u) < 0)
  refine ⟨S, f, g, ?_, ?_, ?_⟩
  · have hs : r.taps (m+1) ⊆ insert m (r.taps m) := by
      intro j hj
      simp only [taps, mem_filter, mem_range, mem_insert] at hj ⊢
      by_cases hjm : j = m
      · exact Or.inl hjm
      · exact Or.inr ⟨by omega,hj.2⟩
    have hv := (card_le_card hs).trans (card_insert_le _ _)
    have := r.card_taps m
    exact card_image_le.trans (by omega)
  · intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact Nat.sub_le _ _
  · intro δ hδ
    have he : responseSum r.e δ (m+1) = r.weight (m+1) := by
      apply sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
      by_cases hz : r.e j = 0
      · simp [hz]
      have hx : m-j ∈ S := mem_image.mpr ⟨j, mem_filter.mpr ⟨hj,hz⟩, rfl⟩
      rw [Nat.add_sub_cancel, hδ _ hx]
      simp only [f,g,Nat.sub_sub_self hjm, decide_eq_true_eq]
      rcases lt_or_gt_of_ne hz with hn|hp
      · rw [if_neg hn.not_gt, if_pos hn, abs_of_neg hn]
        ring
      · rw [if_pos hp, if_neg hp.not_gt, abs_of_pos hp]
        ring
    rw [he]
    exact ht.trans (le_abs_self _)

theorem tail_mass (m : ℕ) :
    (∑ j ∈ range m, |r.R (j+3)|) ≤ r.mass (m+3) := by
  unfold mass
  rw [Nat.add_comm m 3, sum_range_add]
  simp_rw [Nat.add_comm 3]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)

end Response
end Pal355148

namespace Pal355148
open Finset
namespace Response
variable {a c : ℕ} (r : Response a c)

/-- A three-step gap reduces an error by a factor of 1000. -/
theorem gap3 {j : ℕ} (h : ∀ u : ℕ, u < 3 → r.e (j+1+u) = 0) :
    1000 * |r.R j| = |r.R (j+3)| := by
  have hr : r.R (j+3) = 1000 * r.R j := by
    rw [r.high (j+2), r.high (j+1), r.high j, h 2 (by decide), h 1 (by decide), h 0 (by decide)]
    ring
  rw [hr, abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 1000)]

/-- If the real error became large first, isolate the last error by blanking
three positions behind each nonzero coefficient and behind the endpoint. -/
theorem forbid_error {m : ℕ} (h : r.weight (m+1) ≤ 9)
    (ht : 200 * (c:ℤ) < |r.R m|) (hs : r.mass (m+1) < 1000 * (c:ℤ)) :
    ∃ S : Finset ℕ, ∃ f g : ℕ → Bool, S.card ≤ 32 ∧ (∀ u ∈ S, u ≤ m) ∧
      ∀ δ : ℕ → ℤ, (∀ u, |δ u| ≤ 1) →
      (∀ u ∈ S, δ u = (if f u then (1:ℤ) else 0) -
        (if g u then (1:ℤ) else 0)) → 198 * (c:ℤ) < |responseSum r.R δ (m+1)| := by
  let I := insert m (r.taps (m+1))
  let U := (I ×ˢ range 3).image fun x => (m - x.1) + 1 + x.2
  let S := insert 0 (U.filter (· ≤ m))
  let f := fun u : ℕ => decide (u = 0)
  refine ⟨S,f,(fun _ => false),?_,?_,?_⟩
  · have htaps := r.card_taps (m+1)
    have hI : I.card ≤ 10 := (card_insert_le _ _).trans (by omega)
    have hu : U.card ≤ I.card * 3 := card_image_le.trans (by rw [card_product,card_range])
    have hv := card_filter_le U (fun u => u ≤ m)
    exact (card_insert_le _ _).trans (by omega)
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · omega
    · exact (mem_filter.mp hu).2
  intro δ hδ he
  have h0 : δ 0 = 1 := by simpa [f] using he 0 (mem_insert_self 0 _)
  have hskip (j : ℕ) (hj : j < m) (hne : δ (m-j) ≠ 0)
      (k : ℕ) (hk : k ∈ I) (hjk : j < k) (hkm : k ≤ m) : j+3 < k := by
    by_contra! hle
    have hmem : m - j ∈ S := by
      apply mem_insert_of_mem
      refine mem_filter.mpr ⟨?_, Nat.sub_le _ _⟩
      apply mem_image.mpr
      refine ⟨(k,k-j-1),mem_product.mpr ⟨hk,mem_range.mpr (by dsimp; omega)⟩,?_⟩
      dsimp
      omega
    have hne' : m - j ≠ 0 := by omega
    exact hne (by simpa [f,hne'] using he (m-j) hmem)
  have hm : r.mass (m+3) ≤ 2000 * (c:ℤ) := by
    rw [r.mass_succ (m+2),r.mass_succ (m+1)]
    have := r.small (m+2)
    have := r.small (m+1)
    omega
  let t : ℤ := ∑ j ∈ range m, r.R j * δ (m-j)
  have hsmall : 1000 * |t| ≤ 2000 * (c:ℤ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs
      (fun j => r.R j * δ (m-j)) (range m)) (by decide : (0:ℤ) ≤ 1000)) ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) ((r.tail_mass m).trans hm)
    intro j hj
    have hj' := mem_range.mp hj
    by_cases hne : δ (m-j) = 0
    · rw [hne, mul_zero, abs_zero, mul_zero]
      exact abs_nonneg _
    have hjm := hskip j hj' hne m (mem_insert_self _ _) (by omega) le_rfl
    have hg : ∀ u : ℕ, u < 3 → r.e (j+1+u) = 0 := by
      intro u hu
      by_contra hn
      have hmem : j+1+u ∈ I := mem_insert_of_mem
        (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)
      have := hskip j hj' hne _ hmem (by omega) (by omega)
      omega
    rw [abs_mul, ← mul_assoc, r.gap3 hg]
    exact mul_le_of_le_one_right (abs_nonneg _) (hδ _)
  have heq : responseSum r.R δ (m+1) = t + r.R m := by
    unfold responseSum
    simp only [Nat.add_sub_cancel, sum_range_succ, Nat.sub_self, h0, mul_one, t]
  rw [heq]
  have ha := abs_sub (t + r.R m) t
  rw [add_sub_cancel_left] at ha
  omega

end Response
end Pal355148

namespace Pal355148
open Finset

/-- A fixed forbidden pair on at most 32 positions, uniformly in the input length. -/
theorem sparse_obstruction {a c w : ℕ} (hw : 1 ≤ w) (hc : 1 < c)
    (hcop : c.Coprime (101*a)) (h10 : c.Coprime 10)
    (hca : c < 10*a) (hac : a < 8*c) (ha : a < 10^(8*w+8)) :
    ∃ m ≤ 1000*w, ∃ S : Finset ℕ, ∃ f g : ℕ → Bool, S.card ≤ 32 ∧ (∀ u ∈ S, u ≤ m) ∧
      ∀ δ : ℕ → ℤ, (∀ u, |δ u| ≤ 1) →
      (∀ u ∈ S, δ u = (if f u then (1:ℤ) else 0) -
        (if g u then (1:ℤ) else 0)) → ¬ Possible a c m δ := by
  have hc0 : 0 < c := by omega
  obtain ⟨r⟩ := response_exists (a := a) hc0 h10
  obtain ⟨m,hm,h1,h2,hstop⟩ := r.first_stop hw hca ha (r.nonzero hc hcop h10)
  have hb := r.mass_bound hc0 hac h1 h2
  refine ⟨m,hm,?_⟩
  by_cases h : 10 ≤ r.weight (m+1)
  · obtain ⟨S,f,g,hS,hSm,hf⟩ := r.forbid_digit h1 h
    refine ⟨S,f,g,hS,hSm,?_⟩
    intro δ hδ hs hp
    have ht := hf δ hs
    have := (r.exact_response hc0 h10 hb hδ hp).1
    omega
  · obtain ⟨S,f,g,hS,hSm,hf⟩ := r.forbid_error (m:=m) (by omega) (hstop.resolve_left h) (by omega)
    refine ⟨S,f,g,hS,hSm,?_⟩
    intro δ hδ hs hp
    have ht := hf δ hδ hs
    have := (r.exact_response hc0 h10 hb hδ hp).2
    omega

end Pal355148

/-! ## Factor allocation and elementary decimal arithmetic -/

namespace Pal355148

/-- If two natural numbers have the same quotient on division by `H`, then their
difference is less than `H`. -/
private lemma PFac_sub_lt_of_div_eq {H y y' : ℕ} (hH : 0 < H)
    (hd : y / H = y' / H) : y - y' < H := by
  have hy : y = y / H * H + y % H := (Nat.div_add_mod' y H).symm
  have hy' : y' = y' / H * H + y' % H := (Nat.div_add_mod' y' H).symm
  have hq : y' / H * H = y / H * H := by rw [hd]
  rw [hy, hy', hq]
  calc y / H * H + y % H - (y / H * H + y' % H)
      = y % H - y' % H := Nat.add_sub_add_left _ _ _
    _ ≤ y % H := Nat.sub_le _ _
    _ < H := Nat.mod_lt y hH

/-- The one-sided form of `same_cofactor`: under the additional assumption
`y' ≤ y`. -/
private lemma PFac_same_cofactor_le {A M H a c c' y y' : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hA : M * H ≤ 2 * A)
    (hc : Nat.Coprime M A) (ha : 2 * a < M * M)
    (hy : a * y = A * c) (hy' : a * y' = A * c')
    (hd : y / H = y' / H) (hm : y % M = y' % M)
    (hle : y' ≤ y) : c = c' := by
  have hApos : 0 < A := by
    have h1 : 0 < M * H := Nat.mul_pos hM hH
    have h2 : 0 < 2 * A := lt_of_lt_of_le h1 hA
    omega
  have hsub : y - y' < H := PFac_sub_lt_of_div_eq hH hd
  have hMdy : M ∣ y - y' := by
    have hmodeq : y' ≡ y [MOD M] := hm.symm
    exact hmodeq.dvd'
  have hc'c : c' ≤ c := by
    apply Nat.le_of_mul_le_mul_left (c := A)
    · rw [← hy, ← hy']
      exact Nat.mul_le_mul_left a hle
    · exact hApos
  have hdiff : A * (c - c') = a * (y - y') := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, ← hy, ← hy']
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · have hc0 : c = 0 := by
      have h : A * c = 0 := by rw [← hy, ha0, zero_mul]
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact h
    have hc'0 : c' = 0 := by
      have h : A * c' = 0 := by rw [← hy', ha0, zero_mul]
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact h
    rw [hc0, hc'0]
  · have haH : a * H < M * A := by
      have h1 : (2 * a) * H < M * M * H := Nat.mul_lt_mul_of_pos_right ha hH
      have h2 : M * (M * H) ≤ M * (2 * A) := Nat.mul_le_mul_left M hA
      have h1' : 2 * (a * H) < M * (M * H) := by
        calc 2 * (a * H) = (2 * a) * H := by ring
          _ < M * M * H := h1
          _ = M * (M * H) := by ring
      have h2' : M * (M * H) ≤ 2 * (M * A) := by
        calc M * (M * H) ≤ M * (2 * A) := h2
          _ = 2 * (M * A) := by ring
      exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1' h2')
    have hlt1 : A * (c - c') < a * H := by
      rw [hdiff]
      exact Nat.mul_lt_mul_of_pos_left hsub hapos
    have hlt2 : A * (c - c') < M * A := lt_of_lt_of_le hlt1 (le_of_lt haH)
    have hlt3 : A * (c - c') < A * M := by
      rwa [Nat.mul_comm M A] at hlt2
    have hltM : c - c' < M := Nat.lt_of_mul_lt_mul_left hlt3
    have hMcc : M ∣ c - c' := by
      apply hc.dvd_of_dvd_mul_left
      rw [hdiff]
      exact dvd_mul_of_dvd_right hMdy a
    have hzero : c - c' = 0 := Nat.eq_zero_of_dvd_of_lt hMcc hltM
    exact le_antisymm (Nat.le_of_sub_eq_zero hzero) hc'c

theorem orient_pair {A q X Y : ℕ} (hA : 0 < A) (hq : 0 < q) (hp : X * Y = A * q) :
    ∃ x y a c : ℕ, ((x = X ∧ y = Y) ∨ (x = Y ∧ y = X)) ∧
      0 < a ∧ 0 < c ∧ Nat.Coprime a c ∧ a ∣ A ∧ c ∣ q ∧
      a * a ≤ A ∧ c * x = a * q ∧ a * y = A * c := by
  set g := Nat.gcd X q with hg
  set a := X / g with ha
  set c := q / g with hc
  have hgX : g ∣ X := by rw [hg]; exact Nat.gcd_dvd_left X q
  have hgq : g ∣ q := by rw [hg]; exact Nat.gcd_dvd_right X q
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_right X hq
  have hXa : X = g * a := by
    rw [ha]
    exact (Nat.mul_div_cancel' hgX).symm
  have hqc : q = g * c := by
    rw [hc]
    exact (Nat.mul_div_cancel' hgq).symm
  have hcop : Nat.Coprime a c := by
    rw [ha, hc, hg]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hg]; exact hgpos)
  have hXY : X * Y ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (ne_of_gt hA) (ne_of_gt hq)
  have hXpos : 0 < X :=
    Nat.pos_of_ne_zero (fun h => hXY (by rw [h]; exact zero_mul Y))
  have hapos : 0 < a := by
    rw [ha]
    exact Nat.div_pos (Nat.le_of_dvd hXpos hgX) hgpos
  have hcpos : 0 < c := by
    rw [hc]
    exact Nat.div_pos (Nat.le_of_dvd hq hgq) hgpos
  have hcore : a * Y = A * c := by
    have h2 : g * (a * Y) = g * (A * c) := by
      calc g * (a * Y) = g * a * Y := by ring
        _ = X * Y := by rw [← hXa]
        _ = A * q := hp
        _ = A * (g * c) := by rw [← hqc]
        _ = g * (A * c) := by ring
    exact Nat.mul_left_cancel hgpos h2
  have haA : a ∣ A := by
    apply hcop.dvd_of_dvd_mul_right
    exact ⟨Y, hcore.symm⟩
  set v := A / a with hv
  have hAv : A = a * v := by
    rw [hv]
    exact (Nat.mul_div_cancel' haA).symm
  have hYv : Y = c * v := by
    have h : a * Y = a * (c * v) := by
      rw [hcore, hAv]
      ring
    exact Nat.mul_left_cancel hapos h
  have hvpos : 0 < v := by
    rw [hv]
    exact Nat.div_pos (Nat.le_of_dvd hA haA) hapos
  by_cases hcase : a * a ≤ A
  · refine ⟨X, Y, a, c, Or.inl ⟨rfl, rfl⟩, hapos, hcpos, hcop, haA, ?_,
      hcase, ?_, hcore⟩
    · exact ⟨g, by rw [hqc]; ring⟩
    · rw [hXa, hqc]
      ring
  · have hgt : A < a * a := Nat.lt_of_not_le hcase
    have hvlt : v < a := by
      have h : a * v < a * a := by
        rw [← hAv]
        exact hgt
      exact Nat.lt_of_mul_lt_mul_left h
    have hvv : v * v ≤ A :=
      le_of_lt (by
        calc v * v < a * v := Nat.mul_lt_mul_of_pos_right hvlt hvpos
          _ = A := hAv.symm)
    set d := Nat.gcd v g with hdg
    set a2 := v / d with ha2
    set c2 := g / d with hc2
    have hdpos : 0 < d := by
      rw [hdg]
      exact Nat.gcd_pos_of_pos_right v hgpos
    have hdv : d ∣ v := by rw [hdg]; exact Nat.gcd_dvd_left v g
    have hdgd : d ∣ g := by rw [hdg]; exact Nat.gcd_dvd_right v g
    have hvd : v = d * a2 := by
      rw [ha2]
      exact (Nat.mul_div_cancel' hdv).symm
    have hgd : g = d * c2 := by
      rw [hc2]
      exact (Nat.mul_div_cancel' hdgd).symm
    have hcop2 : Nat.Coprime a2 c2 := by
      rw [ha2, hc2, hdg]
      exact Nat.coprime_div_gcd_div_gcd (by rw [← hdg]; exact hdpos)
    have ha2pos : 0 < a2 := by
      rw [ha2]
      exact Nat.div_pos (Nat.le_of_dvd hvpos hdv) hdpos
    have hc2pos : 0 < c2 := by
      rw [hc2]
      exact Nat.div_pos (Nat.le_of_dvd hgpos hdgd) hdpos
    have ha2A : a2 ∣ A := by
      refine ⟨a * d, ?_⟩
      rw [hAv, hvd]
      ring
    have hc2q : c2 ∣ q := by
      refine ⟨d * c, ?_⟩
      rw [hqc, hgd]
      ring
    have ha2sq : a2 * a2 ≤ A := by
      have hle1 : a2 ≤ v := by rw [ha2]; exact Nat.div_le_self v d
      exact le_trans (Nat.mul_le_mul hle1 hle1) hvv
    refine ⟨Y, X, a2, c2, Or.inr ⟨rfl, rfl⟩, ha2pos, hc2pos, hcop2, ha2A, hc2q,
      ha2sq, ?_, ?_⟩
    · rw [hYv, hqc, hvd, hgd]
      ring
    · rw [hXa, hAv, hvd, hgd]
      ring

theorem same_cofactor {A M H a c c' y y' : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hA : M * H ≤ 2 * A)
    (hc : Nat.Coprime M A) (ha : 2 * a < M * M)
    (hy : a * y = A * c) (hy' : a * y' = A * c')
    (hd : y / H = y' / H) (hm : y % M = y' % M) : c = c' := by
  rcases le_total y' y with hle | hle
  · exact PFac_same_cofactor_le hM hH hA hc ha hy hy' hd hm hle
  · exact (PFac_same_cofactor_le hM hH hA hc ha hy' hy hd.symm hm.symm hle).symm

end Pal355148

namespace Pal355148

abbrev IsPal10 (d x : ℕ) : Prop :=
  (Nat.digits 10 x).length = d ∧ (Nat.digits 10 x).reverse = Nat.digits 10 x

def head10 (d k x : ℕ) : ℕ := x / 10^(d-k)

/-- The digit at position `i` (from the right) equals the corresponding digit
from the left for a decimal palindrome. -/
theorem pal10_mirror {x d k : ℕ} (hp : IsPal10 d x) (hk : k < d) :
    x / 10^k % 10 = x / 10^(d-1-k) % 10 := by
  let L := Nat.digits 10 x
  have hLd : L.length = d := hp.1
  have hpal : L.reverse = L := hp.2
  have hkL : k < L.length := by omega
  have hget : L.getD k 0 = L.getD (d - 1 - k) 0 := by
    have h? : L.reverse[k]? = L[d - 1 - k]? := by
      rw [List.getElem?_reverse (l := L) (i := k) hkL]
      rw [show L.length - 1 - k = d - 1 - k by omega]
    rw [hpal] at h?
    simpa [List.getD_eq_getElem?_getD] using
      congrArg (fun o : Option ℕ => o.getD 0) h?
  rw [← Nat.getD_digits x k (by norm_num),
    ← Nat.getD_digits x (d - 1 - k) (by norm_num)]
  exact hget

/-- An `d`-digit decimal palindrome lies in `[10^(d-1), 10^d)`. -/
theorem pal10_bounds {x d : ℕ} (hp : IsPal10 d x) (hd : 0 < d) :
    10^(d-1) ≤ x ∧ x < 10^d := by
  constructor
  · have hlen : (Nat.digits 10 x).length = d := hp.1
    have hlt : d - 1 < (Nat.digits 10 x).length := by omega
    exact (Nat.lt_digits_length_iff (b := 10) (k := d - 1) (by norm_num) x).mp hlt
  · have h := Nat.lt_base_pow_length_digits (b := 10) (m := x) (by norm_num)
    rwa [hp.1] at h

/-- Any number in `[10^(d-1), 10^d)` has exactly `d` decimal digits. -/
theorem pal10_has_digits {x d : ℕ} (hd : 0 < d) (h1 : 10^(d-1) ≤ x) (h2 : x < 10^d) :
    (Nat.digits 10 x).length = d := by
  apply le_antisymm
  · exact (Nat.digits_length_le_iff (b := 10) (k := d) (by norm_num) x).mpr h2
  · have hlt : d - 1 < (Nat.digits 10 x).length :=
      (Nat.lt_digits_length_iff (b := 10) (k := d - 1) (by norm_num) x).mpr h1
    omega

/-- Equal `k`-digit prefixes of two `d`-digit decimal palindromes have equal
`k`-digit suffixes. -/
theorem pal10_suffix {x y d k : ℕ} (hp : IsPal10 d x) (hq : IsPal10 d y)
    (hk : k ≤ d) (he : head10 d k x = head10 d k y) :
    x % 10^k = y % 10^k := by
  have hdrop : (Nat.digits 10 x).drop (d - k) = (Nat.digits 10 y).drop (d - k) := by
    apply Nat.ofDigits_inj_of_len_eq (b := 10) (by norm_num)
    · have hLlen : ((Nat.digits 10 x).drop (d - k)).length = k := by
        rw [List.length_drop, hp.1]
        exact Nat.sub_sub_self hk
      have hMlen : ((Nat.digits 10 y).drop (d - k)).length = k := by
        rw [List.length_drop, hq.1]
        exact Nat.sub_sub_self hk
      rw [hLlen, hMlen]
    · intro l hl
      exact Nat.digits_lt_base (by norm_num) (List.mem_of_mem_drop hl)
    · intro l hl
      exact Nat.digits_lt_base (by norm_num) (List.mem_of_mem_drop hl)
    · have he' := he
      simp only [head10] at he'
      rw [Nat.self_div_pow_eq_ofDigits_drop (d - k) x (by norm_num),
        Nat.self_div_pow_eq_ofDigits_drop (d - k) y (by norm_num)] at he'
      exact he'
  have htake : (Nat.digits 10 x).take k = (Nat.digits 10 y).take k := by
    have hx : (Nat.digits 10 x).take k = ((Nat.digits 10 x).drop (d - k)).reverse := by
      have h1 := List.take_reverse (xs := Nat.digits 10 x) (i := k)
      rw [hp.2, hp.1] at h1
      exact h1
    have hy : (Nat.digits 10 y).take k = ((Nat.digits 10 y).drop (d - k)).reverse := by
      have h1 := List.take_reverse (xs := Nat.digits 10 y) (i := k)
      rw [hq.2, hq.1] at h1
      exact h1
    rw [hx, hdrop, ← hy]
  rw [Nat.self_mod_pow_eq_ofDigits_take k x (by norm_num),
    Nat.self_mod_pow_eq_ofDigits_take k y (by norm_num), htake]

/-- Adding one digit to a prefix corresponds to adding the next mirrored
decimal digit to the suffix. -/
theorem pal10_step {x d k : ℕ} (hp : IsPal10 d x) (hk : k < d) :
    ∃ v : ℕ, v < 10 ∧ head10 d (k+1) x = 10 * head10 d k x + v ∧
      x % 10^(k+1) = x % 10^k + 10^k * v := by
  let L := Nat.digits 10 x
  have hLd : L.length = d := hp.1
  have hpal : L.reverse = L := hp.2
  let i := d - k - 1
  have hi : i < L.length := by
    dsimp [i]
    omega
  let v := L[i]'hi
  have hv : v < 10 := by
    dsimp [v]
    exact Nat.digits_lt_base (by norm_num) (List.getElem_mem hi)
  have hdropi : L.drop i = v :: L.drop (i+1) := by
    dsimp [v]
    exact List.drop_eq_getElem_cons hi
  refine ⟨v, hv, ?_, ?_⟩
  · have hdi : d - (k+1) = i := by dsimp [i]; omega
    have hdk : d - k = i + 1 := by dsimp [i]; omega
    have hhead_k : head10 d k x = Nat.ofDigits 10 (L.drop (i+1)) := by
      unfold head10
      rw [hdk, Nat.self_div_pow_eq_ofDigits_drop (i+1) x (by norm_num)]
    have hhead_k1 : head10 d (k+1) x = Nat.ofDigits 10 (L.drop i) := by
      unfold head10
      rw [hdi, Nat.self_div_pow_eq_ofDigits_drop i x (by norm_num)]
    rw [hhead_k1, hhead_k, hdropi, Nat.ofDigits_cons]
    ring
  · have htake_succ : L.take (k+1) = L.take k ++ [v] := by
      have h1 := List.take_reverse (xs := L) (i := k+1)
      rw [hpal, hLd] at h1
      rw [show d - (k+1) = i by dsimp [i]; omega] at h1
      rw [hdropi] at h1
      rw [List.reverse_cons] at h1
      have htk : (L.drop (i+1)).reverse = L.take k := by
        have h2 := List.take_reverse (xs := L) (i := k)
        rw [hpal, hLd] at h2
        rw [show d - k = i + 1 by dsimp [i]; omega] at h2
        exact h2.symm
      rw [htk] at h1
      exact h1
    have hmod_succ : x % 10^(k+1) = Nat.ofDigits 10 (L.take (k+1)) := by
      simpa [L] using Nat.self_mod_pow_eq_ofDigits_take (k+1) x (by norm_num)
    have hmod_k : x % 10^k = Nat.ofDigits 10 (L.take k) := by
      simpa [L] using Nat.self_mod_pow_eq_ofDigits_take k x (by norm_num)
    have hlen_take : (L.take k).length = k := by
      rw [List.length_take]
      exact Nat.min_eq_left (by omega)
    rw [hmod_succ, hmod_k, htake_succ, Nat.ofDigits_append, hlen_take,
      Nat.ofDigits_singleton]

/-- A `d`-digit number whose mirrored digits agree is a decimal palindrome. -/
theorem pal10_of_mirror {x d : ℕ} (hd : 0 < d) (h1 : 10^(d-1) ≤ x) (h2 : x < 10^d)
    (h : ∀ k < d, x / 10^k % 10 = x / 10^(d-1-k) % 10) : IsPal10 d x := by
  have hlen : (Nat.digits 10 x).length = d := pal10_has_digits hd h1 h2
  refine ⟨hlen, ?_⟩
  have hgetD : ∀ i < d, (Nat.digits 10 x).getD i 0 =
      (Nat.digits 10 x).getD (d - 1 - i) 0 := by
    intro i hi
    have h' := h i hi
    rw [← Nat.getD_digits x i (by norm_num),
      ← Nat.getD_digits x (d - 1 - i) (by norm_num)] at h'
    exact h'
  apply List.ext_getElem?
  intro i
  by_cases hid : i < d
  · have hiL : i < (Nat.digits 10 x).length := by omega
    have hdi : (Nat.digits 10 x).getD i 0 =
        (Nat.digits 10 x).getD (d - 1 - i) 0 := hgetD i hid
    rw [List.getD_eq_getElem (l := Nat.digits 10 x) (d := 0) (n := i) hiL] at hdi
    have hdiL : d - 1 - i < (Nat.digits 10 x).length := by omega
    rw [List.getD_eq_getElem (l := Nat.digits 10 x) (d := 0) (n := d - 1 - i) hdiL] at hdi
    rw [List.getElem?_reverse hiL]
    rw [show (Nat.digits 10 x).length - 1 - i = d - 1 - i by omega]
    rw [List.getElem?_eq_getElem hdiL, List.getElem?_eq_getElem hiL]
    exact congrArg some hdi.symm
  · have hout : d ≤ i := by omega
    have hiL : (Nat.digits 10 x).length ≤ i := by omega
    have hiR : (Nat.digits 10 x).reverse.length ≤ i := by
      rw [List.length_reverse]
      omega
    rw [List.getElem?_eq_none hiR, List.getElem?_eq_none hiL]

end Pal355148

/-! ## Comparing two solutions with the same initial digits -/

namespace Pal355148
open Finset

/-! Low and high evaluations of a word of signed digits. -/
def lowEval (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range n, f j * 10^j
def highEval (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range n, f j * 10^(n-1-j)

@[simp] theorem lowEval_zero (f : ℕ → ℤ) : lowEval f 0 = 0 := by simp [lowEval]
@[simp] theorem highEval_zero (f : ℕ → ℤ) : highEval f 0 = 0 := by simp [highEval]
theorem lowEval_step (f : ℕ → ℤ) (n : ℕ) :
    lowEval f (n+1) = lowEval f n + f n * 10^n := sum_range_succ _ _
theorem highEval_step (f : ℕ → ℤ) (n : ℕ) :
    highEval f (n+1) = 10 * highEval f n + f n := by
  unfold highEval
  rw [sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjn := mem_range.mp hj
  rw [show n-j = n-1-j+1 by omega,pow_succ]
  ring

theorem lowEval_add (f : ℕ → ℤ) (n m : ℕ) :
    lowEval f (n+m) = lowEval f n + 10^n * lowEval (fun j => f (n+j)) m := by
  unfold lowEval
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem highEval_add (f : ℕ → ℤ) (n m : ℕ) :
    highEval f (n+m) = 10^m * highEval f n + highEval (fun j => f (n+j)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,highEval_step,highEval_step (fun j => f (n+j)), ih, pow_succ]
    ring

theorem signed_bound (f : ℕ → ℤ) (hf : ∀ j, |f j| ≤ 1) (n : ℕ) :
    9 * |lowEval f n| < 10^n ∧ 9 * |highEval f n| < 10^n := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [lowEval_step, highEval_step, pow_succ]
    have hl := abs_add_le (lowEval f i) (f i * 10^i)
    have hh := abs_add_le (10 * highEval f i) (f i)
    rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 10^i by positivity)] at hl
    rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 10 by decide)] at hh
    have h := hf i
    have hw := mul_le_of_le_one_left (show (0:ℤ) ≤ 10^i by positivity) h
    omega

/-- A difference obtained by reflecting a word around a gap. -/
def mirrorEval (d b J : ℕ) (δ : ℕ → ℤ) : ℤ :=
  10^b * lowEval δ J + 10^(d-b-2-J) * highEval δ J

theorem mirror_bounds {J b d : ℕ} (hgap : 2*(b+J)+5 ≤ d)
    {δ : ℕ → ℤ} (hδ : ∀ j, |δ j| ≤ 1) {t : ℕ} (ht : t ≤ J) :
    (10:ℤ)^(b+t) ∣ mirrorEval d b J δ - 10^b * lowEval δ t ∧
    101 * |mirrorEval d b J δ - 10^(d-b-2-t) * highEval δ t| ≤
      12 * (10:ℤ)^(d-b-2-t) := by
  let v := fun j => δ (t+j)
  let H := (10:ℤ)^(d-b-2-J)
  have hl : lowEval δ J = lowEval δ t + 10^t * lowEval v (J-t) := by
    simpa only [Nat.add_sub_of_le ht] using lowEval_add δ t (J-t)
  have hh : highEval δ J = 10^(J-t) * highEval δ t + highEval v (J-t) := by
    simpa only [Nat.add_sub_of_le ht] using highEval_add δ t (J-t)
  have hp : (10:ℤ)^(d-b-2-t) = H * 10^(J-t) := by
    unfold H
    rw [← pow_add, show d-b-2-J+(J-t) = d-b-2-t by omega]
  constructor
  · refine ⟨lowEval v (J-t) + 10^(d-b-2-J-(b+t)) * highEval δ J, ?_⟩
    unfold mirrorEval
    rw [hl, mul_add ((10:ℤ)^(b+t)), ← mul_assoc ((10:ℤ)^(b+t)),
      ← pow_add, show b+t+(d-b-2-J-(b+t)) = d-b-2-J by omega, pow_add]
    ring
  have he : mirrorEval d b J δ - 10^(d-b-2-t) * highEval δ t =
      10^b * lowEval δ J + H * highEval v (J-t) := by
    unfold mirrorEval
    rw [hh,hp]
    unfold H
    ring
  have hH : 0 ≤ H := by unfold H; positivity
  have h1 := (signed_bound δ hδ J).1
  have h2 := (signed_bound v (fun j => hδ (t+j)) (J-t)).2
  have h3 : (1000:ℤ)*10^b*10^J ≤ 10^(d-b-2-t) := by
    rw [show (1000:ℤ)=10^3 by decide, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have h4 := mul_le_mul_of_nonneg_left h1.le (show (0:ℤ) ≤ 1000 * 10^b by positivity)
  have h5 := mul_le_mul_of_nonneg_left h2.le hH
  rw [he]
  have h6 := abs_add_le ((10:ℤ)^b * lowEval δ J) (H * highEval v (J-t))
  rw [abs_mul,abs_mul,abs_of_nonneg hH,abs_of_nonneg (show (0:ℤ) ≤ 10^b by positivity)] at h6
  nlinarith only [h6,h3,h4,h5,hp,show (0:ℤ) ≤ 10^(d-b-2-t) by positivity]

end Pal355148

namespace Pal355148
open Finset

theorem pal10_head_of_suffix {x y d k : ℕ} (hx : IsPal10 d x) (hy : IsPal10 d y)
    (hd : 0 < d) (hk : k ≤ d) (he : x % 10^k = y % 10^k) :
    head10 d k x = head10 d k y := by
  induction k with
  | zero =>
    simp [head10, Nat.div_eq_of_lt (pal10_bounds hx hd).2,
      Nat.div_eq_of_lt (pal10_bounds hy hd).2]
  | succ k ih =>
    have h0 : x % 10^k = y % 10^k := by
      have h := congrArg (· % 10^k) he
      have hv : 10^k ∣ (10:ℕ)^(k+1) := pow_dvd_pow _ (by omega)
      simpa only [Nat.mod_mod_of_dvd _ hv] using h
    obtain ⟨v,_,hv,hx'⟩ := pal10_step hx hk
    obtain ⟨w,_,hw,hy'⟩ := pal10_step hy hk
    rw [hx', hy', h0] at he
    have h1 : v = w := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel he)
    rw [hv, hw, h1, ih (by omega) h0]

def hdDiff (d x y i : ℕ) : ℤ := (head10 d i x : ℤ) - head10 d i y
def loDiff (x y i : ℕ) : ℤ := (↑(x % 10^i) : ℤ) - ↑(y % 10^i)
def newDiff (d x y i : ℕ) : ℤ :=
  (↑(head10 d (i+1) x % 10) : ℤ) - ↑(head10 d (i+1) y % 10)

theorem pal10_diff_step {x y d i : ℕ} (hx : IsPal10 d x) (hy : IsPal10 d y) (hi : i < d) :
    |newDiff d x y i| ≤ 9 ∧
    hdDiff d x y (i+1) = 10 * hdDiff d x y i + newDiff d x y i ∧
    loDiff x y (i+1) = loDiff x y i + 10^i * newDiff d x y i := by
  obtain ⟨v,hv,h1,h2⟩ := pal10_step hx hi
  obtain ⟨w,hw,h3,h4⟩ := pal10_step hy hi
  unfold hdDiff loDiff newDiff
  rw [h1,h2,h3,h4,show (10*head10 d i x+v)%10=v by omega,
    show (10*head10 d i y+w)%10=w by omega]
  push_cast
  refine ⟨abs_le.mpr (by omega), by ring, by ring⟩

theorem diff_low_multiple (x y i : ℕ) :
    (10:ℤ)^i ∣ ((x:ℤ)-y)-loDiff x y i := by
  have hx : (↑(x % 10^i) : ℤ) + (10:ℤ)^i * ↑(x / 10^i) = x := by
    exact_mod_cast Nat.mod_add_div x (10^i)
  have hy : (↑(y % 10^i) : ℤ) + (10:ℤ)^i * ↑(y / 10^i) = y := by
    exact_mod_cast Nat.mod_add_div y (10^i)
  refine ⟨(↑(x / 10^i) : ℤ) - ↑(y / 10^i), ?_⟩
  unfold loDiff
  linear_combination hy - hx

theorem diff_head_error (d x y i : ℕ) :
    |((x:ℤ)-y) - 10^(d-i) * hdDiff d x y i| < 10^(d-i) := by
  have h (a : ℕ) : 10^(d-i) * (head10 d i a:ℤ) ≤ a ∧
      (a:ℤ) < 10^(d-i) * (head10 d i a:ℤ) + 10^(d-i) := by
    have h1 := Nat.mul_div_le a (10^(d-i))
    have h2 := Nat.mod_add_div a (10^(d-i))
    have h3 := Nat.mod_lt a (show 0 < (10:ℕ)^(d-i) by positivity)
    unfold head10
    exact_mod_cast (show 10^(d-i)*(a/10^(d-i)) ≤ a ∧
      a < 10^(d-i)*(a/10^(d-i))+10^(d-i) by omega)
  unfold hdDiff
  rw [mul_sub, abs_lt]
  have := h x
  have := h y
  omega

end Pal355148

namespace Pal355148
open Finset

private theorem visible_error {d b J x y a c t : ℕ}
    (hgap : 2*(b+J)+5 ≤ d) (hc : 0 < c)
    {δ : ℕ → ℤ} (hδ : ∀ j, |δ j| ≤ 1) (ht : t ≤ J)
    (hprod : c * ((x:ℤ)-y) = 101 * (a : ℤ) * mirrorEval d b J δ) :
    |101 * (a:ℤ) * highEval δ t - 100 * (c:ℤ) * hdDiff d x y (b+t)| <
      100 * (c:ℤ) + 12 * a := by
  let U := (10:ℤ)^(d-b-2-t)
  have hU : 0 < U := by unfold U; positivity
  have hm := (mirror_bounds hgap hδ ht).2
  have hv := diff_head_error d x y (b+t)
  have hpow : (10:ℤ)^(d-(b+t)) = 100 * U := by
    unfold U
    rw [show (100:ℤ) = 10^2 by decide, ← pow_add, show d-(b+t)=2+(d-b-2-t) by omega]
  rw [hpow] at hv
  have hh := mul_lt_mul_of_pos_left hv (show 0 < (c:ℤ) by omega)
  have hl := mul_le_mul_of_nonneg_left hm (show 0 ≤ (a:ℤ) by omega)
  have he : U * (101 * (a:ℤ) * highEval δ t - 100 * (c:ℤ) * hdDiff d x y (b+t)) =
      c * (((x:ℤ)-y) - 100 * U * hdDiff d x y (b+t)) -
      101 * a * (mirrorEval d b J δ - U * highEval δ t) := by
    linear_combination -hprod
  apply lt_of_mul_lt_mul_left _ hU.le
  rw [← abs_of_pos hU, ← abs_mul, he, abs_of_pos hU]
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℤ) ≤ c by omega),
    abs_of_nonneg (show 0 ≤ 101 * (a:ℤ) by positivity)]
  change ↑a * (101 * |mirrorEval d b J δ - U * highEval δ t|) ≤ ↑a * (12 * U) at hl
  linarith only [hh,hl]

theorem possible_of_mirror {d b J x y a c m : ℕ}
    (hx : IsPal10 d x) (hy : IsPal10 d y)
    (hgap : 2*(b+J)+5 ≤ d) (hc : 0 < c) (h10 : c.Coprime 10)
    {δ : ℕ → ℤ} (hδ : ∀ j, |δ j| ≤ 1) (hm : m < J)
    (hprod : c * ((x:ℤ)-y) = 101 * (a:ℤ) * mirrorEval d b J δ) :
    Possible a c m δ := by
  let A := fun t => 101 * (a:ℤ) * 10^b * lowEval δ t - c * loDiff x y (b+t)
  let B := fun t => A t / (10:ℤ)^(b+t)
  let G := fun t => 101 * (a:ℤ) * highEval δ t - 100 * (c:ℤ) * hdDiff d x y (b+t)
  have hs : x % 10^b = y % 10^b := by
    have h1 := (mirror_bounds hgap hδ (show 0 ≤ J by omega)).1
    rw [lowEval_zero, mul_zero, sub_zero, Nat.add_zero] at h1
    have h2 : (10:ℤ)^b ∣ ↑(c*x) - ↑(c*y) := by
      push_cast
      rw [← mul_sub,hprod]
      exact dvd_mul_of_dvd_right h1 _
    have he : c*y ≡ c*x [MOD 10^b] := Nat.modEq_iff_dvd.mpr (by push_cast; simpa using h2)
    have hmc : Nat.gcd (10^b) c = 1 := (h10.pow_right b).symm
    exact (he.cancel_left_of_coprime hmc).symm
  have hB (t : ℕ) (ht : t ≤ J) : (10:ℤ)^(b+t) * B t = A t := by
    apply Int.mul_ediv_cancel'
    obtain ⟨w,hw⟩ := (mirror_bounds hgap hδ ht).1
    obtain ⟨v,hv⟩ := diff_low_multiple x y (b+t)
    refine ⟨(c:ℤ)*v - 101*a*w, ?_⟩
    unfold A
    linear_combination (c:ℤ)*hv - 101*(a:ℤ)*hw - hprod
  refine ⟨fun j => newDiff d x y (b+j), B, G, ?_, ?_, ?_⟩
  · have hl : loDiff x y b = 0 := by unfold loDiff; rw [hs,sub_self]
    simp [B,A,hl]
  · have h0 := pal10_head_of_suffix hx hy (by omega) (by omega) hs
    simp [G,hdDiff,h0]
  intro j hj
  obtain ⟨hz,hhi,hlo⟩ := pal10_diff_step hx hy (show b+j < d by omega)
  refine ⟨hz,?_,?_,visible_error hgap hc hδ (by omega) hprod⟩
  · have h1 := hB j (by omega)
    have h2 := hB (j+1) (by omega)
    dsimp only [A] at h1 h2
    rw [← Nat.add_assoc, hlo,lowEval_step,pow_succ] at h2
    apply mul_left_cancel₀ (show (10:ℤ)^(b+j) ≠ 0 by positivity)
    rw [pow_add] at h1 h2 ⊢
    linear_combination h1 - h2
  · dsimp only [G]
    rw [← Nat.add_assoc,hhi,highEval_step]
    ring

end Pal355148

/-! ## The family of palindromes and its decimal carries -/

namespace Pal355148
open Finset

abbrev Word10 := ℕ → ℤ

def symVal (m : ℕ) (f : Word10) : ℤ :=
  10^m * highEval f m + lowEval f m

def GoodWord (m : ℕ) (f : Word10) : Prop :=
  ∀ i < m, 0 ≤ f i ∧ f i ≤ 9

theorem eval_congr {m : ℕ} {f g : Word10} (he : ∀ i < m, f i = g i) :
    highEval f m = highEval g m ∧ lowEval f m = lowEval g m := by
  constructor <;> apply sum_congr rfl <;> intro i hi <;> rw [he i (mem_range.mp hi)]

theorem symVal_congr {m : ℕ} {f g : Word10} (he : ∀ i < m, f i = g i) :
    symVal m f = symVal m g := by
  unfold symVal
  rw [(eval_congr he).1,(eval_congr he).2]

theorem symVal_linear (m : ℕ) (f g : Word10) (x y : ℤ) :
    symVal m (fun i => x * f i + y * g i) = x * symVal m f + y * symVal m g := by
  have h (u : ℕ → ℤ) :
      (∑ i ∈ range m, (x*f i + y*g i) * u i) =
      x * (∑ i ∈ range m, f i * u i) + y * (∑ i ∈ range m, g i * u i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  unfold symVal highEval lowEval
  rw [h (fun i => 10^(m-1-i)), h (fun i => 10^i)]
  ring

theorem symVal_mul (m : ℕ) (f : Word10) (x : ℤ) :
    symVal m (fun i => x*f i) = x * symVal m f := by
  simpa using symVal_linear m f f x 0

theorem eval_bounds {m : ℕ} {f : Word10} (hf : GoodWord m f) :
    (0 ≤ highEval f m ∧ highEval f m < 10^m) ∧
    (0 ≤ lowEval f m ∧ lowEval f m < 10^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih fun i hi => hf i (by omega)
    have h1 := hf m (by omega)
    rw [highEval_step,lowEval_step,pow_succ]
    have h2 := mul_le_mul_of_nonneg_right h1.2 (show (0:ℤ) ≤ 10^m by positivity)
    have h3 := mul_nonneg h1.1 (show (0:ℤ) ≤ 10^m by positivity)
    omega

theorem symVal_bounds {m : ℕ} {f : Word10} (hf : GoodWord m f) :
    0 ≤ symVal m f ∧ symVal m f < 10^(2*m) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := eval_bounds hf
  have h5 := mul_le_mul_of_nonneg_left (show highEval f m ≤ 10^m-1 by omega)
      (show (0:ℤ) ≤ 10^m by positivity)
  have h6 := mul_nonneg (show (0:ℤ) ≤ 10^m by positivity) h1
  unfold symVal
  rw [two_mul,pow_add]
  rw [mul_sub, mul_one] at h5
  omega

theorem symVal_split (f : Word10) (k m : ℕ) :
    symVal (k+m) f = 10^(k+2*m) * highEval f k + lowEval f k +
      10^k * symVal m (fun j => f (k+j)) := by
  unfold symVal
  rw [lowEval_add,highEval_add,two_mul,pow_add,pow_add,pow_add]
  ring

theorem symVal_ends {f : Word10} {m k : ℕ} (hf : GoodWord m f) (hk : k ≤ m)
    {x : ℕ} (hx : (x:ℤ) = symVal m f) :
    (head10 (2*m) k x : ℤ) = highEval f k ∧ (↑(x % 10^k) : ℤ) = lowEval f k := by
  let n := m-k
  have hn : m = k+n := by omega
  let tail := fun i => f (k+i)
  have ht : GoodWord n tail := fun i hi => hf _ (by omega)
  have hg := symVal_bounds ht
  have hff : GoodWord k f := fun i hi => hf _ (by omega)
  obtain ⟨⟨hh,_⟩,⟨hl,hu⟩⟩ := eval_bounds hff
  have he : (x:ℤ) = 10^(k+2*n) * highEval f k + lowEval f k + 10^k * symVal n tail := by
    rw [hx,hn,symVal_split]
  have hp := mul_le_mul_of_nonneg_left (show symVal n tail ≤ 10^(2*n)-1 by omega)
      (show (0:ℤ) ≤ 10^k by positivity)
  rw [mul_sub,mul_one,← pow_add] at hp
  have ht0 := mul_nonneg (show (0:ℤ) ≤ 10^k by positivity) hg.1
  constructor
  · unfold head10
    rw [Int.natCast_ediv,show 2*m-k=k+2*n by omega]
    push_cast
    rw [Int.ediv_eq_iff_of_pos (by positivity),mul_comm (highEval f k)]
    omega
  · rw [Int.natCast_emod]
    push_cast
    rw [he,pow_add,mul_assoc ((10:ℤ)^k),Int.add_mul_emod_self_left,
      add_comm,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hl hu

theorem symVal_pal {f : Word10} {m : ℕ} (hm : 0 < m) (hf : GoodWord m f)
    (h0 : 0 < f 0) {x : ℕ} (hx : (x:ℤ) = symVal m f) : IsPal10 (2*m) x := by
  have hb : 10^(2*m-1) ≤ x := by
    have he := (symVal_ends hf hm hx).1
    rw [highEval_step,highEval_zero] at he
    have h1 : 1 ≤ x/10^(2*m-1) := by
      change (↑(x/10^(2*m-1)) : ℤ) = 10*0 + f 0 at he
      omega
    simpa only [one_mul] using (Nat.le_div_iff_mul_le (by positivity)).mp h1
  have ht : x < 10^(2*m) := by
    have := (symVal_bounds hf).2
    rw [← hx] at this
    exact_mod_cast this
  suffices h : ∀ j < m, x / 10^j % 10 = x / 10^(2*m-1-j) % 10 by
    refine pal10_of_mirror (by omega) hb ht ?_
    intro k hk
    by_cases hkm : k < m
    · exact h k hkm
    have h' := h (2*m-1-k) (by omega)
    rw [show 2*m-1-(2*m-1-k)=k by omega] at h'
    exact h'.symm
  intro j hj
  obtain ⟨hh, hl⟩ := symVal_ends hf hj hx
  rw [highEval_step] at hh
  rw [lowEval_step] at hl
  have hfj := hf j hj
  have hv : (↑(x / 10^(2*m-1-j) % 10) : ℤ) = f j := by
    rw [show 2*m-1-j=2*m-(j+1) by omega, Int.natCast_emod]
    change (head10 (2*m) (j+1) x : ℤ) % 10 = f j
    rw [hh]
    omega
  have hw : (↑(x / 10^j % 10) : ℤ) = f j := by
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, Int.natCast_ediv, hl]
    push_cast
    have hlt := (eval_bounds (show GoodWord j f from fun i hi => hf _ (by omega))).2
    rw [Int.ediv_eq_iff_of_pos (by positivity)]
    omega
  omega

end Pal355148

namespace Pal355148
open Finset

/-- Concatenation, seen as a function of the index from the left. -/
def seqJoin {α : Type} (k : ℕ) (f g : ℕ → α) (i : ℕ) :=
  if i < k then f i else g (i-k)
def seqBlocks {α : Type} (n : ℕ) (f g : ℕ → α) :=
  seqJoin (4*n) (fun i => f (i%4)) g

def Carries (k : ℕ) (f : Word10) (l r : ℤ) : Prop :=
  symVal k f + l = r * 10^(2*k)

abbrev StableBlock (k : ℕ) (f : Word10) (l r l' r' : ℤ) : Prop :=
  lowEval f k + l = 10^k * l' ∧ highEval f k + r' = r * 10^k

theorem carries_join {α : Type} {k m : ℕ} {f g : ℕ → α}
    {l r l' r' : ℤ} (F : α → ℤ) (ho : StableBlock k (F ∘ f) l r l' r')
    (hi : Carries m (F ∘ g) l' r') :
    Carries (k+m) (F ∘ seqJoin k f g) l r := by
  have hfront : ∀ i < k, (F ∘ seqJoin k f g) i = (F ∘ f) i :=
    fun i h => by simp only [Function.comp_apply,seqJoin,if_pos h]
  have htail : (fun j => (F ∘ seqJoin k f g) (k+j)) = F ∘ g := by
    funext j
    simp [seqJoin]
  obtain ⟨hv,hu⟩ := eval_congr hfront
  obtain ⟨hl,hr⟩ := ho
  unfold Carries at hi ⊢
  rw [symVal_split, hv, hu, htail, pow_add, show 2*(k+m)=k+(k+2*m) by omega,
    pow_add, pow_add]
  linear_combination hl + (10:ℤ)^k * 10^(2*m) * hr + (10:ℤ)^k * hi

theorem carries_blocks {α : Type} {m : ℕ} {f g : ℕ → α}
    {l r : ℤ} (F : α → ℤ) (ho : StableBlock 4 (F ∘ f) l r l r)
    (hi : Carries m (F ∘ g) l r) (n : ℕ) :
    Carries (4*n+m) (F ∘ seqBlocks n f g) l r := by
  induction n with
  | zero =>
    have h : seqBlocks 0 f g = g := by funext i; simp [seqBlocks,seqJoin]
    simpa only [h,mul_zero,zero_add] using hi
  | succ n ih =>
    have he : seqBlocks (n+1) f g = seqJoin 4 f (seqBlocks n f g) := by
      funext i
      unfold seqBlocks seqJoin
      by_cases hi4 : i < 4
      · simp only [if_pos (show i < 4*(n+1) by omega),if_pos hi4,Nat.mod_eq_of_lt hi4]
      · rw [if_neg hi4]
        split
        · rename_i h
          simp only [if_pos (show i-4 < 4*n by omega),show (i-4)%4=i%4 by omega]
        · rename_i h
          rw [if_neg (show ¬ i-4 < 4*n by omega),show i-4-4*n=i-4*(n+1) by omega]
    rw [he, show 4*(n+1)+m = 4+(4*n+m) by omega]
    exact carries_join F ho ih

abbrev Triple10 := ℤ × ℤ × ℤ

def frontT : ℕ → Triple10
  | 0 => (1,1,9)
  | 1 => (3,1,7)
  | 2 => (2,8,0)
  | 3 => (0,9,1)
  | 4 => (0,3,7)
  | _ => (2,2,6)

def outerT : ℕ → Triple10
  | 0 => (3,7,1)
  | 1 => (0,6,4)
  | 2 => (3,8,2)
  | _ => (0,0,8)

def innerT : ℕ → Triple10
  | 0 => (0,7,3)
  | 1 => (0,5,5)
  | 2 => (0,2,6)
  | _ => (0,4,4)

def finalT : ℕ → Triple10
  | 0 => (0,7,3)
  | 1 => (0,5,5)
  | _ => (2,4,4)

def oneT : ℕ → Triple10 := fun _ => (2,6,2)
def seed (n : ℕ) := seqJoin 6 frontT (seqBlocks (2*n) outerT
  (seqJoin 1 oneT (seqBlocks (2*n) innerT finalT)))

def u10 (t : Triple10) := 91*t.1-101*t.2.1
def v10 (t : Triple10) := 91*t.1+101*t.2.2

theorem seed_carries (n : ℕ) :
    Carries (16*n+10) (u10 ∘ seed n) (-110) 0 ∧
    Carries (16*n+10) (v10 ∘ seed n) 0 110 := by
  rw [show 16*n+10 = 6 + (4*(2*n)+(1+(4*(2*n)+3))) by omega]
  unfold seed
  constructor
  · refine carries_join u10 (l':=-6) (r':=-50) ?_ ?_
    · decide +kernel
    refine carries_blocks u10 ?_ ?_ _
    · decide +kernel
    refine carries_join u10 (l':=-43) (r':=-76) ?_ ?_
    · decide +kernel
    refine carries_blocks u10 ?_ ?_ _
    · decide +kernel
    · unfold Carries; decide +kernel
  · refine carries_join v10 (l':=86) (r':=42) ?_ ?_
    · decide +kernel
    refine carries_blocks v10 ?_ ?_ _
    · decide +kernel
    refine carries_join v10 (l':=47) (r':=36) ?_ ?_
    · decide +kernel
    refine carries_blocks v10 ?_ ?_ _
    · decide +kernel
    · unfold Carries; decide +kernel

end Pal355148

namespace Pal355148
open Finset

def half (n : ℕ) := 16*n+10
def width (n : ℕ) := 32*n+20
def start (n : ℕ) := 8*n+7

theorem width_eq (n : ℕ) : width n = 2 * half n := by unfold width half; omega

/-- A free digit sequence and its constraints, including zeros past its end. -/
def Allowed (n : ℕ) (s : Word10) : Prop :=
  ∀ i, 0 ≤ s i ∧ s i ≤ 2 ∧ (4*n > i ∨ i%4 ≠ 1 → s i ≤ 1) ∧ (8*n ≤ i → s i = 0)

def pushed (b : ℕ) (f : Word10) (i : ℕ) : ℤ := if i < b then 0 else f (i-b)
def ripple (n : ℕ) (s : Word10) (i : ℕ) : ℤ :=
  pushed (start n) s i + pushed (start n+2) s i
def corr (n : ℕ) (s : Word10) (i : ℕ) : ℤ :=
  ripple n s i - pushed (start n+1) s i

theorem shift_symVal {m b J : ℕ} {s : Word10} (he : ∀ i ≥ J, s i = 0) (hk : b+J ≤ m) :
    symVal m (pushed b s) =
      10^b * lowEval s J + 10^(m+(m-b-J)) * highEval s J := by
  let f := pushed b s
  have h0 : ∀ i < b, f i = (fun _ => (0:ℤ)) i := by
    intro i hi
    exact if_pos hi
  obtain ⟨hh,hl⟩ := eval_congr h0
  rw [show highEval (fun _ => (0:ℤ)) b = 0 by simp [highEval]] at hh
  rw [show lowEval (fun _ => (0:ℤ)) b = 0 by simp [lowEval]] at hl
  have hss : (fun j => f (b+j)) = s := by
    funext j
    simp [f,pushed]
  have hzz : (fun j => f (b+J+j)) = (fun _ => (0:ℤ)) := by
    funext j
    have hv : b ≤ b+J+j := by omega
    exact (if_neg (not_lt.mpr hv)).trans (he _ (by omega))
  have hh1 : highEval f (b+J) = highEval s J := by
    rw [highEval_add,hss,hh,mul_zero,zero_add]
  have hl1 : lowEval f (b+J) = 10^b * lowEval s J := by
    rw [lowEval_add,hss,hl,zero_add]
  have hh2 := highEval_add f (b+J) (m-b-J)
  have hl2 := lowEval_add f (b+J) (m-b-J)
  rw [show b+J+(m-b-J)=m by omega,hzz,hh1,show
    highEval (fun _ => (0:ℤ)) (m-b-J) = 0 by simp [highEval], add_zero] at hh2
  rw [show b+J+(m-b-J)=m by omega,hzz,hl1,show
    lowEval (fun _ => (0:ℤ)) (m-b-J) = 0 by simp [lowEval],mul_zero, add_zero] at hl2
  change (10:ℤ)^m * highEval f m + lowEval f m = _
  rw [hh2,hl2,pow_add]
  ring

theorem wave_value {n : ℕ} {s : Word10} (hs : Allowed n s) :
    symVal (half n) (ripple n s) = 101 * mirrorEval (width n) (start n) (8*n) s ∧
    symVal (half n) (corr n s) = 91 * mirrorEval (width n) (start n) (8*n) s := by
  have hz : ∀ i ≥ 8*n, s i = 0 := fun i => (hs i).2.2.2
  let k := width n - start n - 2 - 8*n
  have h0 := shift_symVal (m:=half n) (b:=start n) hz (by unfold half start; omega)
  have h1 := shift_symVal (m:=half n) (b:=start n+1) hz (by unfold half start; omega)
  have h2 := shift_symVal (m:=half n) (b:=start n+2) hz (by unfold half start; omega)
  rw [show half n+(half n-start n-8*n)=k+2 by unfold k half start width; omega, pow_add] at h0
  rw [show half n+(half n-(start n+1)-8*n)=k+1 by unfold k half start width; omega,
    pow_succ,pow_succ] at h1
  rw [show half n+(half n-(start n+2)-8*n)=k by unfold k half start width; omega,pow_add] at h2
  have hx : symVal (half n) (ripple n s) =
      symVal (half n) (pushed (start n) s) + symVal (half n) (pushed (start n+2) s) := by
    unfold ripple
    simpa only [one_mul] using symVal_linear (half n) (pushed (start n) s) (pushed (start n+2) s) 1 1
  have hy : symVal (half n) (corr n s) =
      symVal (half n) (ripple n s) - symVal (half n) (pushed (start n+1) s) := by
    unfold corr
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using
      symVal_linear (half n) (ripple n s) (pushed (start n+1) s) 1 (-1)
  rw [hy,hx,h0,h1,h2]
  unfold mirrorEval
  dsimp only [k]
  constructor <;> ring

end Pal355148

namespace Pal355148
open Finset

def qW (n : ℕ) (s : Word10) (i : ℕ) := (seed n i).1 + ripple n s i
def hW (n : ℕ) (s : Word10) (i : ℕ) := (seed n i).2.1 + corr n s i
def lW (n : ℕ) (s : Word10) (i : ℕ) := (seed n i).2.2 - corr n s i

abbrev validDigit (q h l : ℤ) : Prop :=
  0 ≤ q ∧ q ≤ 3 ∧ 0 ≤ h ∧ h ≤ 9 ∧ 0 ≤ l ∧ l ≤ 9

theorem unchanged {i n : ℕ} (s : Word10) (hi : i < start n) :
    ripple n s i = 0 ∧ corr n s i = 0 := by
  have h1 : i < start n+1 := by omega
  have h2 : i < start n+2 := by omega
  simp [ripple,corr,pushed,hi,h1,h2]

theorem seed_front (n i : ℕ) (hi : i < 6) : seed n i = frontT i := by
  simp only [seed,seqJoin, if_pos hi]
theorem seed_repeat (n i : ℕ) (h1 : 6 ≤ i) (h2 : i < 8*n+6) :
    seed n i = outerT ((i-6)%4) := by
  simp only [seed,seqJoin,seqBlocks,if_neg (not_lt.mpr h1),
    if_pos (show i-6 < 4*(2*n) by omega)]

theorem seed_inner (n i : ℕ) :
    seed n (start n+i) = if i < 8*n then innerT (i%4) else finalT (i-8*n) := by
  unfold seed seqBlocks seqJoin start
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp only [show 8*n+7+i-6-8*n-1=i by omega, show 4*(2*n)=8*n by omega]

theorem unchanged_good {n i : ℕ} (hi : i < start n) :
    validDigit (seed n i).1 (seed n i).2.1 (seed n i).2.2 := by
  by_cases hf : i < 6
  · rw [seed_front _ _ hf]
    interval_cases i <;> decide
  by_cases h2 : i < 8*n+6
  · rw [seed_repeat _ _ (by omega) h2]
    generalize he : (i-6)%4 = k
    have hk : k < 4 := by omega
    interval_cases k <;> decide
  unfold start at hi
  unfold seed seqBlocks seqJoin
  rw [if_neg hf,if_neg (by omega),if_pos (by omega)]
  unfold oneT
  decide

private theorem inner_adjusted {i n : ℕ} (h : i < 8*n+3)
    {u v w : ℤ} (hu : 0 ≤ u ∧ u ≤ 2 ∧ (i%4 ≠ 1 → u ≤ 1) ∧ (8*n ≤ i → u = 0))
    (hv : 0 ≤ v ∧ v ≤ 2 ∧ (i%4 ≠ 2 → v ≤ 1))
    (hw : 0 ≤ w ∧ w ≤ 2 ∧ (i%4 ≠ 3 → w ≤ 1)) :
    validDigit ((seed n (start n+i)).1 + (u+w))
      ((seed n (start n+i)).2.1 + (u+w-v)) ((seed n (start n+i)).2.2 - (u+w-v)) := by
  rw [seed_inner]
  split
  · generalize hk : i%4 = k at *
    have : k < 4 := by omega
    interval_cases k <;> simp only [innerT, validDigit] <;> omega
  · rename_i hle
    generalize hk : i-8*n = k
    have : k < 3 := by omega
    interval_cases k <;> simp only [finalT, validDigit] <;> omega

theorem digits_valid {n : ℕ} {s : Word10} (hs : Allowed n s)
    {i : ℕ} (hi : i < half n) : validDigit (qW n s i) (hW n s i) (lW n s i) := by
  unfold qW hW lW
  by_cases hd : i < start n
  · obtain ⟨hr,hc⟩ := unchanged s hd
    rw [hr,hc,add_zero,add_zero,sub_zero]
    exact unchanged_good hd
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hd)
  have hj : j < 8*n+3 := by unfold start half at *; omega
  have hh (t : ℕ) : pushed (start n+t) s (start n+j) =
      if j < t then 0 else s (j-t) := by
    simp [pushed, show start n+j-(start n+t)=j-t by omega]
  have hb : pushed (start n) s (start n+j) = s j := by simp [pushed]
  unfold corr ripple
  rw [hb,hh,hh]
  apply inner_adjusted hj
  · exact ⟨(hs j).1,(hs j).2.1,fun h => (hs j).2.2.1 (.inr h),(hs j).2.2.2⟩
  · split
    · omega
    · have h := hs (j-1)
      exact ⟨h.1,h.2.1,fun hn => h.2.2.1 (.inr (by omega))⟩
  · split
    · omega
    · have h := hs (j-2)
      exact ⟨h.1,h.2.1,fun hn => h.2.2.1 (.inr (by omega))⟩

end Pal355148

namespace Pal355148
open Finset

def valN (n : ℕ) (f : Word10) := (symVal (half n) f).toNat

theorem cast_valN {n : ℕ} {f : Word10} (hf : GoodWord (half n) f) :
    (valN n f : ℤ) = symVal (half n) f := Int.toNat_of_nonneg (symVal_bounds hf).1

theorem pal_valN {n : ℕ} {f : Word10} (hf : GoodWord (half n) f) (h0 : 0 < f 0) :
    IsPal10 (width n) (valN n f) := by
  rw [width_eq]
  exact symVal_pal (by unfold half; omega) hf h0 (cast_valN hf)

theorem pal_valN3 {n : ℕ} {f : Word10} (hf : ∀ i < half n, 0 ≤ f i ∧ f i ≤ 3)
    (h0 : 0 < f 0) : IsPal10 (width n) (3*valN n f) := by
  have h : GoodWord (half n) f := fun i hi => ⟨(hf i hi).1,(hf i hi).2.trans (by decide)⟩
  have h3 : GoodWord (half n) (fun i => 3 * f i) := by
    intro i hi
    have := hf i hi
    dsimp only
    omega
  rw [width_eq]
  refine symVal_pal (by unfold half; omega) h3 (by omega) ?_
  rw [symVal_mul,Int.natCast_mul, cast_valN h]
  rfl

def pW (i : ℕ) : ℤ := if i%4 = 0 ∨ i%4 = 3 then 3 else 0
def pNum (n : ℕ) := valN n pW
def bNum (n : ℕ) := 3 * pNum n
def qNum (n : ℕ) (s : Word10) := valN n (qW n s)
def hNum (n : ℕ) (s : Word10) := valN n (hW n s)
def lNum (n : ℕ) (s : Word10) := valN n (lW n s)
def target (n : ℕ) (s : Word10) := bNum n * qNum n s

theorem pW_bounds (i : ℕ) : 0 ≤ pW i ∧ pW i ≤ 3 := by unfold pW; split <;> decide
theorem good_p (n : ℕ) : GoodWord (half n) pW :=
  fun i _ => ⟨(pW_bounds i).1,(pW_bounds i).2.trans (by decide)⟩
theorem pal_p (n : ℕ) : IsPal10 (width n) (pNum n) :=
  pal_valN (good_p n) (by decide)
theorem pal_b (n : ℕ) : IsPal10 (width n) (bNum n) :=
  pal_valN3 (f:=pW) (fun i _ => pW_bounds i) (by decide)

theorem b_value (n : ℕ) : 101 * bNum n + 91 = 91 * 10^(width n) := by
  let F : ℤ → ℤ := fun z => 303 * z
  have hd : StableBlock 4 (F ∘ pW) 91 91 91 91 := by unfold F; decide +kernel
  have ht : Carries 2 (F ∘ pW) 91 91 := by unfold F Carries; decide +kernel
  have he : seqBlocks (4*n+2) pW pW = pW := by
    funext i
    unfold seqBlocks seqJoin
    split
    · simp [pW]
    · rename_i h
      simp only [pW,show (i - 4*(4*n+2))%4=i%4 by omega]
  have hv := carries_blocks F hd ht (4*n+2)
  rw [he,show 4*(4*n+2)+2 = half n by unfold half;omega] at hv
  unfold Carries at hv
  rw [← width_eq] at hv
  change symVal (half n) (fun j => 303*pW j) + 91 = _ at hv
  rw [symVal_mul, ← cast_valN (good_p n)] at hv
  have hh : 303 * valN n pW + 91 = 91 * (10:ℕ)^(width n) := by exact_mod_cast hv
  unfold bNum pNum
  omega

theorem good_q {n : ℕ} {s : Word10} (hs : Allowed n s) : GoodWord (half n) (qW n s) := by
  intro i hi
  have := digits_valid hs hi
  unfold validDigit at this
  omega
theorem good_h {n : ℕ} {s : Word10} (hs : Allowed n s) : GoodWord (half n) (hW n s) := by
  intro i hi
  have := digits_valid hs hi
  unfold validDigit at this
  omega
theorem good_l {n : ℕ} {s : Word10} (hs : Allowed n s) : GoodWord (half n) (lW n s) := by
  intro i hi
  have := digits_valid hs hi
  unfold validDigit at this
  omega

theorem wave_start (n : ℕ) (s : Word10) :
    qW n s 0 = 1 ∧ hW n s 0 = 1 ∧ lW n s 0 = 9 := by
  obtain ⟨h1,h2⟩ := unchanged s (show 0 < start n by unfold start; omega)
  unfold qW hW lW
  rw [h1,h2,seed_front n 0 (by decide)]
  decide

theorem pal_q {n : ℕ} {s : Word10} (hs : Allowed n s) : IsPal10 (width n) (qNum n s) :=
  pal_valN (good_q hs) (by rw [(wave_start _ _).1]; decide)
theorem pal_q3 {n : ℕ} {s : Word10} (hs : Allowed n s) : IsPal10 (width n) (3*qNum n s) :=
  pal_valN3 (f:=qW n s) (fun i hi => ⟨(digits_valid hs hi).1,(digits_valid hs hi).2.1⟩)
    (by rw [(wave_start _ _).1]; decide)
theorem pal_h {n : ℕ} {s : Word10} (hs : Allowed n s) : IsPal10 (width n) (hNum n s) :=
  pal_valN (good_h hs) (by rw [(wave_start _ _).2.1]; decide)
theorem pal_l {n : ℕ} {s : Word10} (hs : Allowed n s) : IsPal10 (width n) (lNum n s) :=
  pal_valN (good_l hs) (by rw [(wave_start _ _).2.2]; decide)

end Pal355148

namespace Pal355148
open Finset

def zq (n i : ℕ) := (seed n i).1
def zh (n i : ℕ) := (seed n i).2.1
def zl (n i : ℕ) := (seed n i).2.2

theorem value_expansions {n : ℕ} {s : Word10} (hs : Allowed n s) :
    (qNum n s:ℤ) = symVal (half n) (zq n) + 101 * mirrorEval (width n) (start n) (8*n) s ∧
    (hNum n s:ℤ) = symVal (half n) (zh n) + 91 * mirrorEval (width n) (start n) (8*n) s ∧
    (lNum n s:ℤ) = symVal (half n) (zl n) - 91 * mirrorEval (width n) (start n) (8*n) s := by
  unfold qNum hNum lNum
  rw [cast_valN (good_q hs),cast_valN (good_h hs),cast_valN (good_l hs),
    ← (wave_value hs).1,← (wave_value hs).2]
  refine ⟨?_,?_,?_⟩
  · simpa only [one_mul] using! symVal_linear (half n) (zq n) (ripple n s) 1 1
  · simpa only [one_mul] using! symVal_linear (half n) (zh n) (corr n s) 1 1
  · unfold lW zl
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using
      symVal_linear (half n) (fun i => (seed n i).2.2) (corr n s) 1 (-1)

theorem q_h_l {n : ℕ} {s : Word10} (hs : Allowed n s) :
    91 * qNum n s = 101 * hNum n s + 110 ∧
    91 * qNum n s + 101 * lNum n s = 110 * (10:ℕ)^(width n) := by
  obtain ⟨h1,h2⟩ := seed_carries n
  change symVal (half n) (fun i => 91*zq n i - 101*zh n i) + (-110) =
    0 * 10^(2*half n) at h1
  change symVal (half n) (fun i => 91*zq n i + 101*zl n i) + 0 =
    110 * 10^(2*half n) at h2
  have hu := symVal_linear (half n) (zq n) (zh n) 91 (-101)
  simp only [neg_mul,← sub_eq_add_neg] at hu
  rw [hu, zero_mul] at h1
  rw [symVal_linear,← width_eq] at h2
  obtain ⟨hq,hh,hl⟩ := value_expansions hs
  zify
  rw [hq,hh,hl]
  constructor <;> linarith only [h1,h2]

theorem target_halves {n : ℕ} {s : Word10} (hs : Allowed n s) :
    target n s = hNum n s * 10^(width n) + lNum n s := by
  obtain ⟨hh,hl⟩ := q_h_l hs
  have hb := b_value n
  unfold target
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 101 by decide)
  zify at hb hh hl ⊢
  linear_combination (qNum n s:ℤ) * hb + (10:ℤ)^(width n) * hh - hl

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; omega

theorem target_bounds {n : ℕ} {s : Word10} (hs : Allowed n s) :
    10^(2*width n - 1) ≤ target n s ∧ target n s < 10^(2*width n) := by
  have hw := width_pos n
  have h1 := pal10_bounds (pal_h hs) hw
  have h2 := pal10_bounds (pal_l hs) hw
  rw [target_halves hs, show 2*width n-1 = width n - 1 + width n by omega,
    two_mul,pow_add,pow_add]
  have h3 := Nat.mul_le_mul_right (10^width n) h1.1
  have h4 := Nat.mul_le_mul_right (10^width n) (show hNum n s + 1 ≤ 10^width n by omega)
  rw [add_mul,one_mul] at h4
  omega

theorem target_div_mod {n : ℕ} {s : Word10} (hs : Allowed n s) :
    target n s / 10^(width n) = hNum n s ∧ target n s % 10^(width n) = lNum n s := by
  have hl := (pal10_bounds (pal_l hs) (width_pos n)).2
  rw [target_halves hs,add_comm,Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hl,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl,zero_add]
  exact ⟨rfl,rfl⟩

end Pal355148

/-! ## Leading and trailing digits of the family -/

namespace Pal355148
open Finset

theorem head_restrict {d k t : ℕ} (hkd : k ≤ d) (ht : t ≤ k) (x : ℕ) :
    head10 d t x = head10 d k x / 10^(k-t) := by
  unfold head10
  rw [Nat.div_div_eq_div_mul, ← pow_add, show d-k+(k-t)=d-t by omega]

theorem head_range {d k x : ℕ} :
    head10 d k x * 10^(d-k) ≤ x ∧ x < (head10 d k x + 1) * 10^(d-k) := by
  unfold head10
  rw [add_mul,one_mul,mul_comm (x / 10^(d-k))]
  have h := Nat.mod_add_div x (10^(d-k))
  have h' := Nat.mod_lt x (show 0 < (10:ℕ)^(d-k) by positivity)
  omega

theorem first_range {x d : ℕ} (hd : 0 < d) (hx : IsPal10 d x) :
    1 ≤ head10 d 1 x ∧ head10 d 1 x ≤ 9 := by
  obtain ⟨hl,hh⟩ := pal10_bounds hx hd
  unfold head10
  have he : (10:ℕ)^d = 10 * 10^(d-1) := by
    rw [← pow_succ',show d-1+1=d by omega]
  rw [he] at hh
  have hp : (0:ℕ) < 10^(d-1) := by positivity
  exact ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa),Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hh)⟩

theorem first_last {x d : ℕ} (hd : 0 < d) (hx : IsPal10 d x) :
    x%10 = head10 d 1 x := by
  have h := pal10_mirror hx hd
  have hp := (first_range hd hx).2
  rw [pow_zero, Nat.div_one,Nat.sub_zero] at h
  exact h.trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp))

theorem head_ge_first {d k x : ℕ} (hd : k ≤ d) (hk : 0 < k) :
    head10 d 1 x * 10^k ≤ 10 * head10 d k x := by
  rw [head_restrict hd hk]
  have hp := Nat.div_mul_le_self (head10 d k x) (10^(k-1))
  have hh : (10:ℕ)^k = 10^(k-1)*10 := by rw [← pow_succ,show k-1+1=k by omega]
  rw [hh, ← mul_assoc,mul_comm 10 (head10 d k x)]
  exact Nat.mul_le_mul_right _ hp

theorem head_val {n k : ℕ} {f : Word10} (hf : GoodWord (half n) f) (hk : k ≤ half n) :
    (head10 (width n) k (valN n f) : ℤ) = highEval f k ∧
      (↑(valN n f % 10^k) : ℤ) = lowEval f k := by
  rw [width_eq]
  exact symVal_ends hf hk (cast_valN hf)

theorem head_val3 {n k : ℕ} {f : Word10} (hf : ∀ i < half n, 0 ≤ f i ∧ f i ≤ 3) (hk : k ≤ half n) :
    (head10 (width n) k (3 * valN n f) : ℤ) = highEval (fun i => 3 * f i) k := by
  have h : GoodWord (half n) f := fun i hi => ⟨(hf i hi).1,(hf i hi).2.trans (by decide)⟩
  have h3 : GoodWord (half n) (fun i => 3 * f i) := by
    intro i hi
    dsimp only
    have := hf i hi
    omega
  rw [width_eq]
  refine (symVal_ends h3 hk ?_).1
  rw [symVal_mul,Int.natCast_mul, cast_valN h]
  rfl

theorem same_ends {n k : ℕ} {s t : Word10} (hs : Allowed n s) (ht : Allowed n t)
    (hk : k ≤ start n) :
    head10 (width n) k (hNum n s) = head10 (width n) k (hNum n t) ∧
    lNum n s % 10^k = lNum n t % 10^k := by
  have hk' : k ≤ half n := by unfold start half at *;omega
  have hh : ∀ i < k, hW n s i = hW n t i := by
    intro i hi
    have hi' := hi.trans_le hk
    unfold hW
    rw [(unchanged s hi').2,(unchanged t hi').2]
  have hl : ∀ i < k, lW n s i = lW n t i := by
    intro i hi
    have hi' := hi.trans_le hk
    unfold lW
    rw [(unchanged s hi').2,(unchanged t hi').2]
  constructor
  · apply Int.ofNat_inj.mp
    exact ((head_val (good_h hs) hk').1.trans (eval_congr hh).1).trans (head_val (good_h ht) hk').1.symm
  · apply Int.ofNat_inj.mp
    exact ((head_val (good_l hs) hk').2.trans (eval_congr hl).2).trans (head_val (good_l ht) hk').2.symm

end Pal355148

namespace Pal355148
open Finset

theorem first_seeds {n i : ℕ} (hn : 1 ≤ n) (hi : i < 10) :
    seed n i = seed 1 i := by
  by_cases h6 : i < 6
  · rw [seed_front n i h6,seed_front 1 i h6]
  · rw [seed_repeat _ _ (by omega) (by omega),seed_repeat 1 i (by omega) (by omega)]

theorem first_qhl {n : ℕ} {s : Word10} (hn : 1 ≤ n) (hs : Allowed n s) :
    head10 (width n) 10 (qNum n s) = 1320023030 ∧
    head10 (width n) 10 (3*qNum n s) = 3960069090 ∧
    head10 (width n) 10 (hNum n s) = 1189327680 ∧
    lNum n s % 10^10 = 8241671079 := by
  have hek (i : ℕ) (hi : i < 10) :
      qW n s i = zq 1 i ∧ hW n s i = zh 1 i ∧ lW n s i = zl 1 i := by
    obtain ⟨hr,hc⟩ := unchanged s (show i < start n by unfold start;omega)
    unfold qW hW lW zq zh zl
    rw [hr,hc,first_seeds hn hi]
    simp
  have hk : 10 ≤ half n := by unfold half; omega
  have eq := eval_congr (m:=10) (fun i hi => (hek i hi).1)
  have eq3 := eval_congr (m:=10) (f:=fun i => 3*qW n s i) (g:=fun i => 3*zq 1 i)
    (fun i hi => by rw [(hek i hi).1])
  have eh := eval_congr (m:=10) (fun i hi => (hek i hi).2.1)
  have el := eval_congr (m:=10) (fun i hi => (hek i hi).2.2)
  have hf : ∀ i < half n, 0 ≤ qW n s i ∧ qW n s i ≤ 3 :=
    fun i hi => ⟨(digits_valid hs hi).1,(digits_valid hs hi).2.1⟩
  unfold qNum hNum lNum
  refine ⟨?_,?_,?_,?_⟩ <;> apply Int.ofNat_inj.mp
  · rw [(head_val (good_q hs) hk).1,eq.1]
    decide +kernel
  · rw [head_val3 hf hk,eq3.1]
    decide +kernel
  · rw [(head_val (good_h hs) hk).1,eh.1]
    decide +kernel
  · rw [(head_val (good_l hs) hk).2,el.2]
    decide +kernel

theorem first_pb (n : ℕ) :
    head10 (width n) 10 (pNum n) = 3003300330 ∧
    head10 (width n) 10 (bNum n) = 9009900990 := by
  have hk : 10 ≤ half n := by unfold half; omega
  unfold bNum pNum
  constructor <;> apply Int.ofNat_inj.mp
  · rw [(head_val (good_p n) hk).1]
    decide +kernel
  · rw [head_val3 (f:=pW) (fun i _ => pW_bounds i) hk]
    decide +kernel

end Pal355148

namespace Pal355148
open Finset

/-- A possible competing pair, in either order. -/
structure PairOf (n : ℕ) (s : Word10) (x y : ℕ) : Prop where
  ok : Allowed n s
  px : IsPal10 (width n) x
  py : IsPal10 (width n) y
  mul : x*y = target n s

theorem PairOf.symm {n x y : ℕ} {s : Word10} (p : PairOf n s x y) :
    PairOf n s y x := ⟨p.ok,p.py,p.px,by rw [mul_comm,p.mul]⟩

theorem prefix_product {x y d k h : ℕ}
    (hk : k ≤ d) (he : x*y / 10^(2*d-k) = h) :
    head10 d k x * head10 d k y < (h+1)*10^k ∧
    h*10^k < (head10 d k x+1)*(head10 d k y+1) := by
  have hpow : (10:ℕ)^(2*d-k) = 10^k * (10^(d-k)*10^(d-k)) := by
    rw [← pow_add, ← pow_add, show k+(d-k+(d-k)) = 2*d-k by omega]
  have hl : h*10^(2*d-k) ≤ x*y := by rw [← he]; exact Nat.div_mul_le_self _ _
  have hu : x*y < (h+1)*10^(2*d-k) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  have hx := @head_range d k x
  have hy := @head_range d k y
  constructor
  · have ht := lt_of_le_of_lt (Nat.mul_le_mul hx.1 hy.1) hu
    rw [mul_mul_mul_comm, hpow, ← mul_assoc (h+1)] at ht
    exact Nat.lt_of_mul_lt_mul_right ht
  · have ht := lt_of_le_of_lt hl (Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2)
    rw [hpow,← mul_assoc h, mul_mul_mul_comm (head10 d k x + 1)] at ht
    exact Nat.lt_of_mul_lt_mul_right ht

namespace PairOf
variable {n x y k : ℕ} {s : Word10} (p : PairOf n s x y)
include p

theorem window (hk : k ≤ width n) :
    head10 (width n) k x * head10 (width n) k y <
      (head10 (width n) k (hNum n s)+1)*10^k ∧
    head10 (width n) k (hNum n s)*10^k <
      (head10 (width n) k x + 1)*(head10 (width n) k y + 1) := by
  apply prefix_product hk
  rw [p.mul, show 2*width n-k=width n+(width n-k) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, (target_div_mod p.ok).1]
  rfl

theorem low_eq (hk : k ≤ width n) :
    (x % 10^k)*(y % 10^k) % 10^k = lNum n s % 10^k := by
  rw [← Nat.mul_mod,p.mul,← (target_div_mod p.ok).2,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk)]

theorem window10 (hn : 1 ≤ n) (hk : k ≤ 10) :
    let m := 10^k
    let h := 1189327680 / 10^(10-k)
    head10 (width n) k x * head10 (width n) k y < (h+1)*m ∧
    h*m < (head10 (width n) k x+1)*(head10 (width n) k y+1) ∧
    (x%m)*(y%m)%m = 8241671079 % m := by
  have hd : 10 ≤ width n := by unfold width;omega
  obtain ⟨_,_,hh,hl⟩ := first_qhl hn p.ok
  have h := p.window (hk.trans hd)
  rw [head_restrict hd hk (hNum n s),hh] at h
  refine ⟨h.1,h.2,?_⟩
  rw [p.low_eq (hk.trans hd),← hl,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk)]

omit p in
private theorem first_test (i j : Fin 10) :
    1 ≤ i.val → i.val ≤ j.val → i.val*j.val < 20 →
    10 < (i.val+1)*(j.val+1) → i.val*j.val%10 = 9 →
    (i.val = 1 ∧ j.val = 9) ∨ (i.val = 3 ∧ j.val = 3) := by
  revert i j
  decide +kernel

theorem first_options (hn : 1 ≤ n) (hxy : x ≤ y) :
    (head10 (width n) 1 x = 1 ∧ head10 (width n) 1 y = 9) ∨
    (head10 (width n) 1 x = 3 ∧ head10 (width n) 1 y = 3) := by
  have hx := first_range (width_pos _) p.px
  have hy := first_range (width_pos _) p.py
  have h := p.window10 hn (show 1 ≤ 10 by decide)
  simp only [pow_one] at h
  rw [first_last (width_pos _) p.px, first_last (width_pos _) p.py] at h
  exact first_test ⟨_,Nat.lt_succ_of_le hx.2⟩ ⟨_,Nat.lt_succ_of_le hy.2⟩ hx.1
    (Nat.div_le_div_right hxy) h.1 h.2.1 h.2.2

end PairOf

end Pal355148

/-! ## The 3/3 branch and its two finite tests -/

namespace Pal355148
open Finset

/-- In the 3/3 case the suffix congruence determines the new digit of the
second factor from the first factor and the old low digits. -/
def nextSecond (m r s i : ℕ) : ℕ :=
  (7 * ((8241671079 / m) % 10 + 40 - (r*s/m) % 10 - 3*i)) % 10

def outOfWindow (k x y : ℕ) : Bool :=
  let m := 10^k
  let h := 1189327680 / 10^(10-k)
  decide (y < x) || decide ((h+1)*m ≤ x*y) || decide ((x+1)*(y+1) ≤ h*m)

def prefixTree : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, x, y, _, _ => x == 3003300330 && y == 3960069090
  | t+1, k, x, y, r, s =>
    (List.range 10).all fun i =>
      let m := 10^k
      let j := nextSecond m r s i
      outOfWindow (k+1) (10*x+i) (10*y+j) ||
        prefixTree t (k+1) (10*x+i) (10*y+j) (r+m*i) (s+m*j)

set_option maxHeartbeats 1200000 in
theorem initial_cert : prefixTree 9 1 3 3 3 3 = true := by
  decide +kernel

end Pal355148

namespace Pal355148
def rev4 (x : ℕ) : ℕ :=
  x%10*1000 + x/10%10*100 + x/100%10*10 + x/1000%10
def companion (u : ℕ) := rev4 ((909 + 769 * (rev4 u + 10000 - 330)) % 10000)

def testFour (u : ℕ) : Bool :=
  let v := companion u
  let c := 396007*330+300330*9090
  let t := 396007*u+300330*v
  decide (c+1100000 < t) || decide (t+1100000 < c) || (u == 330 && v == 9090)

set_option maxHeartbeats 3200000 in
theorem four_cert : (List.range 10000).all testFour = true := by
  decide +kernel

end Pal355148

namespace Pal355148
open Finset

theorem mod_one_step {m r s i j z : ℕ} (hm : 0 < m) (hm0 : m%10=0)
    (h : (r+m*i)*(s+m*j) % (m*10) = z % (m*10)) :
    (r*s/m + (r%10)*j + (s%10)*i)%10 = z/m%10 := by
  have ht := congrArg (· / m) h
  simp only [Nat.mod_mul_right_div_self] at ht
  rw [show (r+m*i)*(s+m*j)=r*s+m*(r*j+s*i+m*(i*j)) by ring,
    Nat.add_mul_div_left _ _ hm,← add_assoc,← add_assoc] at ht
  have hr : r%10 ≡ r [MOD 10] := Nat.mod_mod r _
  have hs : s%10 ≡ s [MOD 10] := Nat.mod_mod s _
  have he : 0 ≡ m [MOD 10] := hm0.symm
  have hq := (((Nat.ModEq.refl (r*s/m)).add (hr.mul_right j)).add (hs.mul_right i)).add
    (he.mul_right (i*j))
  rw [zero_mul,add_zero] at hq
  exact hq.trans ht

theorem nextSecond_eq {m r s i j : ℕ} (hm : 0 < m) (hm0 : m%10=0)
    (hi : i < 10) (hj : j < 10) (hr : r%10=3) (hs : s%10=3)
    (h : (r+m*i)*(s+m*j) % (m*10) = 8241671079 % (m*10)) :
    nextSecond m r s i = j := by
  have hv := mod_one_step hm hm0 h
  rw [hr,hs] at hv
  unfold nextSecond
  omega

theorem pow10_zero {k : ℕ} (hk : 1 ≤ k) : (10:ℕ)^k % 10 = 0 := by
  exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))

theorem PairOf.initial {n x y : ℕ} {s : Word10} (p : PairOf n s x y) (hn : 1 ≤ n)
    (hxy : x ≤ y) (hx : head10 (width n) 1 x = 3) (hy : head10 (width n) 1 y = 3) :
    head10 (width n) 10 x = 3003300330 ∧ head10 (width n) 10 y = 3960069090 := by
  have hlx := (first_last (width_pos _) p.px).trans hx
  have hly := (first_last (width_pos _) p.py).trans hy
  have hd : 10 ≤ width n := by unfold width; omega
  have tree : ∀ k, 1 ≤ k → k ≤ 10 →
      prefixTree (10-k) k (head10 (width n) k x) (head10 (width n) k y)
        (x%10^k) (y%10^k) = true := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [hx,hy,pow_one,hlx,hly]
      exact initial_cert
    | succ k hk ih =>
      intro hk1
      specialize ih (by omega)
      obtain ⟨i,hi,hi1,hi2⟩ := pal10_step p.px (show k < width n by omega)
      obtain ⟨j,hj,hj1,hj2⟩ := pal10_step p.py (show k < width n by omega)
      obtain ⟨h1,h2,h3⟩ := p.window10 hn hk1
      rw [hi2,hj2,pow_succ] at h3
      have hm := pow10_zero hk
      have hv : 10 ∣ (10:ℕ)^k := Nat.dvd_of_mod_eq_zero hm
      have he := nextSecond_eq (by positivity) hm hi hj
        ((Nat.mod_mod_of_dvd x hv).trans hlx) ((Nat.mod_mod_of_dvd y hv).trans hly) h3
      rw [show 10-k = (10-(k+1))+1 by omega, prefixTree] at ih
      have ht := List.all_eq_true.mp ih i (List.mem_range.mpr hi)
      dsimp only at ht
      rw [he,← hi1,← hj1,← hi2,← hj2] at ht
      have hle : head10 (width n) (k+1) x ≤ head10 (width n) (k+1) y :=
        Nat.div_le_div_right hxy
      have ho : outOfWindow (k+1) (head10 (width n) (k+1) x)
            (head10 (width n) (k+1) y) = false := by
        simp only [outOfWindow,decide_eq_false (not_lt.mpr hle),decide_eq_false (not_le.mpr h1),
          decide_eq_false (not_le.mpr h2), Bool.false_or]
      simpa only [ho,Bool.false_or] using ht
  have ht := tree 10 (by decide) le_rfl
  rw [Nat.sub_self,prefixTree] at ht
  simpa only [Bool.and_eq_true, beq_iff_eq] using ht

end Pal355148

namespace Pal355148
open Finset

theorem rev4_lt (a : ℕ) : rev4 a < 10000 := by unfold rev4; omega
theorem rev4_invol {a : ℕ} (ha : a < 10000) : rev4 (rev4 a) = a := by
  have hv (i j k l : ℕ) (hi : i<10) (hj : j<10) (hk : k<10) (hl : l<10) :
      rev4 (1000*i+100*j+10*k+l) = 1000*l+100*k+10*j+i := by
    unfold rev4
    omega
  have h1 : a = 1000*(a/1000%10)+100*(a/100%10)+10*(a/10%10)+a%10 := by
    have he1 := Nat.mod_add_div a 10
    have he2 := Nat.mod_add_div (a/10) 10
    have he3 := Nat.mod_add_div (a/100) 10
    rw [Nat.div_div_eq_div_mul] at he2 he3
    norm_num at he2 he3
    omega
  have h2 : rev4 a = 1000*(a%10)+100*(a/10%10)+10*(a/100%10)+a/1000%10 := by
    unfold rev4
    omega
  rw [h2,hv _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  exact h1.symm

theorem four_digits {x d k : ℕ} (hp : IsPal10 d x) (hk : k+4 ≤ d) :
    ∃ u < 10000, head10 d (k+4) x = 10000 * head10 d k x + u ∧
      x%10^(k+4) = x%10^k + 10^k * rev4 u := by
  obtain ⟨a,ha,ha1,ha2⟩ := pal10_step hp (show k < d by omega)
  obtain ⟨b,hb,hb1,hb2⟩ := pal10_step hp (show k+1 < d by omega)
  obtain ⟨c,hc,hc1,hc2⟩ := pal10_step hp (show k+2 < d by omega)
  obtain ⟨e,he,he1,he2⟩ := pal10_step hp (show k+3 < d by omega)
  let u := 1000*a+100*b+10*c+e
  have hr : rev4 u = 1000*e+100*c+10*b+a := by unfold rev4 u;omega
  refine ⟨u,by unfold u; omega,?_,?_⟩
  · rw [he1,hc1,hb1,ha1]
    unfold u
    ring
  rw [he2,hc2,hb2,ha2,hr,pow_add,pow_add,pow_succ]
  ring

theorem low4 {x d : ℕ} (hp : IsPal10 d x) (hd : 4 ≤ d) :
    x%10000 = rev4 (head10 d 4 x) := by
  obtain ⟨u,_,h1,h2⟩ := four_digits (k:=0) hp hd
  have h0 : head10 d 0 x = 0 :=
    Nat.div_eq_of_lt (by simpa using (pal10_bounds hp (by omega)).2)
  simp only [zero_add,h0,mul_zero] at h1
  simpa only [zero_add,pow_zero,Nat.mod_one,one_mul,h1] using! h2

theorem next_pq {n k : ℕ} {s : Word10} (hs : Allowed n s)
    (hk : k%4 = 2) (hk0 : 10 ≤ k) (hkn : k+4 ≤ 8*n+6) :
    head10 (width n) (k+4) (pNum n) = 10000*head10 (width n) k (pNum n) + 330 ∧
    head10 (width n) (k+4) (3*qNum n s) = 10000*head10 (width n) k (3*qNum n s) + 9090 := by
  have hd : k+4 ≤ half n := by unfold half;omega
  have hdk : k ≤ half n := by omega
  have hp : ∀ i < 4, pW (k+i) = pW (2+i) := by
    intro i _
    unfold pW
    rw [show (k+i)%4 = (2+i)%4 by omega]
  have hq : ∀ i < 4, 3*qW n s (k+i) = 3*(outerT i).1 := by
    intro i hi
    unfold qW
    rw [(unchanged s (show k+i < start n by unfold start;omega)).1,add_zero,
      seed_repeat _ _ (by omega) (by omega),show (k+i-6)%4 = i by omega]
  have hp4 : highEval (fun i => pW (k+i)) 4 = 330 :=
    (eval_congr (g:=fun i => pW (2+i)) hp).1.trans (by decide +kernel)
  have hq4 : highEval (fun i => 3*qW n s (k+i)) 4 = 9090 :=
    (eval_congr (g:=fun i => 3*(outerT i).1) hq).1.trans (by decide +kernel)
  have hf : ∀ i < half n, 0 ≤ qW n s i ∧ qW n s i ≤ 3 :=
    fun i hi => ⟨(digits_valid hs hi).1,(digits_valid hs hi).2.1⟩
  have he : (10:ℤ)^4 = 10000 := by decide
  unfold pNum qNum
  constructor <;> apply Int.ofNat_inj.mp <;> rw [Int.natCast_add, Int.natCast_mul]
  · rw [(head_val (good_p n) hd).1,(head_val (good_p n) hdk).1,highEval_add,hp4,he]
    rfl
  · rw [head_val3 hf hd,head_val3 hf hdk,highEval_add]
    change (10:ℤ)^4 * _ + highEval (fun i => 3*qW n s (k+i)) 4 = _
    rw [hq4,he]
    rfl

end Pal355148

namespace Pal355148
open Finset

theorem residue_product {m b : ℕ} (hm : 0 < m) (hb : b ∣ m) (r s i j : ℕ) :
    ((r+m*i)*(s+m*j) % (m*b)) / m =
      (r*s/m + ((r%b)*j + (s%b)*i)) % b := by
  rw [Nat.mod_mul_right_div_self,show (r+m*i)*(s+m*j)=r*s+m*(r*j+s*i+m*(i*j)) by ring,
    Nat.add_mul_div_left _ _ hm]
  have hr : r%b ≡ r [MOD b] := Nat.mod_mod r _
  have hs : s%b ≡ s [MOD b] := Nat.mod_mod s _
  have he : 0 ≡ m [MOD b] := (Nat.modEq_zero_iff_dvd.mpr hb).symm
  have hq := ((hr.mul_right j).add (hs.mul_right i)).add (he.mul_right (i*j))
  rw [zero_mul,add_zero] at hq
  exact ((Nat.ModEq.refl (r*s/m)).add hq).symm

theorem combined_residue {m b r s i j u v : ℕ} (hm : 0 < m) (hb : b ∣ m)
    (h : (r+m*i)*(s+m*j) % (m*b) = (r+m*u)*(s+m*v) % (m*b)) :
    (r%b)*j + (s%b)*i ≡ (r%b)*v + (s%b)*u [MOD b] := by
  have ht := congrArg (· / m) h
  simp only [residue_product hm hb] at ht
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (r*s/m)) ht

private theorem solve_linear {U V : ℕ} (hV : V < 10000)
    (h : 3003*V+693*U ≡ 3003*909+693*330 [MOD 10000]) :
    V = (909+769*(U+10000-330))%10000 := by
  have h1 := h.mul_left 333
  have h2 : 333*(3003*V+693*U)+V ≡ 769*U [MOD 10000] := by
    rw [show 333*(3003*V+693*U)+V = 769*U + 10000*(100*V+23*U) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have h3 : 909+769*(U+10000-330) + 333*(3003*909+693*330) =
      769*U+10000*99259 := by omega
  have h4 : 909+769*(U+10000-330) + 333*(3003*909+693*330) ≡ 769*U [MOD 10000] := by
    rw [h3]
    exact Nat.add_mul_mod_self_left _ _ _
  have ht := ((h1.symm.add (Nat.ModEq.refl V)).trans h2).trans h4.symm
  rw [add_comm (333*(3003*909+693*330))] at ht
  have hv := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) ht
  exact (Nat.mod_eq_of_lt hV).symm.trans hv

theorem extension_sieve {u v : ℕ} (hu : u < 10000) (hv : v < 10000)
    (h : 3003*rev4 v+693*rev4 u ≡ 3003*909+693*330 [MOD 10000])
    (hbound : |396007*((u:ℤ)-330) + 300330*((v:ℤ)-9090)| ≤ 1100000) :
    u=330 ∧ v=9090 := by
  have hc : companion u = v := by
    unfold companion
    rw [← solve_linear (rev4_lt v) h,rev4_invol hv]
  have ht := List.all_eq_true.mp four_cert u (List.mem_range.mpr hu)
  unfold testFour at ht
  rw [hc] at ht
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  rw [abs_le] at hbound
  omega

end Pal355148

namespace Pal355148
open Finset

/-- Linearize the product about the two known factors. The errors from the
unknown tails are less than one unit in the four-digit window. -/
private theorem product_linear {P Y X Z Q H u v : ℤ}
    (hp : 0 ≤ P) (hy : 0 ≤ Y) (hq : 0 < Q) (hh : 0 < H) (hs : P+Y ≤ Q)
    (h1 : |396007*Q-1000000*Y| ≤ Q) (h2 : |300330*Q-1000000*P| ≤ Q)
    (hu : |u| ≤ 10000) (hv : |v| ≤ 10000)
    (he : X*Y=P*Z) (hx : |(X-P)-H*u| ≤ H) (hz : |(Y-Z)-H*v| ≤ H) :
    |396007*u+300330*v| ≤ 1100000 := by
  let a := H*u*(396007*Q-1000000*Y)
  let b := H*v*(300330*Q-1000000*P)
  let c := 1000000 * ((X-P)-H*u) * Y
  let d := 1000000 * ((Y-Z)-H*v) * P
  have ha : |a| ≤ H*10000*Q := by
    dsimp only [a]
    rw [abs_mul,abs_mul,abs_of_pos hh]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu hh.le) h1 (abs_nonneg _) (by positivity)
  have hb : |b| ≤ H*10000*Q := by
    dsimp only [b]
    rw [abs_mul,abs_mul,abs_of_pos hh]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv hh.le) h2 (abs_nonneg _) (by positivity)
  have hc : |c| ≤ 1000000*H*Y := by
    dsimp only [c]
    rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg (by decide : (0:ℤ) ≤ 1000000)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by decide)) hy
  have hd : |d| ≤ 1000000*H*P := by
    dsimp only [d]
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (by decide : (0:ℤ) ≤ 1000000)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by decide)) hp
  have heq : H * Q * (396007*u+300330*v) = a+b-(c+d) := by
    dsimp only [a,b,c,d]
    linear_combination 1000000 * he
  have hpq : 0 < H*Q := mul_pos hh hq
  apply le_of_mul_le_mul_left _ hpq
  rw [← abs_of_pos hpq, ← abs_mul, heq, abs_of_pos hpq]
  have hsum := mul_le_mul_of_nonneg_left hs hh.le
  have hplus := abs_add_le a b
  have hminus := abs_add_le c d
  have hsub := abs_sub (a+b) (c+d)
  linarith only [hplus,hminus,hsub,hpq,hsum,ha,hb,hc,hd]

theorem four_bound {x y p z u v d k : ℕ} (hd : 10 ≤ d)
    (hy : head10 d 10 y = 3960069090) (hp : head10 d 10 p = 3003300330)
    (he : x*y=p*z) (hx : head10 d k x = head10 d k p) (hz : head10 d k y = head10 d k z)
    (hu : u < 10000) (hv : v < 10000)
    (hux : head10 d (k+4) x = 10000 * head10 d k x + u)
    (hvy : head10 d (k+4) y = 10000 * head10 d k y + v)
    (hup : head10 d (k+4) p = 10000 * head10 d k p + 330)
    (hvz : head10 d (k+4) z = 10000 * head10 d k z + 9090) :
    |396007*((u:ℤ)-330) + 300330*((v:ℤ)-9090)| ≤ 1100000 := by
  have hy' := @head_range d 10 y
  have hp' := @head_range d 10 p
  rw [hy] at hy'
  rw [hp] at hp'
  have hq : (10:ℕ)^d = 10000000000 * 10^(d-10) := by
    rw [show (10000000000:ℕ) = 10^10 by decide,← pow_add,Nat.add_sub_of_le hd]
  have hxd := diff_head_error d x p (k+4)
  have hyd := diff_head_error d y z (k+4)
  have h1 : hdDiff d x p (k+4) = (u:ℤ)-330 := by
    unfold hdDiff
    rw [hux,hup,hx]
    omega
  have h2 : hdDiff d y z (k+4) = (v:ℤ)-9090 := by
    unfold hdDiff
    rw [hvy,hvz,hz]
    omega
  rw [h1] at hxd
  rw [h2] at hyd
  have hq' : (10:ℤ)^d = 10000000000 * ↑((10:ℕ)^(d-10)) := by exact_mod_cast hq
  refine product_linear (P:=p) (Y:=y) (X:=x) (Z:=z) (Q:=(10:ℤ)^d)
    (H:=(10:ℤ)^(d-(k+4))) (by omega) (by omega) (by positivity) (by positivity)
    (by omega) ?_ ?_ (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
    (by exact_mod_cast he) hxd.le hyd.le
  · rw [abs_le]
    omega
  · rw [abs_le]
    omega

end Pal355148

namespace Pal355148
open Finset

theorem canonical {n : ℕ} {s : Word10} (hs : Allowed n s) :
    PairOf n s (pNum n) (3*qNum n s) := by
  refine ⟨hs,pal_p n,pal_q3 hs,?_⟩
  unfold target bNum
  ring

theorem PairOf.four_more {n k x y : ℕ} {s : Word10} (p : PairOf n s x y)
    (hn : 1 ≤ n) (hk : k%4 = 2) (hk0 : 10 ≤ k) (hkn : k+4 ≤ 8*n+6)
    (hx : head10 (width n) k x = head10 (width n) k (pNum n))
    (hy : head10 (width n) k y = head10 (width n) k (3*qNum n s)) :
    head10 (width n) (k+4) x = head10 (width n) (k+4) (pNum n) ∧
    head10 (width n) (k+4) y = head10 (width n) (k+4) (3*qNum n s) := by
  have hd : k+4 ≤ width n := by unfold width;omega
  have hd' : k ≤ width n := by omega
  have hd10 : 10 ≤ width n := by omega
  have ht := canonical p.ok
  have ha := (first_pb n).1
  have hb := (first_qhl hn p.ok).2.1
  have hy10 : head10 (width n) 10 y = 3960069090 := by
    rw [head_restrict hd' hk0,hy,← head_restrict hd' hk0,hb]
  obtain ⟨hP,hZ⟩ := next_pq p.ok hk hk0 hkn
  obtain ⟨i,hi,hix,hix'⟩ := four_digits p.px hd
  obtain ⟨j,hj,hjy,hjy'⟩ := four_digits p.py hd
  obtain ⟨ip,_,hip,hip'⟩ := four_digits ht.px hd
  obtain ⟨jz,_,hjz,hjz'⟩ := four_digits ht.py hd
  rw [hP] at hip
  rw [hZ] at hjz
  have hip0 : ip = 330 := by omega
  have hjz0 : jz = 9090 := by omega
  rw [hip0, show rev4 330 = 330 by decide] at hip'
  rw [hjz0, show rev4 9090 = 909 by decide] at hjz'
  have hxk := pal10_suffix p.px ht.px hd' hx
  have hyk := pal10_suffix p.py ht.py hd' hy
  have hR : pNum n%10000 = 3003 := by
    rw [low4 ht.px (by omega),head_restrict hd10 (show 4 ≤ 10 by decide),ha]
    decide
  have hS : (3*qNum n s)%10000 = 693 := by
    rw [low4 ht.py (by omega),head_restrict hd10 (show 4 ≤ 10 by decide),hb]
    decide
  have hmod := (p.low_eq hd).trans (ht.low_eq hd).symm
  rw [hix',hjy',hip',hjz',hxk,hyk,pow_add,show (10:ℕ)^4=10000 by decide] at hmod
  have hdiv : 10000 ∣ (10:ℕ)^k := by
    change (10:ℕ)^4 ∣ 10^k
    exact pow_dvd_pow _ (by omega)
  have hres := combined_residue (by positivity) hdiv hmod
  rw [Nat.mod_mod_of_dvd _ hdiv,Nat.mod_mod_of_dvd _ hdiv,hR,hS] at hres
  have hbound := four_bound hd10 hy10 ha (p.mul.trans ht.mul.symm) hx hy hi hj hix hjy hP hZ
  obtain ⟨rfl,rfl⟩ := extension_sieve hi hj hres hbound
  rw [hix,hjy,hx,hy,hP,hZ]
  exact ⟨rfl,rfl⟩

theorem PairOf.forced {n x y : ℕ} {s : Word10} (p : PairOf n s x y)
    (hn : 1 ≤ n) (hxy : x ≤ y) (hx : head10 (width n) 1 x = 3)
    (hy : head10 (width n) 1 y = 3) (j : ℕ) (hj : j < 2*n) :
    head10 (width n) (4*j+10) x = head10 (width n) (4*j+10) (pNum n) ∧
    head10 (width n) (4*j+10) y = head10 (width n) (4*j+10) (3*qNum n s) := by
  induction j with
  | zero =>
    obtain ⟨h1,h2⟩ := p.initial hn hxy hx hy
    exact ⟨h1.trans (first_pb n).1.symm, h2.trans (first_qhl hn p.ok).2.1.symm⟩
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    rw [show 4*(j+1)+10 = 4*j+10+4 by omega]
    exact p.four_more hn (by omega) (by omega) (by omega) ha hb

end Pal355148

/-! ## Coding all prefixes in the 1/9 branch -/

namespace Pal355148
open Finset

/-! The 1/9 branch. Record a bit at each digit, comparing the two digits.
If the bits agree, any first difference must increase both digits together,
or decrease both together. -/
def digitLt (d x y i : ℕ) : Prop :=
  head10 d (i+1) x % 10 < head10 d (i+1) y % 10

def Along (a b c e : ℕ) : Prop :=
  (a=c ∧ b=e) ∨ (a<c ∧ b<e) ∨ (c<a ∧ e<b)

theorem same_diagonal {i j v w : ℕ} (hi : i < 10) (hj : j < 10) (hv : v < 10) (hw : w < 10)
    (hc : i < j ↔ v < w) (hm : 1*j+9*i ≡ 1*w+9*v [MOD 10]) :
    Along i j v w := by
  unfold Along
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp hm
  push_cast at ht
  have he : (w:ℤ)-v-(j-i) = 10*(t-v+i) := by linear_combination ht
  have hb : -10 < (w:ℤ)-v-(j-i) ∧ (w:ℤ)-v-(j-i) < 10 := by omega
  have hz : t-v+i = 0 := by omega
  omega

theorem along_next {d k x y X Y : ℕ}
    (hx : IsPal10 d x) (hy : IsPal10 d y) (hX : IsPal10 d X) (hY : IsPal10 d Y)
    (hfirst : x%10=1 ∧ y%10=9)
    (hk : 1 ≤ k) (hkd : k < d)
    (hm : x*y % 10^(k+1) = X*Y % 10^(k+1))
    (hc : digitLt d x y k ↔ digitLt d X Y k)
    (ha : Along (head10 d k x) (head10 d k y) (head10 d k X) (head10 d k Y)) :
    Along (head10 d (k+1) x) (head10 d (k+1) y) (head10 d (k+1) X) (head10 d (k+1) Y) := by
  obtain ⟨i,hi,hi1,hi2⟩ := pal10_step hx hkd
  obtain ⟨j,hj,hj1,hj2⟩ := pal10_step hy hkd
  obtain ⟨v,hv,hv1,hv2⟩ := pal10_step hX hkd
  obtain ⟨w,hw,hw1,hw2⟩ := pal10_step hY hkd
  rw [hi1,hj1,hv1,hw1]
  rcases ha with ⟨he,hf⟩|ha|ha
  · have hr := pal10_suffix hx hX (by omega : k ≤ d) he
    have hs := pal10_suffix hy hY (by omega : k ≤ d) hf
    rw [Nat.mul_mod x y, Nat.mul_mod X Y, hi2,hj2,hv2,hw2,← hr,← hs,pow_succ] at hm
    have hdiv : 10 ∣ (10:ℕ)^k := dvd_pow_self _ (by omega)
    have h := combined_residue (by positivity) hdiv hm
    rw [Nat.mod_mod_of_dvd _ hdiv,Nat.mod_mod_of_dvd _ hdiv,hfirst.1,hfirst.2] at h
    unfold digitLt at hc
    rw [hi1,hj1,hv1,hw1] at hc
    have hcmp : i<j ↔ v<w := by omega
    have hd := same_diagonal hi hj hv hw hcmp h
    unfold Along at hd ⊢
    omega
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem along_all {n k x y X Y : ℕ} {s t : Word10}
    (p : PairOf n s x y) (q : PairOf n t X Y) (hk : 1 ≤ k) (hkn : k ≤ start n)
    (hp : head10 (width n) 1 x = 1 ∧ head10 (width n) 1 y = 9)
    (hq : head10 (width n) 1 X = 1 ∧ head10 (width n) 1 Y = 9)
    (hc : ∀ i < k, digitLt (width n) x y i ↔ digitLt (width n) X Y i) :
    Along (head10 (width n) k x) (head10 (width n) k y)
          (head10 (width n) k X) (head10 (width n) k Y) := by
  induction k,hk using Nat.le_induction with
  | base => exact Or.inl ⟨hp.1.trans hq.1.symm,hp.2.trans hq.2.symm⟩
  | succ k hk ih =>
    have hd : k < width n := by unfold start width at *; omega
    refine along_next p.px p.py q.px q.py
      ⟨(first_last (width_pos _) p.px).trans hp.1,(first_last (width_pos _) p.py).trans hp.2⟩
      hk hd ?_ (hc k (by omega)) (ih (by omega) (fun i hi => hc i (by omega)))
    rw [Nat.mul_mod x y, Nat.mul_mod X Y,p.low_eq hd,q.low_eq hd]
    exact (same_ends p.ok q.ok hkn).2

theorem no_jump {P T U V M h : ℕ} (ha : M ≤ P+T) (h1 : h*M < (P+1)*(T+1))
    (h2 : U*V < (h+1)*M) (hp : P+2 ≤ U) (ht : T+2 ≤ V) : False := by
  have h := Nat.mul_le_mul hp ht
  have he : (P+2)*(T+2) = (P+1)*(T+1)+P+T+3 := by ring
  rw [he] at h
  rw [add_mul,one_mul] at h2
  omega

theorem pair_sum_lower {d k x y : ℕ} (hk : 0 < k) (hkd : k ≤ d)
    (h : head10 d 1 x = 1 ∧ head10 d 1 y = 9) :
    10^k ≤ head10 d k x + head10 d k y := by
  have hx := head_ge_first (x:=x) hkd hk
  have hy := head_ge_first (x:=y) hkd hk
  rw [h.1] at hx
  rw [h.2] at hy
  omega

end Pal355148

namespace Pal355148
open Finset

/-- One bit per digit together with two parities and the orientation. -/
abbrev Label10 (k : ℕ) := (Fin k → Bool) × Fin 2 × Fin 2
abbrev FullLabel (k : ℕ) := Bool × Label10 k

def pairLabel (d k x y : ℕ) : Label10 k :=
  (fun i => decide (head10 d (i.val+1) x % 10 < head10 d (i.val+1) y % 10),
    ⟨head10 d k x % 2,by omega⟩,⟨head10 d k y % 2,by omega⟩)

def encodePair (d k x y : ℕ) : FullLabel k :=
  if x ≤ y then (false,pairLabel d k x y) else (true,pairLabel d k y x)

theorem label_card (j : ℕ) : Fintype.card (FullLabel (4*j+10)) = 8192 * 16^j := by
  simp only [FullLabel,Label10,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [pow_add,pow_mul]
  norm_num
  ring

theorem pairLabel_bits {k d x y X Y : ℕ} (h : pairLabel d k x y = pairLabel d k X Y) :
    (∀ i < k, digitLt d x y i ↔ digitLt d X Y i) ∧
    head10 d k x % 2 = head10 d k X % 2 ∧ head10 d k y % 2 = head10 d k Y % 2 := by
  refine ⟨?_, congrArg (fun a => a.2.1.val) h, congrArg (fun a => a.2.2.val) h⟩
  intro i hi
  have he := congrArg (fun a => a.1 ⟨i,hi⟩) h
  simpa [pairLabel,digitLt] using he

theorem shared_q3 {s t : Word10} {n k : ℕ} (hs : Allowed n s) (ht : Allowed n t)
    (hk : k ≤ start n) :
    head10 (width n) k (3*qNum n s) = head10 (width n) k (3*qNum n t) := by
  have hk' : k ≤ half n := by unfold start half at *;omega
  have hf {u : Word10} (hu : Allowed n u) : ∀ i < half n, 0 ≤ qW n u i ∧ qW n u i ≤ 3 :=
    fun i hi => ⟨(digits_valid hu hi).1,(digits_valid hu hi).2.1⟩
  unfold qNum
  apply Int.ofNat_inj.mp
  rw [head_val3 (hf hs) hk',head_val3 (hf ht) hk']
  apply (eval_congr (m:=k) ?_).1
  intro i hi
  dsimp only [qW]
  rw [(unchanged s (hi.trans_le hk)).1,(unchanged t (hi.trans_le hk)).1]

theorem label_unique19 {n k x y X Y : ℕ} {s t : Word10}
    (p : PairOf n s x y) (q : PairOf n t X Y) (hk : 1 ≤ k) (hkn : k ≤ start n)
    (hp : head10 (width n) 1 x = 1 ∧ head10 (width n) 1 y = 9)
    (hq : head10 (width n) 1 X = 1 ∧ head10 (width n) 1 Y = 9)
    (he : pairLabel (width n) k x y = pairLabel (width n) k X Y) :
    head10 (width n) k x = head10 (width n) k X ∧
      head10 (width n) k y = head10 (width n) k Y := by
  obtain ⟨hc,hx,hy⟩ := pairLabel_bits he
  have hd : k ≤ width n := by unfold width start at *;omega
  have hw := p.window hd
  have hv := q.window hd
  rw [← (same_ends p.ok q.ok hkn).1] at hv
  rcases along_all p q hk hkn hp hq hc with heq | ha | hb
  · exact heq
  · exact False.elim (no_jump (pair_sum_lower hk hd hp) hw.2 hv.1 (by omega) (by omega))
  · exact False.elim (no_jump (pair_sum_lower hk hd hq) hv.2 hw.1 (by omega) (by omega))

end Pal355148

namespace Pal355148
open Finset

theorem sorted_prefixes {n j x y X Y : ℕ} {s t : Word10}
    (p : PairOf n s x y) (q : PairOf n t X Y) (hj : j < 2*n)
    (hxy : x ≤ y) (hXY : X ≤ Y)
    (he : pairLabel (width n) (4*j+10) x y = pairLabel (width n) (4*j+10) X Y) :
    head10 (width n) (4*j+10) x = head10 (width n) (4*j+10) X ∧
      head10 (width n) (4*j+10) y = head10 (width n) (4*j+10) Y := by
  have hn : 1 ≤ n := by omega
  have hk : 4*j+10 ≤ start n := by unfold start;omega
  have h0 := (pairLabel_bits he).1 0 (by omega)
  change (head10 (width n) 1 x % 10 < head10 (width n) 1 y % 10 ↔
    head10 (width n) 1 X % 10 < head10 (width n) 1 Y % 10) at h0
  rcases p.first_options hn hxy with hp|hp <;> rcases q.first_options hn hXY with hq|hq
  · exact label_unique19 p q (by omega) hk hp hq he
  · omega
  · omega
  · obtain ⟨ha,hb⟩ := p.forced hn hxy hp.1 hp.2 j hj
    obtain ⟨hu,hv⟩ := q.forced hn hXY hq.1 hq.2 j hj
    exact ⟨ha.trans hu.symm,(hb.trans (shared_q3 p.ok q.ok hk)).trans hv.symm⟩

theorem encoded_prefixes {n j x y X Y : ℕ} {s t : Word10}
    (p : PairOf n s x y) (q : PairOf n t X Y) (hj : j < 2*n)
    (he : encodePair (width n) (4*j+10) x y = encodePair (width n) (4*j+10) X Y) :
    head10 (width n) (4*j+10) x = head10 (width n) (4*j+10) X ∧
      head10 (width n) (4*j+10) y = head10 (width n) (4*j+10) Y := by
  unfold encodePair at he
  split at he <;> split at he
  · rename_i ha hb
    exact sorted_prefixes p q hj ha hb (Prod.mk.inj he).2
  · simp at he
  · simp at he
  · rename_i ha hb
    exact (sorted_prefixes p.symm q.symm hj (by omega) (by omega) (Prod.mk.inj he).2).symm

end Pal355148

/-! ## Counting words avoiding a pair of assignments -/

namespace Pal355148

open Finset

/-! ### Functions on a block and its complement -/

/-- Restriction of a binary string to the complement of a finite set of coordinates. -/
private def PBits_OP {L : ℕ} (B : Finset (Fin L)) (p : Fin L → Bool) : ↥(Bᶜ) → Bool :=
  fun j => p j.1

/-- Build a binary string from a value on `B` and a value on its complement. -/
private def PBits_mk {L : ℕ} (B : Finset (Fin L)) (b : ↥B → Bool) (o : ↥(Bᶜ) → Bool) :
    Fin L → Bool :=
  fun j => if h : j ∈ B then b ⟨j, h⟩ else o ⟨j, by rw [Finset.mem_compl]; exact h⟩

private lemma PBits_OP_mk {L : ℕ} (B : Finset (Fin L)) (b : ↥B → Bool)
    (o : ↥(Bᶜ) → Bool) : PBits_OP B (PBits_mk B b o) = o := by
  funext j
  have hj : j.1 ∉ B := by
    have h := j.2
    rwa [Finset.mem_compl] at h
  simp only [PBits_OP, PBits_mk, dif_neg hj]

private lemma PBits_BP_mk {L : ℕ} (B : Finset (Fin L)) (b : ↥B → Bool)
    (o : ↥(Bᶜ) → Bool) : (fun x : ↥B => PBits_mk B b o x.1) = b := by
  funext x
  simp only [PBits_mk, dif_pos x.2]

/-- Agreement of two strings away from the block `B`, read off from equal restrictions. -/
private lemma PBits_OP_eq_apply {L : ℕ} {B : Finset (Fin L)} {p q : Fin L → Bool}
    (h : PBits_OP B p = PBits_OP B q) {j : Fin L} (hj : j ∉ B) : p j = q j := by
  have hc := congrFun h ⟨j, by rwa [Finset.mem_compl]⟩
  simpa only [PBits_OP] using hc

/-- The fibre of `PBits_OP` over `o` is equivalent to functions on the block `B`. -/
private def PBits_fiberEquiv {L : ℕ} (B : Finset (Fin L)) (o : ↥(Bᶜ) → Bool) :
    {p : Fin L → Bool // PBits_OP B p = o} ≃ (↥B → Bool) where
  toFun p := fun x => p.1 x.1
  invFun b := ⟨PBits_mk B b o, PBits_OP_mk B b o⟩
  left_inv p := by
    apply Subtype.ext
    funext j
    show PBits_mk B (fun x => p.1 x.1) o j = p.1 j
    by_cases hj : j ∈ B
    · simp only [PBits_mk, dif_pos hj]
    · have hpo : PBits_OP B p.1 = o := p.2
      have hval := congrFun hpo ⟨j, by rw [Finset.mem_compl]; exact hj⟩
      simp only [PBits_OP] at hval
      simp only [PBits_mk, dif_neg hj]
      rw [← hval]
  right_inv b := by
    funext x
    simp only [PBits_mk, dif_pos x.2]

private lemma PBits_full_fiber_card {L : ℕ} (B : Finset (Fin L)) (o : ↥(Bᶜ) → Bool) :
    (Finset.univ.filter (fun p : Fin L → Bool => PBits_OP B p = o)).card = 2 ^ B.card := by
  rw [← Fintype.card_subtype (fun p : Fin L → Bool => PBits_OP B p = o)]
  rw [Fintype.card_congr (PBits_fiberEquiv B o)]
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]

/-! ### The fibre counting inequality -/

/-- If every nonempty fibre of `PBits_OP` over the image of `F` is a proper subset of the
full fibre, then `|F| * C ≤ |F'| * (C - 1)` where `C = 2^{|B|}` and `F'` is the union of
the full fibres over the image. -/
private theorem PBits_fiber_count {L : ℕ} (B : Finset (Fin L)) (F : Finset (Fin L → Bool))
    (hproper : ∀ o : ↥(Bᶜ) → Bool, o ∈ F.image (PBits_OP B) →
      F.filter (fun p => PBits_OP B p = o) ≠
        Finset.univ.filter (fun p => PBits_OP B p = o)) :
    F.card * 2 ^ B.card ≤
      (Finset.univ.filter (fun p => PBits_OP B p ∈ F.image (PBits_OP B))).card *
        (2 ^ B.card - 1) := by
  set S' := F.image (PBits_OP B) with hS'
  set F' := Finset.univ.filter (fun p => PBits_OP B p ∈ S') with hF'
  set C := 2 ^ B.card with hC
  have hFsum : F.card = ∑ o ∈ S', (F.filter (fun p => PBits_OP B p = o)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp =>
      Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hF'sum : F'.card = ∑ o ∈ S', (Finset.univ.filter (fun p => PBits_OP B p = o)).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (s := F') (t := S') (f := PBits_OP B)
      (fun p hp => by
        have hp' : PBits_OP B p ∈ S' := (Finset.mem_filter.mp hp).2
        exact hp')
    rw [hsum]
    apply Finset.sum_congr rfl
    intro o ho
    have hfib : F'.filter (fun p => PBits_OP B p = o) =
        Finset.univ.filter (fun p => PBits_OP B p = o) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        simp only [hF', Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h]; exact ⟨ho, rfl⟩
    rw [hfib]
  have hF'fiber : ∀ o ∈ S',
      (Finset.univ.filter (fun p => PBits_OP B p = o)).card = C := by
    intro o ho
    rw [PBits_full_fiber_card B o, hC]
  have hF'card : F'.card = S'.card * C := by
    rw [hF'sum]
    rw [Finset.sum_congr rfl hF'fiber]
    rw [Finset.sum_const, nsmul_eq_mul]; simp
  have hfiber_le : ∀ o ∈ S', (F.filter (fun p => PBits_OP B p = o)).card ≤ C - 1 := by
    intro o ho
    have hne := hproper o ho
    have hsub : F.filter (fun p => PBits_OP B p = o) ⊆
        Finset.univ.filter (fun p => PBits_OP B p = o) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hp).2
    have hssub : F.filter (fun p => PBits_OP B p = o) ⊂
        Finset.univ.filter (fun p => PBits_OP B p = o) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt : (F.filter (fun p => PBits_OP B p = o)).card <
        (Finset.univ.filter (fun p => PBits_OP B p = o)).card :=
      Finset.card_lt_card hssub
    rw [hF'fiber o ho] at hlt
    omega
  have hFbound : F.card ≤ S'.card * (C - 1) := by
    rw [hFsum]
    calc ∑ o ∈ S', (F.filter (fun p => PBits_OP B p = o)).card
        ≤ ∑ _o ∈ S', (C - 1) := Finset.sum_le_sum hfiber_le
      _ = S'.card * (C - 1) := by rw [Finset.sum_const, nsmul_eq_mul]; simp
  have hmain : F.card * C ≤ F'.card * (C - 1) := by
    have h1 : F.card * C ≤ (S'.card * (C - 1)) * C := Nat.mul_le_mul_right C hFbound
    calc F.card * C ≤ (S'.card * (C - 1)) * C := h1
      _ = (C - 1) * (S'.card * C) := by ring
      _ = (C - 1) * F'.card := by rw [hF'card]
      _ = F'.card * (C - 1) := by ring
  exact hmain

/-! ### Arithmetic helpers for the induction step -/

/-- Replace the block size `C` by a larger `D` in the fibre counting inequality. -/
private lemma PBits_ratio {A B C D : ℕ} (hC : 0 < C) (hCD : C ≤ D)
    (h : A * C ≤ B * (C - 1)) : A * D ≤ B * (D - 1) := by
  have hAB : A ≤ B := by
    have hBC : A * C ≤ B * C :=
      le_trans h (Nat.mul_le_mul_left B (Nat.sub_le C 1))
    exact Nat.le_of_mul_le_mul_right hBC hC
  have hsplit : C + (D - C) = D := Nat.add_sub_of_le hCD
  calc A * D = A * (C + (D - C)) := by rw [hsplit]
    _ = A * C + A * (D - C) := by rw [Nat.mul_add]
    _ ≤ B * (C - 1) + B * (D - C) :=
        Nat.add_le_add h (Nat.mul_le_mul_right (D - C) hAB)
    _ = B * ((C - 1) + (D - C)) := by rw [Nat.mul_add]
    _ = B * (D - 1) := by
        have hsub : (C - 1) + (D - C) = D - 1 := by omega
        rw [hsub]

/-- Multiplying the one-step loss through the induction hypothesis. -/
private lemma PBits_step_arith {E F A B C : ℕ} (t : ℕ)
    (h : A * E ≤ B * F) (h2 : B * E ^ t ≤ C * F ^ t) :
    A * E ^ (t + 1) ≤ C * F ^ (t + 1) := by
  rw [pow_succ, pow_succ]
  calc A * (E ^ t * E) = (A * E) * E ^ t := by ring
    _ ≤ (B * F) * E ^ t := Nat.mul_le_mul_right _ h
    _ = (B * E ^ t) * F := by ring
    _ ≤ (C * F ^ t) * F := Nat.mul_le_mul_right _ h2
    _ = C * (F ^ t * F) := by ring

/-! ### The parametrised counting lemma -/

/-- Counting lemma for a set `G` of admissible starting points.  At each step the largest
admissible start is removed together with at most `K * K` starts whose translate intersects
it; the family `F` is enlarged by filling up the fibre over the block at the chosen start. -/
private theorem PBits_aux {L M K : ℕ} (hK : 0 < K) (S : Finset ℕ) (hs : S.card ≤ K)
    (hS : ∀ u ∈ S, u ≤ M) :
    ∀ (t : ℕ) (G : Finset ℕ), t * (K * K) ≤ G.card →
      (∀ i ∈ G, i + M < L) →
      ∀ (F : Finset (Fin L → Bool)) (f g : ℕ → Bool),
      (∀ i ∈ G, ∀ p ∈ F, ∀ q ∈ F,
        (∀ j : Fin L, j.val < i → p j = q j) →
        (∀ u ∈ S, ∀ j : Fin L, j.val = i + u → p j = f u ∧ q j = g u) → False) →
      F.card * (2 ^ K) ^ t ≤ 2 ^ L * (2 ^ K - 1) ^ t := by
  intro t
  induction t with
  | zero =>
      intro G _ _ F f g _
      have hcard : F.card ≤ 2 ^ L := by
        have hle := Finset.card_le_univ F
        simpa [Fintype.card_fun] using hle
      simpa using hcard
  | succ t ih =>
      intro G hG hGadm F f g hbad
      have hGpos : 0 < G.card :=
        Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos t) (Nat.mul_pos hK hK)) hG
      have hGne : G.Nonempty := Finset.card_pos.mp hGpos
      obtain ⟨i, hiG, hile⟩ :
          ∃ i ∈ G, ∀ j ∈ G, j ≤ i :=
        ⟨G.max' hGne, Finset.max'_mem G hGne, fun j hj => Finset.le_max' G j hj⟩
      have hiadm : i + M < L := hGadm i hiG
      by_cases hSempty : S = ∅
      · have hFempty : F = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          exact hbad i hiG p hp p hp (fun j _ => rfl) (by rw [hSempty]; simp)
        rw [hFempty]
        simp
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
        classical
        let gfun : ↥S → Fin L := fun u => ⟨i + u.1, by have := hS u.1 u.2; omega⟩
        let B : Finset (Fin L) := S.attach.image gfun
        have hBleS : B.card ≤ S.card := by
          have hle := Finset.card_image_le (s := S.attach) (f := gfun)
          simpa [B] using hle
        have hBle : B.card ≤ K := le_trans hBleS hs
        let Dset : Finset ℕ := (S ×ˢ S).image (fun r : ℕ × ℕ => i + r.2 - r.1)
        have hDcard : Dset.card ≤ K * K := by
          calc Dset.card ≤ (S ×ˢ S).card := by
                have hle := Finset.card_image_le (s := S ×ˢ S)
                  (f := fun r : ℕ × ℕ => i + r.2 - r.1)
                simpa [Dset] using hle
            _ = S.card * S.card := Finset.card_product S S
            _ ≤ K * K := Nat.mul_le_mul hs hs
        have hiD : i ∈ Dset := by
          obtain ⟨u, huS⟩ := hSne
          refine Finset.mem_image.mpr ⟨(u, u), ?_, ?_⟩
          · exact Finset.mem_product.mpr ⟨huS, huS⟩
          · show i + u - u = i
            omega
        let G' : Finset ℕ := G \ Dset
        have hG'card : t * (K * K) ≤ G'.card := by
          have hsplit := Finset.card_sdiff_add_card_inter G Dset
          have hinter : (G ∩ Dset).card ≤ K * K :=
            le_trans (Finset.card_le_card (Finset.inter_subset_right)) hDcard
          have h1 : (t + 1) * (K * K) ≤ G'.card + (G ∩ Dset).card := by
            rw [hsplit]
            exact hG
          have h2 : (t + 1) * (K * K) ≤ G'.card + K * K :=
            le_trans h1 (Nat.add_le_add_left hinter G'.card)
          have hrew : (t + 1) * (K * K) = t * (K * K) + K * K := by ring
          rw [hrew] at h2
          exact Nat.le_of_add_le_add_right h2
        have hG'adm : ∀ i' ∈ G', i' + M < L := by
          intro i' hi'
          exact hGadm i' (Finset.mem_sdiff.mp hi').1
        let F' : Finset (Fin L → Bool) :=
          Finset.univ.filter (fun p => PBits_OP B p ∈ F.image (PBits_OP B))
        -- Every fibre over the image is proper, because it cannot contain both patterns.
        have hproper : ∀ o : ↥(Bᶜ) → Bool, o ∈ F.image (PBits_OP B) →
            F.filter (fun p => PBits_OP B p = o) ≠
              Finset.univ.filter (fun p => PBits_OP B p = o) := by
          intro o ho heq
          have hexists : ∀ (h : ℕ → Bool), ∃ p : Fin L → Bool,
              PBits_OP B p = o ∧
                ∀ u ∈ S, ∀ j : Fin L, j.val = i + u → p j = h u := by
            intro h
            classical
            let b : ↥B → Bool := fun x =>
              if hx : ∃ u : ↥S, gfun u = (x.1 : Fin L) then
                h (Classical.choose hx).1
              else false
            refine ⟨PBits_mk B b o, PBits_OP_mk B b o, ?_⟩
            intro u hu j hj
            have hg : gfun ⟨u, hu⟩ = j := by
              apply Fin.ext
              show i + u = j.val
              exact hj.symm
            have hjB : j ∈ B := by
              refine Finset.mem_image.mpr ⟨⟨u, hu⟩, ?_⟩
              exact ⟨by simp, hg⟩
            have hx0 : ∃ u' : ↥S, gfun u' = (j : Fin L) := ⟨⟨u, hu⟩, hg⟩
            have hchoose := Classical.choose_spec hx0
            have huv : (Classical.choose hx0).1 = u := by
              have hval := congrArg Fin.val hchoose
              simp only [gfun] at hval
              omega
            show PBits_mk B b o j = h u
            simp only [PBits_mk, dif_pos hjB]
            show b ⟨j, hjB⟩ = h u
            simp only [b]
            change (if hx : ∃ u' : ↥S, gfun u' = j then
              h (Classical.choose hx).1 else false) = h u
            rw [dif_pos hx0, huv]
          obtain ⟨pf, hpfOP, hpfpat⟩ := hexists f
          obtain ⟨pg, hpgOP, hpgpat⟩ := hexists g
          have hpfF : pf ∈ F := by
            have hmem : pf ∈ Finset.univ.filter (fun p => PBits_OP B p = o) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hpfOP
            rw [← heq] at hmem
            exact (Finset.mem_filter.mp hmem).1
          have hpgF : pg ∈ F := by
            have hmem : pg ∈ Finset.univ.filter (fun p => PBits_OP B p = o) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hpgOP
            rw [← heq] at hmem
            exact (Finset.mem_filter.mp hmem).1
          have hpre : ∀ j : Fin L, j.val < i → pf j = pg j := by
            intro j hj
            have hjB : j ∉ B := by
              intro hjBin
              obtain ⟨x, _hxS, hxg⟩ := Finset.mem_image.mp hjBin
              have hval := congrArg Fin.val hxg
              simp only [gfun] at hval
              have := hS x.1 x.2
              omega
            have heq' : PBits_OP B pf = PBits_OP B pg := by rw [hpfOP, hpgOP]
            exact PBits_OP_eq_apply heq' hjB
          have hslot : ∀ u ∈ S, ∀ j : Fin L, j.val = i + u →
              pf j = f u ∧ pg j = g u := by
            intro u hu j hj
            exact ⟨hpfpat u hu j hj, hpgpat u hu j hj⟩
          exact hbad i hiG pf hpfF pg hpgF hpre hslot
        have hmulC : F.card * 2 ^ B.card ≤ F'.card * (2 ^ B.card - 1) := by
          have hfc := PBits_fiber_count B F hproper
          simpa [F'] using hfc
        have hCB : 2 ^ B.card ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hBle
        have hCpos : 0 < 2 ^ B.card := Nat.pow_pos (by norm_num)
        have hmul : F.card * 2 ^ K ≤ F'.card * (2 ^ K - 1) :=
          PBits_ratio hCpos hCB hmulC
        -- Transfer the bad-pair condition to the enlarged family.
        have hbad' : ∀ i' ∈ G', ∀ p ∈ F', ∀ q ∈ F',
            (∀ j : Fin L, j.val < i' → p j = q j) →
            (∀ u ∈ S, ∀ j : Fin L, j.val = i' + u →
              p j = f u ∧ q j = g u) → False := by
          intro i' hi' p hp' q hq' hpre' hslot'
          have hi'G : i' ∈ G := (Finset.mem_sdiff.mp hi').1
          have hi'notD : i' ∉ Dset := (Finset.mem_sdiff.mp hi').2
          have hi'lt : i' < i := by
            have hle' : i' ≤ i := hile i' hi'G
            rcases lt_or_eq_of_le hle' with hlt | heq
            · exact hlt
            · exact absurd (heq ▸ hiD) hi'notD
          have hprefix_notB : ∀ j : Fin L, j.val < i' → j ∉ B := by
            intro j hj hjB
            obtain ⟨x, _hxS, hxg⟩ := Finset.mem_image.mp hjB
            have hval := congrArg Fin.val hxg
            simp only [gfun] at hval
            have := hS x.1 x.2
            omega
          have hslot_notB : ∀ u ∈ S, ∀ j : Fin L, j.val = i' + u → j ∉ B := by
            intro u hu j hj hjB
            obtain ⟨x, _hxS, hxg⟩ := Finset.mem_image.mp hjB
            have hval := congrArg Fin.val hxg
            simp only [gfun] at hval
            apply hi'notD
            refine Finset.mem_image.mpr ⟨(u, x.1), ?_, ?_⟩
            · exact Finset.mem_product.mpr ⟨hu, x.2⟩
            · show i + x.1 - u = i'
              omega
          have hp'img : PBits_OP B p ∈ F.image (PBits_OP B) :=
            (Finset.mem_filter.mp hp').2
          obtain ⟨p0, hp0F, hp0eq⟩ := Finset.mem_image.mp hp'img
          have hq'img : PBits_OP B q ∈ F.image (PBits_OP B) :=
            (Finset.mem_filter.mp hq').2
          obtain ⟨q0, hq0F, hq0eq⟩ := Finset.mem_image.mp hq'img
          have hpre0 : ∀ j : Fin L, j.val < i' → p0 j = q0 j := by
            intro j hj
            have hjB := hprefix_notB j hj
            rw [PBits_OP_eq_apply hp0eq hjB, PBits_OP_eq_apply hq0eq hjB]
            exact hpre' j hj
          have hslot0 : ∀ u ∈ S, ∀ j : Fin L, j.val = i' + u →
              p0 j = f u ∧ q0 j = g u := by
            intro u hu j hj
            have hjB := hslot_notB u hu j hj
            have hp_eq : p0 j = p j := PBits_OP_eq_apply hp0eq hjB
            have hq_eq : q0 j = q j := PBits_OP_eq_apply hq0eq hjB
            obtain ⟨h1, h2⟩ := hslot' u hu j hj
            exact ⟨by rw [hp_eq, h1], by rw [hq_eq, h2]⟩
          exact hbad i' hi'G p0 hp0F q0 hq0F hpre0 hslot0
        have ihapp := ih G' hG'card hG'adm F' f g hbad'
        exact PBits_step_arith t hmul ihapp

/-! ### The main inequality -/

theorem few_bits {L M K t : ℕ} (hK : 0 < K) (S : Finset ℕ) (hs : S.card ≤ K)
    (hS : ∀ u ∈ S, u ≤ M) (hlen : t * (K * K) + M ≤ L)
    (F : Finset (Fin L → Bool)) (f g : ℕ → Bool)
    (hbad : ∀ i : ℕ, i + M < L → ∀ p ∈ F, ∀ q ∈ F,
      (∀ j : Fin L, j.val < i → p j = q j) →
      (∀ u ∈ S, ∀ j : Fin L, j.val = i + u → p j = f u ∧ q j = g u) → False) :
    F.card * (2^K)^t ≤ 2^L * (2^K - 1)^t := by
  let G : Finset ℕ := Finset.range (L - M)
  have hGcard : t * (K * K) ≤ G.card := by
    have hc : G.card = L - M := by simp [G]
    rw [hc]
    omega
  have hGadm : ∀ i ∈ G, i + M < L := by
    intro i hi
    have hi' : i < L - M := Finset.mem_range.mp hi
    omega
  exact PBits_aux hK S hs hS t G hGcard hGadm F f g
    (fun i hi p hp q hq hpre hslot => hbad i (hGadm i hi) p hp q hq hpre hslot)

end Pal355148

namespace Pal355148

/-- Fiber-counting bound: if every fiber of `f : X → Y` over `F` satisfies
`|fiber y| * C ≤ D`, then `|F| * C ≤ |Y| * D`. -/
theorem fiber_le_nat {X Y : Type} [Fintype Y] [DecidableEq Y] (F : Finset X)
    (f : X → Y) (C D : ℕ) (h : ∀ y : Y, (F.filter (fun x => f x = y)).card * C ≤ D) :
    F.card * C ≤ Fintype.card Y * D := by
  classical
  have hcard : F.card = ∑ y : Y, (F.filter (fun x => f x = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := F) (t := Finset.univ) (f := f)]
    simp
  calc
    F.card * C = (∑ y : Y, (F.filter (fun x => f x = y)).card) * C := by rw [hcard]
    _ = ∑ y : Y, (F.filter (fun x => f x = y)).card * C := by rw [Finset.sum_mul]
    _ ≤ ∑ _y : Y, D := Finset.sum_le_sum (fun y _ => h y)
    _ = Fintype.card Y * D := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Abstract single-index union bound: if the whole index set `I` controls each
fiber count (`4 * |I| * |S i| ≤ |F|`), then the union of the `S i` occupies at
most a quarter of `F`.  The case `I = ∅` is harmless. -/
private theorem PUnion_card_biUnion_bound {ι X : Type} [DecidableEq ι] [DecidableEq X]
    (F : Finset X) (I : Finset ι) (S : ι → Finset X)
    (h : ∀ i ∈ I, 4 * I.card * (S i).card ≤ F.card) :
    4 * (I.biUnion S).card ≤ F.card := by
  classical
  by_cases hI : I.card = 0
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp hI
    simp [hIempty]
  · have hIpos : 0 < I.card := Nat.pos_of_ne_zero hI
    have hle : (I.biUnion S).card ≤ ∑ i ∈ I, (S i).card := Finset.card_biUnion_le
    have hsum : 4 * (∑ i ∈ I, (S i).card) ≤ F.card := by
      have hraw : ∑ i ∈ I, 4 * I.card * (S i).card ≤ I.card * F.card := by
        have h₁ : ∑ i ∈ I, 4 * I.card * (S i).card ≤ ∑ i ∈ I, F.card :=
          Finset.sum_le_sum h
        rwa [Finset.sum_const, smul_eq_mul] at h₁
      rw [← Finset.mul_sum] at hraw
      have hmul : I.card * (4 * ∑ i ∈ I, (S i).card) ≤ I.card * F.card := by
        calc
          I.card * (4 * ∑ i ∈ I, (S i).card)
              = (4 * I.card) * (∑ i ∈ I, (S i).card) := by ring
          _ ≤ I.card * F.card := hraw
      exact Nat.le_of_mul_le_mul_left hmul hIpos
    calc
      4 * (I.biUnion S).card ≤ 4 * (∑ i ∈ I, (S i).card) := Nat.mul_le_mul_left 4 hle
      _ ≤ F.card := hsum

/-- Avoiding a finite family of bad predicates when each event
occupying at most a `1/(4 * cardinality of the index set)` fraction of `F`,
cannot cover all of `F` (and the two index families together still cannot
cover all of `F` when `F` is nonempty). -/
theorem exists_avoiding {X : Type} (F : Finset X) (hf : 0 < F.card) (T U : Finset ℕ)
    (badA : ℕ → ℕ → X → Prop) (badB : ℕ → X → Prop)
    [∀ a c, DecidablePred (badA a c)] [∀ a, DecidablePred (badB a)]
    (V : Finset ℕ)
    (h1 : ∀ a ∈ T, ∀ c ∈ U, 4 * (T.card * U.card) * (F.filter (badA a c)).card ≤ F.card)
    (h2 : ∀ a ∈ V, 4 * V.card * (F.filter (badB a)).card ≤ F.card) :
    ∃ x ∈ F, (∀ a ∈ T, ∀ c ∈ U, ¬ badA a c x) ∧ (∀ a ∈ V, ¬ badB a x) := by
  classical
  let SA : ℕ × ℕ → Finset X := fun p => F.filter (fun x => badA p.1 p.2 x)
  let SB : ℕ → Finset X := fun a => F.filter (fun x => badB a x)
  let UA : Finset X := (T.product U).biUnion SA
  let UB : Finset X := V.biUnion SB
  let bad : Finset X := UA ∪ UB
  have hUA : 4 * UA.card ≤ F.card := by
    apply PUnion_card_biUnion_bound (F := F) (I := T.product U) (S := SA)
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    dsimp only [SA]
    rw [Finset.product_eq_sprod, Finset.card_product]
    exact h1 p.1 hp1 p.2 hp2
  have hUB : 4 * UB.card ≤ F.card := by
    apply PUnion_card_biUnion_bound (F := F) (I := V) (S := SB)
    intro a ha
    dsimp only [SB]
    exact h2 a ha
  have hbadle : bad.card ≤ UA.card + UB.card := by
    dsimp only [bad]
    exact Finset.card_union_le UA UB
  have hbad2 : 2 * bad.card ≤ F.card := by omega
  obtain ⟨x, hxF, hxbad⟩ : ∃ x ∈ F, x ∉ bad := by
    by_contra hcon
    push Not at hcon
    have hsub : F.card ≤ bad.card := Finset.card_le_card hcon
    omega
  refine ⟨x, hxF, ?_, ?_⟩
  · intro a ha c hc hbadA
    apply hxbad
    dsimp only [bad, UA, SA]
    exact Finset.mem_union.mpr
      (Or.inl (Finset.mem_biUnion.mpr
        ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, Finset.mem_filter.mpr ⟨hxF, hbadA⟩⟩))
  · intro a ha hbadB
    apply hxbad
    dsimp only [bad, UB, SB]
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_biUnion.mpr
        ⟨a, ha, Finset.mem_filter.mpr ⟨hxF, hbadB⟩⟩))

end Pal355148

/-! ## Independent choices of the free digits -/

namespace Pal355148
open Finset

/-- The first block of choices consists of individual bits. Each subsequent
block has one ternary position and three binary positions. -/
abbrev Mix24 := Bool × Fin 3 × Bool × Bool
abbrev Bits (n : ℕ) := Fin (4*n) → Bool
abbrev Mixes (n : ℕ) := Fin n → Mix24
abbrev Inputs (n : ℕ) := Bits n × Mixes n

def bitZ (b : Bool) : ℤ := if b then 1 else 0
def mixZ (u : Mix24) : ℕ → ℤ
  | 0 => bitZ u.1
  | 1 => u.2.1.val
  | 2 => bitZ u.2.2.1
  | _ => bitZ u.2.2.2

def inp {n : ℕ} (p : Inputs n) (i : ℕ) : ℤ :=
  if hi : i < 4*n then bitZ (p.1 ⟨i,hi⟩)
  else if ht : i < 8*n then mixZ (p.2 ⟨(i-4*n)/4, by omega⟩) (i%4)
  else 0

theorem bitZ_small (b : Bool) : 0 ≤ bitZ b ∧ bitZ b ≤ 1 := by
  cases b <;> decide
theorem bitZ_inj {x y : Bool} (h : bitZ x = bitZ y) : x = y := by
  revert h
  cases x <;> cases y <;> decide
theorem mixZ_small (u : Mix24) (i : ℕ) :
    0 ≤ mixZ u i ∧ mixZ u i ≤ 2 ∧ (i ≠ 1 → mixZ u i ≤ 1) := by
  unfold mixZ
  split
  · have := bitZ_small u.1
    omega
  · omega
  · have := bitZ_small u.2.2.1
    omega
  · have := bitZ_small u.2.2.2
    omega

theorem inputs_ok {n : ℕ} (p : Inputs n) : Allowed n (inp p) := by
  intro i
  unfold inp
  split
  · rename_i h
    have := bitZ_small (p.1 ⟨i,h⟩)
    omega
  · split
    · rename_i h
      have hh := mixZ_small (p.2 ⟨(i-4*n)/4,by omega⟩) (i%4)
      omega
    · omega

theorem mix_digit {n : ℕ} (p : Inputs n) (j : Fin n) (u : ℕ) (hu : u < 4) :
    inp p (4*n+4*j.val+u) = mixZ (p.2 j) u := by
  have hj := j.isLt
  unfold inp
  rw [dif_neg (by omega),dif_pos (by omega)]
  rw [show (4*n+4*j.val+u)%4 = u by omega]
  congr 2
  apply congrArg p.2
  apply Fin.ext
  dsimp only
  omega

theorem inputs_inj {n : ℕ} {p q : Inputs n}
    (h : ∀ i < 8*n, inp p i = inp q i) : p = q := by
  apply Prod.ext
  · funext i
    have he := h i.val (by omega)
    simp only [inp, dif_pos i.isLt] at he
    exact bitZ_inj he
  · funext j
    have hh (u : ℕ) (hu : u < 4) : mixZ (p.2 j) u = mixZ (q.2 j) u := by
      rw [← mix_digit p j u hu,← mix_digit q j u hu]
      exact h _ (by omega)
    refine Prod.ext (bitZ_inj (hh 0 (by decide))) (Prod.ext ?_
      (Prod.ext (bitZ_inj (hh 2 (by decide))) (bitZ_inj (hh 3 (by decide)))))
    exact Fin.ext (Int.ofNat_inj.mp (hh 1 (by decide)))

abbrev Outer (n j : ℕ) :=
  (Fin (min (4*n) (8*n-4*j)) → Bool) × (Fin (n-j) → Mix24)
def outerData {n : ℕ} (j : ℕ) (p : Inputs n) : Outer n j :=
  (fun i => p.1 ⟨i.val,by omega⟩, fun i => p.2 ⟨i.val,by omega⟩)

theorem same_outer {n j : ℕ} {p q : Inputs n} (h : outerData j p = outerData j q) :
    ∀ i < 8*n-4*j, inp p i = inp q i := by
  intro i hi
  unfold inp
  by_cases hu : i < 4*n
  · rw [dif_pos hu,dif_pos hu]
    have he := congrArg (fun z => z.1 ⟨i,by omega⟩) h
    exact congrArg bitZ he
  · rw [dif_neg hu,dif_neg hu,dif_pos (by omega),dif_pos (by omega)]
    have he := congrArg (fun z => z.2 ⟨(i-4*n)/4,by omega⟩) h
    exact congrArg (fun a => mixZ a (i%4)) he

theorem card_mix24 : Fintype.card Mix24 = 24 := by
  simp [Mix24, Fintype.card_prod]

theorem card_inputs (n : ℕ) : Fintype.card (Inputs n) = 2^(4*n)*24^n := by
  simp only [Inputs,Bits,Mixes,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool]
theorem card_outer (n j : ℕ) :
    Fintype.card (Outer n j) = 2^(min (4*n) (8*n-4*j))*24^(n-j) := by
  simp only [Outer,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool]

end Pal355148

namespace Pal355148
open Finset

theorem q_digit_eq {n i : ℕ} {s t : Word10} (hs : Allowed n s) (ht : Allowed n t)
    (he : qNum n s = qNum n t) (hi : i < half n) : qW n s i = qW n t i := by
  have h (k : ℕ) (hk : k ≤ half n) : highEval (qW n s) k = highEval (qW n t) k := by
    have ht1 := (head_val (good_q hs) hk).1
    have ht2 := (head_val (good_q ht) hk).1
    unfold qNum at he
    rw [← ht1,← ht2,he]
  have hh := h _ hi
  rw [highEval_step,highEval_step,h i (by omega)] at hh
  exact add_left_cancel hh

theorem qNum_inj {n : ℕ} {p q : Inputs n} (he : qNum n (inp p) = qNum n (inp q)) :
    p = q := by
  apply inputs_inj
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have h := q_digit_eq (inputs_ok p) (inputs_ok q) he
      (show start n + i < half n by unfold start half; omega)
    have h1 (s : Word10) : pushed (start n) s (start n+i) = s i := by simp [pushed]
    have h2 : pushed (start n+2) (inp p) (start n+i) =
        pushed (start n+2) (inp q) (start n+i) := by
      unfold pushed
      split
      · rfl
      · exact ih _ (by omega) (by omega)
    unfold qW ripple at h
    rw [h1,h1,h2] at h
    omega

theorem common_head {n j : ℕ} {p q : Inputs n} (hj : j ≤ 2*n) (he : outerData j p = outerData j q) :
    head10 (width n) (16*n+7-4*j) (qNum n (inp p)) =
    head10 (width n) (16*n+7-4*j) (qNum n (inp q)) := by
  have hk : 16*n+7-4*j ≤ half n := by unfold half; omega
  have hw : ∀ i < 16*n+7-4*j, qW n (inp p) i = qW n (inp q) i := by
    intro i hi
    have hc (u : ℕ) : pushed (start n+u) (inp p) i = pushed (start n+u) (inp q) i := by
      unfold start pushed
      split
      · rfl
      · exact same_outer he _ (by omega)
    unfold qW ripple
    rw [hc 2]
    exact congrArg (fun z => (seed n i).1 + (z + pushed (start n+2) (inp q) i)) (hc 0)
  apply Int.ofNat_inj.mp
  rw [show qNum n (inp p) = valN n (qW n (inp p)) by rfl,
    show qNum n (inp q) = valN n (qW n (inp q)) by rfl]
  rw [(head_val (good_q (inputs_ok p)) hk).1,(head_val (good_q (inputs_ok q)) hk).1]
  exact (eval_congr hw).1

private theorem close_multiples {u v c M W : ℕ} (hw : 0 < W) (hs : W ≤ M*c)
    (hc : M.Coprime c) (hu : c ∣ u) (hv : c ∣ v) (hl : u%M = v%M)
    (hh : u/W = v/W) : u = v := by
  have step {x y : ℕ} (hx : c ∣ x) (hy : c ∣ y) (h1 : x%M = y%M)
      (h2 : x/W = y/W) : x ≤ y := by
    by_contra! h
    have hm : M ∣ x - y := (Nat.modEq_iff_dvd' h.le).mp (show y ≡ x [MOD M] from h1.symm)
    have hd := hc.mul_dvd_of_dvd_of_dvd hm (Nat.dvd_sub hx hy)
    have he := Nat.le_of_dvd (show 0 < x-y by omega) hd
    have h3 := Nat.mod_lt x hw
    have h4 := Nat.mod_add_div x W
    have h5 := Nat.mod_add_div y W
    rw [h2] at h4
    omega
  exact le_antisymm (step hu hv hl hh) (step hv hu hl.symm hh.symm)

theorem q_between {n j c : ℕ} {p q : Inputs n} (hj : j ≤ 2*n)
    (he : outerData j p = outerData j q)
    (hc : c.Coprime 10) (hbig : 10^(8*j+6) ≤ c)
    (hp : c ∣ qNum n (inp p)) (hq : c ∣ qNum n (inp q)) : p = q := by
  have h1 := common_head hj he
  have hd : 16*n+7-4*j ≤ width n := by unfold width; omega
  have hl := pal10_suffix (pal_q (inputs_ok p)) (pal_q (inputs_ok q)) hd h1
  apply qNum_inj
  refine close_multiples (M:=10^(16*n+7-4*j)) (W:=10^(width n-(16*n+7-4*j)))
    (by positivity) ?_ (hc.pow_right _).symm hp hq hl h1
  have e : width n - (16*n+7-4*j) = (16*n+7-4*j)+(8*j+6) := by unfold width;omega
  rw [e,pow_add]
  exact Nat.mul_le_mul_left _ hbig

end Pal355148

namespace Pal355148
open Finset

theorem mirror_add (d b m l : ℕ) (f : Word10) (h : b+2+(m+l) ≤ d) :
    mirrorEval d b (m+l) f = mirrorEval d b m f +
      mirrorEval d (b+m) l (fun i => f (m+i)) := by
  unfold mirrorEval
  rw [lowEval_add,highEval_add, mul_add ((10:ℤ)^(d-b-2-(m+l))),← mul_assoc,← pow_add,
    show d-b-2-(m+l)+l = d-b-2-m by omega,
    show d-(b+m)-2-l = d-b-2-(m+l) by omega,pow_add (10:ℤ) b]
  ring

theorem mirror_diff (d b m : ℕ) (f g : Word10) :
    mirrorEval d b m f - mirrorEval d b m g =
      mirrorEval d b m (fun i => f i - g i) := by
  have he1 : lowEval (fun i => f i - g i) m = lowEval f m - lowEval g m := by
    simp only [lowEval,sub_mul,sum_sub_distrib]
  have he2 : highEval (fun i => f i - g i) m = highEval f m - highEval g m := by
    simp only [highEval,sub_mul,sum_sub_distrib]
  unfold mirrorEval
  rw [he1,he2]
  ring

theorem mirror_congr {d b m : ℕ} {f g : Word10} (h : ∀ i < m, f i = g i) :
    mirrorEval d b m f = mirrorEval d b m g := by
  unfold mirrorEval
  rw [(eval_congr h).1,(eval_congr h).2]

theorem wave_difference {n : ℕ} (p q : Bits n) (v : Mixes n)
    (i : ℕ) (hi : i < 4*n) (he : ∀ j : Fin (4*n), j.val < i → p j = q j) :
    (qNum n (inp (p,v)) : ℤ) - qNum n (inp (q,v)) =
      101 * mirrorEval (width n) (start n+i) (4*n-i)
        (fun j => inp (p,v) (i+j) - inp (q,v) (i+j)) := by
  rw [(value_expansions (inputs_ok (p,v))).1,(value_expansions (inputs_ok (q,v))).1]
  have h1 : ∀ k < i, inp (p,v) k = inp (q,v) k := by
    intro k hk
    have hv := hk.trans hi
    simp only [inp, dif_pos hv, he ⟨k,hv⟩ hk]
  have h2 : ∀ k < 4*n, inp (p,v) (4*n+k) = inp (q,v) (4*n+k) := by
    intro k _
    simp [inp]
  have h3 : 8*n = 4*n + 4*n := by omega
  have h4 : start n+2+(4*n+4*n) ≤ width n := by unfold start width;omega
  have h5 : start n+2+(i+(4*n-i)) ≤ width n := by unfold start width;omega
  rw [add_sub_add_left_eq_sub,← mul_sub,h3,mirror_add _ _ _ _ _ h4,mirror_add _ _ _ _ _ h4,
    mirror_congr h2,add_sub_add_right_eq_sub]
  have hv (f : Word10) : mirrorEval (width n) (start n) (4*n) f =
      mirrorEval (width n) (start n) i f +
      mirrorEval (width n) (start n+i) (4*n-i) (fun j => f (i+j)) := by
    simpa only [Nat.add_sub_of_le hi.le] using mirror_add _ _ _ _ f h5
  rw [hv,hv (inp (q,v)),mirror_congr h1,add_sub_add_left_eq_sub,mirror_diff]

theorem input_delta_le {n : ℕ} (p q : Bits n) (v : Mixes n) (u : ℕ) :
    |inp (p,v) u - inp (q,v) u| ≤ 1 := by
  unfold inp
  by_cases hu : u < 4*n
  · rw [dif_pos hu,dif_pos hu]
    dsimp only
    have h1 := bitZ_small (p ⟨u,hu⟩)
    have h2 := bitZ_small (q ⟨u,hu⟩)
    rw [abs_le]
    omega
  · simp [hu]

theorem input_possible {n a c i m x y : ℕ} {p q : Bits n} {v : Mixes n}
    (hi : i+m < 4*n) (he : ∀ j : Fin (4*n), j.val < i → p j = q j)
    (hc : 0 < c) (h10 : c.Coprime 10)
    (hx : IsPal10 (width n) x) (hy : IsPal10 (width n) y)
    (h1 : c*x = a*qNum n (inp (p,v))) (h2 : c*y = a*qNum n (inp (q,v))) :
    Possible a c m (fun j => inp (p,v) (i+j) - inp (q,v) (i+j)) := by
  refine possible_of_mirror (J:=4*n-i) (b:=start n+i) hx hy ?_ hc h10
    (fun j => input_delta_le p q v (i+j)) (by omega) ?_
  · unfold start width
    omega
  · have hw := wave_difference p q v i (by omega) he
    zify at h1 h2
    rw [mul_sub,h1,h2,← mul_sub,hw]
    ring

end Pal355148

/-! ## Counting the exceptional choices for small numerators -/

namespace Pal355148
open Finset

open scoped Classical

/-- A reduced multiplier producing an additional palindrome.
Only the smaller numerators will be counted with this predicate. -/
def SmallEvent (n a c : ℕ) (z : Inputs n) : Prop :=
  1 < c ∧ c.Coprime (101*a) ∧ c.Coprime 10 ∧ c < 10*a ∧ a < 8*c ∧
    ∃ x, IsPal10 (width n) x ∧ c * x = a * qNum n (inp z)

theorem small_slice {n w t a c : ℕ} (hw : 1 ≤ w) (ha : a < 10^(8*w+8))
    (hlen : t*(32*32)+1000*w ≤ 4*n) (v : Mixes n) :
    (univ.filter (fun p : Bits n => SmallEvent n a c (p,v))).card * (2^32)^t ≤
    2^(4*n) * (2^32-1)^t := by
  let F := univ.filter (fun p : Bits n => SmallEvent n a c (p,v))
  by_cases hE : F.Nonempty
  · obtain ⟨p0,hp0⟩ := hE
    obtain ⟨hc,hcop,h10,hca,hac,_⟩ := (mem_filter.mp hp0).2
    obtain ⟨m,hm,S,f,g,hS,hSm,hbad⟩ := sparse_obstruction hw hc hcop h10 hca hac ha
    refine few_bits (by decide) S hS hSm (by omega) F f g ?_
    intro i hi p hp q hq hpre hslots
    obtain ⟨_,_,_,_,_,x,hx,he⟩ := (mem_filter.mp hp).2
    obtain ⟨_,_,_,_,_,y,hy,hf⟩ := (mem_filter.mp hq).2
    have hv := input_possible hi hpre (by omega) h10 hx hy he hf
    refine hbad _ (fun j => input_delta_le p q v (i+j)) ?_ hv
    intro u hu
    have hlu : i+u < 4*n := by have := hSm u hu; omega
    obtain ⟨hp',hq'⟩ := hslots u hu ⟨i+u,hlu⟩ rfl
    simp only [inp,dif_pos hlu,hp',hq',bitZ]
  · have hz : F = ∅ := not_nonempty_iff_eq_empty.mp hE
    change F.card * _ ≤ _
    simp [hz]

theorem small_count {n w t a c : ℕ} (hw : 1 ≤ w) (ha : a < 10^(8*w+8))
    (hlen : t*(32*32)+1000*w ≤ 4*n)
    (hsave : 4*(10^(8*w+8)*10^(8*w+9))*(2^32-1)^t ≤ 2^(32*t)) :
    4*(10^(8*w+8)*10^(8*w+9))*(univ.filter (SmallEvent n a c)).card ≤
      Fintype.card (Inputs n) := by
  let F := univ.filter (SmallEvent n a c)
  have hb : F.card * (2^32)^t ≤ Fintype.card (Mixes n) * (2^(4*n)*(2^32-1)^t) := by
    apply fiber_le_nat F Prod.snd
    intro v
    let G := F.filter (fun p => p.2 = v)
    have he : G.card ≤ (univ.filter (fun p : Bits n => SmallEvent n a c (p,v))).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        rw [← hx2]
        exact (mem_filter.mp hx1).2
      · intro x hx y hy he
        exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    exact (Nat.mul_le_mul_right _ he).trans (small_slice hw ha hlen v)
  have hM : Fintype.card (Mixes n) = 24^n := by
    unfold Mixes
    rw [Fintype.card_fun,card_mix24,Fintype.card_fin]
  rw [hM] at hb
  rw [card_inputs]
  let C : ℕ := 4*(10^(8*w+8)*10^(8*w+9))
  rw [pow_mul] at hsave
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((2:ℕ)^32)^t by positivity)
  change C * F.card * _ ≤ _
  calc
    C * F.card * (2^32)^t = C * (F.card * (2^32)^t) := by ring
    _ ≤ C * (24^n * (2^(4*n)*(2^32-1)^t)) := Nat.mul_le_mul_left _ hb
    _ = (2^(4*n)*24^n) * (C*(2^32-1)^t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsave

end Pal355148

/-! ## Counting the exceptional choices for large numerators -/

namespace Pal355148
open Finset

private theorem band_aux {w n a : ℕ} (hn : w < n) (ha : 10^(8*w+8) ≤ a)
    (hb : a < 10^(8*n+10)) :
    ∃ j, w ≤ j ∧ j < n ∧ 10^(8*j+8) ≤ a ∧ a < 10^(8*j+18) := by
  change w+1 ≤ n at hn
  induction n,hn using Nat.le_induction with
  | base => exact ⟨w,le_rfl,by omega,ha,by rw [show 8*(w+1)+10 = 8*w+18 by omega] at hb; exact hb⟩
  | succ k h ih =>
    by_cases hg : 10^(8*k+8) ≤ a
    · refine ⟨k,by omega,by omega,hg,?_⟩
      rw [show 8*(k+1)+10 = 8*k+18 by omega] at hb
      exact hb
    · have hx : a < 10^(8*k+10) :=
        (lt_of_not_ge hg).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨j,h1,h2,h3,h4⟩ := ih hx
      exact ⟨j,h1,by omega,h3,h4⟩

theorem choose_band {n w a : ℕ} (hwn : w ≤ n) (hw : 1 ≤ w)
    (hl : 10^(8*w+8) ≤ a) (hs : a*a < 10^(width n)) :
    ∃ j, w ≤ j ∧ j < 2*n ∧ 10^(8*j+8) ≤ a ∧ a < 10^(8*j+18) := by
  have hh : a < 10^(8*(2*n)+10) := by
    by_contra! hc
    have h := Nat.mul_le_mul hc hc
    rw [← pow_add,show 8*(2*n)+10+(8*(2*n)+10) = width n by unfold width;omega] at h
    exact hs.not_ge h
  exact band_aux (by omega) hl hh

theorem outer_ratio {n j w : ℕ} (hw : w ≤ j) (hn : w ≤ n) (hj : j ≤ 2*n) :
    Fintype.card (Outer n j) * 16^j * 3^w ≤ Fintype.card (Inputs n) * 2^w := by
  have hx {i : ℕ} (hi : w ≤ i) : (16:ℕ)^i * 3^w ≤ 24^i * 2^w := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [pow_add,pow_add,mul_right_comm (16^w),mul_right_comm (24^w),← mul_pow,← mul_pow]
    exact Nat.mul_le_mul_left (48^w) (Nat.pow_le_pow_left (by decide) _)
  rw [card_outer,card_inputs]
  rcases le_total j n with h|h
  · rw [min_eq_left (by omega)]
    have he : (24:ℕ)^n = 24^(n-j)*24^j := by rw [← pow_add,Nat.sub_add_cancel h]
    rw [he,← mul_assoc, mul_assoc ((2:ℕ)^(4*n)*24^(n-j)), mul_assoc ((2:ℕ)^(4*n)*24^(n-j))]
    exact Nat.mul_le_mul_left _ (hx hw)
  · rw [min_eq_right (by omega),Nat.sub_eq_zero_of_le h,pow_zero,mul_one]
    have he : (2:ℕ)^(8*n-4*j) * 16^j = 2^(4*n)*16^n := by
      rw [show (16:ℕ)=2^4 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add]
      congr 1
      omega
    rw [he,mul_assoc,mul_assoc (2^(4*n))]
    exact Nat.mul_le_mul_left _ (hx hn)

end Pal355148

namespace Pal355148
open Finset

theorem first_digit_q {n : ℕ} {s : Word10} (hn : 1 ≤ n) (hs : Allowed n s) :
    head10 (width n) 1 (qNum n s) = 1 := by
  rw [head_restrict (show 10 ≤ width n by unfold width;omega) (show 1 ≤ 10 by decide),
    (first_qhl hn hs).1]
  decide

theorem q_coprime {n : ℕ} {s : Word10} (hn : 1 ≤ n) (hs : Allowed n s) :
    (qNum n s).Coprime 10 ∧ (qNum n s).Coprime 101 := by
  have hq := (first_last (width_pos _) (pal_q hs)).trans (first_digit_q hn hs)
  constructor
  · unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec 10, hq]
    decide
  · let g := Nat.gcd (qNum n s) 101
    have h1 : g ∣ qNum n s := Nat.gcd_dvd_left _ _
    have h2 : g ∣ 101 := Nat.gcd_dvd_right _ _
    have h3 := dvd_mul_of_dvd_right h1 91
    rw [(q_h_l hs).1] at h3
    have h4 : g ∣ 110 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h2 _)).mpr h3
    exact Nat.eq_one_of_dvd_one (show g ∣ 1 from Nat.dvd_gcd h2 h4)

theorem b_coprime (n : ℕ) : (bNum n).Coprime 10 := by
  have hd : 10 ≤ width n := by unfold width;omega
  have h := first_last (width_pos n) (pal_b n)
  rw [head_restrict hd (show 1 ≤ 10 by decide),(first_pb n).2] at h
  unfold Nat.Coprime
  rw [Nat.gcd_comm,Nat.gcd_rec 10,h]
  decide

theorem b_bounds (n : ℕ) :
    0 < bNum n ∧ (10:ℕ)^(width n) ≤ 2*bNum n ∧ bNum n < 10^(width n) := by
  have h := pal10_bounds (pal_b n) (width_pos n)
  have h0 : 0 < (10:ℕ)^(width n-1) := by positivity
  have h1 := b_value n
  omega

theorem q_bounds {n : ℕ} {s : Word10} (hn : 1 ≤ n) (hs : Allowed n s) :
    0 < qNum n s ∧ 10^(width n) < 8*qNum n s ∧ qNum n s < 10^(width n) := by
  have h := (pal10_bounds (pal_q hs) (width_pos n)).2
  have h1 := (@head_range (width n) 10 (qNum n s)).1
  have hd : 10 ≤ width n := by unfold width; omega
  rw [(first_qhl hn hs).1] at h1
  have he : (10:ℕ)^(width n) = 10000000000 * 10^(width n-10) := by
    rw [show (10000000000:ℕ) = 10^10 by decide,← pow_add,Nat.add_sub_of_le hd]
  have h0 : 0 < (10:ℕ)^(width n-10) := by positivity
  omega

theorem q_order {n : ℕ} {s : Word10} (hn : 1 ≤ n) (hs : Allowed n s) :
    qNum n s < pNum n ∧ pNum n < 3*qNum n s ∧ qNum n s < bNum n := by
  obtain ⟨hq,hq3,_,_⟩ := first_qhl hn hs
  obtain ⟨hp,hb⟩ := first_pb n
  have h {x y : ℕ} (hh : head10 (width n) 10 x < head10 (width n) 10 y) : x < y := by
    by_contra! h'
    exact hh.not_ge (Nat.div_le_div_right h')
  exact ⟨h (by omega),h (by omega),h (by omega)⟩

theorem ratio_bounds {n x a c : ℕ} {s : Word10} (hn : 1 ≤ n) (hs : Allowed n s)
    (hx : IsPal10 (width n) x) (ha : 0 < a) (hc : 0 < c)
    (he : c*x = a*qNum n s) : c < 10*a ∧ a < 8*c := by
  obtain ⟨hq,hq1,hq2⟩ := q_bounds hn hs
  obtain ⟨hx1,hx2⟩ := pal10_bounds hx (width_pos n)
  have hp : (10:ℕ)^(width n) = 10*10^(width n-1) := by
    rw [← pow_succ',show width n-1+1=width n by have := width_pos n;omega]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=10^(width n-1))
    have h := Nat.mul_lt_mul_of_pos_left hq2 ha
    rw [← he,hp,← mul_assoc,mul_comm a 10] at h
    exact (Nat.mul_le_mul_left c hx1).trans_lt h
  · apply Nat.lt_of_mul_lt_mul_right (a:=qNum n s)
    rw [← he, mul_comm 8 c,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (hx2.trans hq1) hc

end Pal355148

namespace Pal355148
open Finset

/-- For a fixed numerator and a fixed prefix the denominator is determined.
Here it suffices to know only the second factor's prefix. -/
theorem fixed_den {n j x y X Y a c e : ℕ} {s t : Word10}
    (p : PairOf n s x y) (q : PairOf n t X Y) (hj : j < 2*n)
    (hmax : a < 10^(8*j+18)) (h1 : a*y = bNum n*c) (h2 : a*Y = bNum n*e)
    (he : encodePair (width n) (4*j+10) x y = encodePair (width n) (4*j+10) X Y) :
    c = e := by
  let k := 4*j+10
  have hk : k ≤ width n := by unfold k width;omega
  have hy := (encoded_prefixes p q hj he).2
  refine same_cofactor (M:=10^k) (H:=10^(width n-k)) (by positivity) (by positivity)
    ?_ ((b_coprime n).pow_right k).symm ?_ h1 h2 hy (pal10_suffix p.py q.py hk hy)
  · rw [← pow_add,Nat.add_sub_of_le hk]
    exact (b_bounds n).2.1
  · rw [← pow_add,show k+k=2+(8*j+18) by unfold k;omega,pow_add]
    omega

def LargeEvent (n w a : ℕ) (z : Inputs n) : Prop :=
  10^(8*w+8) ≤ a ∧ a*a ≤ bNum n ∧
  ∃ c x y : ℕ, PairOf n (inp z) x y ∧ a*y = bNum n*c ∧
    c ∣ qNum n (inp z) ∧ c.Coprime 10 ∧ a < 8*c

open scoped Classical

theorem large_fibers {n w j a : ℕ} (hj : j < 2*n)
    (hmin : 10^(8*j+8) ≤ a) (hmax : a < 10^(8*j+18)) :
    (univ.filter (LargeEvent n w a)).card ≤
      8192 * 16^j * Fintype.card (Outer n j) := by
  let F := univ.filter (LargeEvent n w a)
  have ht (z : ↥F) := (show LargeEvent n w a z.1 from (mem_filter.mp z.2).2).2.2
  choose c x y h using ht
  let f (z : ↥F) := (encodePair (width n) (4*j+10) (x z) (y z), outerData j z.1)
  have hf : Function.Injective f := by
    intro z v hE
    obtain ⟨hp,hz,hcz,h10,hac⟩ := h z
    obtain ⟨hq,hv,hcv,_,_⟩ := h v
    obtain ⟨he,ho⟩ := Prod.mk.inj hE
    have hc := fixed_den hp hq hj hmax hz hv he
    have hbig : 10^(8*j+6) ≤ c z := by
      rw [show 8*j+8=2+(8*j+6) by omega,pow_add] at hmin
      omega
    rw [← hc] at hcv
    exact Subtype.ext (q_between hj.le ho h10 hbig hcz hcv)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_prod, label_card] at hcard
  exact hcard

theorem large_count {n w a V : ℕ} (hw : 1 ≤ w) (hwn : w ≤ n)
    (hdiv : 4*1048576*V*2^w ≤ 3^w) :
    4*V*(univ.filter (LargeEvent n w a)).card ≤ Fintype.card (Inputs n) := by
  let F := univ.filter (LargeEvent n w a)
  by_cases hex : F.Nonempty
  · obtain ⟨z,hz⟩ := hex
    obtain ⟨hmin,hmax,_⟩ := (mem_filter.mp hz).2
    obtain ⟨j,hj,hjn,hl,hu⟩ := choose_band hwn hw hmin (hmax.trans_lt (b_bounds n).2.2)
    have he := large_fibers (w:=w) hjn hl hu
    have hr := outer_ratio hj hwn hjn.le
    have hle : 4 * V * 8192 * 2^w ≤ 3^w := by
      have h : 4 * V * 8192 ≤ 4 * 1048576 * V := by omega
      exact (Nat.mul_le_mul_right _ h).trans hdiv
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^w by positivity)
    calc
      _ ≤ 4*V*(8192*16^j*Fintype.card (Outer n j))*2^w :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
      _ = Fintype.card (Outer n j)*16^j * (4*V*8192*2^w) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hle).trans hr
  · rw [show univ.filter (LargeEvent n w a) = ∅ from not_nonempty_iff_eq_empty.mp hex]
    simp

end Pal355148

/-! ## Avoiding both exceptional families -/

namespace Pal355148
open Finset

open scoped Classical

def Clean {n : ℕ} (w : ℕ) (z : Inputs n) : Prop :=
  (∀ a ∈ range (10^(8*w+8)), ∀ c ∈ range (10^(8*w+9)), ¬ SmallEvent n a c z) ∧
    (∀ a ∈ (bNum n).divisors, ¬ LargeEvent n w a z)

theorem clean_exists {n w t : ℕ} (hw : 1 ≤ w) (hwn : w ≤ n)
    (hlen : t*(32*32)+1000*w ≤ 4*n)
    (hsave : 4*(10^(8*w+8)*10^(8*w+9))*(2^32-1)^t ≤ 2^(32*t))
    (hdiv : 4*1048576*(bNum n).divisors.card*2^w ≤ 3^w) :
    ∃ z : Inputs n, Clean w z := by
  have hf : 0 < (univ : Finset (Inputs n)).card := by
    rw [card_univ,card_inputs]
    positivity
  have h := exists_avoiding univ hf (range (10^(8*w+8))) (range (10^(8*w+9)))
    (SmallEvent n) (LargeEvent n w) (bNum n).divisors
  suffices hex : ∃ z ∈ (univ : Finset (Inputs n)), Clean w z by
    obtain ⟨z,_,hz⟩ := hex
    exact ⟨z,hz⟩
  apply h
  · intro a ha c _
    rw [card_range,card_range,card_univ]
    exact small_count hw (mem_range.mp ha) hlen hsave
  · intro a _
    rw [card_univ]
    exact large_count hw hwn hdiv

theorem Clean.denominator {n w : ℕ} {z : Inputs n} (hz : Clean w z) (hn : 1 ≤ n)
    {x y a c : ℕ} (p : PairOf n (inp z) x y)
    (ha : 0 < a) (hc : 0 < c) (hcop : a.Coprime c)
    (hd : a ∣ bNum n) (hq : c ∣ qNum n (inp z)) (hs : a*a ≤ bNum n)
    (hx : c*x = a*qNum n (inp z)) (hy : a*y = bNum n*c) : c = 1 := by
  have hq10 := q_coprime hn p.ok
  have h10 : c.Coprime 10 := Nat.Coprime.of_dvd_left hq hq10.1
  have h101 : c.Coprime 101 := Nat.Coprime.of_dvd_left hq hq10.2
  obtain ⟨hca,hac⟩ := ratio_bounds hn p.ok p.px ha hc hx
  by_contra hne
  by_cases hmin : 10^(8*w+8) ≤ a
  · have ha' : a ∈ (bNum n).divisors := Nat.mem_divisors.mpr ⟨hd,(b_bounds n).1.ne'⟩
    exact hz.2 a ha' ⟨hmin,hs,c,x,y,p,hy,hq,h10,hac⟩
  · have hc' : c < 10^(8*w+9) := by rw [pow_succ]; omega
    exact hz.1 a (mem_range.mpr (by omega)) c (mem_range.mpr hc')
      ⟨by omega,h101.mul_right hcop.symm,h10,hca,hac,x,p.px,hx⟩

theorem Clean.all_pairs {n w : ℕ} {z : Inputs n} (hz : Clean w z) (hn : 1 ≤ n)
    {X Y : ℕ} (p : PairOf n (inp z) X Y) (hord : X ≤ Y) :
    (X=qNum n (inp z) ∧ Y=bNum n) ∨ (X=pNum n ∧ Y=3*qNum n (inp z)) := by
  have hq0 := (q_bounds hn p.ok).1
  obtain ⟨x,y,a,c,ho,ha,hc,hcop,hd,hq,hs,hx,hy⟩ :=
    orient_pair (b_bounds n).1 hq0 p.mul
  have pp : PairOf n (inp z) x y := by
    rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact p
    · exact p.symm
  have he := hz.denominator hn pp ha hc hcop hd hq hs hx hy
  subst c
  rw [one_mul] at hx
  rw [mul_one] at hy
  have hac : a < 8 := by
    have h := (ratio_bounds hn p.ok pp.px ha (show 0 < 1 by decide) (by rw [one_mul,hx])).2
    omega
  have hlast : x%10 = a := by
    have hq1 := (first_last (width_pos _) (pal_q p.ok)).trans (first_digit_q hn p.ok)
    rw [hx,Nat.mul_mod,hq1,mul_one,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : a<10)]
  have ht : a=1 ∨ a=3 := by
    have h := first_last (width_pos _) pp.px
    rcases le_total x y with hle | hle
    · have := pp.first_options hn hle
      omega
    · have := pp.symm.first_options hn hle
      omega
  have hl := q_order hn p.ok
  unfold bNum at hy
  rcases ht with rfl | rfl
  · rw [one_mul] at hx hy
    unfold bNum at *
    omega
  · have hp : y=pNum n := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hy
    omega

end Pal355148

/-! ## A divisor bound and the choice of the length parameters -/

namespace Pal355148
open Filter Topology

/-- For every `K` there is a constant `C0` with `(v+1)^K ≤ C0 * 2^v` for all `v`. -/
private lemma PTau_pow_succ_le_const_mul_two_pow (K : ℕ) :
    ∃ C0 : ℕ, 0 < C0 ∧ ∀ v : ℕ, (v + 1) ^ K ≤ C0 * 2 ^ v := by
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ K / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt K (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ K / (2 : ℝ) ^ n ≤ 1 :=
    htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max 2 ((N + 1) ^ K), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro v
  rcases lt_or_ge v N with hv | hv
  · have h1 : v + 1 ≤ N + 1 := by omega
    have h2 : (v + 1) ^ K ≤ (N + 1) ^ K := Nat.pow_le_pow_left h1 K
    calc (v + 1) ^ K ≤ (N + 1) ^ K := h2
      _ ≤ max 2 ((N + 1) ^ K) := le_max_right _ _
      _ = max 2 ((N + 1) ^ K) * 1 := (Nat.mul_one _).symm
      _ ≤ max 2 ((N + 1) ^ K) * 2 ^ v := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  · have h1 : N ≤ v + 1 := by omega
    have h2 : ((v + 1 : ℕ) : ℝ) ^ K ≤ (2 : ℝ) ^ (v + 1) := by
      have h := hN (v + 1) h1
      rwa [div_le_one (pow_pos (by norm_num : (0 : ℝ) < 2) _)] at h
    have h3 : (v + 1) ^ K ≤ 2 ^ (v + 1) := by exact_mod_cast h2
    calc (v + 1) ^ K ≤ 2 ^ (v + 1) := h3
      _ = 2 * 2 ^ v := by rw [pow_succ, Nat.mul_comm]
      _ ≤ max 2 ((N + 1) ^ K) * 2 ^ v := Nat.mul_le_mul_right _ (le_max_left _ _)

/-- `v + 1 ≤ 2^v` for every natural `v`. -/
private lemma PTau_succ_le_two_pow (v : ℕ) : v + 1 ≤ 2 ^ v :=
  Nat.succ_le_of_lt v.lt_two_pow_self

/-- `(a+1)^K ≤ 2^(K*a)` for every `K` and `a`. -/
private lemma PTau_succ_pow_le_two_pow_mul (a K : ℕ) :
    (a + 1) ^ K ≤ 2 ^ (K * a) := by
  calc (a + 1) ^ K ≤ (2 ^ a) ^ K := Nat.pow_le_pow_left (PTau_succ_le_two_pow a) K
    _ = 2 ^ (a * K) := by rw [pow_mul]
    _ = 2 ^ (K * a) := by rw [Nat.mul_comm]

/-- The part of the divisor product coming from primes below `2^K`. -/
private lemma PTau_prod_small_bound (K C0 N : ℕ)
    (hC0 : ∀ v : ℕ, (v + 1) ^ K ≤ C0 * 2 ^ v)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S.filter (fun p => p < 2 ^ K), (N.factorization p + 1) ^ K) ≤
      C0 ^ (S.filter (fun p => p < 2 ^ K)).card *
        (∏ p ∈ S.filter (fun p => p < 2 ^ K), p ^ N.factorization p) := by
  calc (∏ p ∈ S.filter (fun p => p < 2 ^ K), (N.factorization p + 1) ^ K)
      ≤ ∏ p ∈ S.filter (fun p => p < 2 ^ K), C0 * p ^ N.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hp2 : 2 ≤ p := (hS p hpS).two_le
        exact (hC0 (N.factorization p)).trans
          (Nat.mul_le_mul_left C0 (Nat.pow_le_pow_left hp2 _))
    _ = C0 ^ (S.filter (fun p => p < 2 ^ K)).card *
          (∏ p ∈ S.filter (fun p => p < 2 ^ K), p ^ N.factorization p) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- The part of the divisor product coming from primes at least `2^K`. -/
private lemma PTau_prod_large_bound (K N : ℕ) (S : Finset ℕ) :
    (∏ p ∈ S.filter (fun p => ¬ p < 2 ^ K), (N.factorization p + 1) ^ K) ≤
      ∏ p ∈ S.filter (fun p => ¬ p < 2 ^ K), p ^ N.factorization p := by
  apply Finset.prod_le_prod'
  intro p hp
  have hp2K : 2 ^ K ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
  have h1 : (N.factorization p + 1) ^ K ≤ 2 ^ (K * N.factorization p) :=
    PTau_succ_pow_le_two_pow_mul (N.factorization p) K
  have h2 : 2 ^ (K * N.factorization p) = (2 ^ K) ^ N.factorization p := by
    rw [pow_mul]
  rw [h2] at h1
  exact h1.trans (Nat.pow_le_pow_left hp2K _)

/-- Splitting the prime factorization of `N` into small and large primes recovers `N`. -/
private lemma PTau_prod_recombine (K N : ℕ) (hN0 : N ≠ 0) :
    (∏ p ∈ N.primeFactors.filter (fun p => p < 2 ^ K), p ^ N.factorization p) *
        (∏ p ∈ N.primeFactors.filter (fun p => ¬ p < 2 ^ K), p ^ N.factorization p) = N := by
  rw [Finset.prod_filter_mul_prod_filter_not (N.primeFactors) (fun p => p < 2 ^ K)
    (fun p => p ^ N.factorization p)]
  exact (Nat.prod_primeFactors_pow_factorization hN0).symm

theorem divcard_bound (K : ℕ) (hK : 0 < K) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N → (Nat.divisors N).card ^ K ≤ C * N := by
  obtain ⟨C0, hC0pos, hC0⟩ := PTau_pow_succ_le_const_mul_two_pow K
  refine ⟨C0 ^ (2 ^ K), pow_pos hC0pos _, ?_⟩
  intro N hN
  have _hK : 0 < K := hK
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN
  rw [Nat.card_divisors hN0, ← Finset.prod_pow]
  rw [← Finset.prod_filter_mul_prod_filter_not (N.primeFactors) (fun p => p < 2 ^ K)
    (fun p => (N.factorization p + 1) ^ K)]
  have hsmall := PTau_prod_small_bound K C0 N hC0 N.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hlarge := PTau_prod_large_bound K N N.primeFactors
  have hQ := PTau_prod_recombine K N hN0
  have hcard : (N.primeFactors.filter (fun p => p < 2 ^ K)).card ≤ 2 ^ K := by
    have hsub : N.primeFactors.filter (fun p => p < 2 ^ K) ⊆ Finset.range (2 ^ K) := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  calc (∏ p ∈ N.primeFactors.filter (fun p => p < 2 ^ K), (N.factorization p + 1) ^ K) *
        (∏ p ∈ N.primeFactors.filter (fun p => ¬ p < 2 ^ K), (N.factorization p + 1) ^ K)
      ≤ (C0 ^ (N.primeFactors.filter (fun p => p < 2 ^ K)).card *
            (∏ p ∈ N.primeFactors.filter (fun p => p < 2 ^ K), p ^ N.factorization p)) *
          (∏ p ∈ N.primeFactors.filter (fun p => ¬ p < 2 ^ K), p ^ N.factorization p) :=
        Nat.mul_le_mul hsmall hlarge
    _ = C0 ^ (N.primeFactors.filter (fun p => p < 2 ^ K)).card * N := by
        rw [Nat.mul_assoc, hQ]
    _ ≤ C0 ^ (2 ^ K) * N :=
        Nat.mul_le_mul_right N (Nat.pow_le_pow_right hC0pos hcard)

end Pal355148

namespace Pal355148

/-- A Bernoulli-type lower bound for `(a + 1) ^ (w + 1)`. -/
private lemma PGrowth_pow_add_mul_le (a w : ℕ) :
    a ^ (w + 1) + (w + 1) * a ^ w ≤ (a + 1) ^ (w + 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
      have hstep : (a ^ (w + 1) + (w + 1) * a ^ w) * (a + 1) =
          a ^ (w + 1 + 1) + (w + 1 + 1) * a ^ (w + 1) + (w + 1) * a ^ w := by
        rw [pow_succ a (w + 1), pow_succ a w]
        ring
      calc
        a ^ (w + 1 + 1) + (w + 1 + 1) * a ^ (w + 1)
            = a ^ (w + 1 + 1) + (w + 2) * a ^ (w + 1) := by ring
        _ ≤ a ^ (w + 1 + 1) + (w + 2) * a ^ (w + 1) + (w + 1) * a ^ w :=
              Nat.le_add_right _ _
        _ = (a ^ (w + 1) + (w + 1) * a ^ w) * (a + 1) := hstep.symm
        _ ≤ (a + 1) ^ (w + 1) * (a + 1) :=
              Nat.mul_le_mul_right _ ih
        _ = (a + 1) ^ (w + 1 + 1) := (pow_succ (a + 1) (w + 1)).symm

/-- A small base inequality: `c * A ^ (A * c) ≤ (A + 1) ^ (A * c)`. -/
private lemma PGrowth_base (A c : ℕ) (hA : 0 < A) :
    c * A ^ (A * c) ≤ (A + 1) ^ (A * c) := by
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hAne : (A : ℝ) ≠ 0 := ne_of_gt hA0
  have hbern := Real.mul_add_one_le_add_one_pow
    (a := (1 : ℝ) / (A : ℝ)) (by positivity) (A * c)
  have h1 : (1 : ℝ) / (A : ℝ) * ((A * c : ℕ) : ℝ) + 1 = (c : ℝ) + 1 := by
    push_cast
    rw [one_div, inv_mul_cancel_left₀ hAne]
  have h2 : ((1 : ℝ) / (A : ℝ) + 1) ^ (A * c) =
      ((A : ℝ) + 1) ^ (A * c) / (A : ℝ) ^ (A * c) := by
    have hbase : (1 : ℝ) / (A : ℝ) + 1 = ((A : ℝ) + 1) / (A : ℝ) := by
      field_simp [hAne]
      ring
    rw [hbase, div_pow]
  have h3 : (c : ℝ) + 1 ≤ ((A : ℝ) + 1) ^ (A * c) / (A : ℝ) ^ (A * c) := by
    rw [← h2, ← h1]
    exact hbern
  have h4 : ((c : ℝ) + 1) * (A : ℝ) ^ (A * c) ≤ ((A : ℝ) + 1) ^ (A * c) := by
    have hp : (0 : ℝ) < (A : ℝ) ^ (A * c) := pow_pos hA0 _
    calc
      ((c : ℝ) + 1) * (A : ℝ) ^ (A * c)
          ≤ (((A : ℝ) + 1) ^ (A * c) / (A : ℝ) ^ (A * c)) *
              (A : ℝ) ^ (A * c) :=
            mul_le_mul_of_nonneg_right h3 hp.le
      _ = ((A : ℝ) + 1) ^ (A * c) := by
            rw [div_mul_cancel₀ _ (pow_ne_zero _ hAne)]
  have h5 : (c : ℝ) * (A : ℝ) ^ (A * c) ≤ ((A : ℝ) + 1) ^ (A * c) := by
    have hp : (0 : ℝ) ≤ (A : ℝ) ^ (A * c) := (pow_pos hA0 _).le
    have hc : (c : ℝ) ≤ (c : ℝ) + 1 := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right hc hp) h4
  have h6 : ((c * A ^ (A * c) : ℕ) : ℝ) ≤ (((A + 1) ^ (A * c) : ℕ) : ℝ) := by
    push_cast
    exact h5
  exact_mod_cast h6

/-- For `w ≥ 1`, the concrete factor is at most `(4 * 10 ^ 33) ^ w`. -/
private lemma PGrowth_factor (w : ℕ) (hw : 1 ≤ w) :
    4 * (10 ^ (8 * w + 8) * 10 ^ (8 * w + 9)) ≤ (4 * 10 ^ 33) ^ w := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have h16 : 10 ^ 16 ≤ 4 * 10 ^ 33 := by norm_num
  have h16k : 10 ^ (16 * k) ≤ (4 * 10 ^ 33) ^ k := by
    have h := pow_le_pow_left' h16 k
    rwa [← pow_mul] at h
  have hprod : 10 ^ (8 * (k + 1) + 8) * 10 ^ (8 * (k + 1) + 9) =
      10 ^ (16 * k + 33) := by
    rw [← pow_add]
    congr 1
    ring
  calc
    4 * (10 ^ (8 * (k + 1) + 8) * 10 ^ (8 * (k + 1) + 9))
        = 4 * 10 ^ (16 * k + 33) := by rw [hprod]
    _ = (4 * 10 ^ 33) * 10 ^ (16 * k) := by
        rw [show 16 * k + 33 = 33 + 16 * k by ring, pow_add]
        ring
    _ ≤ (4 * 10 ^ 33) * (4 * 10 ^ 33) ^ k := Nat.mul_le_mul_left _ h16k
    _ = (4 * 10 ^ 33) ^ (k + 1) := by rw [pow_succ]; ring

/-- If `a < b` and `M > 0`, then `M * a ^ w ≤ b ^ w` eventually. -/
private lemma PGrowth_eventually_mul_pow_le {a b M : ℕ} (hab : a < b) (hM : 0 < M) :
    ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → M * a ^ w ≤ b ^ w := by
  refine ⟨a * M + 1, ?_⟩
  intro w hw
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have hb : a + 1 ≤ b := by omega
  have hbern := PGrowth_pow_add_mul_le a k
  have hbpow : (a + 1) ^ (k + 1) ≤ b ^ (k + 1) := pow_le_pow_left' hb _
  let m := M - 1
  have hM_eq : M = m + 1 := by dsimp [m]; omega
  have hMle : m * a ≤ k + 1 := by
    calc
      m * a ≤ M * a := Nat.mul_le_mul_right a (by dsimp [m]; omega)
      _ = a * M := Nat.mul_comm M a
      _ ≤ a * M + 1 := Nat.le_succ _
      _ ≤ k + 1 := hw
  have hmul : m * a * a ^ k ≤ (k + 1) * a ^ k :=
    Nat.mul_le_mul_right (a ^ k) hMle
  have hsplit : M * a ^ (k + 1) = a ^ (k + 1) + m * a ^ (k + 1) := by
    rw [hM_eq]
    ring
  have hpow : m * a ^ (k + 1) = m * a * a ^ k := by
    rw [pow_succ]
    ring
  calc
    M * a ^ (k + 1) = a ^ (k + 1) + m * a ^ (k + 1) := hsplit
    _ = a ^ (k + 1) + m * a * a ^ k := by rw [hpow]
    _ ≤ a ^ (k + 1) + (k + 1) * a ^ k := Nat.add_le_add_left hmul _
    _ ≤ (a + 1) ^ (k + 1) := hbern
    _ ≤ b ^ (k + 1) := hbpow

/-- `(2 ^ 32) ^ (T * w) = 2 ^ (32 * (T * w))`. -/
private lemma PGrowth_two_pow_mul (T w : ℕ) :
    ((2 : ℕ) ^ 32) ^ (T * w) = (2 : ℕ) ^ (32 * (T * w)) := by
  rw [← pow_mul]

/-- Rewrite `(A + 1) ^ (T * w)` once `A + 1 = 2 ^ 32` is known. -/
private lemma PGrowth_succ_pow (A T w : ℕ) (hA : A + 1 = 2 ^ 32) :
    (A + 1) ^ (T * w) = (2 : ℕ) ^ (32 * (T * w)) := by
  rw [hA, ← pow_mul]

/-- There is a positive `K` with `10 ^ (32 * r + 20) * 2 ^ K < 3 ^ K`. -/
private lemma PGrowth_exists_K (r : ℕ) :
    ∃ K : ℕ, 0 < K ∧ 10 ^ (32 * r + 20) * 2 ^ K < 3 ^ K := by
  let A := 10 ^ (32 * r + 20)
  let K := 2 * A + 1
  refine ⟨K, by omega, ?_⟩
  have hbern : (1 / 2 : ℝ) * (K : ℝ) + 1 ≤ ((1 / 2 : ℝ) + 1) ^ K :=
    Real.mul_add_one_le_add_one_pow (by norm_num) K
  have hAK : (A : ℝ) < ((1 / 2 : ℝ) + 1) ^ K := by
    have hKval : (1 / 2 : ℝ) * (K : ℝ) + 1 = (A : ℝ) + 3 / 2 := by
      simp only [K]
      push_cast
      ring
    rw [hKval] at hbern
    linarith
  have h3 : ((1 / 2 : ℝ) + 1) ^ K * (2 : ℝ) ^ K = (3 : ℝ) ^ K := by
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, ← mul_pow]
    norm_num
  have hmain : (A : ℝ) * (2 : ℝ) ^ K < (3 : ℝ) ^ K := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    calc
      (A : ℝ) * (2 : ℝ) ^ K
          < ((1 / 2 : ℝ) + 1) ^ K * (2 : ℝ) ^ K :=
            mul_lt_mul_of_pos_right hAK h2pos
      _ = (3 : ℝ) ^ K := h3
  have hcast : ((A * 2 ^ K : ℕ) : ℝ) < ((3 ^ K : ℕ) : ℝ) := by
    push_cast
    exact hmain
  have hnat : A * 2 ^ K < 3 ^ K := by exact_mod_cast hcast
  simpa only [A] using hnat

private lemma PGrowth_raise (c A T w : ℕ) (hh : c * A^T ≤ (A+1)^T) :
    c ^ w * A ^ (T*w) ≤ (A+1)^(T*w) := by
  have h := Nat.pow_le_pow_left hh w
  rw [mul_pow] at h
  rw [pow_mul A, pow_mul (A+1)]
  exact h

theorem small_saving :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ w : ℕ, 1 ≤ w →
      ∃ t : ℕ, t*(32*32) + 1000*w ≤ 4*(r*w) ∧
      4*(10^(8*w+8)*10^(8*w+9))*(2^32-1)^t ≤ (2:ℕ)^(32*t) := by
  let A := 2 ^ 32 - 1
  let c := 4 * 10 ^ 33
  let T := A * c
  let r := T * 1024 + 1000
  have hApos : 0 < A := by
    dsimp [A]
    norm_num
  have hbase : c * A ^ T ≤ (A + 1) ^ T := by
    dsimp [T]
    exact PGrowth_base A c hApos
  refine ⟨r, ?_, ?_⟩
  · dsimp [r]
    omega
  · intro w hw
    refine ⟨T * w, ?_, ?_⟩
    · have harith : T * w * (32 * 32) + 1000 * w = (T * 1024 + 1000) * w := by
        ring
      rw [harith]
      dsimp [r]
      simpa [mul_comm] using
        Nat.le_mul_of_pos_left ((T * 1024 + 1000) * w) (by norm_num : 0 < 4)
    · have hfactor : 4 * (10 ^ (8 * w + 8) * 10 ^ (8 * w + 9)) ≤ c ^ w := by
        dsimp [c]
        exact PGrowth_factor w hw
      have hbw := PGrowth_raise c A T w hbase
      calc
        4 * (10 ^ (8 * w + 8) * 10 ^ (8 * w + 9)) * A ^ (T * w)
            ≤ c ^ w * A ^ (T * w) := Nat.mul_le_mul_right _ hfactor
        _ ≤ (A + 1) ^ (T * w) := hbw
        _ = (2 : ℕ) ^ (32 * (T * w)) := by
            exact PGrowth_succ_pow A T w
              (Nat.sub_add_cancel Nat.one_le_two_pow)

theorem large_saving (r : ℕ)
    (hdiv : ∀ K : ℕ, 0 < K → ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N → (Nat.divisors N).card ^ K ≤ C * N) :
    ∃ w0 : ℕ, ∀ w ≥ w0, ∀ N : ℕ, 0 < N → N < 10^(32*(r*w)+20) →
      4 * 1048576 * (Nat.divisors N).card * 2^w ≤ (3:ℕ)^w := by
  obtain ⟨K, hK, hAK⟩ := PGrowth_exists_K r
  obtain ⟨C, hCpos, hCbound⟩ := hdiv K hK
  let A := 10 ^ (32 * r + 20)
  let M := (4 * 1048576) ^ K * C
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (pow_pos (by norm_num) _) hCpos
  obtain ⟨w0, hw0⟩ := PGrowth_eventually_mul_pow_le hAK hMpos
  refine ⟨max w0 1, ?_⟩
  intro w hw N hNpos hNlt
  have hw0le : w0 ≤ w := le_trans (Nat.le_max_left _ _) hw
  have hw1 : 1 ≤ w := le_trans (Nat.le_max_right _ _) hw
  have hdivK := hCbound N hNpos
  have hdK : (Nat.divisors N).card ^ K ≤ C * A ^ w := by
    calc
      (Nat.divisors N).card ^ K ≤ C * N := hdivK
      _ ≤ C * 10 ^ (32 * (r * w) + 20) :=
            Nat.mul_le_mul_left _ (le_of_lt hNlt)
      _ ≤ C * A ^ w := by
            apply Nat.mul_le_mul_left
            dsimp [A]
            rw [← pow_mul]
            apply pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 10)
            rw [add_mul]
            have hrew : 32 * (r * w) = 32 * r * w := by ring
            rw [hrew]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 20 hw1) _
  have hpowL : (4 * 1048576 * (Nat.divisors N).card * 2 ^ w) ^ K ≤
      M * (A * 2 ^ K) ^ w := by
    have hEq : (4 * 1048576 * (Nat.divisors N).card * 2 ^ w) ^ K =
        (4 * 1048576) ^ K * (Nat.divisors N).card ^ K * 2 ^ (w * K) := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have h2pow : 2 ^ (w * K) = (2 ^ K) ^ w := by
      rw [Nat.mul_comm w K]
      exact pow_mul (2 : ℕ) K w
    have hEq2 : (4 * 1048576) ^ K * (C * A ^ w) * 2 ^ (w * K) =
        M * (A * 2 ^ K) ^ w := by
      dsimp [M]
      rw [mul_pow, h2pow]
      ring
    calc
      (4 * 1048576 * (Nat.divisors N).card * 2 ^ w) ^ K
          = (4 * 1048576) ^ K * (Nat.divisors N).card ^ K * 2 ^ (w * K) := hEq
      _ ≤ (4 * 1048576) ^ K * (C * A ^ w) * 2 ^ (w * K) :=
            Nat.mul_le_mul_right (2 ^ (w * K))
              (Nat.mul_le_mul_left ((4 * 1048576) ^ K) hdK)
      _ = M * (A * 2 ^ K) ^ w := hEq2
  have htargetK : (4 * 1048576 * (Nat.divisors N).card * 2 ^ w) ^ K ≤
      (3 ^ w) ^ K := by
    have h1 : (4 * 1048576 * (Nat.divisors N).card * 2 ^ w) ^ K
        ≤ M * (A * 2 ^ K) ^ w := hpowL
    have h2 : M * (A * 2 ^ K) ^ w ≤ (3 ^ K) ^ w := hw0 w hw0le
    have h3 : (3 ^ K) ^ w = (3 ^ w) ^ K := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h3] at h2
    exact le_trans h1 h2
  exact (Nat.pow_le_pow_iff_left (ne_of_gt hK)).mp htargetK

end Pal355148

/-! ## The original decomposition finset and unboundedness -/

namespace Pal355148
open OMA.S_oeis_a355148

theorem decomp_member {d N x y : ℕ} (hd : 0 < d) :
    (x,y) ∈ decomps d N ↔ x ≤ y ∧ IsPal10 d x ∧ IsPal10 d y ∧ x*y = N := by
  simp only [decomps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨hx,hx'⟩ := pal10_bounds h.2.1 hd
  obtain ⟨hy,hy'⟩ := pal10_bounds h.2.2.1 hd
  exact ⟨⟨hx,by omega⟩,⟨hy,by omega⟩⟩

theorem Clean.term {n w : ℕ} {z : Inputs n} (hz : Clean w z) (hn : 1 ≤ n) :
    IsConcat (width n) (target n (inp z)) ∧
      (decomps (width n) (target n (inp z))).card = 2 := by
  have hs := inputs_ok z
  have hd := width_pos n
  obtain ⟨hq,hpq,hqb⟩ := q_order hn hs
  constructor
  · obtain ⟨hl,hu⟩ := target_bounds hs
    refine ⟨hd,pal10_has_digits (by omega) hl hu,?_,?_⟩
    · rw [(target_div_mod hs).1]
      exact pal_h hs
    · rw [(target_div_mod hs).2]
      exact pal_l hs
  · have hde : decomps (width n) (target n (inp z)) =
        {(qNum n (inp z), bNum n), (pNum n, 3*qNum n (inp z))} := by
      ext ⟨x,y⟩
      rw [decomp_member hd,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hle,hx,hy,he⟩
        rcases hz.all_pairs hn ⟨hs,hx,hy,he⟩ hle with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact .inl (Prod.ext h₁ h₂)
        · exact .inr (Prod.ext h₁ h₂)
      · rintro (he|he)
        · cases he
          exact ⟨hqb.le,pal_q hs,pal_b n,mul_comm _ _⟩
        · cases he
          exact ⟨hpq.le,pal_p n,pal_q3 hs,(canonical hs).mul⟩
    rw [hde]
    exact Finset.card_pair (fun he => hq.ne (congrArg Prod.fst he))

end Pal355148

namespace Pal355148
open OMA.S_oeis_a355148

/-- The two exceptional families together cover at most half the choices. Taking the
scale arbitrarily large yields terms with unbounded numbers of digits. -/
theorem solve : Set.Infinite {N : ℕ | ∃ d : ℕ, IsConcat d N ∧ (decomps d N).card = 2} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨r,hr,hsmall⟩ := small_saving
  obtain ⟨w₀,hlarge⟩ := large_saving r divcard_bound
  let w := a + w₀ + 1
  let n := r * w
  have hw : 1 ≤ w := by unfold w; omega
  have hwn : w ≤ n := Nat.le_mul_of_pos_left _ hr
  have hn : 1 ≤ n := hw.trans hwn
  obtain ⟨t,hlen,hsave⟩ := hsmall w hw
  have hd := hlarge w (by unfold w; omega) (bNum n) (b_bounds n).1 (b_bounds n).2.2
  obtain ⟨z,hz⟩ := clean_exists hw hwn hlen hsave hd
  refine ⟨target n (inp z), ⟨width n, hz.term hn⟩,?_⟩
  calc
    a < 2^a := Nat.lt_two_pow_self
    _ ≤ 10^a := Nat.pow_le_pow_left (by decide) _
    _ ≤ 10^(2*width n - 1) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold width
      unfold w at hwn
      omega
    _ ≤ target n (inp z) := (target_bounds (inputs_ok z)).1

end Pal355148

theorem OMA.solution : type_of% @OMA.S_oeis_a355148.main := by
  exact Pal355148.solve
