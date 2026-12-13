import OMAReductions.R_oeis_a081169_R1_H4_R1
import Mathlib

-- Reduction oeis-a081169.R1.H4.R1.H2.R1
-- Credit: @Qwert-ly

/-!
Two obstructions for the ordinary, unaccelerated 3x - 1 map.

Direct witnesses handle the four starting classes below 20000. A trajectory
that never goes below its start either repeats or has distinct values.
In the first case the distinct odd cycle entries are at least two apart.
Multiplying the local fifth-power inequalities over them gives a telescoping
bound on the powers of 2 and 3. In particular a cycle entirely above the
cutoff has at least 359 distinct odd entries.

For the second case the weight of a prefix is 2 per halving and 1/3 per
odd step, multiplied together. The weighted current value never increases.
For distinct iterates above the starting value, the sum of squared weights
is bounded by an explicit telescoping sum. Thus a single large partial sum
suffices, with no prescribed length or pointwise bound on its last term.
-/

namespace OMA.R_oeis_a081169_R1_H4_R1_H2_R1

open OMA.S_oeis_a081169

/-- Exclude finite invariant sets with a large odd part and the indicated
narrow power ratio. Both counts refer to distinct elements of C. -/
def H1 : Prop :=
  ∀ C : Finset ℕ, (∀ x ∈ C, 20000 ≤ x) →
    let o := (C.filter fun x => x % 2 ≠ 0).card
    let e := (C.filter fun x => x % 2 = 0).card
    359 ≤ o → 2 ^ e < 3 ^ o →
    20000 * (3 ^ o) ^ 5 ≤ (20000 + 2 * o) * (2 ^ e) ^ 5 →
    C.image tmap ≠ C

/-- A finite parity-prefix test on the nonrepeating branch. -/
def H2 : Prop :=
  ∀ y : ℕ, 20000 ≤ y →
    (y % 256 = 193 ∨ y % 256 = 209 ∨ y % 256 = 225 ∨ y % 256 = 229) →
    y % 8192 ∉ ([209, 225, 449, 737, 977, 1233, 1473, 1505, 1509, 1745, 1761, 2241, 2257, 2273, 2497, 2753, 2785, 3009, 3265, 3281, 3521, 3809, 4033, 4289, 4305, 4545, 4833, 5057, 5073, 5329, 5569, 5585, 5601, 5605, 5841, 5857, 5861, 6097, 6113, 6117, 6337, 6353, 6369, 6593, 6625, 6629, 6865, 6881, 7105, 7121, 7377, 7393, 7617, 7649, 7653, 7889, 7905] : List ℕ) →
    let x := fun i : ℕ => (tmap^[i]) y
    Function.Injective x →
    ∃ N : ℕ, (y : ℚ)^2 / ((y : ℚ) - 1) <
      ∑ n ∈ Finset.range N, (∏ i ∈ Finset.range n,
        if x i % 2 = 0 then (2 : ℚ) else 1 / 3)^2

-- Seven bits per quotient give a witness step count, verified by the kernel.
set_option maxHeartbeats 2000000 in
lemma small193 (q : ℕ) (hq : q < 79) :
    ∃ k : ℕ, (tmap^[k]) (256*q+193) < 256*q+193 := by
  have check : (List.range 79).all (fun t =>
      decide ((tmap^[((10164243390876606180731342519259690178929442600620257214263776152959885084946189550650028526862381442675856250717670275881607482954378682464605760774774738418038900760 : ℕ) >>> (7*t)) &&& 127]) (256*t+193) < 256*t+193)) = true := by
    decide +kernel
  exact ⟨_, of_decide_eq_true (List.all_eq_true.mp check q (List.mem_range.mpr hq))⟩

set_option maxHeartbeats 2000000 in
lemma small209 (q : ℕ) (hq : q < 79) :
    ∃ k : ℕ, (tmap^[k]) (256*q+209) < 256*q+209 := by
  have check : (List.range 79).all (fun t =>
      decide ((tmap^[((6050367100363710900616422579378098564929720223880521963950168317743194706105540943362700263774840882279521997722105577043273282941805949877740979527062134620274445968 : ℕ) >>> (7*t)) &&& 127]) (256*t+209) < 256*t+209)) = true := by
    decide +kernel
  exact ⟨_, of_decide_eq_true (List.all_eq_true.mp check q (List.mem_range.mpr hq))⟩

set_option maxHeartbeats 2000000 in
lemma small225 (q : ℕ) (hq : q < 79) :
    ∃ k : ℕ, (tmap^[k]) (256*q+225) < 256*q+225 := by
  have check : (List.range 79).all (fun t =>
      decide ((tmap^[((3732640600167056307177582933968682087597767641457528213762819672487314552660888199857455490450969054058528028248814462207219267246732621211272791910750555457253025173 : ℕ) >>> (7*t)) &&& 127]) (256*t+225) < 256*t+225)) = true := by
    decide +kernel
  exact ⟨_, of_decide_eq_true (List.all_eq_true.mp check q (List.mem_range.mpr hq))⟩

set_option maxHeartbeats 2000000 in
lemma small229 (q : ℕ) (hq : q < 79) :
    ∃ k : ℕ, (tmap^[k]) (256*q+229) < 256*q+229 := by
  have check : (List.range 79).all (fun t =>
      decide ((tmap^[((5571825246355747582798906745487711027357434149312926905772231593509095912668660479908590434666206649002249621686224609793614016349646312093764723948411407186658890049 : ℕ) >>> (7*t)) &&& 127]) (256*t+229) < 256*t+229)) = true := by
    decide +kernel
  exact ⟨_, of_decide_eq_true (List.all_eq_true.mp check q (List.mem_range.mpr hq))⟩

lemma small_start (y : ℕ) (hy : y < 20000)
    (h : y % 256 = 193 ∨ y % 256 = 209 ∨ y % 256 = 225 ∨ y % 256 = 229) :
    ∃ k : ℕ, (tmap^[k]) y < y := by
  let q := y / 256
  have hq : q < 79 := by unfold q; omega
  rcases h with h | h | h | h
  · rw [show y = 256*q+193 by unfold q; omega]
    exact small193 q hq
  · rw [show y = 256*q+209 by unfold q; omega]
    exact small209 q hq
  · rw [show y = 256*q+225 by unfold q; omega]
    exact small225 q hq
  · rw [show y = 256*q+229 by unfold q; omega]
    exact small229 q hq

lemma local_bound (x : ℕ) (hx : 193 ≤ x) : x * (3*x)^5 ≤ (x+2) * (3*x-1)^5 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [show 3*(193+t)-1 = 578+3*t by omega]
  ring_nf
  omega

lemma telescope (S : Finset ℕ) (m : ℕ) (hm : 193 ≤ m)
    (hs : ∀ x ∈ S, m ≤ x ∧ x % 2 ≠ 0) :
    m * (∏ x ∈ S, 3*x)^5 ≤ (m+2*S.card) * (∏ x ∈ S, (3*x-1))^5 := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => simp
  | insert a s hlt ih =>
    obtain ⟨ha, hoa⟩ := hs a (Finset.mem_insert_self a s)
    have h1 : m * (3*a)^5 ≤ (m+2) * (3*a-1)^5 := by
      have h := local_bound a (by omega)
      have h' : (3*a-1)^5 ≤ (3*a)^5 := Nat.pow_le_pow_left (by omega) _
      have hg := Nat.mul_le_mul_left (a-m) h'
      rw [Nat.sub_mul, Nat.sub_mul] at hg
      have hh := Nat.mul_le_mul_right ((3*a-1)^5) ha
      have hh' := Nat.mul_le_mul_right ((3*a)^5) ha
      rw [add_mul] at h ⊢
      omega
    have h2 := ih (m+2) (by omega) (by
      intro b hb
      obtain ⟨_, hob⟩ := hs b (Finset.mem_insert_of_mem hb)
      have := hlt b hb
      exact ⟨by omega, hob⟩)
    have hn : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.prod_insert hn, Finset.prod_insert hn, Finset.card_insert_of_notMem hn,
      mul_pow, mul_pow, show m+2*(s.card+1) = m+2+2*s.card by omega]
    calc
      _ = (m * (3*a)^5) * (∏ x ∈ s, 3*x)^5 := by ring
      _ ≤ ((m+2) * (3*a-1)^5) * (∏ x ∈ s, 3*x)^5 := Nat.mul_le_mul_right _ h1
      _ = (3*a-1)^5 * ((m+2) * (∏ x ∈ s, 3*x)^5) := by ring
      _ ≤ (3*a-1)^5 * ((m+2+2*s.card) * (∏ x ∈ s, (3*x-1))^5) :=
        Nat.mul_le_mul_left _ h2
      _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma odd_count (o e : ℕ) (h : 2 ^ e < 3 ^ o)
    (h' : 20000 * (3 ^ o) ^ 5 ≤ (20000 + 2 * o) * (2 ^ e) ^ 5) : 359 ≤ o := by
  by_contra hsmall
  have chk : (List.range 359).all (fun i =>
      decide (i = 0 ∨ (20000 + 2*i) * (2 ^ (3^i-1 : ℕ).log2)^5 < 20000 * (3^i)^5)) = true := by
    decide +kernel
  have hp : 0 < 2 ^ e := by positivity
  have ho : o ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at h
    omega
  have ht := (of_decide_eq_true (List.all_eq_true.mp chk o (List.mem_range.mpr (by omega)))).resolve_left ho
  have he : e ≤ (3^o-1 : ℕ).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  apply (not_lt_of_ge h')
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) he) 5)) ht

lemma invariant_bound (C : Finset ℕ) (hne : C.Nonempty) (hi : C.image tmap = C)
    (hl : ∀ x ∈ C, 20000 ≤ x) (h1 : H1) : False := by
  let E := C.filter fun x => x % 2 = 0
  let O := C.filter fun x => x % 2 ≠ 0
  have he : ∀ x ∈ E, tmap x * 2 = x := by
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    rw [tmap, if_pos hh]
    omega
  have ho : ∀ x ∈ O, 20000 ≤ x ∧ x % 2 ≠ 0 := by
    intro x hx
    obtain ⟨hc, hh⟩ := Finset.mem_filter.mp hx
    exact ⟨hl x hc, hh⟩
  have hneO : O.Nonempty := by
    let a := C.min' hne
    have ha : a ∈ C := C.min'_mem hne
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
    intro hz
    have hta : tmap a ∈ C := by
      have hm := Finset.mem_image_of_mem tmap ha
      rwa [hi] at hm
    have hh : a ≤ tmap a := C.min'_le _ hta
    have := he a (Finset.mem_filter.mpr ⟨ha, hz⟩)
    have := hl a ha
    omega
  have hpE : 0 < ∏ x ∈ E, tmap x := by
    apply Finset.prod_pos
    intro x hx
    have := he x hx
    have := hl x (Finset.mem_filter.mp hx).1
    omega
  have hpO : 0 < ∏ x ∈ O, x := by
    apply Finset.prod_pos
    intro x hx
    have := ho x hx
    omega
  have hprod : (∏ x ∈ O, (3*x-1)) = 2^E.card * ∏ x ∈ O, x := by
    have hinj : Set.InjOn tmap C := Finset.card_image_iff.mp (congrArg Finset.card hi)
    have hperm : (∏ x ∈ C, tmap x) = ∏ x ∈ C, x := by
      calc
        _ = ∏ x ∈ C.image tmap, x := (Finset.prod_image hinj).symm
        _ = _ := by rw [hi]
    have hs : (∏ x ∈ E, tmap x) * (∏ x ∈ O, tmap x) =
        (∏ x ∈ E, x) * (∏ x ∈ O, x) :=
      (Finset.prod_filter_mul_prod_filter_not C (fun x => x % 2 = 0) tmap).trans
        (hperm.trans (Finset.prod_filter_mul_prod_filter_not C (fun x => x % 2 = 0)
          (fun x => x)).symm)
    have hE : (∏ x ∈ E, x) = (∏ x ∈ E, tmap x) * 2^E.card := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x hx => (he x hx).symm
    have hO : (∏ x ∈ O, tmap x) = ∏ x ∈ O, (3*x-1) := by
      exact Finset.prod_congr rfl fun x hx => if_neg (ho x hx).2
    rw [hE, hO, mul_assoc] at hs
    exact Nat.eq_of_mul_eq_mul_left hpE hs
  have h3 : (∏ x ∈ O, 3*x) = 3^O.card * ∏ x ∈ O, x := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hstrict : 2^E.card < 3^O.card := by
    have hh : (∏ x ∈ O, (3*x-1)) < ∏ x ∈ O, 3*x :=
      Finset.prod_lt_prod_of_nonempty (fun x hx => by have := ho x hx; omega)
        (fun x hx => by have := ho x hx; omega) hneO
    rw [hprod, h3] at hh
    exact (Nat.mul_lt_mul_right hpO).mp hh
  have hbound := telescope O 20000 (by decide) ho
  rw [h3, hprod, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at hbound
  have hr := Nat.le_of_mul_le_mul_right hbound (pow_pos hpO 5)
  exact h1 C hl (odd_count _ _ hstrict hr) hstrict hr hi


lemma orbit_cycle (x : ℕ → ℕ) (hx : ∀ i, x (i+1) = tmap (x i))
    (h : ¬ Function.Injective x) :
    ∃ C : Finset ℕ, C.Nonempty ∧ C.image tmap = C ∧ ∀ z ∈ C, ∃ i, z = x i := by
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp h
  obtain ⟨i, j, hij, he⟩ : ∃ i j : ℕ, i < j ∧ x i = x j := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, hab⟩
    · exact ⟨b, a, hgt, hab.symm⟩
  refine ⟨(Finset.Ico i j).image x,
    ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hij⟩, rfl⟩⟩, ?_, ?_⟩
  · symm
    refine Finset.eq_of_subset_of_card_le ?_ Finset.card_image_le
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hik, hkj⟩ := Finset.mem_Ico.mp hk
    by_cases hki : k = i
    · subst k
      refine Finset.mem_image.mpr ⟨x (j-1), Finset.mem_image.mpr
        ⟨j-1, Finset.mem_Ico.mpr (by omega), rfl⟩, ?_⟩
      rw [← hx, show j - 1 + 1 = j by omega, he]
    · refine Finset.mem_image.mpr ⟨x (k-1), Finset.mem_image.mpr
        ⟨k-1, Finset.mem_Ico.mpr (by omega), rfl⟩, ?_⟩
      rw [← hx, show k - 1 + 1 = k by omega]
  · intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨k, rfl⟩

lemma invsum (S : Finset ℕ) (y : ℕ) (hy : 2 ≤ y) (hs : ∀ a ∈ S, y ≤ a) :
    ∑ a ∈ S, (1 / (a : ℚ)) ^ 2 ≤ 1 / ((y : ℚ) - 1) := by
  induction S using Finset.induction_on_min generalizing y with
  | empty =>
    rw [Finset.sum_empty]
    have hy' : (2 : ℚ) ≤ y := by exact_mod_cast hy
    exact div_nonneg (by norm_num) (by linarith)
  | insert a s hlt ih =>
    have hya := hs a (Finset.mem_insert_self a s)
    have hy' : (2 : ℚ) ≤ y := by exact_mod_cast hy
    have hya' : (y : ℚ) ≤ a := by exact_mod_cast hya
    have ha : 0 < (a : ℚ) := by linarith
    have ha' : 0 < (a : ℚ) - 1 := by linarith
    have htail := ih (a + 1) (by omega) (fun b hb => Nat.succ_le_of_lt (hlt b hb))
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htail
    rw [Finset.sum_insert (fun h => lt_irrefl a (hlt a h))]
    refine (add_le_add_right htail _).trans ?_
    apply le_trans _ (one_div_le_one_div_of_le (by linarith : 0 < (y : ℚ) - 1)
      (show (y : ℚ) - 1 ≤ (a : ℚ) - 1 by linarith))
    field_simp
    nlinarith

lemma prefix_bound (x : ℕ → ℕ) (hx : ∀ i, x (i+1) = tmap (x i))
    (y : ℕ) (h0 : x 0 = y) (hy : 2 ≤ y) (hb : ∀ i, y ≤ x i)
    (hinj : Function.Injective x) (N : ℕ) :
    (∑ n ∈ Finset.range N, (∏ i ∈ Finset.range n,
      if x i % 2 = 0 then (2 : ℚ) else 1 / 3)^2) ≤ (y : ℚ)^2 / ((y : ℚ) - 1) := by
  let w := fun i => if x i % 2 = 0 then (2 : ℚ) else 1 / 3
  let P := fun n => ∏ i ∈ Finset.range n, w i
  have hpos (n : ℕ) : 0 ≤ P n := by
    apply Finset.prod_nonneg
    intro i _
    unfold w
    split <;> norm_num
  have hstep (i : ℕ) : w i * x (i+1) ≤ (x i : ℚ) := by
    rw [hx, tmap]
    unfold w
    by_cases h : x i % 2 = 0
    · rw [if_pos h, if_pos h]
      exact_mod_cast (show 2 * (x i / 2) ≤ x i by omega)
    · rw [if_neg h, if_neg h]
      have ht : ((3*x i-1 : ℕ) : ℚ) ≤ 3 * (x i : ℚ) := by
        exact_mod_cast (Nat.sub_le (3*x i) 1)
      linarith
  have hprod (n : ℕ) : P n * x n ≤ (y : ℚ) := by
    induction n with
    | zero => simp [P, h0]
    | succ n ih =>
      rw [show P (n+1) = P n * w n from Finset.prod_range_succ w n, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hstep n) (hpos n)).trans ih
  have hsum := invsum ((Finset.range N).image x) y hy (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hb i)
  rw [Finset.sum_image hinj.injOn] at hsum
  calc
    _ ≤ ∑ n ∈ Finset.range N, (y : ℚ)^2 * (1 / (x n : ℚ))^2 := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← mul_pow, ← mul_div_assoc, mul_one]
      have hn : (0 : ℚ) < x n := by exact_mod_cast (show 0 < x n by have := hb n; omega)
      exact pow_le_pow_left₀ (hpos n) ((le_div_iff₀ hn).mpr (hprod n)) 2
    _ = (y : ℚ)^2 * ∑ n ∈ Finset.range N, (1 / (x n : ℚ))^2 := by rw [Finset.mul_sum]
    _ ≤ (y : ℚ)^2 * (1 / ((y : ℚ) - 1)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_oeis_a081169_R1_H4_R1.H2 := by
  intro h1 h2 y _ _ hclass hres
  by_cases hsmall : y < 20000
  · exact small_start y hsmall hclass
  have hy : 20000 ≤ y := Nat.le_of_not_gt hsmall
  let x := fun i : ℕ => (tmap^[i]) y
  have hx (i : ℕ) : x (i+1) = tmap (x i) := Function.iterate_succ_apply' tmap i y
  by_contra hn
  have hb : ∀ i, y ≤ x i := fun i => Nat.le_of_not_gt (fun h => hn ⟨i, h⟩)
  by_cases hi : Function.Injective x
  · obtain ⟨N, hN⟩ := h2 y hy hclass hres hi
    exact not_lt_of_ge (prefix_bound x hx y rfl (by omega) hb hi N) hN
  · obtain ⟨C, hne, hC, hsub⟩ := orbit_cycle x hx hi
    apply invariant_bound C hne hC _ h1
    intro z hz
    obtain ⟨i, rfl⟩ := hsub z hz
    exact hy.trans (hb i)

end OMA.R_oeis_a081169_R1_H4_R1_H2_R1
