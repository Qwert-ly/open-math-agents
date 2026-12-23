import OMAStatements.S_oeis_a399995
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find

-- Source: https://oeis.org/A399995, Joshua B. Weinstein. Statement by @max-otc.
-- Credit: @Qwert-ly
-- Prefix validation and pair updates from @aleksandralekseev78140-star (PR #122828).
-- Ordered convolution from @Qwert-ly (PR #336257).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399995.R2.lean (via LTS Wiki)

namespace OMA.R_oeis_a399995_R3
open OMA.S_oeis_a399995 Finset

/-!
# A399995 via support size and prefix maxima

Write D(n) for the number of distinct values in the first n terms and
M(n) for their maximum. At a first crossing of x, suppose the preceding
n terms have at most seven unordered representations of x. Reflection
i ↦ x-i, with the middle term treated separately, gives 2D(n) ≤ x+16.

Split each [60·2^j,120·2^j) into four equal intervals [u,v). It suffices
that 2D(u) ≥ u+8 and M(v) ≤ u-9. Indeed, if u ≤ n < v then the crossing
term is included in the first v terms, so x+17 ≤ 2D(n). This forces at
least eight old pairs. At a visit to x, the two initial zeros supply
two more pairs. The small values and initial segment are checked below.
-/

/-- A lower bound on the size of the support at each left endpoint. -/
def H1 : Prop :=
  ∀ j i : ℕ, 4 ≤ i → i < 8 →
    let u := i * (15 * 2^j)
    u + 8 ≤ 2 * (lists (u-1)).toFinset.card

/-- An upper bound on the maximum through each right endpoint. -/
def H2 : Prop :=
  ∀ j i : ℕ, 4 ≤ i → i < 8 →
    let d := 15 * 2^j
    ∀ y ∈ lists ((i+1)*d-1), y + 9 ≤ i*d

theorem interval (n : ℕ) (h : 60 ≤ n) :
    ∃ j i : ℕ, 4 ≤ i ∧ i < 8 ∧ i * (15 * 2^j) ≤ n ∧ n < (i+1) * (15 * 2^j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < 120
    · by_cases a : n < 75
      · exact ⟨0,4,by norm_num; omega⟩
      by_cases b : n < 90
      · exact ⟨0,5,by norm_num; omega⟩
      by_cases c : n < 105
      · exact ⟨0,6,by norm_num; omega⟩
      exact ⟨0,7,by norm_num; omega⟩
    obtain ⟨j,i,lo,hi,l,r⟩ := ih (n/2) (by omega) (by omega)
    have dbl (a : ℕ) : a * (15 * 2^(j+1)) = 2 * (a * (15 * 2^j)) := by
      rw [pow_succ]; ring
    exact ⟨j+1,i,lo,hi,by rw [dbl]; omega,by rw [dbl]; omega⟩

/-- Inserting a value contributes a row, a column, and a possible diagonal
entry. Thus the ordered convolution counts the unordered pairs twice and
the diagonal once. -/
theorem ordered_count (ways : List ℕ → ℕ → ℕ)
    (empty : ∀ t, ways [] t = 0)
    (snoc : ∀ l x t, ways (l ++ [x]) t =
      ways l t + l.countP (fun i => decide (i+x=t))) (l : List ℕ) (t : ℕ) :
    (∑ i ∈ range (t+1), l.count i * l.count (t-i)) =
      2 * ways l t + if t%2 = 0 then l.count (t/2) else 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [empty]
  | append_singleton l x ih =>
    let e := fun i : ℕ => if x = i then 1 else (0 : ℕ)
    have add (i : ℕ) : (l ++ [x]).count i = l.count i + e i := by
      simp only [List.count_append, List.count_singleton, beq_iff_eq, e]
    have row : (∑ i ∈ range (t+1), e i * l.count (t-i)) =
        l.countP (fun i => decide (i+x=t)) := by
      simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, Nat.lt_succ_iff]
      by_cases hx : x ≤ t
      · rw [if_pos hx, List.count_eq_countP]
        apply List.countP_congr
        intro i _
        simp only [beq_iff_eq,decide_eq_true_eq]
        omega
      · rw [if_neg hx]
        simp [show (fun i : ℕ => decide (i+x=t)) = (fun _ => false) by
          funext i; simp [show i+x ≠ t by omega]]
    have col : (∑ i ∈ range (t+1), e (t-i) * l.count i) =
        l.countP (fun i => decide (i+x=t)) := by
      rw [← row, ← sum_range_reflect (fun i => e i * l.count (t-i)) (t+1)]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega)]
    have diag : (∑ i ∈ range (t+1), e i * e (t-i)) =
        if t%2 = 0 then e (t/2) else 0 := by
      simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
      split_ifs <;> omega
    have expand (i : ℕ) :
        (l ++ [x]).count i * (l ++ [x]).count (t-i) =
        l.count i * l.count (t-i) + e i * l.count (t-i) +
        e (t-i) * l.count i + e i * e (t-i) := by
      rw [add,add]; ring
    simp only [expand, sum_add_distrib]
    rw [ih, row, col, diag, snoc, add]
    split <;> omega

/-- Sum a pointwise reflection inequality. The extra unit on the right
pays for a possible unpaired position at x/2. -/
theorem reflect (k x c r : ℕ) (f : ℕ → ℕ)
    (conv : (∑ i ∈ range (x+1), (lists k).count i * (lists k).count (x-i)) =
      2*r + if x%2 = 0 then (lists k).count (x/2) else 0)
    (off : ∀ a b, f a + f b ≤ 2*c + 2*(a*b))
    (mid : ∀ a, 2*f a + 2*a ≤ 2*c + 2*(a*a) + 2) :
    (∑ i ∈ range (x+1), f ((lists k).count i)) ≤ c*(x+1) + 2*r + 1 := by
  let h (i : ℕ) := (lists k).count i
  let diag := if x%2 = 0 then h (x/2) else 0
  have one (i : ℕ) :
      f (h i) + f (h (x-i)) + (if x/2=i then 2*diag else 0) ≤
      2*c + 2*(h i*h (x-i)) + (if x/2=i then 2 else 0) := by
    have a := off (h i) (h (x-i))
    by_cases e : x/2=i
    · rw [if_pos e,if_pos e]
      unfold diag
      split
      · rw [e,show x-i=i by omega]
        have := mid (h i)
        omega
      · omega
    · rw [if_neg e,if_neg e]; exact Nat.add_le_add_right a 0
  have s := sum_le_sum (s:=range (x+1)) fun i _ => one i
  simp only [sum_add_distrib, sum_ite_eq, mem_range, if_pos (show x/2 < x+1 by omega),
    sum_const,card_range,smul_eq_mul,← mul_sum] at s
  have rev : (∑ i ∈ range (x+1), f (h (x-i))) = ∑ i ∈ range (x+1), f (h i) :=
    sum_range_reflect (fun i => f (h i)) (x+1)
  have eq : (∑ i ∈ range (x+1), h i * h (x-i)) = 2*r + diag :=
    conv
  rw [rev,eq] at s
  change (∑ i ∈ range (x+1), f (h i)) ≤ _
  nlinarith only [s]

/-- Every value in the prefix occurs at some time no later than its end. -/
theorem support {k y : ℕ} (hy : y ∈ lists k) :
    ∃ i ≤ k, (lists i).getLast?.getD 0 = y := by
  induction k with
  | zero =>
    have : y = 0 := by simpa [lists] using hy
    exact ⟨0,le_rfl,this.symm⟩
  | succ k ih =>
    rw [lists, List.mem_append, List.mem_singleton] at hy
    rcases hy with h|e
    · obtain ⟨i,le,rfl⟩ := ih h
      exact ⟨i,by omega,rfl⟩
    · exact ⟨k+1,le_rfl,by simp [lists,e]⟩

theorem support_size {k x : ℕ} (before : ∀ i ≤ k, (lists i).getLast?.getD 0 < x) :
    (∑ i ∈ range (x+1), (if (lists k).count i = 0 then 0 else 2)) = 2*(lists k).toFinset.card := by
  have h : (range (x+1)).filter (fun i => (lists k).count i ≠ 0) = (lists k).toFinset := by
    ext i
    rw [mem_filter,mem_range,List.mem_toFinset,← Nat.pos_iff_ne_zero,List.count_pos_iff]
    constructor
    · exact And.right
    · intro hi
      obtain ⟨j,hj,rfl⟩ := support hi
      exact ⟨by have := before j hj; omega,hi⟩
  have e (i : ℕ) : (if (lists k).count i = 0 then 0 else 2) =
      (if (lists k).count i ≠ 0 then 2 else 0) := by simp
  simp only [e,← Finset.sum_filter,h,sum_const,smul_eq_mul,Nat.mul_comm]

/-- A level with at most seven old pairs forces a small support. -/
theorem sparse {k x r : ℕ} (before : ∀ i ≤ k, (lists i).getLast?.getD 0 < x)
    (few : r ≤ 7)
    (conv : (∑ i ∈ range (x+1), (lists k).count i * (lists k).count (x-i)) =
      2*r + if x%2 = 0 then (lists k).count (x/2) else 0) :
    2*(lists k).toFinset.card ≤ x + 16 := by
  have s := reflect k x 1 r (fun a => if a=0 then 0 else 2) conv
    (by
      intro a b
      by_cases ha : a=0
      · rw [if_pos ha]; split <;> omega
      by_cases hb : b=0
      · rw [if_pos hb]; split <;> omega
      rw [if_neg ha,if_neg hb]
      have := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      omega)
    (by intro a; split <;> nlinarith)
  rw [support_size before] at s
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399995.main := by
  intro lower upper
  let pairs (l : List ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
    (range l.length ×ˢ range l.length).filter fun p =>
      p.1 < p.2 ∧ l.getD p.1 0 + l.getD p.2 0 = t

  let ways (l : List ℕ) (t : ℕ) := (pairs l t).card

  let col (l : List ℕ) (x t : ℕ) : Finset ℕ :=
    (range l.length).filter fun i => l.getD i 0 + x = t

  have old_get {l : List ℕ} (r : List ℕ) {i : ℕ} (hi : i < l.length) :
      (l ++ r).getD i 0 = l.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have last_get (l : List ℕ) (x : ℕ) :
      (l ++ [x]).getD l.length 0 = x := by
    simp [List.getD_eq_getElem?_getD]

  have mem_pairs {l : List ℕ} {t i j : ℕ} :
      (i,j) ∈ pairs l t ↔ i < j ∧ j < l.length ∧ l.getD i 0 + l.getD j 0 = t := by
    simp only [pairs, mem_filter, mem_product, mem_range]
    omega

  /- Appending a term preserves old pairs and adds precisely one column. -/
  have ways_snoc (l : List ℕ) (x t : ℕ) :
      ways (l ++ [x]) t = ways l t + (col l x t).card := by
    let C := col l x t ×ˢ ({l.length} : Finset ℕ)
    have hc (i j : ℕ) : (i,j) ∈ C ↔ (i < l.length ∧ l.getD i 0 + x = t) ∧ j = l.length := by
      simp [C, col, eq_comm]
    have he : pairs (l ++ [x]) t = pairs l t ∪ C := by
      ext ⟨i,j⟩
      simp only [mem_union, mem_pairs, hc, List.length_append, List.length_singleton]
      constructor
      · rintro ⟨hij,hj,hs⟩
        by_cases h : j < l.length
        · exact Or.inl ⟨hij,h,by simpa only [old_get _ (hij.trans h),old_get _ h] using hs⟩
        · have h' : j = l.length := by omega
          subst j
          exact Or.inr ⟨⟨hij,by simpa only [old_get _ hij,last_get] using hs⟩,rfl⟩
      · rintro (⟨hij,hj,hs⟩ | ⟨⟨hi,hs⟩,rfl⟩)
        · exact ⟨hij,by omega,by simpa only [old_get _ (hij.trans hj),old_get _ hj] using hs⟩
        · exact ⟨hi,by omega,by simpa only [old_get _ hi,last_get] using hs⟩
    have hd : Disjoint (pairs l t) C := by
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hp hq
      have := (mem_pairs.mp hp).2.1
      have := ((hc i j).mp hq).2
      omega
    simp only [ways, he, Finset.card_union_of_disjoint hd, C, Finset.card_product,
      Finset.card_singleton, Nat.mul_one]

  let v (i : ℕ) : ℕ := (lists i).getLast?.getD 0

  have len (i : ℕ) : (lists i).length = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [lists, ih]

  have next_v (i : ℕ) : v (i+1) = next (lists i) := by
    simp [v,lists]

  have succ_ways (i : ℕ) : v (i+1) = ways (lists i) (v i) := next_v i

  have a_eq (i : ℕ) : a (i+1) = v i := by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [a, Nat.add_sub_cancel, next_v, lists]
      rw [← len i, last_get]

  have hist_snoc (i : ℕ) : lists (i+1) = lists i ++ [v (i+1)] := by
    rw [next_v]; rfl

  have ways_mono (t : ℕ) : Monotone fun i => ways (lists i) t := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hist_snoc, ways_snoc]
    omega

  have zero_head (i : ℕ) : (lists (i+1)).getD 0 0 = 0 ∧ (lists (i+1)).getD 1 0 = 0 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [hist_snoc]
      have h := len (i+1)
      simpa only [old_get _ (show 0 < (lists (i+1)).length by omega),
        old_get _ (show 1 < (lists (i+1)).length by omega)] using ih

  have two_zeros (i x : ℕ) : 2 ≤ (col (lists (i+1)) x x).card := by
    have hz := zero_head i
    have le : ({0,1} : Finset ℕ) ⊆ col (lists (i+1)) x x := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.mpr ⟨mem_range.mpr (by rw [len]; omega), by rw [hz.1,Nat.zero_add]⟩
      · exact mem_filter.mpr ⟨mem_range.mpr (by rw [len]; omega), by rw [hz.2,Nat.zero_add]⟩
    exact le_trans (by decide : 2 ≤ ({0,1} : Finset ℕ).card) (card_le_card le)

  have col_count (l : List ℕ) (x t : ℕ) :
      (col l x t).card = l.countP (fun d => decide (d+x=t)) := by
    have hr : (List.range l.length).toFinset = range l.length := by ext; simp
    have hl : (List.range l.length).map (fun i => l.getD i 0) = l := by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp [List.getD_eq_getElem?_getD,h₂]
    have hc := congrArg (List.countP (fun d : ℕ => decide (d+x=t))) hl
    dsimp only [col]
    rw [←hr,List.Nodup.card_eq_countP (List.nodup_range)]
    simpa only [List.countP_map,Function.comp_def] using hc

  have ordered (l : List ℕ) (t : ℕ) :
      (∑ i ∈ range (t+1), l.count i * l.count (t-i)) =
        2 * ways l t + if t%2 = 0 then l.count (t/2) else 0 := by
    apply ordered_count ways (fun _ => rfl)
    intro s x y
    rw [ways_snoc, col_count]

  /- Pair count in a reversed prefix, executable using only equality and lists. -/
  let fast (t : ℕ) (r : List ℕ) : ℕ :=
    List.rec (motive := fun _ : List ℕ => ℕ) 0
      (fun x s acc => acc + s.countP (fun d => decide (d+x=t))) r

  have fast_correct (t : ℕ) (r : List ℕ) : fast t r = ways r.reverse t := by
    induction r with
    | nil => rfl
    | cons x r ih =>
      change fast t r + _ = ways (x::r).reverse t
      simp only [List.reverse_cons,ways_snoc,col_count,List.countP_reverse,ih]

  /- Validate proposed terms from the recurrence; the input is not assumed correct. -/
  let valid (r xs : List ℕ) : Bool :=
    List.rec (motive := fun _ : List ℕ => List ℕ → Bool) (fun _ => true)
      (fun x _ more p => (x == fast (p.reverse.getLast?.getD 0) p) && more (x::p)) xs r

  have valid_sound (tail r : List ℕ) (i : ℕ) (hr : r.reverse = lists i)
      (h : valid r tail = true) : r.reverse ++ tail = lists (i+tail.length) := by
    induction tail generalizing r i with
    | nil => simp [hr]
    | cons x xs ih =>
      obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp h
      have hx' : x = next (lists i) := by
        change (x == fast _ r) = true at hx
        rw [beq_iff_eq,fast_correct,hr] at hx
        exact hx
      have hn : (x::r).reverse = lists (i+1) := by simp [List.reverse_cons,hr,hx',lists]
      have he := ih (x::r) (i+1) hn hs
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Nat.add_right_comm i 1 xs.length,Nat.add_assoc] using he

  /- A finite set of old representations gives a permanent lower bound, not
  just a bound on the index of a possible counterexample. -/
  have buffered {i m : ℕ} (him : m < i) (hi : 2 ≤ i) :
      ways (lists m) (v i) + 2 ≤ v (i+1) := by
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = k+1+1 := ⟨i-2,by omega⟩
    have hm : ways (lists m) (v (k+1+1)) ≤ ways (lists (k+1)) (v (k+1+1)) :=
      ways_mono _ (by omega : m ≤ k+1)
    have hc := two_zeros k (v (k+1+1))
    rw [succ_ways (k+1+1),hist_snoc (k+1),ways_snoc]
    omega

  let sample : List ℕ := [
      0,1,2,2,4,3,4,6,6,8,7,6,10,11,6,12,
      13,10,15,8,14,18,14,20,16,19,13,13,15,17,21,26,
      18,22,22,24,27,22,26,30,28,37,20,26,36,27,27]

  have checkpoint : [0] ++ sample = lists 47 := by
    exact valid_sound sample [0] 0 rfl (by decide)

  have sample9 : ∀ i : Fin 55, 6 ≤ i.val → 8 ≤ fast i.val ([0] ++ sample).reverse := by
    decide

  /- A 9 cannot follow a predecessor between 6 and 54 after the checkpoint. -/
  have guard9 (i : ℕ) (hi : 48 ≤ i) (hl : 6 ≤ v i) (hu : v i ≤ 54) : 10 ≤ v (i+1) := by
    have hr := sample9 ⟨v i, by omega⟩ hl
    change 8 ≤ fast (v i) ([0] ++ sample).reverse at hr
    rw [fast_correct,List.reverse_reverse,checkpoint] at hr
    have h := buffered (i:=i) (m:=47) (by omega) (by omega)
    omega

  /- The prefix ends with 27; the following term (the 49th) is 29. -/
  have start_val : v 48 = 29 := by
    rw [show 48 = 47+1 by decide,succ_ways]
    unfold v
    rw [← checkpoint]
    have h : fast (([0] ++ sample).getLast?.getD 0) ([0] ++ sample).reverse = 29 := by decide
    simpa only [fast_correct,List.reverse_reverse] using h

  have old_mem {i j : ℕ} (h : i ≤ j) : v i ∈ lists j := by
    induction j, h using Nat.le_induction with
    | base => cases i with
              | zero => decide
              | succ n => rw [hist_snoc n]; simp
    | succ j h ih => rw [hist_snoc j]; exact List.mem_append_left _ ih

  have prefix_info {i : ℕ} (hi : i ≤ 47) :
      v i ≤ 37 ∧ v i ≠ 5 ∧ v i ≠ 9 := by
    have hm := old_mem hi
    rw [← checkpoint] at hm
    have hg : ([0] ++ sample).all (fun x => decide (x ≤ 37 ∧ x ≠ 5 ∧ x ≠ 9)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hg _ hm)

  /- The first sixty terms all lie below the levels requiring reflection. -/
  have large (k : ℕ) (hk : 54 < v (k+1)) : 59 ≤ k := by
    by_contra! small
    let extra : List ℕ := [29,29,31,30,40,36,35,38,31,33,44,43]
    have hc : ([0] ++ sample) ++ extra = lists 59 := by
      have he := valid_sound extra ([0] ++ sample).reverse 47
        (by rw [List.reverse_reverse,checkpoint]) (by decide)
      rw [List.reverse_reverse] at he
      exact he
    have hm := old_mem (show k+1 ≤ 59 by omega)
    rw [← hc] at hm
    have hv : (([0] ++ sample) ++ extra).all (fun x => decide (x ≤ 54)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp hv _ hm)
    omega

  have mono : Monotone fun k => (lists k).toFinset.card := by
    apply monotone_nat_of_le_succ
    intro k
    apply card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    rw [List.mem_toFinset,hist_snoc]
    exact List.mem_append_left _ hy

  /- The prefix has length k+1. The term crossing x is at position k+2,
  so it is already included at the right endpoint of the interval. -/
  have crossing (k x : ℕ) (hx : 54 < x) (before : ∀ j ≤ k, v j < x)
      (after : x ≤ v (k+1)) : 8 ≤ ways (lists k) x := by
    by_contra! few
    have hk := large k (hx.trans_le after)
    obtain ⟨j,i,lo,hi,l,r⟩ := interval (k+1) (by omega)
    let d := 15 * 2^j
    have h₁ : i*d + 8 ≤ 2 * (lists (i*d-1)).toFinset.card := lower j i lo hi
    have h₂ : v (k+1) + 9 ≤ i*d :=
      upper j i lo hi _ (old_mem (show k+1 ≤ (i+1)*d-1 by unfold d; omega))
    have hm : (lists (i*d-1)).toFinset.card ≤ (lists k).toFinset.card :=
      mono (show i*d-1 ≤ k by unfold d; omega)
    have hs := sparse before (by omega : ways (lists k) x ≤ 7) (ordered (lists k) x)
    omega

  /- Every x above the certified band already has eight pairs in the
  prefix strictly before its first crossing, hence before any visit to x. -/
  have covered (j : ℕ) (hx : 54 < v j) : 8 ≤ ways (lists (j-1)) (v j) := by
    classical
    have ex : ∃ r, v j ≤ v r := ⟨j, le_rfl⟩
    have hle : Nat.find ex ≤ j := Nat.find_min' ex (le_refl (v j))
    have hr : v j ≤ v (Nat.find ex) := Nat.find_spec ex
    have hpos : 0 < Nat.find ex := by
      by_contra! he
      rw [show Nat.find ex = 0 by omega, show v 0 = 0 by rfl] at hr
      omega
    have hbefore (i : ℕ) (hi : i ≤ Nat.find ex - 1) : v i < v j :=
      Nat.lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
    have he := crossing (Nat.find ex - 1) (v j) hx hbefore (by
      rw [Nat.sub_add_cancel hpos]; exact hr)
    exact he.trans (ways_mono _ (by omega : Nat.find ex - 1 ≤ j-1))

  /- After the checkpoint, a predecessor in the certified band has
  eight old pairs. Larger predecessors have the crossing certificate.
  Appending the predecessor itself adds the two zero pairs. -/
  have tail (i : ℕ) (hi : 48 ≤ i) : 10 ≤ v i := by
    induction i, hi using Nat.le_induction with
    | base => rw [start_val]; decide
    | succ i hi ih =>
      by_cases h : v i ≤ 54
      · exact guard9 i hi (by omega) h
      · have old := covered i (by omega)
        have grow := buffered (i:=i) (m:=i-1) (by omega) (by omega)
        omega

  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i+1 := ⟨n-1, by omega⟩
  rw [a_eq]
  by_cases hi : i ≤ 47
  · exact (prefix_info hi).2
  · have h := tail i (by omega)
    omega

end OMA.R_oeis_a399995_R3
