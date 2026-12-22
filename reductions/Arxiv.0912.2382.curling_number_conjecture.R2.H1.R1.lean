import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R2

/-!
A shortest surviving binary seed first diverges from its tail at a whole
square or cube. The two cases remain open.
Credit: @Qwert-ly
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2_H1_R1

open Arxiv.«0912.2382»

def H1 : Prop :=
  ∀ Y : List ℤ, Y ≠ [] →
    let W := (List.replicate 2 Y).flatten
    7 < W.length →
    (∀ x ∈ W, x = 2 ∨ x = 3) →
    k W = 2 → k W.tail < 2 →
    (∀ m, k (S W m) = 2 ∨ k (S W m) = 3) →
    (∀ m, ∀ U ∈ ([[3,3,3], [2,3,2,3,2,3,2], [3,3,2,3,3,2,3,3],
      [3,2,3,3,2,3,3,2,3]] : List (List ℤ)), ¬ (U <:+ S W m)) →
    (∀ b N : ℕ, ∃ m ≥ N, k (S W m) = 3 ∧
      ∀ Z : List ℤ, Z ≠ [] → (Z ++ Z ++ Z) <:+ S W m → b < Z.length) →
    False

def H2 : Prop :=
  ∀ Y : List ℤ, Y ≠ [] →
    let W := (List.replicate 3 Y).flatten
    7 < W.length →
    (∀ x ∈ W, x = 2 ∨ x = 3) →
    k W = 3 → k W.tail < 3 →
    (∀ m, k (S W m) = 2 ∨ k (S W m) = 3) →
    (∀ m, ∀ U ∈ ([[3,3,3], [2,3,2,3,2,3,2], [3,3,2,3,3,2,3,3],
      [3,2,3,3,2,3,3,2,3]] : List (List ℤ)), ¬ (U <:+ S W m)) →
    (∀ b N : ℕ, ∃ m ≥ N, k (S W m) = 3 ∧
      ∀ Z : List ℤ, Z ≠ [] → (Z ++ Z ++ Z) <:+ S W m → b < Z.length) →
    False

section Helpers

private def binary (L : List ℤ) := ∀ x ∈ L, x = 2 ∨ x = 3
private def live (L : List ℤ) := ∀ m, k (S L m) ≠ 1
private def outputs (L : List ℤ) := ∀ m, k (S L m) = 2 ∨ k (S L m) = 3

private lemma step (L : List ℤ) (m : ℕ) :
    S L (m + 1) = S L m ++ [(k (S L m) : ℤ)] := by rw [S] <;> rfl

private lemma shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j + m) := by
  induction m with
  | zero => simp [S]
  | succ m ih => simp [S, ih]

private lemma suffix_rep_le_k {L Y : List ℤ} {r : ℕ} (hY : Y ≠ [])
    (h : (List.replicate r Y).flatten <:+ L) : r ≤ k L := by
  obtain ⟨X, e⟩ := h
  exact le_csSup (bddAbove_exponents L) ⟨X, Y, hY, e.symm⟩

private lemma copies {L : List ℤ} {r : ℕ} (hn : L ≠ []) (hr : r ≤ k L) :
    ∃ Y : List ℤ, Y ≠ [] ∧ (List.replicate r Y).flatten <:+ L := by
  obtain ⟨X,Y,hy,e⟩ := k_attained hn
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hr
  rw [hd, Nat.add_comm r d, List.replicate_add, List.flatten_append,
    ← List.append_assoc] at e
  exact ⟨Y,hy,_,e.symm⟩

private lemma k_append_fresh (L : List ℤ) (c : ℤ) (hc : c ∉ L) :
    k (L ++ [c]) = 1 := by
  have hn : L ++ [c] ≠ [] := by simp
  have lo := one_le_k hn
  by_contra h
  obtain ⟨Y,hy,X,e⟩ := copies hn (show 2 ≤ k (L ++ [c]) by omega)
  have eq : X ++ Y ++ Y = L ++ [c] := by
    simpa [List.replicate_succ, List.append_assoc] using e
  induction Y using List.reverseRecOn with
  | nil => contradiction
  | append_singleton T a _ =>
    have ha : a = c := by
      have t := congrArg List.reverse eq
      simpa [List.reverse_append] using (congrArg List.head? t)
    subst a
    rw [← List.append_assoc] at eq
    have he := List.append_cancel_right eq
    exact hc (by rw [← he]; simp)

private lemma closure {L : List ℤ} (_hn : L ≠ []) (hb : binary L) (hl : live L) :
    (∀ m, binary (S L m)) ∧ outputs L := by
  have next (m : ℕ) (h : binary (S L m)) :
      k (S L m) = 2 ∨ k (S L m) = 3 := by
    have mem : (k (S L m) : ℤ) ∈ S L m := by
      by_contra bad
      apply hl (m+1)
      rw [step]
      exact k_append_fresh _ _ bad
    have a := h _ mem
    omega
  have inv (m : ℕ) : binary (S L m) := by
    induction m with
    | zero => exact hb
    | succ m ih =>
      rw [step]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton.mp hx]
        have a := next m ih
        omega
  exact ⟨inv, fun m => next m (inv m)⟩

private def enc (L : List ℤ) := L.reverse.map (fun x => decide (x = 3))
private def dec (v : List Bool) := v.reverse.map (fun x => if x then (3 : ℤ) else 2)

private lemma recover {L : List ℤ} (hb : binary L) : dec (enc L) = L := by
  simp only [dec, enc, ← List.map_reverse, List.reverse_reverse, List.map_map]
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ht : binary L := fun x hx => hb x (by simp [hx])
    rw [List.map_cons, ih ht]
    rcases hb a (by simp) with h | h <;> simp [h]

private lemma enc_step (L : List ℤ) (m : ℕ) :
    enc (S L (m+1)) = decide (k (S L m) = 3) :: enc (S L m) := by
  simp [step, enc]
  omega

private lemma prefix_bound {L : List ℤ} (hb : binary L) {u : List Bool}
    (hu : u ≠ []) {r : ℕ} (h : (List.replicate r u).flatten <+: enc L) :
    r ≤ k L := by
  obtain ⟨v,hv⟩ := h
  apply suffix_rep_le_k (Y := dec u) (by simpa [dec] using hu)
  refine ⟨dec v, ?_⟩
  have he := (congrArg dec hv).trans (recover hb)
  simpa only [dec, List.reverse_append, List.map_append, List.reverse_flatten,
    List.map_replicate, List.reverse_replicate, List.map_flatten] using he

private lemma enc_power {L Y : List ℤ} {r : ℕ}
    (h : (List.replicate r Y).flatten <:+ L) :
    (List.replicate r (enc Y)).flatten <+: enc L := by
  obtain ⟨X,hX⟩ := h
  refine ⟨enc X, ?_⟩
  simpa only [enc, List.reverse_append, List.map_append, List.reverse_flatten,
    List.map_replicate, List.reverse_replicate, List.map_flatten] using congrArg enc hX

private def hasPower (v : List Bool) (r : ℕ) : Bool :=
  (List.range (v.length / 2)).any fun i =>
    v.take (r * (i+1)) == (List.replicate r (v.take (i+1))).flatten

private lemma detects {L : List ℤ} (hn : L ≠ []) (hb : binary L) {r : ℕ} (hr : 2 ≤ r) :
    hasPower (enc L) r = true ↔ r ≤ k L := by
  unfold hasPower
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,hi,e⟩
    have hi' := List.mem_range.mp hi
    have hp : 0 < ((enc L).take (i+1)).length := by rw [List.length_take]; omega
    apply prefix_bound hb (List.length_pos_iff.mp hp)
    rw [← beq_iff_eq.mp e]
    exact ⟨_, List.take_append_drop _ _⟩
  · intro hk
    obtain ⟨Y,hY,h⟩ := copies hn hk
    obtain ⟨v,hv⟩ := enc_power h
    have hp : 0 < (enc Y).length := by simpa [enc] using List.length_pos_iff.mpr hY
    have len := congrArg List.length hv
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate_nat] at len
    have low := Nat.mul_le_mul_right (enc Y).length hr
    refine ⟨(enc Y).length - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hp, ← hv]
    apply beq_iff_eq.mpr
    have size : (List.replicate r (enc Y)).flatten.length = r * (enc Y).length := by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat]
    rw [List.take_left' size]
    have first : ((List.replicate r (enc Y)).flatten ++ v).take (enc Y).length = enc Y := by
      cases r with
      | zero => omega
      | succ r => rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.take_left]
    rw [first]

private def curlBool (v : List Bool) : ℕ :=
  if hasPower v 4 then 4 else if hasPower v 3 then 3 else if hasPower v 2 then 2 else 1

private def checkSeed : ℕ → List Bool → Bool
  | 0, _ => false
  | n+1, v =>
    let r := curlBool v
    if r == 1 || r == 4 then true else checkSeed n ((r == 3) :: v)

private def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

private lemma covered (v : List Bool) : v ∈ allBits v.length := by
  induction v with
  | nil => simp [allBits]
  | cons a v ih => cases a <;> simp [allBits, ih]

set_option maxHeartbeats 2000000 in
private lemma small (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 7) :
    (allBits n).all (checkSeed 9) = true := by
  interval_cases n <;> decide +kernel

-- On a surviving orbit the cap never binds. Every inspection continues.
private lemma large {L : List ℤ} (hn : L ≠ []) (hb : binary L) (hl : live L) :
    7 < L.length := by
  obtain ⟨inv,out⟩ := closure hn hb hl
  have fail (n m : ℕ) : checkSeed n (enc (S L m)) = false := by
    induction n generalizing m with
    | zero => rfl
    | succ n ih =>
      have test {r : ℕ} (hr : 2 ≤ r) := detects (S_ne_nil hn m) (inv m) hr
      have top : hasPower (enc (S L m)) 4 = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        have ge := (test (r := 4) (by decide)).mp he
        have h := out m
        omega
      have recu := ih (m+1)
      rw [enc_step] at recu
      rcases out m with h | h
      · have no : hasPower (enc (S L m)) 3 = false := by
          apply Bool.eq_false_iff.mpr
          intro he
          have ge := (test (r := 3) (by decide)).mp he
          omega
        have yes := (test (r := 2) (by decide)).mpr (le_of_eq h.symm)
        simp [checkSeed, curlBool, top, no, yes]
        simpa [h] using recu
      · have yes := (test (r := 3) (by decide)).mpr (le_of_eq h.symm)
        simp [checkSeed, curlBool, top, yes]
        simpa [h] using recu
  by_contra! h
  have len : (enc L).length = L.length := by simp [enc]
  have pos := List.length_pos_iff.mpr hn
  have ok := List.all_eq_true.mp (small (enc L).length (by omega) (by omega)) _ (covered (enc L))
  have bad : checkSeed 9 (enc L) = false := fail 9 0
  rw [bad] at ok
  contradiction

private lemma lower3 {L Y : List ℤ} (hy : Y ≠ []) (h : Y ++ Y ++ Y <:+ L) : 3 ≤ k L := by
  apply suffix_rep_le_k hy
  simpa [List.replicate_succ, List.append_assoc] using h

private lemma avoid {W : List ℤ} (out : outputs W) (m : ℕ) :
    ∀ U ∈ ([[3,3,3], [2,3,2,3,2,3,2], [3,3,2,3,3,2,3,3],
      [3,2,3,3,2,3,3,2,3]] : List (List ℤ)), ¬ (U <:+ S W m) := by
  have force (i : ℕ) (Y : List ℤ) (hy : Y ≠ []) (h : Y ++ Y ++ Y <:+ S W i) :
      S W (i+1) = S W i ++ [3] := by
    have a := lower3 hy h
    have b := out i
    rw [step, show k (S W i) = 3 by omega] <;> rfl
  have stop (i : ℕ) (Y : List ℤ) (hy : Y ≠ [])
      (h : (List.replicate 4 Y).flatten <:+ S W i) : False := by
    have a := suffix_rep_le_k hy h
    have b := out i
    omega
  have triple (i : ℕ) (h : [3,3,3] <:+ S W i) : False := by
    have e := force i [3] (by decide) h
    obtain ⟨P,hP⟩ := h
    apply stop (i+1) [3] (by decide)
    rw [e, ← hP, List.append_assoc]
    exact ⟨P,rfl⟩
  have long (i : ℕ) (h : [3,2,3,3,2,3,3,2,3] <:+ S W i) : False := by
    have e := force i [3,2,3] (by decide) h
    obtain ⟨P,hP⟩ := h
    rw [← hP, List.append_assoc] at e
    have f := force (i+1) [2,3,3] (by decide) (by
      rw [e]
      exact ⟨P ++ [3], List.append_assoc _ [3] _⟩)
    apply triple (i+1+1)
    rw [f,e,List.append_assoc]
    exact ⟨P ++ [3,2,3,3,2,3,3,2], List.append_assoc _ [3,2,3,3,2,3,3,2] _⟩
  intro U hu h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact triple m h
  · obtain ⟨P,hP⟩ := h
    have e := force m [3,2] (by decide) (by
      rw [← hP]
      exact ⟨P ++ [2], List.append_assoc _ [2] _⟩)
    apply stop (m+1) [2,3] (by decide)
    rw [e, ← hP, List.append_assoc]
    exact ⟨P,rfl⟩
  · obtain ⟨P,hP⟩ := h
    rcases out m with a | a
    · have e := force (m+1) [3,3,2] (by decide) (by
        rw [step,a,← hP,List.append_assoc]
        exact ⟨P, by simp [List.append_assoc]⟩)
      apply long (m+1+1)
      rw [e,step,a,← hP,List.append_assoc,List.append_assoc]
      exact ⟨P ++ [3], List.append_assoc _ [3] _⟩
    · apply triple (m+1)
      rw [step,a,← hP,List.append_assoc]
      exact ⟨P ++ [3,3,2,3,3,2], List.append_assoc _ [3,3,2,3,3,2] _⟩
  · exact long m h

private lemma no_period {W : List ℤ} (out : outputs W) (p d : ℕ) (hd : 0 < d)
    (per : ∀ t, k (S W (p+t)) = k (S W (p+d+t))) : False := by
  have blocks (t : ℕ) : ∃ B : List ℤ, B.length = t ∧
      ∀ q : ℕ, S W (p + q*d + t) = S W (p + q*d) ++ B := by
    induction t with
    | zero => exact ⟨[],rfl,by simp⟩
    | succ t ih =>
      obtain ⟨B,hB,e⟩ := ih
      have same (q : ℕ) : k (S W (p + q*d + t)) = k (S W (p+t)) := by
        induction q with
        | zero => simp
        | succ q ihq =>
          rw [Nat.succ_mul, show p + (q*d+d) + t = p+d+(q*d+t) by omega,
            ← per, ← Nat.add_assoc]
          exact ihq
      refine ⟨B ++ [(k (S W (p+t)) : ℤ)], by simp [hB], ?_⟩
      intro q
      rw [← Nat.add_assoc, step, same, e, List.append_assoc]
  obtain ⟨B,hB,e⟩ := blocks d
  have run (q : ℕ) : S W (p+q*d) = S W p ++ (List.replicate q B).flatten := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, e, ih, List.replicate_succ',
        List.flatten_append, List.flatten_singleton, List.append_assoc]
  have pos : B ≠ [] := List.length_pos_iff.mp (by omega)
  have a := suffix_rep_le_k (L := S W (p+4*d)) (r := 4) pos ⟨_,(run 4).symm⟩
  have b := out (p+4*d)
  omega

private lemma collision (f : ℕ → List Bool) (w N : ℕ) (len : ∀ i ≥ N, (f i).length = w) :
    ∃ i j, N ≤ i ∧ i < j ∧ f i = f j := by
  let g : ℕ → ↥((allBits w).toFinset) := fun i => ⟨f (N+i), by
    apply List.mem_toFinset.mpr
    have h := covered (f (N+i))
    rw [len _ (by omega)] at h
    exact h⟩
  have h := not_injective_infinite_finite g
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,eq,ne⟩ := h
  have e : f (N+i) = f (N+j) := congrArg Subtype.val eq
  rcases lt_or_gt_of_ne ne with a | a
  · exact ⟨N+i,N+j,by omega,by omega,e⟩
  · exact ⟨N+j,N+i,by omega,by omega,e.symm⟩

private lemma unbounded {W : List ℤ} (inv : ∀ m, binary (S W m)) (out : outputs W)
    (b N : ℕ) : ∃ m ≥ N, k (S W m) = 3 ∧
      ∀ Z : List ℤ, Z ≠ [] → (Z ++ Z ++ Z) <:+ S W m → b < Z.length := by
  by_contra! smallCube
  let win := fun i => (enc (S W i)).take (3*b)
  have transfer (i j : ℕ) (hi : N ≤ i) (he : win i = win j) (h : k (S W i) = 3) :
      3 ≤ k (S W j) := by
    obtain ⟨Z,hz,hs,hl⟩ := smallCube i hi h
    have rep : (List.replicate 3 Z).flatten <:+ S W i := by
      simpa [List.replicate_succ, List.append_assoc] using hs
    have vis : (List.replicate 3 (enc Z)).flatten <+: win i := by
      apply List.prefix_take_iff.mpr
      refine ⟨enc_power rep, ?_⟩
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat,
        enc, List.length_map, List.length_reverse]
      omega
    rw [he] at vis
    exact prefix_bound (u := enc Z) (inv j) (by simpa [enc] using hz) (List.prefix_take_iff.mp vis).1
  have same (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (he : win i = win j) :
      k (S W i) = k (S W j) := by
    have a := out i
    have c := out j
    rcases a with a | a
    · rcases c with c | c
      · omega
      · have y := transfer j i hj he.symm c
        omega
    · have x := transfer i j hi he a
      omega
  obtain ⟨p,q,hp,hq,e⟩ := collision win (3*b) (N+3*b) (by
    intro i hi
    simp only [win, List.length_take, enc, List.length_map, List.length_reverse, S_length]
    omega)
  have eq (t : ℕ) : win (p+t) = win (q+t) := by
    induction t with
    | zero => exact e
    | succ t ih =>
      have hk := same _ _ (by omega : N ≤ p+t) (by omega : N ≤ q+t) ih
      unfold win at ih ⊢
      rw [← Nat.add_assoc, ← Nat.add_assoc, enc_step, enc_step, hk]
      generalize 3*b = w at ih ⊢
      cases w with
      | zero => simp
      | succ w =>
        have h := congrArg (List.take w) ih
        simp only [List.take_take, Nat.min_eq_left (Nat.le_succ w)] at h
        rw [List.take_succ_cons, List.take_succ_cons, h]
  apply no_period out p (q-p) (by omega)
  intro t
  rw [show p+(q-p) = q by omega]
  exact same _ _ (by omega : N ≤ p+t) (by omega : N ≤ q+t) (eq t)

private lemma whole {W : List ℤ} (hn : W ≠ []) (ht : W.tail ≠ [])
    (diff : k W ≠ k W.tail) :
    k W.tail < k W ∧ ∃ Y : List ℤ, Y ≠ [] ∧ W = (List.replicate (k W) Y).flatten := by
  have suf : W.tail <:+ W := by
    cases W with
    | nil => contradiction
    | cons a T => exact ⟨[a],rfl⟩
  obtain ⟨Z,hZ,h⟩ := copies ht (le_refl _)
  have le := suffix_rep_le_k hZ (h.trans suf)
  have lt : k W.tail < k W := by omega
  obtain ⟨X,Y,hY,e⟩ := k_attained hn
  refine ⟨lt,Y,hY,?_⟩
  cases X with
  | nil => exact e
  | cons a X =>
    exfalso
    apply (not_le.mpr lt)
    exact suffix_rep_le_k hY ⟨X, (congrArg List.tail e).symm⟩

private lemma divergence (a : ℤ) (T : List ℤ) (hl : live (a :: T)) (dead : ¬ live T) :
    ∃ j, S (a :: T) j = a :: S T j ∧ k (S (a :: T) j) ≠ k (S T j) := by
  classical
  have ex : ∃ j, k (S (a :: T) j) ≠ k (S T j) := by
    by_contra! same
    exact dead (fun m h => hl m ((same m).trans h))
  have agree (i : ℕ) (hi : i ≤ Nat.find ex) : S (a :: T) i = a :: S T i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := not_not.mp (Nat.find_min ex (show i < Nat.find ex by omega))
      rw [step, step T, e, ih (by omega)] <;> rfl
  exact ⟨_, agree _ le_rfl, Nat.find_spec ex⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2.H1 := by
  classical
  intro sq cu L hn hb
  by_contra! never
  have ex : ∃ n : ℕ, ∃ A : List ℤ, A.length = n ∧ A ≠ [] ∧ binary A ∧ live A :=
    ⟨_,L,rfl,hn,hb,never⟩
  obtain ⟨A,len,ha,ba,la⟩ := Nat.find_spec ex
  have big := large ha ba la
  obtain ⟨a,T,hA⟩ := List.exists_cons_of_ne_nil ha
  subst A
  rw [List.length_cons] at len big
  have ht : T ≠ [] := List.length_pos_iff.mp (by omega)
  have dead : ¬ live T := fun l =>
    Nat.find_min ex (show T.length < Nat.find ex by omega)
      ⟨T,rfl,ht,fun x hx => ba x (by simp [hx]),l⟩
  obtain ⟨j,e,diff⟩ := divergence a T la dead
  let W := S (a :: T) j
  have tail : W.tail = S T j := by rw [show W = a :: S T j from e] <;> rfl
  have size : 7 < W.length := by simp only [W,S_length,List.length_cons]; omega
  have wn : W ≠ [] := S_ne_nil ha j
  have wb : binary W := (closure ha ba la).1 j
  have wl : live W := by
    intro m
    unfold W
    rw [shift]
    exact la _
  obtain ⟨inv,out⟩ := closure wn wb wl
  obtain ⟨lt,Y,hy,rep⟩ := whole wn (by rw [tail]; exact S_ne_nil ht j) (by rw [tail]; exact diff)
  have first : k W = 2 ∨ k W = 3 := out 0
  rcases first with h | h
  · rw [h] at rep lt
    have goal := sq Y hy
    simp only [← rep] at goal
    exact goal size wb h lt out (avoid out) (unbounded inv out)
  · rw [h] at rep lt
    have goal := cu Y hy
    simp only [← rep] at goal
    exact goal size wb h lt out (avoid out) (unbounded inv out)

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2_H1_R1
