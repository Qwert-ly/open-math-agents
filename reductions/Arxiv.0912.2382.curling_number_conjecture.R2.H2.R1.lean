import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R2

/-!
Reduction to record cubes for maximum 4 and for larger maxima.
Credit: @Qwert-ly

The generalized transient-symbol cropping lemma is adapted from @para1lel,
PR #222059, via the parent reduction.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2_H2_R1

open Arxiv.«0912.2382»

def H1 : Prop :=
  ∀ (M : ℕ) (T : List ℤ), M = 4 → T ≠ [] →
    (∀ x ∈ T, 2 ≤ x ∧ x ≤ (M : ℤ)) →
    (∀ n, 2 ≤ k (S T n) ∧ k (S T n) ≤ M) →
    (∀ n a : ℕ, 2 ≤ a → a ≤ M →
      ∃ j, n ≤ j ∧ j < n + T.length ∧ k (S T j) = a) →
    (∀ n, 4 ≤ k (S T n) →
      ∀ X Y : List ℤ, Y ≠ [] →
        S T n = X ++ (List.replicate (k (S T n)) Y).flatten →
        k (S T n) * Y.length < T.length) →
    (∀ B : ℕ, ∃ (n : ℕ) (X Y : List ℤ),
      B < Y.length ∧ Y.head? = some 2 ∧ (M : ℤ) ∈ Y ∧
      k (S T n) = 3 ∧ S T n = X ++ (List.replicate 3 Y).flatten ∧
      (∀ U V : List ℤ, V ≠ [] →
        S T n = U ++ (List.replicate 3 V).flatten → Y.length ≤ V.length) ∧
      (∀ i < n, k (S T i) = 3 →
        ∃ U V : List ℤ, V ≠ [] ∧ V.length < Y.length ∧
          S T i = U ++ (List.replicate 3 V).flatten)) →
    False

def H2 : Prop :=
  ∀ (M : ℕ) (T : List ℤ), 5 ≤ M → T ≠ [] →
    (∀ x ∈ T, 2 ≤ x ∧ x ≤ (M : ℤ)) →
    (∀ n, 2 ≤ k (S T n) ∧ k (S T n) ≤ M) →
    (∀ n a : ℕ, 2 ≤ a → a ≤ M →
      ∃ j, n ≤ j ∧ j < n + T.length ∧ k (S T j) = a) →
    (∀ n, 4 ≤ k (S T n) →
      ∀ X Y : List ℤ, Y ≠ [] →
        S T n = X ++ (List.replicate (k (S T n)) Y).flatten →
        k (S T n) * Y.length < T.length) →
    (∀ B : ℕ, ∃ (n : ℕ) (X Y : List ℤ),
      B < Y.length ∧ Y.head? = some 2 ∧ (M : ℤ) ∈ Y ∧
      k (S T n) = 3 ∧ S T n = X ++ (List.replicate 3 Y).flatten ∧
      (∀ U V : List ℤ, V ≠ [] →
        S T n = U ++ (List.replicate 3 V).flatten → Y.length ≤ V.length) ∧
      (∀ i < n, k (S T i) = 3 →
        ∃ U V : List ℤ, V ≠ [] ∧ V.length < Y.length ∧
          S T i = U ++ (List.replicate 3 V).flatten)) →
    False

section Helpers

-- Source: @para1lel, PR #222059, committed proof
-- proofs/Arxiv.0912.2382.curling_number_conjecture.R1.H2.R2.H1.lean
private theorem crop (P T : List ℤ) (c : ℤ) (hlen : P.length + 1 ≤ T.length)
    (hc : c ∉ T) : k (P ++ [c] ++ T) = k T := by
  set L := P ++ [c] ++ T with hL
  have hT : T ≠ [] := by
    intro h
    simp [h] at hlen
  have htail : T <:+ L := List.suffix_append _ _
  apply le_antisymm
  · by_cases htwo : 2 ≤ k L
    · obtain ⟨X, Y, hY, hrep⟩ := k_attained (htail.ne_nil hT)
      let R := (List.replicate (k L) Y).flatten
      have hR : R <:+ L := ⟨X, hrep.symm⟩
      have htotal : L.length = P.length + 1 + T.length := by
        rw [hL, List.length_append, List.length_append, List.length_singleton]
      have hlength := congrArg List.length hrep
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate_nat] at hlength
      have hsize : Y.length ≤ T.length := by
        have hcopies := Nat.mul_le_mul_right Y.length htwo
        omega
      have hlast : Y <:+ R := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k L ≠ 0 by omega)
        dsimp [R]
        rw [hr, List.replicate_succ', List.flatten_append, List.flatten_singleton]
        exact List.suffix_append _ _
      have hyT : Y <:+ T := List.suffix_of_suffix_length_le (hlast.trans hR) htail hsize
      have hRc : c ∉ R := by
        intro h
        obtain ⟨Z, hZ, hcZ⟩ := List.mem_flatten.mp h
        have hZY := (List.mem_replicate.mp hZ).2
        exact hc (hyT.subset (hZY ▸ hcZ))
      have hRT : R <:+ T := by
        apply List.suffix_of_suffix_length_le hR htail
        by_contra! hlarge
        have hcut : c :: T <:+ L := by
          rw [hL, List.append_assoc]
          exact List.suffix_append P (c :: T)
        have hcutR : c :: T <:+ R :=
          List.suffix_of_suffix_length_le hcut hR (by simpa using hlarge)
        exact hRc (hcutR.subset (by simp))
      obtain ⟨W, hW⟩ := hRT
      exact le_csSup (bddAbove_exponents T) ⟨W, Y, hY, hW.symm⟩
    · have hone := one_le_k hT
      omega
  · obtain ⟨X, Y, hY, hrep⟩ := k_attained hT
    have hrepT : (List.replicate (k T) Y).flatten <:+ T := ⟨X, hrep.symm⟩
    obtain ⟨W, hW⟩ := hrepT.trans htail
    exact le_csSup (bddAbove_exponents L) ⟨W, Y, hY, hW.symm⟩

private theorem shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j + m) := by
  induction m with
  | zero => simp [S]
  | succ m ih => simp [S, ih]

private theorem split_last_bad (A : ℤ → Prop) [DecidablePred A] (W : List ℤ)
    (hW : ¬ ∀ x ∈ W, A x) :
    ∃ P T c, W = P ++ [c] ++ T ∧ (¬ A c) ∧
      (∀ x ∈ T, A x) := by
  induction W using List.reverseRecOn with
  | nil => simp at hW
  | append_singleton W a ih =>
    by_cases ha : A a
    · have hW' : ¬ ∀ x ∈ W, A x := by
        intro hw
        apply hW
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
      obtain ⟨P, T, c, he, hc, ht⟩ := ih hW'
      refine ⟨P, T ++ [a], c, ?_, hc, ?_⟩
      · rw [he, List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ht x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
    · exact ⟨W, [], a, by simp, by simpa using ha, by simp⟩

/-- Restart on the eventual alphabet. -/
private theorem restart (A : ℤ → Prop) [DecidablePred A] (L : List ℤ) (hL : L ≠ []) (N : ℕ)
    (hb : ∀ n ≥ N, A (k (S L n) : ℤ)) :
    ∃ j T, N ≤ j ∧ T ≠ [] ∧ (∀ x ∈ T, A x) ∧
      ∀ m, k (S T m) = k (S L (j + m)) := by
  by_cases hgood : ∀ x ∈ S L N, A x
  · exact ⟨N, S L N, le_rfl, S_ne_nil hL N, hgood,
      fun m => congrArg k (shift L N m)⟩
  obtain ⟨P, Q, c, he, hc, hQ⟩ := split_last_bad A (S L N) hgood
  have grow (n : ℕ) : ∃ T, S L (N + n) = P ++ [c] ++ T ∧ n ≤ T.length ∧
      (∀ x ∈ T, A x) := by
    induction n with
    | zero => exact ⟨Q, he, Nat.zero_le _, hQ⟩
    | succ n ih =>
      obtain ⟨T, ht, hn, hT⟩ := ih
      refine ⟨T ++ [(k (S L (N + n)) : ℤ)], ?_, ?_, ?_⟩
      · calc
          S L (N + (n + 1)) = S L (N + n) ++ [Int.ofNat (k (S L (N + n)))] := by
            rw [show N + (n + 1) = N + n + 1 by omega, Arxiv.«0912.2382».S.eq_def]
          _ = P ++ [c] ++ (T ++ [Int.ofNat (k (S L (N + n)))]) := by rw [ht, List.append_assoc]
          _ = P ++ [c] ++ (T ++ [(k (S L (N + n)) : ℤ)]) := by rfl
      · simpa using Nat.succ_le_succ hn
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hT x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hb (N + n) (by omega)
  obtain ⟨T, ht, hlen, hT⟩ := grow (P.length + 1)
  let j := N + (P.length + 1)
  have inv (m : ℕ) : S L (j + m) = P ++ [c] ++ S T m ∧
      (∀ x ∈ S T m, A x) := by
    induction m with
    | zero => exact ⟨ht, hT⟩
    | succ m ih =>
      have hnot : c ∉ S T m := by
        intro hm
        exact hc (ih.2 c hm)
      have same : k (S L (j + m)) = k (S T m) := by
        rw [ih.1]
        exact crop P (S T m) c (by rw [S_length]; omega) hnot
      constructor
      · calc
          S L (j + (m + 1)) = S L (j + m) ++ [Int.ofNat (k (S L (j + m)))] := by
            rw [show j + (m + 1) = j + m + 1 by omega, Arxiv.«0912.2382».S.eq_def]
          _ = P ++ [c] ++ (S T m ++ [Int.ofNat (k (S T m))]) := by
            rw [same, ih.1, List.append_assoc]
          _ = P ++ [c] ++ S T (m + 1) := by simp [S, Nat.add_assoc]
      · have hg := hb (j + m) (by dsimp [j]; omega)
        rw [same] at hg
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih.2 x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hg
  refine ⟨j, T, by dsimp [j]; omega, ?_, hT, ?_⟩
  · intro hz
    simp [hz] at hlen
  · intro m
    rw [(inv m).1]
    exact (crop P (S T m) c (by rw [S_length]; omega) (by
      intro hm
      exact hc ((inv m).2 c hm))).symm

private noncomputable def seq (L : List ℤ) (i : ℕ) : ℤ :=
  if h : i < L.length then L[i] else (k (S L (i - L.length)) : ℤ)

private theorem out (L : List ℤ) (n : ℕ) :
    seq L (L.length + n) = (k (S L n) : ℤ) := by
  rw [seq, dif_neg (by omega), Nat.add_sub_cancel_left]

private theorem seq_eq_getElem (L : List ℤ) (n i : ℕ) (hi : i < (S L n).length) :
    (S L n)[i] = seq L i := by
  induction n with
  | zero =>
    change i < L.length at hi
    change L[i] = _
    rw [seq, dif_pos hi]
  | succ n ih =>
    have e := S_length L n
    have d := S_length L (n+1)
    change i < ((S L n) ++ [Int.ofNat (k (S L n))]).length at hi
    change ((S L n) ++ [Int.ofNat (k (S L n))])[i]'hi = _
    by_cases h : i < (S L n).length
    · rw [List.getElem_append_left h, ih h]
    · have eq : i = L.length + n := by simp [List.length_append] at hi; omega
      subst i
      rw [List.getElem_append_right (by omega), out]
      simp [S_length]

private def Per (f : ℕ → ℤ) (N s p : ℕ) : Prop :=
  s ≤ N ∧ ∀ i, N ≤ i + s → i + p < N → f i = f (i+p)

private def SuffixPow (L : List ℤ) (n r p : ℕ) : Prop :=
  Per (seq L) (L.length+n) (r*p) p

private theorem repLen (r : ℕ) (Y : List ℤ) :
    (List.replicate r Y).flatten.length = r * Y.length := by
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat]

private theorem readAt {W X Y Z : List ℤ} (e : W = X ++ Y ++ Z)
    (j : ℕ) (hj : j < Y.length) : seq W (X.length+j) = Y[j] := by
  subst W
  rw [seq, dif_pos (by simp <;> omega), List.getElem_append_left (by simp <;> omega),
    List.getElem_append_right (by omega)]
  simp

private theorem block {W X Y : List ℤ} {r : ℕ}
    (e : W = X ++ (List.replicate r Y).flatten) (hr : 1 ≤ r) :
    Per (seq W) W.length (r*Y.length) Y.length := by
  cases r with
  | zero => omega
  | succ r =>
    let R := (List.replicate r Y).flatten
    have a : W = X ++ R ++ Y := by
      rw [e, List.replicate_succ', List.flatten_append, List.flatten_singleton,
        List.append_assoc]
    have b : W = X ++ Y ++ R := by
      rw [e, List.replicate_succ, List.flatten_cons, List.append_assoc]
    have d : W.length = X.length + R.length + Y.length := by
      rw [a, List.length_append, List.length_append]
    have l : R.length = r * Y.length := repLen _ _
    rw [Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro i hi hj
    have h : i-X.length < R.length := by omega
    have u := readAt a _ h
    have v := readAt (W := W) (X := X ++ Y) (Y := R) (Z := [])
      (by rw [List.append_nil, b]) _ h
    rw [List.length_append, show X.length + Y.length + (i-X.length) = i+Y.length by omega] at v
    rw [show X.length + (i-X.length) = i by omega] at u
    exact u.trans v.symm

private theorem lastBlock {W X Y : List ℤ} {r : ℕ}
    (e : W = X ++ (List.replicate r Y).flatten) (hr : 1 ≤ r)
    (j : ℕ) (hj : j < Y.length) :
    seq W (W.length - Y.length + j) = Y[j] := by
  cases r with
  | zero => omega
  | succ r =>
    let R := X ++ (List.replicate r Y).flatten
    have a : W = R ++ Y := by
      unfold R
      rw [e, List.replicate_succ', List.flatten_append, List.flatten_singleton,
        List.append_assoc]
    have d : W.length = R.length + Y.length := by rw [a, List.length_append]
    rw [d, Nat.add_sub_cancel]
    exact readAt (W := W) (X := R) (Y := Y) (Z := []) (by rw [List.append_nil, a]) j hj

private theorem realize (W : List ℤ) (r p : ℕ) (hp : 0 < p) (hr : 1 ≤ r)
    (h : Per (seq W) W.length (r*p) p) :
    ∃ X Y : List ℤ, Y.length = p ∧ W = X ++ (List.replicate r Y).flatten := by
  have hs := h.1
  have ht : p ≤ r*p := by simpa using Nat.mul_le_mul_right p hr
  let X := W.take (W.length-r*p)
  let Y := W.drop (W.length-p)
  let V := X ++ (List.replicate r Y).flatten
  have lx : X.length = W.length-r*p := by
    unfold X
    rw [List.length_take, min_eq_left (by omega)]
  have ly : Y.length = p := by
    unfold Y
    rw [List.length_drop]
    omega
  have lv : V.length = W.length := by
    dsimp [V]
    rw [List.length_append, lx, repLen, ly]
    omega
  have hv := block (W := V) (X := X) (Y := Y) (r := r) rfl hr
  rw [lv, ly] at hv
  have eq (i : ℕ) (hi : i < W.length) : seq W i = seq V i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases a : i < X.length
      · have b : i < V.length := by omega
        rw [seq, dif_pos hi, seq, dif_pos b]
        unfold V
        rw [List.getElem_append_left a]
        simp only [X, List.getElem_take]
      by_cases b : i < X.length + p
      · have c : i-X.length < Y.length := by omega
        have u := readAt (W := V) (X := X) (Y := Y)
          (Z := (List.replicate (r-1) Y).flatten) (by
            have head : List.replicate r Y = Y :: List.replicate (r-1) Y := by
              cases r with
              | zero => omega
              | succ r => rfl
            unfold V
            rw [head, List.flatten_cons, List.append_assoc]) _ c
        rw [show X.length + (i-X.length) = i by omega] at u
        rw [u]
        have step (m : ℕ) (hm : i + m*p < W.length) :
            seq W i = seq W (i+m*p) := by
          induction m with
          | zero => simp
          | succ m ih' =>
            rw [Nat.succ_mul, ← Nat.add_assoc] at hm ⊢
            exact (ih' (by omega)).trans (h.2 _ (by omega) hm)
        have d : i+(r-1)*p = W.length-p+(i-X.length) := by
          rw [Nat.sub_mul, one_mul]
          omega
        have u' := step (r-1) (by omega)
        rw [d] at u'
        rw [u', seq, dif_pos (by omega)]
        simp only [Y, List.getElem_drop]
      have u := h.2 (i-p) (by omega) (by omega)
      have v := hv.2 (i-p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at u v
      exact u.symm.trans ((ih (i-p) (by omega) (by omega)).trans v)
  refine ⟨X, Y, ly, List.ext_getElem lv.symm ?_⟩
  intro i hi hj
  change W[i]'hi = V[i]'hj
  simpa only [seq, dif_pos hi, dif_pos (show i < V.length from hj)] using eq i hi

private theorem agree (L : List ℤ) (n i : ℕ) (hi : i < L.length+n) :
    seq (S L n) i = seq L i := by
  have h : i < (S L n).length := by rwa [S_length]
  rw [seq, dif_pos h, seq_eq_getElem]

private theorem hasPower_iff_periodic (L : List ℤ) (n r p : ℕ) (hp : 0 < p) (hr : 1 ≤ r) :
    (∃ X Y : List ℤ, Y.length = p ∧ S L n = X ++ (List.replicate r Y).flatten) ↔
      SuffixPow L n r p := by
  constructor
  · rintro ⟨X,Y,rfl,e⟩
    have b := block e hr
    rw [S_length] at b
    refine ⟨b.1, fun i a c => ?_⟩
    rw [← agree L n i (by omega), ← agree L n (i+Y.length) c]
    exact b.2 i a c
  · intro h
    apply realize _ _ _ hp hr
    rw [S_length]
    refine ⟨h.1, fun i a c => ?_⟩
    rw [agree L n i (by omega), agree L n _ c]
    exact h.2 i a c

variable {L : List ℤ} {n r p q M : ℕ}

private theorem lower (hp : 0 < p) (hr : 1 ≤ r) (h : SuffixPow L n r p) :
    r ≤ k (S L n) := by
  obtain ⟨X,Y,l,e⟩ := (hasPower_iff_periodic L n r p hp hr).mpr h
  exact le_csSup (bddAbove_exponents (S L n)) ⟨X,Y,List.length_pos_iff.mp (by omega),e⟩

private theorem witness (hL : L ≠ []) (hr : 1 ≤ r) (h : r ≤ k (S L n)) :
    ∃ p, 0 < p ∧ SuffixPow L n r p := by
  obtain ⟨X,Y,y,e⟩ := k_attained (S_ne_nil hL n)
  have hp := List.length_pos_iff.mpr y
  have b := (hasPower_iff_periodic L n _ _ hp (one_le_k (S_ne_nil hL n))).mp ⟨X,Y,rfl,e⟩
  have d := Nat.mul_le_mul_right Y.length h
  exact ⟨_,hp,le_trans d b.1,fun i a c => b.2 i (by omega) c⟩

-- Before the last block use the earlier cube directly. Across its right
-- boundary translate both endpoints back by p, then compare there.
private theorem descent (a : SuffixPow L n 3 p) (pn : p ≤ n)
    (b : SuffixPow L (n-p) 3 q) (lt : q < p) : SuffixPow L n 3 q := by
  have s := a.1
  refine ⟨by omega, ?_⟩
  intro i hi hj
  by_cases c : i+q < L.length+(n-p)
  · exact b.2 i (by omega) c
  have u := a.2 (i-p) (by omega) (by omega)
  have v := a.2 (i-p+q) (by omega) (by omega)
  have w := b.2 (i-p) (by omega) (by omega)
  rw [show i-p+p = i by omega] at u
  rw [show i-p+q+p = i+q by omega] at v
  exact u.symm.trans (w.trans v)

private def Often (f : ℕ → ℕ) (a : ℕ) : Prop := ∀ N, ∃ i ≥ N, f i = a

private theorem peak (f : ℕ → ℕ) (B : ℕ) (bound : ∀ i, f i ≤ B) :
    ∃ d N, Often f d ∧ ∀ i ≥ N, Often f (f i) ∧ f i ≤ d := by
  classical
  have cut (b : ℕ) : ∃ N, ∀ i ≥ N, f i ≤ b → Often f (f i) := by
    induction b with
    | zero =>
      by_cases h : Often f 0
      · exact ⟨0, fun i _ hi => by rwa [show f i = 0 by omega]⟩
      unfold Often at h
      push Not at h
      obtain ⟨N,hN⟩ := h
      exact ⟨N, fun i hi h' => False.elim (hN i hi (by omega))⟩
    | succ b ih =>
      obtain ⟨N,hN⟩ := ih
      by_cases h : Often f (b+1)
      · refine ⟨N, fun i hi h' => ?_⟩
        by_cases e : f i = b+1
        · rwa [e]
        exact hN i hi (by omega)
      unfold Often at h
      push Not at h
      obtain ⟨K,hK⟩ := h
      refine ⟨N+K, fun i hi h' => hN i (by omega) ?_⟩
      have := hK i (by omega)
      omega
  obtain ⟨N,hN⟩ := cut B
  let A := (Finset.range (B+1)).filter (Often f)
  have mem (i : ℕ) (hi : N ≤ i) : f i ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound i)), hN i hi (bound i)⟩
  have ne : A.Nonempty := ⟨_,mem N le_rfl⟩
  exact ⟨A.max' ne,N,(Finset.mem_filter.mp (A.max'_mem ne)).2,
    fun i hi => ⟨hN i hi (bound i), A.le_max' _ (mem i hi)⟩⟩

private noncomputable def val (T : List ℤ) (i : ℕ) := k (S T i)

private theorem two (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M) :
    Often (val L) 2 := by
  classical
  by_contra bad
  unfold Often at bad
  push Not at bad
  obtain ⟨K,hK⟩ := bad
  have ex (i : ℕ) : ∃ p, 0 < p ∧ SuffixPow L (K+i) 3 p := by
    apply witness (n := K+i) (r := 3) hL (by decide)
    change 3 ≤ val L (K+i)
    have miss := hK (K+i) (by omega)
    have low := (bounds (K+i)).1
    omega
  let f := fun i => Nat.find (ex i)
  have spec (i : ℕ) : 0 < f i ∧ SuffixPow L (K+i) 3 (f i) := Nat.find_spec (ex i)
  have back (i : ℕ) (hi : f i ≤ i) : f i ≤ f (i-f i) := by
    by_contra! lt
    have b := (spec (i-f i)).2
    rw [show K+(i-f i) = K+i-f i by omega] at b
    exact Nat.find_min (ex i) lt ⟨(spec _).1, descent (spec i).2 (by omega) b lt⟩
  have small (i : ℕ) : f i ≤ L.length+K := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have pos := (spec i).1
      have len := (spec i).2.1
      by_cases le : f i ≤ i
      · exact (back i le).trans (ih _ (by omega : i-f i < i))
      omega
  obtain ⟨d,N,hd,hN⟩ := peak f _ small
  have grow (m i : ℕ) (hi : N+m*d ≤ i) (e : f i = d) :
      SuffixPow L (K+i) (m+3) d := by
    induction m generalizing i with
    | zero =>
      rw [← e]
      exact (spec i).2
    | succ m ih =>
      rw [Nat.succ_mul] at hi
      have b := back i (by omega)
      rw [e] at b
      have u := (hN (i-d) (by omega)).2
      have a := ih (i-d) (by omega) (by omega)
      have c := (spec i).2
      rw [e] at c
      have s := a.1
      unfold SuffixPow
      rw [show m.succ+3 = (m+3).succ by omega, Nat.succ_mul]
      refine ⟨by omega, ?_⟩
      intro j hj hk
      by_cases t : j+d < L.length+(K+(i-d))
      · exact a.2 j (by omega) t
      exact c.2 j (by omega) hk
  obtain ⟨i,hi,e⟩ := hd (N+M*d)
  have pos : 0 < d := by rw [← e]; exact (spec i).1
  have lo := lower pos (by omega : 1 ≤ M+3) (grow M i hi e)
  have up := (bounds (K+i)).2
  unfold val at up
  omega

-- A square at the next prefix copies both the letter and its preceding gap.
private theorem gap (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i)
    (i g : ℕ) (hg : g ≤ i)
    (free : ∀ t, i ≤ t+g → t < i → seq L t ≠ seq L i) : g < L.length := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases a : i < L.length
    · omega
    obtain ⟨p,hp,b⟩ := witness (n := i-L.length+1) hL (by decide : 1 ≤ 2) (lo _)
    have d := b.1
    have e := b.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at e
    have gp : g < p := by
      by_contra! h
      exact free (i-p) (by omega) (by omega) e
    apply ih (i-p) (by omega) (by omega)
    intro t ht hu eq
    have u := b.2 t (by omega) (by omega)
    exact free (t+p) (by omega) (by omega) (u.symm.trans (eq.trans e))

private theorem support (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i) (i : ℕ) :
    seq L i ∈ L := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases a : i < L.length
    · rw [seq, dif_pos a]
      exact List.getElem_mem _
    obtain ⟨p,hp,b⟩ := witness (n := i-L.length+1) hL (by decide : 1 ≤ 2) (lo _)
    have d := b.1
    have e := b.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at e
    rw [← e]
    exact ih _ (by omega)

private def Windows (T : List ℤ) (m : ℕ) : Prop :=
  ∀ n a : ℕ, 2 ≤ a → a ≤ m →
    ∃ j, n ≤ j ∧ j < n + T.length ∧ k (S T j) = a

-- Cropping one letter loses at most one copy.
private theorem rise (i : ℕ) : val L (i+1) ≤ val L i + 1 := by
  by_contra! bad
  have ne : S L (i+1) ≠ [] := by
    have := S_length L (i+1)
    exact List.length_pos_iff.mp (by omega)
  obtain ⟨X,Y,y,e⟩ := k_attained ne
  have hp := List.length_pos_iff.mpr y
  have b := (hasPower_iff_periodic L (i+1) _ _ hp (one_le_k ne)).mp ⟨X,Y,rfl,e⟩
  have d := b.1
  unfold val at bad
  have u := Nat.mul_le_mul_right Y.length
    (show (k (S L i)+1).succ ≤ k (S L (i+1)) from bad)
  rw [Nat.succ_mul] at u
  have a : SuffixPow L i (k (S L i)+1) Y.length :=
    ⟨by omega, fun j hj hk => b.2 j (by omega) (by omega)⟩
  exact Nat.not_succ_le_self _ (lower hp (by omega) a)

private theorem windows (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M)
    (high : Often (val L) M) : Windows L M := by
  classical
  intro n a ha am
  obtain ⟨i,hi,ei⟩ := two hL bounds n
  obtain ⟨m,hm,em⟩ := high i
  have reach (t : ℕ) (ht : i ≤ t) (hu : a ≤ val L t) : ∃ j ≥ n, val L j = a := by
    induction t with
    | zero =>
      have e : i = 0 := by omega
      subst i
      exact ⟨0,hi,by omega⟩
    | succ t ih =>
      by_cases e : val L (t+1) = a
      · exact ⟨t+1,by omega,e⟩
      have := rise (L := L) t
      apply ih
      · by_contra! h
        rw [show i = t+1 by omega] at ei
        omega
      omega
  have ex := reach m hm (by omega)
  let j := Nat.find ex
  have hj : n ≤ j ∧ val L j = a := Nat.find_spec ex
  have g := gap hL (fun t => (bounds t).1) (L.length+j) (j-n) (by omega)
  have small : j-n < L.length := by
    apply g
    intro t ht hu e
    rw [show t = L.length+(t-L.length) by omega, out, out] at e
    apply Nat.find_min ex (show t-L.length < j by omega)
    refine ⟨by omega, ?_⟩
    have u := hj.2
    unfold val at u ⊢
    omega
  exact ⟨j,hj.1,by omega,hj.2⟩

private def Short (T : List ℤ) : Prop :=
  ∀ n, 4 ≤ k (S T n) → ∀ X Y : List ℤ, Y ≠ [] →
    S T n = X ++ (List.replicate (k (S T n)) Y).flatten →
    k (S T n) * Y.length < T.length

private theorem barrier {j : ℕ} (hj : j < n) (ej : k (S L j) = 2)
    (last : ∀ i, j < i → i < n → k (S L i) ≠ 2)
    (hr : 4 ≤ r) (hp : 0 < p) (h : SuffixPow L n r p) : r*p < n-j := by
  have d := h.1
  by_cases a : j+p < n
  · by_contra! bad
    have e := h.2 (L.length+j) (by omega) (by omega)
    rw [Nat.add_assoc, out, out, ej] at e
    exact last (j+p) (by omega) a (by omega)
  have u := Nat.mul_le_mul_right p hr
  have b : SuffixPow L j 3 p := ⟨by omega, fun i hi hu => h.2 i (by omega) (by omega)⟩
  have := lower hp (by decide : 1 ≤ 3) b
  omega

private theorem shortAfter (win : Windows L M) (hm : 4 ≤ M)
    (z : ℕ) (ez : k (S L z) = 2) : Short (S L (z+1)) := by
  intro n hn X Y y e
  rw [shift] at hn e ⊢
  have last (t : ℕ) : ∃ j, z ≤ j ∧ j < z+1+t ∧ k (S L j) = 2 ∧
      ∀ i, j < i → i < z+1+t → k (S L i) ≠ 2 := by
    induction t with
    | zero => exact ⟨z,le_rfl,by omega,ez,fun i a b => by omega⟩
    | succ t ih =>
      by_cases c : k (S L (z+1+t)) = 2
      · exact ⟨z+1+t,by omega,by omega,c,fun i a b => by omega⟩
      obtain ⟨j,a,b,d,f⟩ := ih
      refine ⟨j,a,by omega,d,fun i hi hu => ?_⟩
      by_cases u : i = z+1+t
      · rwa [u]
      exact f i hi (by omega)
  obtain ⟨j,a,b,d,f⟩ := last n
  have hp := List.length_pos_iff.mpr y
  have h := (hasPower_iff_periodic L (z+1+n) _ _ hp (by omega : 1 ≤ k (S L (z+1+n)))).mp
    ⟨X,Y,rfl,e⟩
  have s := barrier b d f hn hp h
  rw [S_length]
  by_cases u : z+1+n-j ≤ L.length
  · omega
  -- The next 2 bounds the entire intervening run.
  obtain ⟨i,hi,hu,ei⟩ := win (j+1) 2 le_rfl (by omega)
  exact False.elim (f i (by omega) (by omega) ei)


private def Visible (T : List ℤ) (W : ℕ) : Prop :=
  ∀ i, 3 ≤ k (S T i) → ∃ p, 0 < p ∧ SuffixPow T i (k (S T i)) p ∧ k (S T i)*p ≤ W

private theorem compareWindow {W a b : ℕ} (vis : Visible L W)
    (lo : ∀ i, 2 ≤ val L i)
    (same : ∀ i < W, val L (a+i) = val L (b+i)) :
    val L (a+W) ≤ val L (b+W) := by
  by_cases low : val L (a+W) ≤ 2
  · exact low.trans (lo _)
  unfold val at low ⊢
  obtain ⟨p,hp,h,s⟩ := vis (a+W) (by omega)
  have eq (i : ℕ) (hi : i < W) :
      seq L (L.length+a+i) = seq L (L.length+b+i) := by
    rw [Nat.add_assoc, Nat.add_assoc L.length b, out, out]
    exact congrArg Int.ofNat (same i hi)
  apply lower (r := k (S L (a+W))) hp (by omega)
  refine ⟨by omega, ?_⟩
  intro j hj hk
  let i := j-(L.length+b)
  have e : j = L.length+b+i := by dsimp [i]; omega
  rw [e, ← eq i (by omega), Nat.add_assoc (L.length+b), ← eq (i+p) (by omega),
    ← Nat.add_assoc (L.length+a)]
  exact h.2 _ (by omega) (by omega)

-- Equal output windows propagate forever, contradicting the global cap.
private theorem invisible (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M)
    (W : ℕ) (vis : Visible L W) : False := by
  let f : ℕ → Fin W → Fin (M+1) := fun i j =>
    ⟨val L (i+j.val), Nat.lt_succ_of_le (bounds _).2⟩
  have collision : ∃ a b, a < b ∧ f a = f b := by
    by_contra! bad
    have inj : Function.Injective f := by
      intro i j e
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (bad i j h e)
      · exact h
      exact False.elim (bad j i h e.symm)
    haveI : Finite ℕ := Finite.of_injective f inj
    exact not_finite ℕ
  obtain ⟨a,b,lt,e⟩ := collision
  have same (t : ℕ) : val L (a+t) = val L (b+t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases c : t < W
      · exact congrArg Fin.val (congrFun e ⟨t,c⟩)
      have prev (i : ℕ) (hi : i < W) :
          val L (a+(t-W)+i) = val L (b+(t-W)+i) := by
        rw [Nat.add_assoc, Nat.add_assoc b]
        exact ih _ (by omega)
      have u := compareWindow vis (fun i => (bounds i).1) prev
      have v := compareWindow (a := b+(t-W)) (b := a+(t-W)) vis
        (fun i => (bounds i).1) (fun i hi => (prev i hi).symm)
      rw [show a+(t-W)+W = a+t by omega, show b+(t-W)+W = b+t by omega] at u v
      exact le_antisymm u v
  let d := b-a
  let n := a+(M+1)*d
  have h : SuffixPow L n (M+1) d := by
    unfold n
    refine ⟨by omega, ?_⟩
    intro i hi hu
    let t := i-(L.length+a)
    have x : i = L.length+(a+t) := by dsimp [t]; omega
    have y : i+d = L.length+(b+t) := by dsimp [d]; omega
    rw [y,x,out,out]
    exact congrArg Int.ofNat (same t)
  have big := lower (by dsimp [d]; omega : 0 < d) (by omega) h
  exact Nat.not_succ_le_self M (big.trans (bounds n).2)

private theorem highCube (hL : L ≠ []) (sh : Short L) (hn : 4 ≤ k (S L n)) :
    ∃ p, 0 < p ∧ SuffixPow L n (k (S L n)) p ∧ k (S L n)*p < L.length := by
  obtain ⟨X,Y,hy,e⟩ := k_attained (S_ne_nil hL n)
  have hp := List.length_pos_iff.mpr hy
  exact ⟨_,hp,(hasPower_iff_periodic L n _ _ hp (one_le_k (S_ne_nil hL n))).mp
    ⟨X,Y,rfl,e⟩, sh n hn X Y hy e⟩

private theorem large (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M)
    (sh : Short L) (B : ℕ) :
    ∃ n, k (S L n) = 3 ∧ ¬ ∃ p, 0 < p ∧ SuffixPow L n 3 p ∧ p ≤ B := by
  by_contra bad
  apply invisible bounds (L.length+3*B)
  intro i hi
  by_cases e : k (S L i) = 3
  · have ex : ∃ p, 0 < p ∧ SuffixPow L i 3 p ∧ p ≤ B := by
      by_contra h
      exact bad ⟨i,e,h⟩
    obtain ⟨p,hp,u,v⟩ := ex
    rw [e]
    exact ⟨_,hp,u,by omega⟩
  obtain ⟨p,hp,u,v⟩ := highCube (n := i) hL sh (by omega)
  exact ⟨p,hp,u,by omega⟩


private theorem records (hL : L ≠ []) (hm : 4 ≤ M)
    (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M)
    (win : Windows L M) (sh : Short L) :
    ∀ B : ℕ, ∃ (n : ℕ) (X Y : List ℤ),
      B < Y.length ∧ Y.head? = some 2 ∧ (M : ℤ) ∈ Y ∧
      k (S L n) = 3 ∧ S L n = X ++ (List.replicate 3 Y).flatten ∧
      (∀ U V : List ℤ, V ≠ [] →
        S L n = U ++ (List.replicate 3 V).flatten → Y.length ≤ V.length) ∧
      (∀ i < n, k (S L i) = 3 →
        ∃ U V : List ℤ, V ≠ [] ∧ V.length < Y.length ∧
          S L i = U ++ (List.replicate 3 V).flatten) := by
  classical
  intro B
  have ex := large hL bounds sh (B+L.length)
  let n := Nat.find ex
  have hn : k (S L n) = 3 ∧ ¬ ∃ p, 0 < p ∧ SuffixPow L n 3 p ∧ p ≤ B+L.length :=
    Nat.find_spec ex
  have cubes := witness (n := n) hL (by decide : 1 ≤ 3) hn.1.ge
  let p := Nat.find cubes
  have sp : 0 < p ∧ SuffixPow L n 3 p := Nat.find_spec cubes
  have hp := sp.1
  have len := sp.2.1
  have big : B+L.length < p := by
    by_contra! h
    exact hn.2 ⟨p,hp,sp.2,h⟩
  have prev (i : ℕ) (hi : i < n) (ei : k (S L i) = 3) :
      ∃ q, 0 < q ∧ SuffixPow L i 3 q ∧ q < p := by
    have u : ∃ q, 0 < q ∧ SuffixPow L i 3 q ∧ q ≤ B+L.length := by
      by_contra bad
      exact Nat.find_min ex hi ⟨ei,bad⟩
    obtain ⟨q,hq,a,b⟩ := u
    exact ⟨q,hq,a,by omega⟩
  have first : k (S L (n-p)) = 2 := by
    have lo : 2 ≤ k (S L (n-p)) := (bounds _).1
    by_contra bad
    have earlier : ∃ q, 0 < q ∧ SuffixPow L (n-p) 3 q ∧ q < p := by
      by_cases e : k (S L (n-p)) = 3
      · exact prev _ (by omega) e
      have h : 4 ≤ k (S L (n-p)) := by omega
      obtain ⟨q,hq,a,b⟩ := highCube hL sh h
      have u := Nat.mul_le_mul_right q h
      exact ⟨q,hq,⟨by omega,fun j hj hk => a.2 j (by omega) hk⟩,by omega⟩
    obtain ⟨q,hq,a,b⟩ := earlier
    exact Nat.find_min cubes b ⟨hq,descent sp.2 (by omega) a b⟩
  obtain ⟨X,Y,ly,e⟩ := (hasPower_iff_periodic L n 3 p hp (by decide)).mpr sp.2
  have read (j : ℕ) (hj : j < Y.length) :
      (k (S L (n-p+j)) : ℤ) = Y[j] := by
    have u := lastBlock e (by decide) j hj
    rw [S_length, ly, show L.length+n-p+j = L.length+(n-p+j) by omega,
      agree L n _ (by omega), out] at u
    exact u
  refine ⟨n,X,Y,by omega,?_,?_,hn.1,e,?_,?_⟩
  · have u := read 0 (by omega)
    rw [Nat.add_zero,first] at u
    cases Y with
    | nil => simp at ly; omega
    | cons x xs => simpa using congrArg some u.symm
  · obtain ⟨i,hi,hu,ei⟩ := win (n-p) M (by omega) le_rfl
    have u := read (i-(n-p)) (by omega)
    rw [show n-p+(i-(n-p)) = i by omega,ei] at u
    rw [u]
    exact List.getElem_mem _
  · intro U V hv ev
    rw [ly]
    have v := List.length_pos_iff.mpr hv
    exact Nat.find_min' cubes ⟨v,(hasPower_iff_periodic L n 3 _ v (by decide)).mp ⟨U,V,rfl,ev⟩⟩
  · intro i hi ei
    obtain ⟨q,hq,a,b⟩ := prev i hi ei
    obtain ⟨U,V,l,v⟩ := (hasPower_iff_periodic L i 3 q hq (by decide)).mpr a
    exact ⟨U,V,List.length_pos_iff.mp (by omega),by omega,v⟩

private theorem boundSeed (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i) :
    ∃ B, ∀ i, val L i ≤ B := by
  let A := (L.map Int.toNat).toFinset
  have mem (i : ℕ) : val L i ∈ A := by
    have h := support hL lo (L.length+i)
    rw [out] at h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,by simp [val]⟩)
  have ne : A.Nonempty := ⟨_,mem 0⟩
  exact ⟨A.max' ne, fun i => A.le_max' _ (mem i)⟩

private theorem transfer {T : List ℤ} {j : ℕ}
    (same : ∀ m, k (S T m) = k (S L (j+m))) (h : Often (val L) M) :
    Often (val T) M := by
  intro N
  obtain ⟨i,hi,e⟩ := h (j+N)
  refine ⟨i-j,by omega,?_⟩
  unfold val
  rw [same,show j+(i-j) = i by omega]
  exact e

end Helpers

theorem main : H1 → H2 →
    OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2.H2 := by
  classical
  intro four more L hL never
  by_contra bad
  have lo (i : ℕ) : 2 ≤ val L i := by
    have := one_le_k (S_ne_nil hL i)
    have h := never i
    unfold val
    omega
  obtain ⟨B,hB⟩ := boundSeed hL lo
  obtain ⟨M,N,high,tail⟩ := peak (val L) B hB
  have hm : 4 ≤ M := by
    by_contra! h
    apply bad
    exact ⟨N,fun i hi => (tail i hi).2.trans (by omega)⟩
  let A := fun x : ℤ => 2 ≤ x ∧ x ≤ (M : ℤ)
  have good (i : ℕ) (hi : N ≤ i) : A (k (S L i) : ℤ) := by
    have u := lo i
    have v := (tail i hi).2
    unfold val at u v
    dsimp [A]
    omega
  obtain ⟨j,U,hj,hU,alphabet,same⟩ := restart A L hL N good
  have bounds (i : ℕ) : 2 ≤ val U i ∧ val U i ≤ M := by
    unfold val
    rw [same]
    exact ⟨lo _,(tail _ (by omega : N ≤ j+i)).2⟩
  have top := transfer same high
  obtain ⟨z,_,ez⟩ := two hU bounds 0
  let T := S U (z+1)
  have ht : T ≠ [] := S_ne_nil hU _
  have eq (i : ℕ) : k (S T i) = k (S U (z+1+i)) := congrArg k (shift U _ _)
  have bt (i : ℕ) : 2 ≤ val T i ∧ val T i ≤ M := by
    unfold val
    rw [eq]
    exact bounds _
  have atT (x : ℤ) (hx : x ∈ T) : A x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    change A ((S U (z+1))[i]'hi)
    rw [seq_eq_getElem]
    exact alphabet _ (support hU (fun t => (bounds t).1) i)
  have win := windows ht bt (transfer eq top)
  have sh : Short T := shortAfter (windows hU bounds top) hm z ez
  have recs := records ht hm bt win sh
  by_cases e : M = 4
  · exact four M T e ht atT bt win sh recs
  exact more M T (by omega) ht atT bt win sh recs

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2_H2_R1
