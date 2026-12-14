import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R2

/-!
Seven colours suffice for simple graphs of maximum degree five.

The proof uses the marked matching and deletion ideas of Peiwei Wu and Qian Peng,
Total eight-coloring of graphs of maximum degree at most six, sections 2-5,
https://hexagonmath.org/pdf/2612.00547v2. Here three matching colours suffice.
We obtain them by pairing alternating path ends in a Vizing colouring. Removing
five-cliques first makes all deletion vertices independent and separates them
from the vertices missed by a matching. This allows a direct cycle argument
with four colours, contracting two successive edges at each deletion vertex.
-/

/- The fan argument for edge coloring. -/

namespace Seven
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

structure EC (G : SimpleGraph V) where
  c : V → V → Fin 6
  symm : ∀ x y, c x y = c y x
  inj : ∀ {x y z}, G.Adj x y → G.Adj x z → c x y = c x z → y = z

namespace EC
variable (C : EC G)

def Miss (x : V) (a : Fin 6) : Prop := ∀ y, G.Adj x y → C.c x y ≠ a

def pair (a b : Fin 6) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (C.c x y = a ∨ C.c x y = b)
  symm := ⟨by
    rintro x y ⟨h, e⟩
    exact ⟨h.symm, by rwa [C.symm]⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

theorem swap (a b : Fin 6) (S : Set V) [DecidablePred (· ∈ S)]
    (hS : ∀ x y, x ∈ S → (C.pair a b).Adj x y → y ∈ S) :
    ∃ D : EC G, ∀ x y, G.Adj x y → D.c x y = if x ∈ S then Equiv.swap a b (C.c x y)
      else C.c x y := by
  classical
  let f (x y : V) := if x ∈ S then Equiv.swap a b (C.c x y) else C.c x y
  have hsymm (x y : V) (h : G.Adj x y) : f x y = f y x := by
    by_cases hpair : C.c x y = a ∨ C.c x y = b
    · have h' : (C.pair a b).Adj x y := ⟨h,hpair⟩
      have e : x ∈ S ↔ y ∈ S := ⟨fun k => hS x y k h', fun k => hS y x k h'.symm⟩
      simp only [f, e, C.symm y x]
    · push Not at hpair
      simp [f, C.symm y x, Equiv.swap_apply_of_ne_of_ne hpair.1 hpair.2]
  refine ⟨⟨fun x y => if G.Adj x y then f x y else 0, ?_, ?_⟩, ?_⟩
  · intro x y
    by_cases h : G.Adj x y
    · simpa only [if_pos h, if_pos h.symm] using hsymm x y h
    · simp [h, show ¬G.Adj y x from fun e => h e.symm]
  · intro x y z hy hz he
    simp only [if_pos hy, if_pos hz, f] at he
    split_ifs at he
    · exact C.inj hy hz ((Equiv.swap a b).injective he)
    · exact C.inj hy hz he

  · intro x y h
    exact if_pos h

lemma no_three [Fintype V] {a b : Fin 6} {x y z : V}
    (xy : (C.pair a b).Reachable x y) (xz : (C.pair a b).Reachable x z)
    (mx : C.Miss x a) (my : C.Miss y b) (mz : C.Miss z b)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  classical
  let K := (C.pair a b).connectedComponentMk x
  let u : K := ⟨x, rfl⟩
  let v : K := ⟨y, ConnectedComponent.sound xy.symm⟩
  let w : K := ⟨z, ConnectedComponent.sound xz.symm⟩
  have uv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
  have uw : u ≠ w := fun h => hxz (congrArg Subtype.val h)
  have vw : v ≠ w := fun h => hyz (congrArg Subtype.val h)
  let A : Finset K := {u,v,w}
  have hA : A.card = 3 := by simp [A, uv, uw, vw]
  let B := K.toSimpleGraph
  have small (t : K) : B.degree t + (if t ∈ A then 1 else 0) ≤ 2 := by
    let f (p : K) := C.c t.val p.val
    let F := (B.neighborFinset t).image f
    have hf : F.card = B.degree t := by
      unfold F
      rw [Finset.card_image_of_injOn, card_neighborFinset_eq_degree]
      intro p hp q hq he
      have ap : (C.pair a b).Adj t.val p.val := (B.mem_neighborFinset _ _).mp hp
      have aq : (C.pair a b).Adj t.val q.val := (B.mem_neighborFinset _ _).mp hq
      exact Subtype.ext (C.inj ap.1 aq.1 he)
    have hh {d : Fin 6} (hd : d ∈ F) :
        (d = a ∨ d = b) ∧ ¬ C.Miss t.val d := by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
      have ap : (C.pair a b).Adj t.val p.val := (B.mem_neighborFinset _ _).mp hp
      exact ⟨ap.2, fun h => h _ ap.1 rfl⟩
    rw [← hf]
    by_cases h : t ∈ A
    · rw [if_pos h]
      suffices F.card ≤ 1 by omega
      apply Finset.card_le_one.mpr
      intro d hd e he
      obtain ⟨hd, hd'⟩ := hh hd
      obtain ⟨he, he'⟩ := hh he
      have hm : C.Miss t.val a ∨ C.Miss t.val b := by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact Or.inl mx
        · exact Or.inr my
        · exact Or.inr mz
      grind
    · rw [if_neg h, add_zero]
      have hs : F ⊆ {a,b} := fun d hd => by simpa using (hh hd).1
      exact (Finset.card_le_card hs).trans Finset.card_le_two
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => small t)
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      hA, B.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hh
  have hn : Nat.card K ≤ Nat.card B.edgeSet + 1 :=
    K.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hn
  omega

inductive Fan (L : EC G) (x y : V) : V → Prop where
  | base : Fan L x y y
  | step {v w : V} : Fan L x y v → G.Adj x w → L.Miss v (L.c x w) → Fan L x y w

def Star (x y t : V) (a : Fin 6) (f : V → Fin 6) : Prop :=
  (∀ v, (v = y ∨ G.Adj x v) → v ≠ t → f v ≠ a ∧
    ∀ u, G.Adj v u → u ≠ x → f v ≠ C.c v u) ∧
  (∀ v w, (v = y ∨ G.Adj x v) → (w = y ∨ G.Adj x w) → v ≠ t → w ≠ t →
    f v = f w → v = w)

lemma recolor {x y z : V} {a : Fin 6} (h : C.Fan x y z) (ha : C.Miss x a)
    (T : Set V) : ∃ (t : V) (f : V → Fin 6), (t = z ∨ t ∈ T) ∧ C.Star x y t a f ∧
        ∀ u ∈ T, f u = C.c x u := by
  classical
  induction h generalizing T with
  | base =>
    refine ⟨y, C.c x, Or.inl rfl, ⟨?_, ?_⟩, fun u _ => rfl⟩
    · intro v hv hvy
      have hv := hv.resolve_left hvy
      refine ⟨ha _ hv, fun u hu hux he => hux (C.inj hu hv.symm ?_)⟩
      rw [C.symm v x, he]
    · intro v w hv hw hvy hwy
      exact C.inj (hv.resolve_left hvy) (hw.resolve_left hwy)
  | @step v w _ hw hmiss ih =>
    obtain ⟨t, f, ht, st, heq⟩ := ih (insert w T)
    by_cases done : t = w ∨ t ∈ T
    · exact ⟨t, f, done, st, fun u hu => heq u (Set.mem_insert_of_mem w hu)⟩
    have tv : t = v := ht.resolve_right (by simpa using done)
    subst t
    have vw : v ≠ w := fun h => done (Or.inl h)
    have ew : f w = C.c x w := heq w (Set.mem_insert _ _)
    refine ⟨w, fun u => if u = v then C.c x w else f u, Or.inl rfl, ⟨?_, ?_⟩, ?_⟩
    · intro u hu huw
      dsimp only
      split_ifs with huv
      · subst u
        exact ⟨ha _ hw, fun t ht _ => (hmiss _ ht).symm⟩
      · exact st.1 u hu huv
    · intro p q hp hq hpw hqw e
      dsimp only at e
      split_ifs at e with pv qv qv
      · exact pv.trans qv.symm
      · exact (hqw (st.2 q w hq (Or.inr hw) qv vw.symm (e.symm.trans ew.symm))).elim
      · exact (hpw (st.2 p w hp (Or.inr hw) pv vw.symm (e.trans ew.symm))).elim
      · exact st.2 p q hp hq pv qv e
    · intro u hu
      dsimp only
      rw [if_neg (show u ≠ v from fun e => done (Or.inr (e ▸ hu)))]
      exact heq u (Set.mem_insert_of_mem w hu)

lemma fan_end {x y z : V} {a : Fin 6} {H : SimpleGraph V}
    (hmain : ∀ v, H.Adj x v → v = y ∨ G.Adj x v)
    (hoff : ∀ v w, H.Adj v w → v ≠ x → w ≠ x → G.Adj v w)
    (h : C.Fan x y z) (ha : C.Miss x a) (hz : C.Miss z a) :
    Nonempty (EC H) := by
  classical
  obtain ⟨t, f, ht, st, _⟩ := C.recolor h ha ∅
  have tz : t = z := ht.resolve_right (Set.notMem_empty t)
  subst t
  let F (v : V) := if v = z then a else f v
  have inj {v w : V} (hv : H.Adj x v) (hw : H.Adj x w) (e : F v = F w) : v = w := by
    dsimp [F] at e
    split_ifs at e with hvz hwz hwz
    · exact hvz.trans hwz.symm
    · exact ((st.1 _ (hmain _ hw) hwz).1 e.symm).elim
    · exact ((st.1 _ (hmain _ hv) hvz).1 e).elim
    · exact st.2 _ _ (hmain _ hv) (hmain _ hw) hvz hwz e
  have ne {v w : V} (hv : H.Adj v x) (hw : H.Adj v w) (hwx : w ≠ x) :
      F v ≠ C.c v w := by
    have hw' := hoff v w hw hv.ne hwx
    dsimp [F]
    split_ifs with hvz
    · subst v
      exact (hz _ hw').symm
    · exact (st.1 _ (hmain _ hv.symm) hvz).2 _ hw' hwx
  refine ⟨⟨fun v w => if v = x then F w else if w = x then F v else C.c v w, ?_, ?_⟩⟩
  · intro v w
    by_cases h : v = x
    · subst v
      simp
      exact fun h => congrArg F h
    by_cases h' : w = x
    · subst w
      simp [h]
    · simp [h, h', C.symm v w]
  · intro v w u hw hu e
    by_cases hv : v = x
    · subst v
      simp only at e
      exact inj hw hu e
    simp only [if_neg hv] at e
    split_ifs at e with hwx hux hux
    · exact hwx.trans hux.symm
    · subst w
      exact (ne hw hu hux e).elim
    · subst u
      exact (ne hu hw hwx e.symm).elim
    · exact C.inj (hoff _ _ hw hv hwx) (hoff _ _ hu hv hux) e

lemma fan_chain {x y z : V} {a b : Fin 6} {H : SimpleGraph V}
    (hmain : ∀ v, H.Adj x v → v = y ∨ G.Adj x v)
    (hoff : ∀ v w, H.Adj v w → v ≠ x → w ≠ x → G.Adj v w)
    (hn : ¬ Nonempty (EC H)) (h : C.Fan x y z)
    (ha : C.Miss x a) (hz : C.Miss z b) :
    (C.pair a b).Reachable x z := by
  classical
  let S := {v | ¬ (C.pair a b).Reachable x v}
  have hx : x ∉ S := fun h => h Reachable.rfl
  have hS (u v : V) (hu : u ∈ S) (huv : (C.pair a b).Adj u v) : v ∈ S :=
    fun h => hu (h.trans huv.symm.reachable)
  obtain ⟨D, hD⟩ := C.swap a b S hS
  have eqx (v : V) (hv : G.Adj x v) : D.c x v = C.c x v := by
    rw [hD _ _ hv, if_neg hx]
  have hda : D.Miss x a := fun v hv => by rw [eqx v hv]; exact ha v hv
  have swapend (u : V) (hu : D.Fan x y u) (huS : u ∈ S) (hm : C.Miss u b) : False := by
    apply hn
    refine D.fan_end hmain hoff hu hda ?_
    intro v hv he
    rw [hD u v hv, if_pos huS, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at he
    exact hm v hv he
  have move (v : V) (hv : C.Fan x y v) : D.Fan x y v := by
    induction hv with
    | base => exact .base
    | @step p q _ hq hmiss ih =>
      refine .step ih hq ?_
      intro t ht e
      rw [eqx _ hq, hD p t ht] at e
      split_ifs at e with hp
      · have hc : C.c x q ≠ b := fun h' => swapend p ih hp (h' ▸ hmiss)
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (ha q hq) hc] at e
        exact hmiss t ht e
      · exact hmiss t ht e
  exact Classical.byContradiction fun h' => swapend z (move z h) h' hz

lemma vizing_aux [Fintype V] : ∀ [DecidableRel G.Adj], (∀ x, G.degree x ≤ 5) →
    Nonempty (EC G) := by
  classical
  induction G using WellFoundedLT.induction with
  | ind H ih =>
    intro inst h
    by_cases he : ∃ x y, H.Adj x y
    case neg =>
      exact ⟨⟨fun _ _ => 0, fun _ _ => rfl, fun {_ _ _} h' _ _ =>
        (he ⟨_, _, h'⟩).elim⟩⟩
    obtain ⟨x,y,hxy⟩ := he
    let B := H.deleteEdges {s(x,y)}
    have hxy' : ¬ B.Adj x y := fun h' => (deleteEdges_adj.mp h').2 (Set.mem_singleton _)
    have hle : B ≤ H := deleteEdges_le _
    have hlt : B < H := lt_of_le_not_ge hle (fun h' => hxy' (h' hxy))
    have hB : ∀ v, B.degree v ≤ 5 := fun v => (B.degree_le_of_le hle).trans (h v)
    obtain ⟨D⟩ := ih B hlt hB
    have hmain (v : V) (hv : H.Adj x v) : v = y ∨ B.Adj x v := by
      by_cases h' : v = y
      · exact .inl h'
      · right
        exact deleteEdges_adj.mpr ⟨hv, by simp [h', hxy.ne]⟩
    have hoff (v w : V) (hv : H.Adj v w) (hvx : v ≠ x) (hwx : w ≠ x) :
        B.Adj v w :=
      deleteEdges_adj.mpr ⟨hv, by simp [hvx, hwx]⟩
    have hm (v : V) : ∃ d, D.Miss v d := by
      obtain ⟨d,hd⟩ :=
        OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R2.exists_not_mem_fin
          ((B.neighborFinset v).image (D.c v)) (by
            apply lt_of_le_of_lt Finset.card_image_le
            rw [card_neighborFinset_eq_degree]
            exact Nat.lt_succ_of_le (hB v))
      exact ⟨d, fun w hw e => hd (Finset.mem_image.mpr ⟨w, (B.mem_neighborFinset _ _).mpr hw, e⟩)⟩
    choose f hf using hm
    by_contra hn
    have key (v : V) (hv : D.Fan x y v) :
        ∃ w, B.Adj x w ∧ D.c x w = f v := by
      by_contra! hmiss
      exact hn (D.fan_end hmain hoff hv hmiss (hf v))
    choose! g hg using key
    let T := Finset.univ.filter (D.Fan x y)
    have mem (v : V) : v ∈ T ↔ D.Fan x y v := by simp [T]
    have hy : y ∈ T := (mem y).mpr .base
    have lt : (T.erase y).card < T.card := Finset.card_erase_lt_of_mem hy
    have maps : Set.MapsTo g ↑T ↑(T.erase y) := by
      intro v hv
      have hv' := (mem v).mp hv
      obtain ⟨hv1, hv2⟩ := hg v hv'
      exact Finset.mem_erase.mpr ⟨fun h' => hxy' (h' ▸ hv1),
        (mem _).mpr (.step hv' hv1 (by rw [hv2]; exact hf v))⟩
    obtain ⟨p,hp,q,hq,hpq,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to lt maps
    have hp := (mem p).mp hp
    have hq := (mem q).mp hq
    have eq' : f p = f q := by rw [← (hg p hp).2, ← (hg q hq).2, eq]
    have hxv (v : V) (hv : D.Fan x y v) : x ≠ v := by
      cases hv with
      | base => exact hxy.ne
      | step _ hv _ => exact hv.ne
    have hp' : D.Miss p (f q) := by rw [← eq']; exact hf p
    exact D.no_three (D.fan_chain hmain hoff hn hp (hf x) hp')
      (D.fan_chain hmain hoff hn hq (hf x) (hf q)) (hf x) hp' (hf q)
      (hxv p hp) (hxv q hq) hpq

end EC

theorem exists_ec [Fintype V] [DecidableRel G.Adj] (h : ∀ x, G.degree x ≤ 5) :
    ∃ C : EC G, ∀ ⦃x y⦄, G.Adj x y → C.Miss x 0 → ¬ C.Miss y 0 := by
  classical
  obtain ⟨C⟩ := EC.vizing_aux h
  let F (D : EC G) := Finset.univ.filter (fun v => D.Miss v 0)
  let A := Finset.univ.filter (fun T : Finset V => ∃ D : EC G, F D = T)
  have mem (D : EC G) : F D ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, D, rfl⟩
  obtain ⟨T, hT, ht⟩ := Finset.exists_min_image A Finset.card ⟨F C, mem C⟩
  obtain ⟨D,rfl⟩ := (Finset.mem_filter.mp hT).2
  refine ⟨D, ?_⟩
  intro x y hxy hx hy
  let P (u v : V) := (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  let _ : DecidableRel P := fun u v => Classical.propDecidable _
  have vert (u v : V) (e : P u v) : D.Miss u 0 := by
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact hx
    · exact hy
  let E : EC G := {
    c := fun u v => if P u v then 0 else D.c u v
    symm := by
      intro u v
      have hp : P u v ↔ P v u := by unfold P; tauto
      simp only [hp,D.symm u v]
    inj := by
      intro u v w hv hw he
      split_ifs at he with pv pw pw
      · unfold P at pv pw
        grind
      · exact (vert _ _ pv w hw he.symm).elim
      · exact (vert _ _ pw v hv he).elim
      · exact D.inj hv hw he }
  have ss : F E ⊂ F D := by
    refine ⟨?_, ?_⟩
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro v hv he
      exact hu' _ hv (by simp [E, he])
    · intro hsub
      have ee := (Finset.mem_filter.mp (hsub (show x ∈ F D from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))).2
      exact ee y hxy (by simp [E, show P x y from .inl ⟨rfl,rfl⟩])
  exact (Finset.card_lt_card ss).not_ge (ht _ (mem E))

end Seven

/- Pairing the endpoints of alternating paths to avoid common missed colours. -/

namespace Astra.Pairing
open SimpleGraph
variable {V : Type}

abbrev Match (A : SimpleGraph V) := ∀ ⦃x y z⦄, A.Adj x y → A.Adj x z → y = z
abbrev Miss (A : SimpleGraph V) (x : V) := ∀ y, ¬ A.Adj x y

/- Choose a set meeting every edge of the first matching while avoiding the second.
Eliminate a pair, joining its two forbidden neighbours to each other. -/
set_option maxHeartbeats 1500000 in
lemma transversalOn (U : Finset V) {P Q : SimpleGraph V} (hp : Match P) (hq : Match Q) :
    ∃ S : V → Prop, (∀ x, S x → x ∈ U) ∧
      (∀ x y, x ∈ U → y ∈ U → P.Adj x y → S x ∨ S y) ∧
      (∀ x y, Q.Adj x y → S x → ¬ S y) := by
  classical
  induction U using Finset.strongInduction generalizing Q with
  | H U ih =>
    by_cases h : ∃ x y, x ∈ U ∧ y ∈ U ∧ P.Adj x y
    · obtain ⟨x,y,hx,hy,hxy⟩ := h
      have nxy := hxy.ne
      let U' := (U.erase x).erase y
      let Q' : SimpleGraph V := {
        Adj := fun a b => a ∈ U' ∧ b ∈ U' ∧
          (Q.Adj a b ∨ Q.Adj a x ∧ Q.Adj b y ∨ Q.Adj a y ∧ Q.Adj b x)
        symm := ⟨by
          rintro a b ⟨ha,hb,ab | ⟨ax,by'⟩ | ⟨ay,bx⟩⟩
          · exact ⟨hb,ha,.inl ab.symm⟩
          · exact ⟨hb,ha,.inr (.inr ⟨by',ax⟩)⟩
          · exact ⟨hb,ha,.inr (.inl ⟨bx,ay⟩)⟩⟩
        loopless := ⟨by
          rintro a ⟨_,_,aa | ⟨ax,ay⟩ | ⟨ay,ax⟩⟩
          · exact aa.ne rfl
          · exact nxy (hq ax ay)
          · exact nxy (hq ax ay)⟩ }
      have mq : Match Q' := by
        rintro a b c ⟨_,hb,ab⟩ ⟨_,hc,ac⟩
        have eb := Finset.mem_erase.mp hb
        have ec := Finset.mem_erase.mp hc
        have bx := (Finset.mem_erase.mp eb.2).1
        have cx := (Finset.mem_erase.mp ec.2).1
        rcases ab with ab | ⟨ax,by'⟩ | ⟨ay,bx'⟩ <;> rcases ac with ac | ⟨ax',cy⟩ | ⟨ay',cx'⟩
        · exact hq ab ac
        · exact (bx (hq ab ax')).elim
        · exact (eb.1 (hq ab ay')).elim
        · exact (cx (hq ac ax)).elim
        · exact hq by'.symm cy.symm
        · exact (nxy (hq ax ay')).elim
        · exact (ec.1 (hq ac ay)).elim
        · exact (nxy (hq ax' ay)).elim
        · exact hq bx'.symm cx'.symm
      have hsub : U' ⊂ U := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hx)
      obtain ⟨S,sub,hit,ind⟩ := ih U' hsub mq
      obtain ⟨z,hz,hfree⟩ : ∃ z, (z = x ∨ z = y) ∧ ∀ a, S a → ¬Q.Adj a z := by
        by_cases hz : ∀ a, S a → ¬Q.Adj a x
        · exact ⟨x,.inl rfl,hz⟩
        push Not at hz
        obtain ⟨a,ha,ax⟩ := hz
        exact ⟨y,.inr rfl,fun b hb by' =>
          ind a b ⟨sub a ha, sub b hb, .inr (.inl ⟨ax,by'⟩)⟩ ha hb⟩
      refine ⟨fun a => a = z ∨ S a, ?_, ?_, ?_⟩
      · rintro a (rfl | ha)
        · rcases hz with rfl | rfl
          · exact hx
          · exact hy
        · exact hsub.1 (sub a ha)
      · intro a b ha hb ab
        by_cases ax : a = x
        · subst a
          have := hp ab hxy
          subst b
          exact hz.symm.imp (fun h => .inl h.symm) (fun h => .inl h.symm) |>.symm
        by_cases ay : a = y
        · subst a
          have := hp ab hxy.symm
          subst b
          exact hz.imp (fun h => .inl h.symm) (fun h => .inl h.symm) |>.symm
        have bx : b ≠ x := fun h => ay (hp ab.symm (h.symm ▸ hxy))
        have by' : b ≠ y := fun h => ax (hp ab.symm (h.symm ▸ hxy.symm))
        exact (hit a b (by simp [U',ax,ay,ha]) (by simp [U',bx,by',hb]) ab).imp Or.inr Or.inr
      · rintro a b ab (rfl | ha) (rfl | hb)
        · exact ab.ne rfl
        · exact hfree b hb ab.symm
        · exact hfree a ha ab
        · exact ind a b ⟨sub a ha, sub b hb, .inl ab⟩ ha hb
    · exact ⟨fun _ => False, fun _ f => f.elim,
        fun a b ha hb ab => (h ⟨a,b,ha,hb,ab⟩).elim, fun _ _ _ f => f.elim⟩

variable [Fintype V]

lemma transversal {P Q : SimpleGraph V} (hp : Match P) (hq : Match Q) :
    ∃ S : V → Prop, (∀ x y, P.Adj x y → S x ∨ S y) ∧
      (∀ x y, Q.Adj x y → S x → ¬ S y) := by
  obtain ⟨S,_,hit,ind⟩ := transversalOn Finset.univ hp hq
  exact ⟨S,fun x y => hit x y (Finset.mem_univ _) (Finset.mem_univ _),ind⟩

/-- In any component of the union of two matchings at most two vertices can be
endpoints. Count using the connected graph edge bound. -/
lemma fewEnds {A B : SimpleGraph V} (ha : Match A) (hb : Match B)
    (c : (A ⊔ B).ConnectedComponent) :
    Nat.card {x : c // Miss A x.val ∨ Miss B x.val} ≤ 2 := by
  classical
  let G := c.toSimpleGraph
  let ends : c → Prop := fun x => Miss A x.val ∨ Miss B x.val
  have small (x : c) (T : SimpleGraph V) (ht : Match T) :
      (Finset.univ.filter (fun y : c => T.Adj x.val y.val)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha' b hb'
    exact Subtype.ext (ht (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2)
  have bound (x : c) : G.degree x + (if ends x then 1 else 0) ≤ 2 := by
    let U (T : SimpleGraph V) := Finset.univ.filter (fun y : c => T.Adj x.val y.val)
    have incl : G.neighborFinset x ⊆ U A ∪ U B := by
      intro y hy
      have h : A.Adj x.val y.val ∨ B.Adj x.val y.val := (G.mem_neighborFinset x y).mp hy
      simpa [U] using h
    have le : G.degree x ≤ (U A).card + (U B).card :=
      (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
    have ua : (U A).card ≤ 1 := small x A ha
    have ub : (U B).card ≤ 1 := small x B hb
    split
    · next h =>
      rcases h with h | h
      · have e : (U A).card = 0 := by simp [U,h]
        omega
      · have e : (U B).card = 0 := by simp [U,h]
        omega
    · omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, edgeFinset_card] at h
  simp only [Nat.cast_id] at h
  have hc : Nat.card c ≤ Nat.card G.edgeSet + 1 :=
    c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  change Nat.card {x : c // ends x} ≤ 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

lemma pairEnds {A B : SimpleGraph V} (ha : Match A) (hb : Match B)
    (hab : ∀ x, Miss A x → ¬ Miss B x) :
    ∃ P : SimpleGraph V, Match P ∧ (∀ x y, P.Adj x y → Miss A x ∨ Miss B x) ∧
      (∀ x y, (A ⊔ B).connectedComponentMk x = (A ⊔ B).connectedComponentMk y →
        Miss A x → Miss B y → P.Adj x y) := by
  classical
  let k := (A ⊔ B).connectedComponentMk
  let P : SimpleGraph V := {
    Adj := fun x y => k x = k y ∧
      (Miss A x ∧ Miss B y ∨ Miss B x ∧ Miss A y)
    symm := ⟨by
      rintro x y ⟨h, ⟨a,b⟩ | ⟨b,a⟩⟩
      · exact ⟨h.symm,.inr ⟨b,a⟩⟩
      · exact ⟨h.symm,.inl ⟨a,b⟩⟩⟩
    loopless := ⟨by
      rintro x ⟨_, ⟨a,b⟩ | ⟨b,a⟩⟩ <;> exact hab x a b⟩ }
  have ends (x y : V) (h : P.Adj x y) : Miss A x ∨ Miss B x :=
    h.2.imp And.left And.left
  refine ⟨P, ?_, ends, fun x y h a b => ⟨h,.inl ⟨a,b⟩⟩⟩
  intro x y z xy xz
  by_contra yz
  let c := k x
  let E := {a : c // Miss A a.val ∨ Miss B a.val}
  let u : E := ⟨⟨x,rfl⟩, ends x y xy⟩
  let v : E := ⟨⟨y,xy.1.symm⟩, ends y x xy.symm⟩
  let w : E := ⟨⟨z,xz.1.symm⟩, ends z x xz.symm⟩
  have vw : v ≠ w := fun h => yz (congrArg (fun e : E => e.val.val) h)
  have uv : u ≠ v := fun h => xy.ne (congrArg (fun e : E => e.val.val) h)
  have uw : u ≠ w := fun h => xz.ne (congrArg (fun e : E => e.val.val) h)
  have big : 3 ≤ Nat.card E := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have h := Finset.card_le_card (Finset.subset_univ ({u,v,w} : Finset E))
    rwa [Finset.card_insert_of_notMem (by simp [uv,uw]),Finset.card_pair vw] at h
  have sm : Nat.card E ≤ 2 := fewEnds ha hb c
  omega

lemma select {A B : SimpleGraph V} (ha : Match A) (hb : Match B)
    (S : V → Prop) (hit : ∀ x y, (A ⊔ B).connectedComponentMk x =
      (A ⊔ B).connectedComponentMk y → Miss A x → Miss B y → S x ∨ S y) :
    ∃ R T : SimpleGraph V, Match R ∧ Match T ∧ R ⊔ T = A ⊔ B ∧
      ((∀ x y, A.Adj x y → ¬ B.Adj x y) → ∀ x y, R.Adj x y → ¬ T.Adj x y) ∧
      (∀ x, Miss R x → Miss A x ∨ Miss B x) ∧ (∀ x, Miss R x → S x) ∧
      (∀ x, Miss T x → Miss A x ∨ Miss B x) := by
  classical
  let k := (A ⊔ B).connectedComponentMk
  let flip := fun x => ∃ y, k y = k x ∧ Miss A y ∧ ¬ S y
  have hflip (x y : V) (h : (A ⊔ B).Adj x y) : flip x = flip y := by
    have e : k x = k y := ConnectedComponent.connectedComponentMk_eq_of_adj h
    simp only [flip,e]
  let R : SimpleGraph V := {
    Adj := fun x y => if flip x then B.Adj x y else A.Adj x y
    symm := ⟨by
      intro x y h
      split at h
      · next hf =>
        rw [if_pos (show flip y from (hflip x y (.inr h)) ▸ hf)]
        exact h.symm
      · next hf =>
        rw [if_neg (show ¬ flip y from (hflip x y (.inl h)) ▸ hf)]
        exact h.symm⟩
    loopless := ⟨by intro x; simp⟩ }
  let T : SimpleGraph V := {
    Adj := fun x y => if flip x then A.Adj x y else B.Adj x y
    symm := ⟨by
      intro x y h
      split at h
      · next hf =>
        rw [if_pos (show flip y from (hflip x y (.inl h)) ▸ hf)]
        exact h.symm
      · next hf =>
        rw [if_neg (show ¬ flip y from (hflip x y (.inr h)) ▸ hf)]
        exact h.symm⟩
    loopless := ⟨by intro x; simp⟩ }
  refine ⟨R,T,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y z h g
    by_cases hf : flip x
    · exact hb (by simpa [R,hf] using h : B.Adj x y) (by simpa [R,hf] using g)
    · exact ha (by simpa [R,hf] using h : A.Adj x y) (by simpa [R,hf] using g)
  · intro x y z h g
    by_cases hf : flip x
    · exact ha (by simpa [T,hf] using h : A.Adj x y) (by simpa [T,hf] using g)
    · exact hb (by simpa [T,hf] using h : B.Adj x y) (by simpa [T,hf] using g)
  · ext x y
    by_cases hf : flip x <;> simp [R,T,hf,or_comm]
  · intro hd x y h g
    by_cases hf : flip x
    · exact hd x y (by simpa [T,hf] using g) (by simpa [R,hf] using h)
    · exact hd x y (by simpa [R,hf] using h) (by simpa [T,hf] using g)
  · intro x h
    by_cases hf : flip x
    · exact .inr (by simpa [Miss,R,hf] using h)
    · exact .inl (by simpa [Miss,R,hf] using h)
  · intro x h
    by_cases hf : flip x
    · have b : Miss B x := by simpa [Miss,R,hf] using h
      obtain ⟨y,e,a,ny⟩ := hf
      exact (hit y x e a b).resolve_left ny
    · by_contra nx
      exact hf ⟨x,rfl,by simpa [Miss,R,hf] using h,nx⟩
  · intro x h
    by_cases hf : flip x
    · exact .inl (by simpa [Miss,T,hf] using h)
    · exact .inr (by simpa [Miss,T,hf] using h)

lemma combine {A B Q : SimpleGraph V} (ha : Match A) (hb : Match B)
    (hq : Match Q) (hab : ∀ x, Miss A x → ¬ Miss B x)
    (hd : ∀ x y, A.Adj x y → ¬ B.Adj x y) :
    ∃ R T : SimpleGraph V, Match R ∧ Match T ∧ R ⊔ T = A ⊔ B ∧
      (∀ x y, R.Adj x y → ¬ T.Adj x y) ∧
      (∀ x, Miss R x → Miss A x ∨ Miss B x) ∧
      (∀ x y, Q.Adj x y → Miss R x → ¬ Miss R y) ∧
      (∀ x, Miss T x → Miss A x ∨ Miss B x) := by
  obtain ⟨P,hp,_,pairs⟩ := pairEnds ha hb hab
  obtain ⟨S,hs,ind⟩ := transversal hp hq
  obtain ⟨R,T,hr,ht,eq,dis,mr,sr,mt⟩ :=
    select ha hb S (fun x y e a b => hs x y (pairs x y e a b))
  exact ⟨R,T,hr,ht,eq,dis hd,mr,fun x y xy h g => ind x y xy (sr x h) (sr y g),mt⟩

/-- First orient both pairs of alternating paths together, to avoid P.
Their two resulting matchings are combined a second time to avoid Q. -/
lemma third {A B C D P Q : SimpleGraph V} (ha : Match A) (hb : Match B)
    (hc : Match C) (hd : Match D) (hp : Match P) (hq : Match Q)
    (hab : ∀ x, Miss A x → ¬ Miss B x) (hcd : ∀ x, Miss C x → ¬ Miss D x)
    (hac : ∀ x, (Miss A x ∨ Miss B x) → ¬ (Miss C x ∨ Miss D x)) :
    ∃ R : SimpleGraph V, Match R ∧ R ≤ (A ⊔ B) ⊔ (C ⊔ D) ∧
      (∀ x, Miss R x → (Miss A x ∨ Miss B x) ∨ (Miss C x ∨ Miss D x)) ∧
      (∀ x y, (P ⊔ Q).Adj x y → Miss R x → ¬ Miss R y) := by
  obtain ⟨J,hj,ej,pj⟩ := pairEnds ha hb hab
  obtain ⟨K,hk,ek,pk⟩ := pairEnds hc hd hcd
  have mjk : Match (J ⊔ K) := by
    rintro x y z (xy | xy) (xz | xz)
    · exact hj xy xz
    · exact (hac x (ej x y xy) (ek x z xz)).elim
    · exact (hac x (ej x z xz) (ek x y xy)).elim
    · exact hk xy xz
  obtain ⟨S,hs,ip⟩ := transversal mjk hp
  obtain ⟨U,U',hu,_,eu,_,mu,su,_⟩ :=
    select ha hb S (fun x y e a b => hs x y (.inl (pj x y e a b)))
  obtain ⟨W,W',hw,_,ew,_,mw,sw,_⟩ :=
    select hc hd S (fun x y e a b => hs x y (.inr (pk x y e a b)))
  obtain ⟨L,hl,_,pl⟩ := pairEnds hu hw (fun x u w => hac x (mu x u) (mw x w))
  obtain ⟨T,ht,iq⟩ := transversal hl hq
  obtain ⟨R,R',hr,_,er,_,mr,tr,_⟩ :=
    select hu hw T (fun x y e u w => ht x y (pl x y e u w))
  have sr (x) (h : Miss R x) : S x := (mr x h).elim (su x) (sw x)
  refine ⟨R,hr,?_,fun x h => (mr x h).imp (mu x) (mw x),?_⟩
  · rw [← eu, ← ew]
    exact le_trans (le_sup_left.trans er.le) (sup_le_sup le_sup_left le_sup_left)
  · rintro x y (xy | xy) h g
    · exact ip x y xy (sr x h) (sr y g)
    · exact iq x y xy (tr x h) (tr y g)

end Astra.Pairing

namespace Astra.Pairing
open SimpleGraph
variable {V : Type} [Fintype V]

lemma separate (G : SimpleGraph V) [DecidableRel G.Adj] (reg : ∀ v, G.degree v = 5)
    (M : Fin 6 → SimpleGraph V) (mt : ∀ i, Match (M i))
    (cov : ∀ x y, G.Adj x y → ∃ i, (M i).Adj x y) :
    ∀ x (i j : Fin 6), i ≠ j → Miss (M i) x → ¬ Miss (M j) x := by
  classical
  intro x i j ne hi hj
  let S (a : Fin 6) := Finset.univ.filter (fun y => (M a).Adj x y)
  let I := (Finset.univ.erase i).erase j
  have ss : G.neighborFinset x ⊆ I.biUnion S := by
    intro y hy
    obtain ⟨a,ha⟩ := cov x y ((G.mem_neighborFinset x y).mp hy)
    have ai : a ≠ i := by rintro rfl; exact hi y ha
    have aj : a ≠ j := by rintro rfl; exact hj y ha
    exact Finset.mem_biUnion.mpr ⟨a, by simp [I,ai,aj], by simp [S,ha]⟩
  have ic : I.card = 4 := by
    simp [I,Finset.card_erase_of_mem,ne.symm]
  have bound : G.degree x ≤ I.card := by
    calc
      _ ≤ (I.biUnion S).card := Finset.card_le_card ss
      _ ≤ ∑ a ∈ I, (S a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ I, 1 := by
        apply Finset.sum_le_sum
        intro a _
        exact Finset.card_le_one.mpr (fun y hy z hz =>
          mt a (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2)
      _ = _ := by simp
  rw [reg,ic] at bound
  omega

lemma extend {G P A : SimpleGraph V} (ha : Match A) (le : A ≤ G \ P)
    (safe : ∀ x y, P.Adj x y → Miss A x → ¬ Miss A y) :
    ∃ R : SimpleGraph V, Match R ∧ A ≤ R ∧ R ≤ G \ P ∧
      ∀ x y, G.Adj x y → Miss R x → ¬ Miss R y := by
  classical
  induction A using WellFoundedGT.induction with
  | ind A ih =>
    by_cases h : ∀ x y, G.Adj x y → Miss A x → ¬ Miss A y
    · exact ⟨A,ha,le_rfl,le,h⟩
    push Not at h
    obtain ⟨x,y,xy,hx,hy⟩ := h
    have e : (G \ P).Adj x y := ⟨xy,fun p => safe x y p hx hy⟩
    have hle : A ⊔ edge x y ≤ G \ P := sup_le le ((edge_le_iff _).mpr (.inr e))
    have hlt : A < A ⊔ edge x y :=
      lt_of_le_not_ge le_sup_left (fun hge =>
        hx y (hge (.inr ((edge_adj x y x y).mpr ⟨.inl ⟨rfl,rfl⟩,xy.ne⟩))))
    have free (u v : V) (uv : (edge x y).Adj u v) : Miss A u := by
      rcases ((edge_adj x y u v).mp uv).1 with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact hx
      · exact hy
    have m : Match (A ⊔ edge x y) := by
      rintro u v w (a | a) (b | b)
      · exact ha a b
      · exact (free u w b v a).elim
      · exact (free u v a w b).elim
      · rw [edge_adj] at a b
        grind
    obtain ⟨R,r,l,g,t⟩ := ih _ hlt m hle (fun a b ab h k =>
      safe a b ab (fun z az => h z (.inl az)) (fun z bz => k z (.inl bz)))
    exact ⟨R,r,hlt.le.trans l,g,t⟩

/- Start with an edge colouring in six colours whose first colour is maximal.
Choose the second matching by switching two colours along alternating paths.
After enlarging this matching, each vertex misses at most one of the resulting
six classes. Apply the two simultaneous switches of the third matching lemma
to the last four classes and enlarge again. -/
set_option maxHeartbeats 1300000 in
lemma markedTriple (G : SimpleGraph V) [DecidableRel G.Adj] (reg : ∀ v, G.degree v = 5) :
    ∃ M : Fin 3 → SimpleGraph V, (∀ i, Match (M i)) ∧ (∀ i, M i ≤ G) ∧
      (∀ i x y, G.Adj x y → Miss (M i) x → ¬ Miss (M i) y) ∧
      (∀ x i j, Miss (M i) x → Miss (M j) x → i = j) ∧
      (∀ x y i j, (M i).Adj x y → (M j).Adj x y → i = j) := by
  classical
  obtain ⟨E, hE⟩ := Seven.exists_ec (G := G) (fun x => (reg x).le)
  let F (i : Fin 6) : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ E.c x y = i
    symm := ⟨by rintro x y ⟨xy,h⟩; exact ⟨xy.symm,(E.symm _ _).trans h⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hf (i) : Match (F i) := fun _ _ _ h k => E.inj h.1 k.1 (h.2.trans k.2.symm)
  have hle (i) (hi : i ≠ 0) : F i ≤ G \ F 0 :=
    fun _ _ h => ⟨h.1, fun k => hi (h.2.symm.trans k.2)⟩
  have sep := separate G reg F hf (fun x y h => ⟨E.c x y,h,rfl⟩)
  have fs (x y) (h : G.Adj x y) (u : Miss (F 0) x) (v : Miss (F 0) y) : False :=
    hE h (fun z hz ez => u z ⟨hz,ez⟩) (fun z hz ez => v z ⟨hz,ez⟩)
  obtain ⟨R,T,hr,ht,eq,_,_,sr,_⟩ := combine (hf 1) (hf 3) (hf 0)
    (fun x => sep x 1 3 (by decide))
    (fun _ _ a b => (by decide : (1 : Fin 6) ≠ 3) (a.2.symm.trans b.2))
  have rt : R ⊔ T ≤ G \ F 0 := eq.le.trans (sup_le (hle 1 (by decide)) (hle 3 (by decide)))
  obtain ⟨N,hn,rn,ln,sn⟩ := extend hr (le_sup_left.trans rt) sr
  let A := T \ N
  let B := F 2 \ N
  let C := F 4 \ N
  let D := F 5 \ N
  have ma : Match A := fun _ _ _ h k => ht h.1 k.1
  have mb : Match B := fun _ _ _ h k => hf 2 h.1 k.1
  have mc : Match C := fun _ _ _ h k => hf 4 h.1 k.1
  have md : Match D := fun _ _ _ h k => hf 5 h.1 k.1
  let K : Fin 6 → SimpleGraph V := ![F 0,N,A,B,C,D]
  have mk : ∀ i, Match (K i) := by
    intro i
    fin_cases i
    · exact hf 0
    · exact hn
    · exact ma
    · exact mb
    · exact mc
    · exact md
  have cover : ∀ x y, G.Adj x y → ∃ i, (K i).Adj x y := by
    intro x y xy
    by_cases ny : N.Adj x y
    · exact ⟨1,ny⟩
    have aux : (F 1 ⊔ F 3).Adj x y → ∃ i, (K i).Adj x y := by
      rw [← eq]
      rintro (r|t)
      · exact (ny (rn r)).elim
      · exact ⟨2,t,ny⟩
    generalize he : E.c x y = i
    fin_cases i
    · exact ⟨0,xy,he⟩
    · exact aux (.inl ⟨xy,he⟩)
    · exact ⟨3,⟨xy,he⟩,ny⟩
    · exact aux (.inr ⟨xy,he⟩)
    · exact ⟨4,⟨xy,he⟩,ny⟩
    · exact ⟨5,⟨xy,he⟩,ny⟩
  have sk := separate G reg K mk cover
  obtain ⟨U,mu,lu,ue,us⟩ := third ma mb mc md (hf 0) hn
    (fun x => sk x 2 3 (by decide)) (fun x => sk x 4 5 (by decide)) (by
      rintro x (a|b) (c|d)
      · exact sk x 2 4 (by decide) a c
      · exact sk x 2 5 (by decide) a d
      · exact sk x 3 4 (by decide) b c
      · exact sk x 3 5 (by decide) b d)
  have lift (M : SimpleGraph V) (l : M ≤ G \ F 0) : M \ N ≤ G \ (F 0 ⊔ N) :=
    fun _ _ h => ⟨(l h.1).1, fun g => g.elim (l h.1).2 h.2⟩
  have ul : U ≤ G \ (F 0 ⊔ N) := lu.trans (sup_le
    (sup_le (lift T (le_sup_right.trans rt)) (lift _ (hle 2 (by decide))))
    (sup_le (lift _ (hle 4 (by decide))) (lift _ (hle 5 (by decide)))))
  obtain ⟨W,mw,uw,lw,sw⟩ := extend mu ul us
  have diff (x) (i : Fin 6) (hi : i < 2) (h : Miss (K i) x) (w : Miss W x) : False := by
    have q := sk x i
    rcases ue x (fun y uy => w y (uw uy)) with (a|b)|(c|d)
    · exact q 2 (by omega) h a
    · exact q 3 (by omega) h b
    · exact q 4 (by omega) h c
    · exact q 5 (by omega) h d
  refine ⟨![F 0,N,W], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hf 0
    · exact hn
    · exact mw
  · intro i
    fin_cases i
    · exact fun _ _ h => h.1
    · exact fun _ _ h => (ln h).1
    · exact fun _ _ h => (lw h).1
  · intro i
    fin_cases i
    · exact fs
    · exact sn
    · exact sw
  · intro x i j a b
    fin_cases i <;> fin_cases j
    · rfl
    · exact (sk x 0 1 (by decide) a b).elim
    · exact (diff x 0 (by decide) a b).elim
    · exact (sk x 0 1 (by decide) b a).elim
    · rfl
    · exact (diff x 1 (by decide) a b).elim
    · exact (diff x 0 (by decide) b a).elim
    · exact (diff x 1 (by decide) b a).elim
    · rfl
  · intro x y i j a b
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((ln b).2 a).elim
    · exact ((lw b).2 (.inl a)).elim
    · exact ((ln a).2 b).elim
    · rfl
    · exact ((lw b).2 (.inr a)).elim
    · exact ((lw a).2 (.inl b)).elim
    · exact ((lw a).2 (.inr b)).elim
    · rfl

end Astra.Pairing

open SimpleGraph Astra.Pairing in
set_option maxHeartbeats 1000000 in
theorem Astra.mark {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ v, G.degree v = 5) :
    ∃ (Q : SimpleGraph V) (m : V → V → Fin 3) (w : V → Option (Fin 3)),
      Q ≤ G ∧ (∀ v, Nat.card (Q.neighborSet v) = 2 + (w v).toList.length) ∧
      (∀ u v, m u v = m v u) ∧
      (∀ u v z, G.Adj u v → ¬ Q.Adj u v → G.Adj u z → ¬ Q.Adj u z → m u v = m u z → v = z) ∧
      (∀ u v c, G.Adj u v → w u = some c → w v ≠ some c) ∧
      (∀ u v, G.Adj u v → ¬ Q.Adj u v → w u ≠ some (m u v)) := by
  classical
  obtain ⟨M,mt,le,ind,uniq,dis⟩ := markedTriple G reg
  let m (x y : V) := if h : ∃ i, (M i).Adj x y then h.choose else 0
  let w (x : V) := if h : ∃ i, Miss (M i) x then some h.choose else none
  let Q : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ¬∃ i, (M i).Adj x y
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun ⟨i,t⟩ => h.2 ⟨i,t.symm⟩⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have edge (x y) (xy : G.Adj x y) (no : ¬ Q.Adj x y) : (M (m x y)).Adj x y := by
    have h : ∃ i, (M i).Adj x y := by by_contra n; exact no ⟨xy,n⟩
    simpa only [m,dif_pos h] using h.choose_spec
  have miss (x) (i) : w x = some i ↔ Miss (M i) x := by
    unfold w
    split
    · next h =>
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec,fun t => uniq x _ _ h.choose_spec t⟩
    · next h => exact ⟨fun e => (by cases e),fun t => (h ⟨i,t⟩).elim⟩
  have inj (x y z) (xy : G.Adj x y) (ny : ¬ Q.Adj x y) (xz : G.Adj x z)
      (nz : ¬ Q.Adj x z) (e : m x y = m x z) : y = z :=
    mt _ (edge x y xy ny) (e.symm ▸ edge x z xz nz)
  refine ⟨Q,m,w,fun _ _ h => h.1,?_,?_,inj,?_,?_⟩
  · intro x
    let S := G.neighborFinset x
    let T := Finset.univ.filter (fun i => w x ≠ some i)
    have tc : T.card + (w x).toList.length = 3 := by
      unfold T
      generalize w x = o
      cases o with
      | none => decide
      | some i => fin_cases i <;> decide
    have bij : (S.filter (fun y => ¬Q.Adj x y)).card = T.card := by
      refine Finset.card_bij (fun y _ => m x y) ?_ ?_ ?_
      · intro y h
        obtain ⟨hy,ny⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun e => (miss x _).mp e y (edge x y ((G.mem_neighborFinset x y).mp hy) ny)⟩
      · intro y h z g
        obtain ⟨hy,ny⟩ := Finset.mem_filter.mp h
        obtain ⟨hz,nz⟩ := Finset.mem_filter.mp g
        exact inj x y z ((G.mem_neighborFinset x y).mp hy) ny ((G.mem_neighborFinset x z).mp hz) nz
      · intro i hi
        have n : ¬∀ y, ¬(M i).Adj x y :=
          fun t => (Finset.mem_filter.mp hi).2 ((miss x i).mpr t)
        push Not at n
        obtain ⟨y,h⟩ := n
        have ny : ¬Q.Adj x y := fun q => q.2 ⟨i,h⟩
        exact ⟨y,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr (le i h),ny⟩,
          dis x y _ i (edge x y (le i h) ny) h⟩
    have eq : S.filter (Q.Adj x) = Q.neighborFinset x := by
      ext y
      simp only [S, Finset.mem_filter,mem_neighborFinset]
      exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
    have sum := Finset.card_filter_add_card_filter_not (s := S) (Q.Adj x)
    have sc : S.card = 5 := reg x
    rw [eq,bij,sc] at sum
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
    omega
  · intro x y
    by_cases h : ∃ i, (M i).Adj x y
    · obtain ⟨i,hi⟩ := h
      have n : ¬Q.Adj x y := fun t => t.2 ⟨i,hi⟩
      exact dis x y _ _ (edge x y (le i hi) n)
        (edge y x (le i hi.symm) (fun g => n g.symm)).symm
    · have k : ¬∃ i, (M i).Adj y x := fun ⟨i,t⟩ => h ⟨i,t.symm⟩
      simp [m,h,k]
  · exact fun x y i xy a b => ind i x y xy ((miss x i).mp a) ((miss y i).mp b)
  · exact fun x y xy n e => (miss x _).mp e y (edge x y xy n)

/- Selection of the deletion set and the four representatives. -/

namespace Astra
open SimpleGraph
namespace Root
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → Prop)

def Good (D : Finset V) (f : V → Fin 4) : Prop :=
  ∀ ⦃u v⦄, u ∈ D → v ∈ D → G.Adj u v → f u ≠ f v

def wt (D : Finset V) : ℕ := ∑ u ∈ D, (D.filter (G.Adj u)).card

lemma wt_erase (A : Finset V) {x : V} (hx : x ∈ A) :
    wt G (A.erase x) + 2 * (A.filter (G.Adj x)).card = wt G A := by
  let D := A.erase x
  have hd : x ∉ D := Finset.notMem_erase _ _
  have he : insert x D = A := Finset.insert_erase hx
  have step (u : V) :
      (A.filter (G.Adj u)).card = (D.filter (G.Adj u)).card + (if G.Adj x u then 1 else 0) := by
    rw [← he, Finset.filter_insert]
    by_cases h : G.Adj x u
    · rw [if_pos h.symm, if_pos h, Finset.card_insert_of_notMem]
      exact fun t => hd (Finset.mem_filter.mp t).1
    · rw [if_neg (fun h' => h h'.symm), if_neg h, add_zero]
  have ht : (A.filter (G.Adj x)).card = (D.filter (G.Adj x)).card := by
    simpa using step x
  change wt G D + _ = _
  unfold wt
  conv => rhs; arg 1; rw [← he]
  rw [Finset.sum_insert hd]
  have ss : ∑ u ∈ D, (A.filter (G.Adj u)).card =
      ∑ u ∈ D, ((D.filter (G.Adj u)).card + (if G.Adj x u then 1 else 0)) :=
    Finset.sum_congr rfl (fun u _ => step u)
  rw [ss, Finset.sum_add_distrib,Finset.sum_boole, Nat.cast_id, ht]
  generalize (∑ u ∈ D, (D.filter (G.Adj u)).card) = m
  change m + 2 * (D.filter (G.Adj x)).card = (D.filter (G.Adj x)).card +
    (m + (D.filter (G.Adj x)).card)
  omega

def Best (D : Finset V) : Prop :=
  ∀ (E : Finset V) (g : V → Fin 4), (∀ v ∈ E, ¬W v) → Good G E g →
    E.card ≤ D.card ∧ (D.card = E.card → wt G D ≤ wt G E)

structure Hole (A : Finset V) (x : V) (f : V → Fin 4) : Prop where
  inside : x ∈ A
  free : ∀ v ∈ A, ¬ W v
  ok : Good G (A.erase x) f
  best : Best G W (A.erase x)
  small : (A.filter (G.Adj x)).card ≤ 4

variable {G W} {A : Finset V} {x y z : V} {f : V → Fin 4}

lemma rainbow (_hx : x ∈ A) (ok : Good G (A.erase x) f)
    (bad : ∀ g, ¬ Good G A g) (hs : (A.filter (G.Adj x)).card ≤ 4) :
    (A.filter (G.Adj x)).card = 4 ∧ Set.InjOn f ↑(A.filter (G.Adj x)) ∧
      ∀ c, ∃ v ∈ A, G.Adj x v ∧ f v = c := by
  have surj (c : Fin 4) : ∃ v ∈ A, G.Adj x v ∧ f v = c := by
    by_contra! absent
    let g (u : V) := if u = x then c else f u
    apply bad g
    intro p q hp hq hpq
    dsimp [g]
    split_ifs with pe qe qe
    · exact (hpq.ne (pe.trans qe.symm)).elim
    · subst p
      exact (absent q hq hpq).symm
    · subst q
      exact absent p hp hpq.symm
    · exact ok (Finset.mem_erase.mpr ⟨pe,hp⟩) (Finset.mem_erase.mpr ⟨qe,hq⟩) hpq
  have he : (A.filter (G.Adj x)).image f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro c
    obtain ⟨v,hv,hxv,eq⟩ := surj c
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv,hxv⟩, eq⟩
  have h4 : ((A.filter (G.Adj x)).image f).card = 4 := by simp [he]
  have eq := le_antisymm hs (h4 ▸ Finset.card_image_le (s := A.filter (G.Adj x)) (f := f))
  exact ⟨eq, Finset.card_image_iff.mp (h4.trans eq.symm), surj⟩

lemma Hole.bad (h : Hole G W A x f) (g : V → Fin 4) : ¬ Good G A g :=
  fun h' => (Finset.card_erase_lt_of_mem h.inside).not_ge (h.best A g h.free h').1

lemma Hole.uniq (h : Hole G W A x f) (hy : y ∈ A) (hz : z ∈ A)
    (xy : G.Adj x y) (xz : G.Adj x z) (e : f y = f z) : y = z :=
  (rainbow h.inside h.ok h.bad h.small).2.1
    (Finset.mem_filter.mpr ⟨hy,xy⟩) (Finset.mem_filter.mpr ⟨hz,xz⟩) e

lemma Hole.move (h : Hole G W A x f) (hy : y ∈ A) (xy : G.Adj x y) :
    Hole G W A y (fun v => if v = x then f y else f v) := by
  let g (v : V) := if v = x then f y else f v
  have ok : Good G (A.erase y) g := by
    intro u v hu hv uv
    obtain ⟨uy,hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨vy,hv⟩ := Finset.mem_erase.mp hv
    dsimp [g]
    split_ifs with ux vx vx
    · exact (uv.ne (ux.trans vx.symm)).elim
    · subst u
      exact fun e => vy (h.uniq hv hy uv xy e.symm)
    · subst v
      exact fun e => uy (h.uniq hu hy uv.symm xy e)
    · exact h.ok (Finset.mem_erase.mpr ⟨ux,hu⟩) (Finset.mem_erase.mpr ⟨vx,hv⟩) uv
  have eq : (A.erase x).card = (A.erase y).card := by
    rw [Finset.card_erase_of_mem h.inside, Finset.card_erase_of_mem hy]
  have le := (h.best _ g (fun v hv => h.free _ (Finset.mem_erase.mp hv).2) ok).2 eq
  have ex := wt_erase G A h.inside
  have ey := wt_erase G A hy
  have sx := h.small
  have small : (A.filter (G.Adj y)).card ≤ 4 := by omega
  have sy := (rainbow hy ok h.bad small).1
  refine ⟨hy,h.free,ok,?_,small⟩
  intro E g' free ok'
  obtain ⟨hl, hw⟩ := h.best E g' free ok'
  refine ⟨hl.trans_eq eq, fun he => ?_⟩
  have hh := hw (eq.trans he)
  omega

inductive Ch (G : SimpleGraph V) (D : Finset V) (f : V → Fin 4)
    (i j : Fin 4) (u : V) : V → Prop where
  | start : u ∈ D → (f u = i ∨ f u = j) → Ch G D f i j u u
  | step {p q} : Ch G D f i j u p → q ∈ D → G.Adj p q →
      (f q = i ∨ f q = j) → Ch G D f i j u q

variable {i j k : Fin 4} {u v p q : V} {D : Finset V}

lemma Ch.mem {V : Type} {G : SimpleGraph V} {D : Finset V} {f : V → Fin 4} {u v : V}
    (h : Ch G D f i j u v) : v ∈ D ∧ (f v = i ∨ f v = j) := by
  cases h with
  | start a b => exact ⟨a,b⟩
  | step _ a _ b => exact ⟨a,b⟩

lemma Hole.switch (h : Hole G W A x f) (i j : Fin 4) (u : V) :
    ∃ g, Hole G W A x g ∧
      ∀ v, (Ch G (A.erase x) f i j u v → g v = Equiv.swap i j (f v)) ∧
        (¬ Ch G (A.erase x) f i j u v → g v = f v) := by
  classical
  let P := Ch G (A.erase x) f i j u
  let g (v : V) := if P v then Equiv.swap i j (f v) else f v
  have mixed (v w : V) (hw : w ∈ A.erase x) (vw : G.Adj v w)
      (hp : P v) (hn : ¬ P w) : Equiv.swap i j (f v) ≠ f w := by
    intro e
    apply hn
    refine .step hp hw vw ?_
    rw [← e]
    rcases hp.mem.2 with he|he <;> simp [he]
  refine ⟨g, ⟨h.inside,h.free,?_,h.best,h.small⟩,
    fun v => ⟨fun hv => if_pos hv, fun hv => if_neg hv⟩⟩
  intro v w hv hw vw
  dsimp [g]
  split_ifs with pv pw pw
  · exact (Equiv.swap i j).injective.ne (h.ok hv hw vw)
  · exact mixed v w hw vw pv pw
  · exact (mixed w v hv vw.symm pw pv).symm
  · exact h.ok hv hw vw

lemma Hole.link (h : Hole G W A x f) (hu : u ∈ A) (hv : v ∈ A)
    (xu : G.Adj x u) (xv : G.Adj x v) :
    Ch G (A.erase x) f (f u) (f v) u v := by
  by_cases eq : u = v
  · subst v
    exact .start (Finset.mem_erase.mpr ⟨xu.ne.symm,hu⟩) (.inl rfl)
  obtain ⟨g, hg, switch⟩ := h.switch (f u) (f v) u
  have gu : g u = f v := by
    rw [(switch u).1 (.start (Finset.mem_erase.mpr ⟨xu.ne.symm,hu⟩) (.inl rfl)),
      Equiv.swap_apply_left]
  by_contra hn
  exact eq (hg.uniq hu hv xu xv (gu.trans ((switch v).2 hn).symm))

lemma Hole.slide (h : Hole G W A x f) (xu : G.Adj x u)
    (hv : Ch G (A.erase x) f i j u v) :
    ∃ g, Hole G W A v g ∧ ∀ w c, c ≠ i → c ≠ j → (g w = c ↔ w ≠ x ∧ f w = c) := by
  induction hv with
  | start hu hc =>
    refine ⟨_, h.move (Finset.mem_erase.mp hu).2 xu, ?_⟩
    intro w c ci cj
    split_ifs <;> grind
  | @step p q hp hq pq hqf ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_, hg.move (Finset.mem_erase.mp hq).2 pq, ?_⟩
    intro w c ci cj
    have := he q c ci cj
    have := he w c ci cj
    have := hp.mem.2
    split_ifs <;> grind

lemma Hole.sep (h : Hole G W A x f) (xu : G.Adj x u) (xv : G.Adj x v)
    (ij : i ≠ j) (_ik : i ≠ k) (jk : j ≠ k)
    (l : Ch G (A.erase x) f j i u p) (r : Ch G (A.erase x) f i k v p) : G.Adj x p := by
  by_contra nx
  have peq : f p = i := by
    have := l.mem.2
    have := r.mem.2
    grind
  obtain ⟨g,hg,ge⟩ := h.slide xu l
  obtain ⟨t,ht,pt,te⟩ := (rainbow hg.inside hg.ok hg.bad hg.small).2.2 j
  obtain ⟨s,hs,ps,se⟩ := (rainbow hg.inside hg.ok hg.bad hg.small).2.2 i
  have other (w : V) (hw : w ∈ A) (pw : G.Adj p w) (e : g w = i ∨ g w = j) :
      w ≠ x ∧ f w = j := by
    have wx : w ≠ x := fun e => nx (e ▸ pw.symm)
    have ne : f w ≠ i := fun e' =>
      h.ok (Finset.mem_erase.mpr ⟨wx,hw⟩) l.mem.1 pw.symm (e'.trans peq.symm)
    refine ⟨wx,?_⟩
    by_contra e'
    have eq := (ge w (f w) e' ne).mpr ⟨wx,rfl⟩
    grind
  obtain ⟨g',hg',ge'⟩ := h.slide xv r
  have e₁ := (ge' t j ij.symm jk).mpr (other t ht pt (.inr te))
  have e₂ := (ge' s j ij.symm jk).mpr (other s hs ps (.inl se))
  have he := hg'.uniq ht hs pt ps (e₁.trans e₂.symm)
  exact ij (se.symm.trans (he ▸ te))

lemma Hole.clique (h : Hole G W A x f) (hu : u ∈ A) (hv : v ∈ A)
    (xu : G.Adj x u) (xv : G.Adj x v) (uv : u ≠ v) : G.Adj u v := by
  by_contra non
  have ne : f u ≠ f v := fun e => uv (h.uniq hu hv xu xv e)
  obtain ⟨k,hk⟩ :=
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R2.exists_not_mem_fin
      ({f u, f v} : Finset (Fin 4)) (lt_of_le_of_lt Finset.card_le_two (by decide))
  have uk : f u ≠ k := fun e => hk (by simp [e])
  have vk : f v ≠ k := fun e => hk (by simp [e])
  have hh := h.move hu xu
  obtain ⟨t,ht,ut,ft⟩ := (rainbow hh.inside hh.ok hh.bad hh.small).2.2 (f v)
  have tx : t ≠ x := by intro e; rw [if_pos e] at ft; exact ne ft
  rw [if_neg tx] at ft
  have ntx : ¬ G.Adj x t := fun e => non ((h.uniq ht hv e xv ft) ▸ ut)
  obtain ⟨g,hg,sw⟩ := h.switch (f u) k u
  have hu' := Finset.mem_erase.mpr ⟨xu.ne.symm,hu⟩
  have ht' := Finset.mem_erase.mpr ⟨tx,ht⟩
  have gu : g u = k := by
    rw [(sw u).1 (.start hu' (.inl rfl)), Equiv.swap_apply_left]
  have gt : g t = f v := by
    refine ((sw t).2 (fun e => ?_)).trans ft
    have := e.mem.2
    grind
  have through : Ch G (A.erase x) g (f v) (f u) v t := by
    have keep {p : V} (lp : Ch G (A.erase x) f (f v) (f u) v p) (pu : p ≠ u) :
        g p = f v ∨ g p = f u := by
      have out : ¬ Ch G (A.erase x) f (f u) k u p := by
        intro pp
        have xp := h.sep xv xu ne uk vk lp pp
        have eq : f p = f u := by
          have := pp.mem.2
          have := lp.mem.2
          grind
        exact pu (h.uniq (Finset.mem_erase.mp lp.mem.1).2 hu xp xu eq)
      rw [(sw p).2 out]
      exact lp.mem.2
    have lift {p : V} (lp : Ch G (A.erase x) f (f v) (f u) v p) :
        Ch G (A.erase x) g (f v) (f u) v t ∨
          (p ≠ u ∧ Ch G (A.erase x) g (f v) (f u) v p) := by
      induction lp with
      | start a b => exact .inr ⟨uv.symm,.start a (keep (.start a b) uv.symm)⟩
      | @step p q hp hq pq fq ih =>
        rcases ih with e|⟨_,e⟩
        · exact .inl e
        by_cases eq : q = u
        · subst q
          have fp := hp.mem.2.resolve_right (h.ok hp.mem.1 hq pq)
          have pe := Finset.mem_erase.mp hp.mem.1
          have eq' : p = t := hh.uniq pe.2 ht pq.symm ut (by simp [pe.1,tx,fp,ft])
          exact .inl (eq' ▸ e)
        exact .inr ⟨eq,.step e hq pq (keep (.step hp hq pq fq) eq)⟩
    exact (lift (h.link hv hu xv xu)).resolve_right (fun e => e.1 rfl)
  have here : Ch G (A.erase x) g (f v) k u t :=
    .step (.start hu' (.inr gu)) ht' ut (.inl gt)
  have flip {w : V} (e : Ch G (A.erase x) g (f v) (f u) v w) :
      Ch G (A.erase x) g (f u) (f v) v w := by
    induction e with
    | start a b => exact .start a b.symm
    | step _ a b c ih => exact .step ih a b c.symm
  exact ntx (hg.sep xv xu ne.symm vk uk (flip through) here)

lemma Hole.forbidden (h : Hole G W A x f) (no : G.CliqueFree 5) : False := by
  let N := A.filter (G.Adj x)
  have nx : x ∉ N := fun e => (Finset.mem_filter.mp e).2.ne rfl
  have hc : G.IsNClique 5 (insert x N) := by
    rw [isNClique_iff]
    refine ⟨?_, by rw [Finset.card_insert_of_notMem nx,
      (rainbow h.inside h.ok h.bad h.small).1]⟩
    intro u hu v hv uv
    simp only [Finset.mem_coe,N,Finset.mem_insert,Finset.mem_filter] at hu hv
    rcases hu with rfl|⟨hu,xu⟩ <;> rcases hv with rfl|⟨hv,xv⟩
    · exact (uv rfl).elim
    · exact xv
    · exact xu.symm
    · exact h.clique hu hv xu xv uv
  exact hc.not_cliqueFree no

lemma representatives (X : Finset V) (good : Good G D f)
    (free : ∀ v ∈ D, ¬ W v) (best : Best G W D)
    (xd : ∀ x ∈ X, x ∉ D ∧ ¬ W x)
    (indep : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (i : Fin 4) : ∃ s : X → V, Function.Injective s ∧ ∀ x, G.Adj x.val (s x) ∧ f (s x) = i := by
  classical
  let N (x : X) := D.filter (fun v => G.Adj x.val v ∧ f v = i)
  have matchable (S : Finset X) : S.card ≤ (S.biUnion N).card := by
    let B := S.image (fun x => x.val)
    let T := S.biUnion N
    let E := D \ T
    let g (v : V) := if v ∈ B then i else f v
    have bX : B ⊆ X := by
      intro u hu
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
      exact x.property
    have dis : Disjoint E B := by
      apply Finset.disjoint_left.mpr
      intro x hx hxb
      exact (xd x (bX hxb)).1 (Finset.mem_sdiff.mp hx).1
    have mixed (u v : V) (hu : u ∈ B) (hv : v ∈ E) (uv : G.Adj u v) : g u ≠ g v := by
      rw [show g u = i from if_pos hu,
        show g v = f v from if_neg (Finset.disjoint_left.mp dis hv)]
      intro e
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hd,ht⟩ := Finset.mem_sdiff.mp hv
      exact ht (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hd,uv,e.symm⟩⟩)
    have ag : Good G (E ∪ B) g := by
      intro u v hu hv uv
      rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
      · rw [show g u = f u from if_neg (Finset.disjoint_left.mp dis hu),
          show g v = f v from if_neg (Finset.disjoint_left.mp dis hv)]
        exact good (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 uv
      · exact (mixed _ _ hv hu uv.symm).symm
      · exact mixed _ _ hu hv uv
      · exact (indep u (bX hu) v (bX hv) uv).elim
    have af : ∀ v ∈ E ∪ B, ¬W v := by
      intro v hv
      rcases Finset.mem_union.mp hv with e|e
      · exact free v (Finset.mem_sdiff.mp e).1
      · exact (xd v (bX e)).2
    have h₁ := (best _ g af ag).1
    have hb : B.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [Finset.card_union_of_disjoint dis, hb] at h₁
    have h₂ : D.card - T.card ≤ E.card := Finset.le_card_sdiff _ _
    change S.card ≤ T.card
    omega
  obtain ⟨s,hs,hN⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp matchable
  exact ⟨s,hs,fun x => (Finset.mem_filter.mp (hN x)).2⟩

end Root
open Root

theorem roots {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ v, G.degree v = 5) (no : G.CliqueFree 5)
    (W : V → Prop) :
    ∃ (X : Finset V) (f : V → Fin 4) (R : V → Finset V),
      (∀ x ∈ X, ¬ W x) ∧ (∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X ∧ ¬ W y) ∧
      (∀ u v, u ∉ X → v ∉ X → ¬ W u → ¬ W v → G.Adj u v → f u ≠ f v) ∧
      (∀ x ∈ X, R x ⊆ G.neighborFinset x ∧ 4 ≤ (R x).card) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ R x, z ∈ R y → x = y) := by
  classical
  let U := Finset.univ.filter (fun D : Finset V => (∀ v ∈ D, ¬ W v) ∧
    ∃ f : V → Fin 4, Good G D f)
  have ue : (∅ : Finset V) ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun _ => 0,
      by intro u v h; exact (Finset.notMem_empty u h).elim⟩
  obtain ⟨B,hB,max⟩ := Finset.exists_max_image U Finset.card ⟨∅,ue⟩
  obtain ⟨D,hD,min⟩ := Finset.exists_min_image (U.filter (fun S => S.card = B.card))
    (wt G) ⟨B,Finset.mem_filter.mpr ⟨hB,rfl⟩⟩
  obtain ⟨hD,de⟩ := Finset.mem_filter.mp hD
  obtain ⟨free,f,good⟩ := (Finset.mem_filter.mp hD).2
  have best : Best G W D := by
    intro E g hE hg
    have e : E ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE,g,hg⟩
    exact ⟨(max _ e).trans_eq de.symm, fun eq =>
      min _ (Finset.mem_filter.mpr ⟨e,eq.symm.trans de⟩)⟩
  let X := Finset.univ.filter (fun v => v ∉ D ∧ ¬ W v)
  have xd (x : V) (h : x ∈ X) : x ∉ D ∧ ¬ W x := (Finset.mem_filter.mp h).2
  have near (x : V) (hx : x ∈ X) (y : V) (xy : G.Adj x y) : y ∈ D := by
    by_contra ny
    let A := insert x D
    have eq : A.erase x = D := Finset.erase_insert (xd _ hx).1
    have hy : y ∉ A := fun h => ny ((Finset.mem_insert.mp h).resolve_left xy.ne.symm)
    have sub : A.filter (G.Adj x) ⊆ (G.neighborFinset x).erase y := by
      intro u hu
      obtain ⟨ha,hxu⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨fun e => hy (e ▸ ha), (G.mem_neighborFinset _ _).mpr hxu⟩
    have hs := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr xy),
      card_neighborFinset_eq_degree, reg] at hs
    have hh : Hole G W A x f := by
      refine ⟨Finset.mem_insert_self _ _,?_,by rwa [eq],by rwa [eq],hs⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|h
      · exact (xd _ hx).2
      · exact free _ h
    exact hh.forbidden no
  have ind : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y :=
    fun x hx y hy e => (xd _ hy).1 (near x hx y e)
  choose s hs sg using representatives X good free best xd ind
  let T (x : X) := Finset.univ.image (fun i => s i x)
  let R (x : V) := if h : x ∈ X then T ⟨x,h⟩ else ∅
  have din (v : V) (h : v ∉ X) (e : ¬ W v) : v ∈ D := by
    by_contra hn
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,e⟩)
  refine ⟨X,f,R,fun x hx => (xd x hx).2,?_,?_,?_,?_⟩
  · intro x hx y xy
    exact ⟨fun hy => ind x hx y hy xy, free _ (near x hx y xy)⟩
  · exact fun u v hu hv eu ev uv => good (din _ hu eu) (din _ hv ev) uv
  · intro x hx
    have eq : R x = T ⟨x,hx⟩ := dif_pos hx
    rw [eq]
    constructor
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact (G.mem_neighborFinset _ _).mpr (sg i ⟨x,hx⟩).1
    · unfold T
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro i j e
      exact (sg i ⟨x,hx⟩).2.symm.trans ((congrArg f e).trans (sg j ⟨x,hx⟩).2)
  · intro x hx y hy z hz hw
    have ex : R x = T ⟨x,hx⟩ := dif_pos hx
    have ey : R y = T ⟨y,hy⟩ := dif_pos hy
    rw [ex] at hz
    rw [ey] at hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hw
    have ij : j = i := (sg j ⟨y,hy⟩).2.symm.trans ((congrArg f e).trans (sg i ⟨x,hx⟩).2)
    subst j
    exact congrArg Subtype.val (hs i e.symm)

theorem order {V : Type} [Fintype V] [DecidableEq V] (G Q : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (_sub : Q ≤ G)
    (X : Finset V) (dq : ∀ x ∈ X, Q.degree x = 2) (R : V → Finset V)
    (rep : ∀ x ∈ X, R x ⊆ G.neighborFinset x ∧ 4 ≤ (R x).card)
    (uniq : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ R x, z ∈ R y → x = y) :
    ∃ (t : V → V) (r : V → ℕ), (∀ x ∈ X, t x ∈ R x ∧ ¬Q.Adj x (t x)) ∧
      (∀ x ∈ X, ∀ y ∈ X, Q.Adj y (t x) → r y < r x) ∧ Set.InjOn r ↑X := by
  classical
  induction X using Finset.strongInduction with
  | H U ih =>
    by_cases empty : U = ∅
    · subst U
      exact ⟨id, fun _ => 0, by simp⟩
    have dis : (U : Set V).PairwiseDisjoint R := by
      intro u hu v hv uv
      exact Finset.disjoint_left.mpr (fun {z} h k => uv (uniq _ hu _ hv z h k))
    have large : U.card * 4 ≤ (U.biUnion R).card := by
      rw [Finset.card_biUnion dis]
      have h := Finset.sum_le_sum (s := U) (fun x hx => (rep _ hx).2)
      simpa only [Finset.sum_const,smul_eq_mul] using h
    have small := Finset.card_biUnion_le_card_mul U (fun v => Q.neighborFinset v) 2
      (fun x hx => by rw [card_neighborFinset_eq_degree,dq _ hx])
    have fail : ¬ U.biUnion R ⊆ U.biUnion (fun v => Q.neighborFinset v) := by
      intro h
      have := Finset.card_le_card h
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨z,hz,nz⟩ := Finset.not_subset.mp fail
    obtain ⟨a,ha,haz⟩ := Finset.mem_biUnion.mp hz
    have na (y : V) (hy : y ∈ U) : ¬ Q.Adj y z :=
      fun e => nz (Finset.mem_biUnion.mpr ⟨y,hy,(Q.mem_neighborFinset y z).mpr e⟩)
    have ss := Finset.erase_ssubset ha
    obtain ⟨t,r,tok,lt,inj⟩ := ih (U.erase a) ss (fun x hx => dq _ (ss.1 hx))
      (fun x hx => rep x (ss.1 hx))
      (fun x hx y hy => uniq x (ss.1 hx) y (ss.1 hy))
    refine ⟨fun x => if x = a then z else t x, fun x => if x = a then 0 else r x + 1,
      ?_, ?_, ?_⟩
    · intro x hx
      by_cases e : x = a
      · subst x
        simp [haz,na a ha]
      · simpa only [if_neg e] using tok x (Finset.mem_erase.mpr ⟨e,hx⟩)
    · intro x hx y hy e
      dsimp only at e ⊢
      by_cases xa : x = a
      · rw [if_pos xa] at e
        exact (na _ hy e).elim
      rw [if_neg xa] at e ⊢
      by_cases ya : y = a
      · rw [if_pos ya]; exact Nat.succ_pos _
      rw [if_neg ya]
      exact Nat.succ_lt_succ (lt x (Finset.mem_erase.mpr ⟨xa,hx⟩)
        y (Finset.mem_erase.mpr ⟨ya,hy⟩) e)
    · intro x hx y hy e
      dsimp only at e
      by_cases xa : x = a
      · subst x
        by_cases ya : y = a
        · exact ya.symm
        · simp [ya] at e
      by_cases ya : y = a
      · subst y; simp [xa] at e
      rw [if_neg xa,if_neg ya] at e
      exact inj (Finset.mem_erase.mpr ⟨xa,hx⟩) (Finset.mem_erase.mpr ⟨ya,hy⟩)
        (Nat.succ.inj e)

end Astra

/-
On a cycle, x records the vertices at which a forbidden colour will be
specified later. Its value is supplied by h. The colour of each edge can use
only inputs through the rank of its incident marked vertex. An edge with
neither end marked has to be coloured before any inputs are revealed.
-/
namespace Astra
open SimpleGraph
open scoped Fin.CommRing

abbrev Tint := Fin 4
variable {V : Type}

def Early (r : V → ℕ) (x : Option V) (k : V) : Prop :=
  ∃ v, x = some v ∧ r k ≤ r v

def Timely (r : V → ℕ) (x y : Option V) (p : (V → Tint) → Tint) : Prop :=
  ∀ h h' : V → Tint, (∀ k, Early r x k ∨ Early r y k → h k = h' k) → p h = p h'

def shade (h : V → Tint) (x : Option V) (a : Tint) : Tint :=
  (x.map h).getD a

namespace Online
variable {I : Type}
lemma spare (a b c : Tint) : ∃ d : Tint, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  revert a b c
  decide

-- At a join of two ordinary ends we require different unordered pairs
-- consisting of the forbidden colour and the chosen edge colour.
def Rel (a b c d : Tint) : Prop := ¬ ((a = b ∧ c = d) ∨ (a = d ∧ c = b))

lemma rel_symm {a b c d} (h : Rel a b c d) : Rel b a d c := by unfold Rel at *; grind

def Allowed (σ : Equiv.Perm I) (a b z : I → Tint) (S : Finset I) (p : I → Tint) : Prop :=
  ∀ i ∈ S, p i ≠ a i ∧ p i ≠ b i ∧
    (σ i ∈ S → b i = a (σ i) → p i ≠ p (σ i)) ∧
    (¬ (σ i ∈ S ∧ b i = a (σ i)) → p i ≠ z i)

set_option maxHeartbeats 1600000 in
lemma ordinary (σ : Equiv.Perm I) (a b : I → Tint)
    (S : Finset I) (loop : ∀ i ∈ S, σ i = i → a i ≠ b i) (z : I → Tint) :
    ∃ p, Allowed σ a b z S p := by
  classical
  induction S using Finset.strongInduction generalizing z with
  | H S ih =>
    by_cases src : ∃ i ∈ S, ¬(σ.symm i ∈ S ∧ b (σ.symm i) = a i)
    · obtain ⟨i,hi,hn⟩ := src
      obtain ⟨p,hp⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
        (fun j hj => loop j (Finset.mem_erase.mp hj).2) z
      obtain ⟨c,ha,hb,hc⟩ := spare (a i) (b i)
        (if σ i ∈ S ∧ b i = a (σ i) then p (σ i) else z i)
      refine ⟨fun j => if j = i then c else p j, ?_⟩
      intro j hj
      dsimp only
      by_cases hji : j = i
      · subst j
        simp only [↓reduceIte]
        refine ⟨ha,hb,?_,fun h => by simpa [h] using hc⟩
        intro m e
        have ne : σ i ≠ i := by intro he; rw [he] at e; exact loop i hi he e.symm
        rw [if_neg ne]
        rwa [if_pos ⟨m,e⟩] at hc
      rw [if_neg hji]
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hp j (Finset.mem_erase.mpr ⟨hji,hj⟩)
      refine ⟨h₁,h₂,?_,fun hh => h₄ (fun h => hh ⟨(Finset.mem_erase.mp h.1).2,h.2⟩)⟩
      intro m e
      have ne : σ j ≠ i := by
        intro eq
        rw [← eq, Equiv.symm_apply_apply] at hn
        exact hn ⟨hj,e⟩
      rw [if_neg ne]
      exact h₃ (Finset.mem_erase.mpr ⟨ne,m⟩) e

    have prev (i) (hi : i ∈ S) : σ.symm i ∈ S ∧ b (σ.symm i) = a i :=
      Classical.byContradiction fun h => src ⟨i,hi,h⟩
    have next (i) (hi : i ∈ S) : σ i ∈ S ∧ b i = a (σ i) := by
      have he : S.image σ.symm = S := Finset.eq_of_subset_of_card_le
        (by intro j hj; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj; exact (prev _ hk).1)
        (Finset.card_image_of_injective _ σ.symm.injective).ge
      have hm := hi
      rw [← he] at hm
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
      rw [Equiv.apply_symm_apply]
      exact ⟨hk,(prev _ hk).2⟩
    have ne (i) (hi : i ∈ S) : σ i ≠ i := by
      have e := (next i hi).2
      intro he
      rw [he] at e
      exact loop i hi he e.symm
    by_cases ex : ∃ i ∈ S, a i = b i ∨ (b (σ i) ≠ a i ∧ b (σ i) ≠ b i)
    · obtain ⟨i,hi,hx⟩ := ex
      obtain ⟨p,hp⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
        (fun j hj => loop j (Finset.mem_erase.mp hj).2) (fun _ => b (σ i))
      obtain ⟨c,h₀,h₁,h₂,h₃⟩ : ∃ c, c ≠ a i ∧ c ≠ b i ∧ c ≠ p (σ i) ∧ c ≠ p (σ.symm i) := by
        rcases hx with h|h
        · obtain ⟨c,h₁,h₂,h₃⟩ := spare (a i) (p (σ i)) (p (σ.symm i))
          exact ⟨c,h₁,h ▸ h₁,h₂,h₃⟩
        · have hn : σ.symm i ≠ i := fun e => ne i hi (by simpa [e] using (σ.apply_symm_apply i))
          exact ⟨_,h.1,h.2,(hp _ (Finset.mem_erase.mpr ⟨ne i hi,(next _ hi).1⟩)).2.1.symm,
            ((hp _ (Finset.mem_erase.mpr ⟨hn,(prev _ hi).1⟩)).2.2.2 (by simp)).symm⟩
      refine ⟨fun j => if j = i then c else p j, ?_⟩
      intro j hj
      dsimp only
      refine ⟨?_,?_,?_,fun h => (h (next j hj)).elim⟩
      · split
        · subst j; exact h₀
        · exact (hp _ (Finset.mem_erase.mpr ⟨by assumption,hj⟩)).1
      · split
        · subst j; exact h₁
        · exact (hp _ (Finset.mem_erase.mpr ⟨by assumption,hj⟩)).2.1
      · intro m e
        by_cases hji : j = i
        · subst j; simpa [ne i hi] using h₂
        rw [if_neg hji]
        split
        · rename_i hj'
          rw [← hj', Equiv.symm_apply_apply] at h₃
          exact h₃.symm
        · exact (hp _ (Finset.mem_erase.mpr ⟨hji,hj⟩)).2.2.1
            (Finset.mem_erase.mpr ⟨by assumption,m⟩) e
    have sep (i) (hi : i ∈ S) : a i ≠ b i := fun h => ex ⟨i,hi,.inl h⟩
    choose c hc using spare
    let d (x y : Tint) := c x y (c x y y)
    let g (x y : Tint) := if x < y then c x y y else d y x
    refine ⟨fun i => g (a i) (b i), ?_⟩
    intro i hi
    obtain ⟨hm,he⟩ := next i hi
    have hs := sep _ hm
    have h₁ := sep i hi
    have eq : b (σ i) = a i := Classical.byContradiction fun hn =>
      ex ⟨i,hi,.inr ⟨hn,fun h => hs (he.symm.trans h.symm)⟩⟩
    simp [eq, ← he, hm]
    rcases lt_or_gt_of_ne h₁ with h|h
    · simp only [g,d,if_pos h,if_neg h.not_gt]
      have := hc (a i) (b i) (b i)
      have := hc (a i) (b i) (c (a i) (b i) (b i))
      grind
    · simp only [g,d,if_pos h,if_neg h.not_gt]
      have := hc (b i) (a i) (a i)
      have := hc (b i) (a i) (c (b i) (a i) (a i))
      grind

def fits (a b p h c : Tint) := c ≠ b ∧ c ≠ h ∧ Rel a b p c

lemma flex (a b p h : Tint) : ∃ c, fits a b p h c := by
  obtain ⟨c,h₁,h₂,h₃⟩ := spare b h (if a = b then p else a)
  exact ⟨c, h₁,h₂, by unfold Rel; split at h₃ <;> grind⟩

-- If only one colour works at a port, the other two colours are precisely
-- the forbidden pair at the far end. Thus different pairs prevent two
-- simultaneous forced choices of the same colour.
lemma locked {a b p h c : Tint} (_hp : p ≠ a)
    (lk : ∀ d, fits a b p h d → d = c) (hc : fits a b p h c) :
    ∀ d, d = a ∨ d = p ↔ d ≠ h ∧ d ≠ c := by
  have hb : a = b ∨ p = b := by
    by_contra! he
    obtain ⟨d,h₁,h₂,h₃⟩ := spare b h c
    exact h₃ (lk d ⟨h₁,h₂, by unfold Rel; grind⟩)
  have alt (d) : fits a b p h d ↔ d ≠ h ∧ d ≠ a ∧ d ≠ p := by
    unfold fits Rel; grind
  have := (alt c).mp hc
  intro d
  constructor
  · intro hd
    have hh : h ≠ a ∧ h ≠ p := by
      obtain ⟨e,h₁,h₂,h₃⟩ := spare a p c
      by_contra! h
      exact h₃ (lk e ((alt e).mpr (by grind)))
    grind
  · intro hd
    by_contra! he
    exact hd.2 (lk d ((alt d).mpr ⟨hd.1,he⟩))

lemma extend (a b p d e q h : Tint) (hp : p ≠ a) (hq : q ≠ d) (rr : Rel a d p q) :
    ∃ c t, fits a b p h c ∧ fits d e q h t ∧ c ≠ t := by
  obtain ⟨c,hc⟩ := flex a b p h
  obtain ⟨t,ht⟩ := flex d e q h
  by_contra! hn
  have eq : c = t := hn c t hc ht
  subst t
  have h₁ := locked hp (fun z hz => hn z c hz ht) hc
  have h₂ := locked hq (fun z hz => (hn c z hc hz).symm) ht
  have h₃ := (h₁ a).trans (h₂ a).symm
  have h₄ := (h₁ p).trans (h₂ p).symm
  unfold Rel at rr
  grind

lemma double (a b h : Tint) :
    ∃ c t, c ≠ a ∧ c ≠ h ∧ t ≠ b ∧ t ≠ h ∧ c ≠ t ∧ Rel a b c t := by
  revert a b h
  unfold Rel
  decide

/-
Indices in S are edges. The permutation gives the next edge, and x,y are
the two endpoint marks. Static ends have forbidden colours a,b. The safe
condition prevents an equal pair of static labels on a one-edge circuit.
-/
structure Circuit (S : Finset I) (σ : Equiv.Perm I) (x y : I → Option V) (a b : I → Tint) : Prop where
  closed : ∀ i, σ i ∈ S ↔ i ∈ S
  align : ∀ i ∈ S, y i = x (σ i)
  sep : ∀ i ∈ S, x i = none ∨ y i = none
  safe : ∀ i ∈ S, x i = none → y i = none → a i = b i →
    ∃ k ∈ S, x k = none ∧ y k = none ∧ k ≠ i ∧ (σ i = k ∨ σ k = i)

def Link (d : Option V) (b a c t : Tint) : Prop :=
  (d = none → Rel b a c t) ∧ (d ≠ none → c ≠ t)

def Win (S : Finset I) (σ : Equiv.Perm I) (r : V → ℕ)
    (x y : I → Option V) (a b : I → Tint) : Prop :=
  ∃ p : I → (V → Tint) → Tint, ∀ i ∈ S,
    Timely r (x i) (y i) (p i) ∧
    ∀ h, p i h ≠ shade h (x i) (a i) ∧ p i h ≠ shade h (y i) (b i) ∧
      Link (y i) (b i) (a (σ i)) (p i h) (p (σ i) h)

variable {S : Finset I} {σ : Equiv.Perm I} {r : V → ℕ}
    {x y : I → Option V} {a b : I → Tint}

lemma still (C : Circuit S σ x y a b) (hs : ∀ i ∈ S, y i = none) :
    Win S σ r x y a b := by
  have xs (i) (hi : i ∈ S) : x i = none := by
    have m := (C.closed (σ.symm i)).mp (by simpa)
    simpa using (C.align _ m).symm.trans (hs _ m)
  have loop (i) (hi : i ∈ S) (e : σ i = i) (he : a i = b i) : False := by
    obtain ⟨k,_,_,_,hne,h|h⟩ := C.safe _ hi (xs i hi) (hs i hi) he
    · exact hne (h.symm.trans e)
    · exact hne (σ.injective (h.trans e.symm))
  obtain ⟨p,hp⟩ := ordinary σ a b S loop (fun i => a (σ i))
  refine ⟨fun i _ => p i, fun i hi => ⟨fun _ _ _ => rfl, fun h => ?_⟩⟩
  rw [xs i hi, hs i hi]
  obtain ⟨ha,hb,hc,hd⟩ := hp i hi
  have m := (C.closed i).mpr hi
  refine ⟨ha,hb,fun _ => ?_,fun he => (he rfl).elim⟩
  rintro (⟨e,hp'⟩|⟨e,hp'⟩)
  · exact hc m e hp'
  · by_cases he : b i = a (σ i)
    · exact hb (hp'.trans he.symm)
    · exact hd (by simp [he]) hp'

lemma collapse (C : Circuit S σ x y a b)
    {i j : I} {w : V} (hi : i ∈ S) (ij : σ i = j) (yi : y i = some w)
    [DecidableEq I] :
    Circuit ((S.erase i).erase j) (σ.trans (Equiv.swap i (σ j))) x y a b := by
  have hj : j ∈ S := ij ▸ (C.closed i).mpr hi
  have xi : x i = none := (C.sep _ hi).resolve_right (by simp [yi])
  have xj : x j = some w := by rw [← ij, ← C.align i hi, yi]
  have yj : y j = none := (C.sep _ hj).resolve_left (by simp [xj])
  have vi : σ j ≠ j := fun h => (by have := σ.injective (h.trans ij.symm); grind)
  have inj (u k) : σ u = σ k ↔ u = k := σ.injective.eq_iff
  have xv : x (σ j) = none := (C.align j hj).symm.trans yj
  have val (u) (hu : u ≠ j) (e : σ u ≠ i) :
      (σ.trans (Equiv.swap i (σ j))) u = σ u :=
    Equiv.swap_apply_of_ne_of_ne e (σ.injective.ne hu)
  constructor
  · intro u
    simp only [Finset.mem_erase]
    by_cases e : u = j
    · subst u; simp
    by_cases e' : u = i
    · subst u; simp [ij, Equiv.swap_apply_of_ne_of_ne (show j ≠ i by grind) vi.symm]
    by_cases h : σ u = i
    · rw [Equiv.trans_apply,h,Equiv.swap_apply_left]
      have he := C.closed u
      have := (C.closed j).mpr hj
      have := σ.injective.ne e
      grind
    · rw [val u e h, C.closed]
      have := σ.injective.ne e'
      grind
  · intro u hu
    simp only [Finset.mem_erase] at hu
    by_cases h : σ u = i
    · simp [C.align u hu.2.2,h,xi,xv]
    rw [val u hu.1 h]
    exact C.align u hu.2.2
  · intro u hu
    simp only [Finset.mem_erase] at hu
    exact C.sep _ hu.2.2
  · intro u hu h₁ h₂ eq
    simp only [Finset.mem_erase] at hu
    obtain ⟨k,hk,h₃,h₄,hne,h⟩ := C.safe u hu.2.2 h₁ h₂ eq
    have ki : k ≠ i := by grind
    have kj : k ≠ j := by grind
    refine ⟨k, by simp [kj,ki,hk], h₃,h₄,hne,?_⟩
    rcases h with h|h
    · exact .inl ((val u hu.1 (by rw [h]; exact ki)).trans h)
    · exact .inr ((val k kj (by rw [h]; exact hu.2.1)).trans h)

set_option maxHeartbeats 2000000 in
lemma expand (C : Circuit S σ x y a b)
    {i j : I} {w : V} (hi : i ∈ S) (ij : σ i = j) (yi : y i = some w)
    (mx : ∀ k ∈ S, ∀ z, y k = some z → r z ≤ r w)
    [DecidableEq I] (W : Win ((S.erase i).erase j) (σ.trans (Equiv.swap i (σ j))) r x y a b) :
    Win S σ r x y a b := by
  let T := (S.erase i).erase j
  let τ := σ.trans (Equiv.swap i (σ j))
  have hj : j ∈ S := (C.closed i).mpr hi |> fun h => ij ▸ h
  have xi : x i = none := (C.sep _ hi).resolve_right (by simp [yi])
  have xj : x j = some w := by rw [← ij, ← C.align i hi, yi]
  have yj : y j = none := (C.sep _ hj).resolve_left (by simp [xj])
  have ne : i ≠ j := by grind
  have mem (u) : u ∈ T ↔ u ≠ j ∧ u ≠ i ∧ u ∈ S := by simp [T]
  have pre (k) (hk : k ∈ S) : σ.symm k ∈ S := (C.closed _).mp (by simpa)
  let u := σ.symm i
  let v := σ j
  have ui : σ u = i := σ.apply_symm_apply _
  have uj : u = j ↔ v = i := by rw [← σ.injective.eq_iff,ui]; exact eq_comm
  have vv : v ≠ j := fun h => ne (σ.injective (ij.trans h.symm))
  have uu : u ≠ i := by intro h; rw [h,ij] at ui; exact ne ui.symm
  have yu : y u = none := by rw [C.align _ (pre _ hi),ui,xi]
  have xv : x v = none := (C.align _ hj).symm.trans yj
  have um (e : v ≠ i) : u ∈ T := (mem _).mpr ⟨mt uj.mp e,uu,pre _ hi⟩
  have vm (e : v ≠ i) : v ∈ T := (mem _).mpr ⟨vv,e,(C.closed _).mpr hj⟩
  obtain ⟨p,hp⟩ := W
  have past (k) (hk : k ∈ T) (h g : V → Tint) (e : ∀ z, r z ≤ r w → h z = g z) :
      p k h = p k g := by
    have m := ((mem k).mp hk).2.2
    apply (hp k hk).1 h g
    rintro z (⟨l,hl,hz⟩ | ⟨l,hl,hz⟩)
    · apply e z (hz.trans (mx _ (pre k m) l ?_))
      rw [C.align _ (pre k m), Equiv.apply_symm_apply,hl]
    · exact e z (hz.trans (mx k m l hl))
  let Cut (h : V → Tint) (c d : Tint) : Prop :=
    c ≠ a i ∧ c ≠ h w ∧ d ≠ b j ∧ d ≠ h w ∧ c ≠ d ∧
    (v = i → Rel (b j) (a i) d c) ∧
    (v ≠ i → Rel (b u) (a i) (p u h) c ∧ Rel (b j) (a v) d (p v h))
  have moves (h) : ∃ c d, Cut h c d := by
    by_cases e : v = i
    · obtain ⟨c,d,h₁,h₂,h₃,h₄,h₅,h₆⟩ := double (a i) (b j) (h w)
      exact ⟨c,d,h₁,h₂,h₃,h₄,h₅,fun _ => rel_symm h₆,fun hn => (hn e).elim⟩
    have up := (hp u (um e)).2 h
    have vp := (hp v (vm e)).2 h
    have rel := up.2.2.1 yu
    have tv : τ u = v := by simp [τ,ui,v]
    change Rel _ (a (τ u)) _ (p (τ u) h) at rel
    rw [tv] at rel
    have hu : p u h ≠ b u := by simpa [shade,yu] using up.2.1
    have hv : p v h ≠ a v := by simpa [shade,xv] using vp.1
    obtain ⟨c,d,⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇⟩ :=
      extend _ (a i) _ _ (b j) _ (h w) hu hv rel
    exact ⟨c,d,h₁,h₂,h₄,h₅,h₇,fun he => (e he).elim,fun _ => ⟨h₃,rel_symm h₆⟩⟩
  choose c d cd using moves
  let clip (h : V → Tint) := fun z => if r z ≤ r w then h z else 0
  have fix (h : V → Tint) : Cut h (c (clip h)) (d (clip h)) := by
    have he (z) (hz : r z ≤ r w) : clip h z = h z := if_pos hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := cd (clip h)
    rw [he w le_rfl] at h₂ h₄
    refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,fun hn => ?_⟩
    simpa only [past _ (um hn) _ _ he,past _ (vm hn) _ _ he] using h₇ hn

  let q (k : I) (h : V → Tint) :=
    if k = i then c (clip h) else if k = j then d (clip h) else p k h
  have agree (k) (hk : k ∈ T) : q k = p k := by
    obtain ⟨h₁,h₂,_⟩ := (mem k).mp hk
    funext h
    simp [q,h₁,h₂]
  have clips (h g : V → Tint) (he : ∀ z, r z ≤ r w → h z = g z) : clip h = clip g := by
    funext z
    unfold clip
    split
    · exact he _ (by assumption)
    · rfl
  refine ⟨q, fun k hk => ?_⟩
  by_cases ki : k = i
  · subst k
    rw [xi,yi,ij]
    constructor
    · intro h g he
      have e := clips h g (fun z hz => he z (.inr ⟨w,rfl,hz⟩))
      simp [q,e]
    · intro h
      obtain ⟨h₁,h₂,_,_,h₅,_⟩ := fix h
      simpa [q,shade,Link,ne.symm] using And.intro h₁ (And.intro h₂ h₅)
  by_cases kj : k = j
  · subst k
    rw [xj,yj]
    constructor
    · intro h g he
      have e := clips h g (fun z hz => he z (.inl ⟨w,rfl,hz⟩))
      simp [q,e,ne.symm]
    · intro h
      obtain ⟨_,_,h₃,h₄,_,h₆,h₇⟩ := fix h
      refine ⟨by simpa [q,ne.symm,shade] using h₄,by simpa [q,ne.symm,shade] using h₃,
        fun _ => ?_, fun hn => (hn rfl).elim⟩
      change Rel (b j) (a v) (q j h) (q v h)
      by_cases e : v = i
      · rw [e]
        simpa [q,ne.symm] using h₆ e
      · rw [agree v (vm e)]
        simpa [q,ne.symm] using (h₇ e).2
  have km := (mem k).mpr ⟨kj,ki,hk⟩
  rw [agree _ km]
  refine ⟨(hp k km).1, fun h => ?_⟩
  obtain ⟨ha,hb,hl⟩ := (hp k km).2 h
  refine ⟨ha,hb,?_⟩
  by_cases he : σ k = i
  · have ku : k = u := σ.injective (he.trans ui.symm)
    subst k
    rw [yu,ui]
    have e : v ≠ i := mt uj.mpr kj
    exact ⟨fun _ => by simpa [q] using ((fix h).2.2.2.2.2.2 e).1,
      fun hn => (hn rfl).elim⟩
  have m : σ k ∈ T := (mem _).mpr ⟨fun e => ki (σ.injective (e.trans ij.symm)),he,
    (C.closed _).mpr hk⟩
  rw [agree _ m]
  have et : (σ.trans (Equiv.swap i (σ j))) k = σ k :=
    Equiv.swap_apply_of_ne_of_ne he (σ.injective.ne kj)
  rw [et] at hl
  exact hl

-- Contract the edges meeting at a highest-ranked input. The new static
-- join is the pair inequality needed by extend. Expanding in reverse order
-- then uses only colours already available at the time of each input.
lemma play (C : Circuit S σ x y a b) : Win S σ r x y a b := by
  classical
  induction S using Finset.strongInduction generalizing σ with
  | H S ih =>
    by_cases hs : ∀ i ∈ S, y i = none
    · exact still C hs
    push Not at hs
    obtain ⟨k,hk,hn⟩ := hs
    let F := S.filter (fun i => y i ≠ none)
    have ne : F.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨hk,hn⟩⟩
    obtain ⟨i,hi,maximum⟩ := F.exists_max_image (fun i => ((y i).map r).getD 0) ne
    obtain ⟨hm,hne⟩ := Finset.mem_filter.mp hi
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hne
    have lt : (S.erase i).erase (σ i) ⊂ S :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hm)
    refine expand C hm (j := σ i) rfl hw ?_ (ih _ lt (collapse C hm rfl hw))
    intro l hl z hz
    simpa [hw,hz] using maximum l (Finset.mem_filter.mpr ⟨hl,by simp [hz]⟩)

end Online
open Online

theorem onlineRing {n : ℕ} (r : V → ℕ)
    (x : Fin (n+3) → Option V) (g : Fin (n+3) → Tint)
    (sep : ∀ i v, x i = some v → x (i+1) = none)
    (_inj : ∀ i j v w, x i = some v → x j = some w → r v = r w → i = j)
    (ok : ∀ i, x i = none → x (i+1) = none → g i = g (i+1) →
      x (i-1) = none ∨ x (i+1+1) = none) :
    ∃ p : Fin (n+3) → (V → Tint) → Tint,
      (∀ i, Timely r (x i) (x (i+1)) (p i)) ∧
      ∀ i h, p i h ≠ shade h (x i) (g i) ∧
        p i h ≠ shade h (x (i+1)) (g (i+1)) ∧ p i h ≠ p (i+1) h := by
  let σ : Equiv.Perm (Fin (n+3)) := Equiv.addRight 1
  have ne (i : Fin (n+3)) : i + 1 ≠ i := by
    intro e
    have he : (1 : Fin (n+3)) = 0 := add_left_cancel (e.trans (add_zero i).symm)
    exact (ne_of_beq_false rfl) he
  have C : Circuit Finset.univ σ x (fun i => x (i+1)) g (fun i => g (i+1)) := by
    refine ⟨by simp,fun _ _ => rfl,?_,?_⟩
    · intro i _
      cases h : x i with
      | none => exact .inl rfl
      | some v => exact .inr (sep i v h)
    intro i _ h₁ h₂ he
    rcases ok i h₁ h₂ he with h|h
    · have hl : i - 1 ≠ i := by
        intro e
        exact ne i (by simpa only [e] using sub_add_cancel i 1)
      exact ⟨i - 1,Finset.mem_univ _,h, by simpa using h₁, hl, .inr (sub_add_cancel i 1)⟩
    · exact ⟨i + 1,Finset.mem_univ _,h₂,h,ne _,.inl rfl⟩
  obtain ⟨p,hp⟩ := play (r := r) C
  refine ⟨p,fun i => (hp i (Finset.mem_univ _)).1,fun i h => ?_⟩
  obtain ⟨ha,hb,hl⟩ := (hp i (Finset.mem_univ _)).2 h
  refine ⟨ha,hb,?_⟩
  by_cases e : x (i+1) = none
  · exact fun he => hl.1 e (.inl ⟨rfl,he⟩)
  · exact hl.2 e

end Astra

namespace Astra
/- Lift the cyclic construction to a graph by deleting either a simple cycle
or a longest path in a forest. Three dummy vertices complete a path to a
cycle without introducing any extra constraint between its ends. -/
namespace OnlineLift
open SimpleGraph SimpleGraph.Walk
open scoped Fin.CommRing
variable {V I : Type} {n : ℕ}
abbrev Col (V : Type) := (V → Tint) → Tint

def Paint (Q : SimpleGraph V) (r : V → ℕ) (x : V → Option V) (f : V → Option Tint) : Prop :=
  ∃ e : V → V → Col V, (∀ a b, e a b = e b a) ∧
    (∀ a b, Q.Adj a b → Timely r (x a) (x b) (e a b)) ∧
    (∀ a b h, Q.Adj a b → f a ≠ some (e a b h) ∧ ∀ k, x a = some k → h k ≠ e a b h) ∧
    (∀ a b c h, Q.Adj a b → Q.Adj a c → b ≠ c → e a b h ≠ e a c h)

def Good (R : SimpleGraph V) (e : V → V → Col V) (x : V → Option V)
    (f : V → Option Tint) (a : V) (c : Col V) : Prop :=
  (∀ h, f a ≠ some (c h) ∧ ∀ k, x a = some k → h k ≠ c h) ∧
  ∀ h b, R.Adj a b → c h ≠ e a b h

def dropLayer (Q : SimpleGraph V) (s t : I → V) : SimpleGraph V :=
  Q.deleteEdges (Set.range fun i => s(s i, t i))

lemma dropAdj {Q : SimpleGraph V} {s t : I → V} {x y : V} :
    (dropLayer Q s t).Adj x y ↔ Q.Adj x y ∧ ∀ i, s(s i, t i) ≠ s(x, y) := by
  simp [dropLayer, deleteEdges_adj, Set.mem_range]

lemma dropLt {Q : SimpleGraph V} {s t : I → V} (i : I) (h : Q.Adj (s i) (t i)) :
    dropLayer Q s t < Q := by
  refine ⟨fun _ _ h' => (dropAdj.mp h').1, fun h' => ?_⟩
  exact (dropAdj.mp (h' _ _ h)).2 i rfl

section
variable [Fintype V]

def bans (R : SimpleGraph V) [DecidableRel R.Adj] (e : V → V → Tint)
    (f : V → Option Tint) (x : V) : Finset Tint :=
  (f x).toList.toFinset ∪ (R.neighborFinset x).image (e x)

lemma bans_size (R : SimpleGraph V) [DecidableRel R.Adj] (e : V → V → Tint)
    (f : V → Option Tint) (x : V) :
    (bans R e f x).card ≤ R.degree x + (f x).toList.length := by
  rw [Nat.add_comm, ← card_neighborFinset_eq_degree]
  exact le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (List.toFinset_card_le _) Finset.card_image_le)

lemma excluded {Q R : SimpleGraph V} [DecidableRel Q.Adj] [DecidableRel R.Adj]
    (le : R ≤ Q) {x : V} {T : Finset V}
    (adj : ∀ y ∈ T, Q.Adj x y) (dis : ∀ y ∈ T, ¬ R.Adj x y) :
    R.degree x + T.card ≤ Q.degree x := by
  classical
  have h : R.neighborFinset x ∪ T ⊆ Q.neighborFinset x := by
    intro y hy
    rw [mem_neighborFinset]
    rcases Finset.mem_union.mp hy with hy | hy
    · exact le ((R.mem_neighborFinset _ _).mp hy)
    · exact adj _ hy
  have hd : Disjoint (R.neighborFinset x) T :=
    Finset.disjoint_left.mpr fun y hy hy' => dis _ hy' ((R.mem_neighborFinset _ _).mp hy)
  have hc := Finset.card_le_card h
  rwa [Finset.card_union_of_disjoint hd, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at hc

end

variable {Q : SimpleGraph V} {r : V → ℕ} {x : V → Option V} {f : V → Option Tint}

set_option maxHeartbeats 700000 in
lemma rebuild (s t : I → V) (e : V → V → Col V)
    (sym : ∀ a b, e a b = e b a)
    (tim : ∀ a b, (dropLayer Q s t).Adj a b → Timely r (x a) (x b) (e a b))
    (av : ∀ a b h, (dropLayer Q s t).Adj a b → f a ≠ some (e a b h) ∧
      ∀ k, x a = some k → h k ≠ e a b h)
    (inc : ∀ a b c h, (dropLayer Q s t).Adj a b → (dropLayer Q s t).Adj a c →
      b ≠ c → e a b h ≠ e a c h)
    (p : I → Col V)
    (localTime : ∀ i, Timely r (x (s i)) (x (t i)) (p i))
    (valid : ∀ i, Good (dropLayer Q s t) e x f (s i) (p i) ∧
      Good (dropLayer Q s t) e x f (t i) (p i))
    (neq : ∀ i j, i ≠ j → (s i = s j ∨ s i = t j ∨ t i = s j ∨ t i = t j) →
      ∀ h, p i h ≠ p j h) :
    Paint Q r x f := by
  classical
  let lookup (q : Sym2 V) : Option (Col V) :=
    if h : ∃ i, s(s i,t i) = q then some (p h.choose) else none
  let d (a b : V) := (lookup s(a,b)).getD (e a b)
  have casesAt (a b : V) (ab : Q.Adj a b) :
      ((dropLayer Q s t).Adj a b ∧ d a b = e a b) ∨
      ∃ i, ((s i = a ∧ t i = b) ∨ (s i = b ∧ t i = a)) ∧ d a b = p i ∧
        Good (dropLayer Q s t) e x f a (p i) := by
    by_cases hk : ∃ i, s(s i,t i) = s(a,b)
    · have he := Sym2.eq_iff.mp hk.choose_spec
      refine Or.inr ⟨hk.choose, he, by unfold d lookup; rw [dif_pos hk]; rfl, ?_⟩
      rcases he with ⟨he,_⟩ | ⟨_,he⟩
      · have hv := (valid hk.choose).1
        rwa [he] at hv
      · have hv := (valid hk.choose).2
        rwa [he] at hv
    · exact Or.inl ⟨dropAdj.mpr ⟨ab, not_exists.mp hk⟩, by unfold d lookup; rw [dif_neg hk]; rfl⟩
  refine ⟨d, fun a b => ?_, ?_, ?_, ?_⟩
  · unfold d
    rw [Sym2.eq_swap, sym]
  · intro a b ab
    rcases casesAt a b ab with ⟨ha, hd⟩ | ⟨i, hi, hd, _⟩
    · rw [hd]
      exact tim a b ha
    · rw [hd]
      rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact localTime i
      · exact fun h h' hh => localTime i h h' (fun k hk => hh k hk.symm)
  · intro a b h ab
    rcases casesAt a b ab with ⟨ha, hd⟩ | ⟨i, _, hd, hb⟩
    · rw [hd]
      exact av _ _ h ha
    · rw [hd]
      exact hb.1 h
  · intro a b c h ab ac bc
    rcases casesAt a b ab with ⟨hy, hd⟩ | ⟨i, hi, hd, hb⟩ <;>
      rcases casesAt a c ac with ⟨hz, hd'⟩ | ⟨j, hj, hd', hb'⟩ <;> rw [hd, hd']
    · exact inc a b c h hy hz bc
    · exact (hb'.2 h b hy).symm
    · exact hb.2 h c hz
    · exact neq i j (by grind) (by grind) h

variable [Fintype V]

set_option maxHeartbeats 1600000 in
lemma strip [DecidableRel Q.Adj]
    (sp : ∀ a b k, Q.Adj a b → x a = some k → x b = none ∧ (f b).isSome = true)
    (de : ∀ a k, x a = some k → Q.degree a ≤ 2 ∧ f a = none)
    (inj : ∀ a b v w, x a = some v → x b = some w → r v = r w → a = b)
    (proper : ∀ a b c, Q.Adj a b → f a = some c → f b ≠ some c)
    (cap : ∀ v, Q.degree v + (f v).toList.length ≤ 3)
    (ih : ∀ R < Q, Paint R r x f)
    (s : Fin (n+3) → V) (D : Fin (n+3) → Prop)
    (start : D 0) (step : D 1)
    (unq : ∀ i j, D i → D j → s i = s j → i = j)
    (adj : ∀ i, D i → D (i+1) → Q.Adj (s i) (s (i+1)))
    (neighbor : ∀ i, D i → D (i-1) ∨ D (i+1))
    (bound : ∀ i, D i → ¬ (D (i-1) ∧ D (i+1)) → Q.degree (s i) = 1)
    (bridge : ∀ i, D (i-1) → D (i+1+1) → D i ∧ D (i+1)) :
    Paint Q r x f := by
  classical
  let J := {i : Fin (n+3) // D i ∧ D (i+1)}
  let a : J → V := fun i => s i.val
  let b : J → V := fun i => s (i.val+1)
  let R := dropLayer Q a b
  have lt : R < Q := dropLt (s := a) (t := b) ⟨0,start,by simpa using step⟩ (adj 0 start (by simpa using step))
  obtain ⟨e,sym,tim,av,inc⟩ := ih R lt
  let e₀ := fun u v => e u v (fun _ => 0)
  have diff (i) (di : D i) : R.degree (s i) + 2 ≤ Q.degree (s i) ∨
      Q.degree (s i) = 1 ∧ R.degree (s i) = 0 := by
    by_cases h : D (i-1) ∧ D (i+1)
    · left
      have hne : s (i-1) ≠ s (i+1) := by
        intro he
        have h' := unq _ _ h.1 h.2 he
        simp only [sub_eq_iff_eq_add, add_assoc i, left_eq_add] at h'
        exact (ne_of_beq_false rfl) h'
      have prev : Q.Adj (s i) (s (i-1)) := by
        simpa using (adj (i-1) h.1 (by simpa using di)).symm
      have np : ¬R.Adj (s i) (s (i-1)) := by
        intro t
        apply (dropAdj.mp t.symm).2 ⟨i-1,h.1,by simpa using di⟩
        simp [a,b]
      have nn : ¬R.Adj (s i) (s (i+1)) := fun t =>
        (dropAdj.mp t).2 ⟨i,di,h.2⟩ rfl
      have cc := excluded lt.le (x := s i) (T := {s (i-1),s (i+1)})
        (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using
          And.intro prev (adj i di h.2))
        (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using
          And.intro np nn)
      rwa [Finset.card_pair hne] at cc
    · right
      have hh := bound i di h
      refine ⟨hh,?_⟩
      have nei : ∃ v, Q.Adj (s i) v ∧ ¬R.Adj (s i) v := by
        by_cases next : D (i+1)
        · exact ⟨_,adj i di next,fun t => (dropAdj.mp t).2 ⟨i,di,next⟩ rfl⟩
        have prev : D (i-1) := (neighbor i di).resolve_right next
        refine ⟨s (i-1),by simpa using (adj (i-1) prev (by simpa using di)).symm,?_⟩
        intro t
        apply (dropAdj.mp t.symm).2 ⟨i-1,prev,by simpa using di⟩
        simp [a,b]
      obtain ⟨v,hv,nv⟩ := nei
      have cc := excluded lt.le (x := s i) (T := {v})
        (by simpa using hv) (by simpa using nv)
      rw [Finset.card_singleton] at cc
      omega
  have one (i) (di : D i) : R.degree (s i) + (f (s i)).toList.length ≤ 1 := by
    have h₁ := cap (s i)
    have h₂ : (f (s i)).toList.length ≤ 1 := by cases f (s i) <;> simp
    rcases diff i di with h | h <;> omega
  have pick (i) : ∃ g : Tint, ∀ c, D i → c ∈ bans R e₀ f (s i) → c = g := by
    by_cases di : D i
    · have hc := (bans_size R e₀ f (s i)).trans (one i di)
      by_cases h : (bans R e₀ f (s i)).Nonempty
      · obtain ⟨g,hg⟩ := h
        exact ⟨g,fun _ _ t => Finset.card_le_one.mp hc _ t _ hg⟩
      · exact ⟨0,fun c _ t => (h ⟨c,t⟩).elim⟩
    · exact ⟨0,fun _ h => (di h).elim⟩
  choose g hg using pick
  let X (i) := if D i then x (s i) else none
  have yes (i) (di : D i) : X i = x (s i) := if_pos di
  have active (i v) (h : X i = some v) : D i ∧ x (s i) = some v := by
    simpa [X] using h
  have fx (i) (di : D i) (z : (f (s i)).isSome = true) : f (s i) = some (g i) := by
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp z
    rw [← hg i u di (by simp [bans,hu])]
    exact hu
  have sep (i v) (h : X i = some v) : X (i+1) = none := by
    obtain ⟨di,hi⟩ := active i v h
    by_cases dj : D (i+1)
    · exact (yes _ dj).trans (sp _ _ v (adj _ di dj) hi).1
    · exact if_neg dj
  have unique (i j v w) (h : X i = some v) (k : X j = some w) (l : r v = r w) : i = j := by
    obtain ⟨di,hi⟩ := active i v h
    obtain ⟨dj,hj⟩ := active j w k
    exact unq _ _ di dj (inj _ _ v w hi hj l)
  have ok (i) (_ : X i = none) (_ : X (i+1) = none) (he : g i = g (i+1)) :
      X (i-1) = none ∨ X (i+1+1) = none := by
    cases hp : X (i-1) with
    | none => exact .inl rfl
    | some v =>
      cases hn : X (i+1+1) with
      | none => exact .inr rfl
      | some w =>
        obtain ⟨dp,ap⟩ := active _ _ hp
        obtain ⟨dn,an⟩ := active _ _ hn
        obtain ⟨di,dj⟩ := bridge i dp dn
        have ep : Q.Adj (s (i-1)) (s i) := by simpa using adj (i-1) dp (by simpa using di)
        have fi := fx i di (sp _ _ v ep ap).2
        have fj := fx (i+1) dj (sp _ _ w (adj _ dj dn).symm an).2
        exact (proper _ _ _ (adj i di dj) fi (he.symm ▸ fj)).elim
  obtain ⟨p,tp,pp⟩ := onlineRing r X g sep unique ok
  -- Any surviving edge at this layer has two fixed endpoints. Its colour
  -- therefore agrees with the one computed at the constant input.
  have good (i) (di : D i) (c : Col V) (avoid : ∀ h, c h ≠ shade h (X i) (g i)) :
      Good R e x f (s i) c := by
    have st (z) (hz : R.Adj (s i) z) : x (s i) = none ∧ x z = none := by
      have pos : 0 < R.degree (s i) := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z,(R.mem_neighborFinset _ _).mpr hz⟩
      constructor
      · cases hi : x (s i) with
        | none => rfl
        | some k =>
          have h := (de _ _ hi).1
          rcases diff i di with h'|h' <;> omega
      · cases hi : x z with
        | none => rfl
        | some k =>
          obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (sp _ _ k (lt.le hz.symm) hi).2
          have h := one i di
          simp [hu] at h
          omega
    refine ⟨fun h => ⟨?_,?_⟩, ?_⟩
    · intro he
      have hi : x (s i) = none := by
        cases hh : x (s i) with
        | none => rfl
        | some k => rw [(de _ k hh).2] at he; contradiction
      have eq := hg i (c h) di (by simp [bans,he])
      exact avoid h (by simpa [shade,yes i di,hi] using eq)
    · intro k hk
      exact Ne.symm (by simpa [shade,yes i di,hk] using avoid h)
    · intro h z hz cc
      obtain ⟨u,v⟩ := st z hz
      have eq := tim _ _ hz h (fun _ => 0) (by simp [u,v,Early])
      have gg := hg i (e₀ (s i) z) di (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ((R.mem_neighborFinset _ _).mpr hz)))
      exact avoid h (by simpa [shade,yes i di,u] using cc.trans (eq.trans gg))
  refine rebuild a b e sym tim av inc (fun i => p i.val) ?_ ?_ ?_
  · intro i
    simpa only [a,b,yes i.val i.property.1,yes _ i.property.2] using tp i.val
  · intro i
    exact ⟨good i.val i.property.1 _ (fun h => (pp _ h).1),
      good (i.val+1) i.property.2 _ (fun h => (pp i.val h).2.1)⟩
  · intro i j ne eq h
    have ni : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    change p i.val h ≠ p j.val h
    rcases eq with e | e | e | e
    · exact (ni (unq _ _ i.property.1 j.property.1 e)).elim
    · rw [unq _ _ i.property.1 j.property.2 e]
      exact (pp _ h).2.2.symm
    · rw [← unq _ _ i.property.2 j.property.1 e]
      exact (pp _ h).2.2
    · exact (ni (add_right_cancel (unq _ _ i.property.2 j.property.2 e))).elim

lemma forestEnd [DecidableRel Q.Adj] (acy : Q.IsAcyclic) {a b : V} {p : Q.Walk a b}
    (hp : p.IsPath) (pos : 0 < p.length)
    (long : ∀ u v (q : Q.Walk u v), q.IsPath → q.length ≤ p.length) : Q.degree a = 1 := by
  refine degree_eq_one_iff_existsUnique_adj.mpr ⟨p.snd,
    p.adj_snd (not_nil_iff_lt_length.mpr pos), fun w hw => ?_⟩
  apply acy.eq_snd_of_adj_start hp hw
  by_contra he
  have h3 := long _ _ (cons hw.symm p) (hp.cons he)
  simp at h3

set_option maxHeartbeats 1200000 in
theorem solve (Q : SimpleGraph V) [dq : DecidableRel Q.Adj]
    (r : V → ℕ) (x : V → Option V) (f : V → Option Tint)
    (cap : ∀ v, Q.degree v + (f v).toList.length ≤ 3)
    (sp : ∀ a b k, Q.Adj a b → x a = some k → x b = none ∧ (f b).isSome = true)
    (de : ∀ a k, x a = some k → Q.degree a ≤ 2 ∧ f a = none)
    (inj : ∀ a b v w, x a = some v → x b = some w → r v = r w → a = b)
    (proper : ∀ a b c, Q.Adj a b → f a = some c → f b ≠ some c) :
    Paint Q r x f := by
  classical
  revert cap sp de proper dq
  induction Q using WellFoundedLT.induction with
  | ind Q ih =>
    intro dq cap sp de proper
    have recur (R : SimpleGraph V) (lt : R < Q) : Paint R r x f := by
      refine @ih R lt (fun _ _ => Classical.propDecidable _) ?_
        (fun a b k ab => sp a b k (lt.le ab)) ?_ (fun a b c ab => proper a b c (lt.le ab))
      · intro v
        exact le_trans (Nat.add_le_add_right (degree_le_of_le lt.le) _) (cap v)
      · intro a k h
        exact ⟨(degree_le_of_le lt.le).trans (de a k h).1, (de a k h).2⟩
    by_cases he : ∃ u v, Q.Adj u v
    · obtain ⟨u,v,huv⟩ := he
      by_cases acy : Q.IsAcyclic
      · let _ : Nonempty V := ⟨u⟩
        obtain ⟨a,b,p,hp,long⟩ := exists_isPath_forall_isPath_length_le_length Q
        have pos : 0 < p.length := by
          simpa [Nat.succ_le_iff] using long u v (cons huv nil) (by simp [cons_isPath_iff,huv.ne])
        have fa := forestEnd acy hp pos long
        have fb := forestEnd acy hp.reverse (by simpa using pos)
          (by simpa using long)
        let s := fun i : Fin (p.length+1+3) => p.getVert i.val
        let D := fun i : Fin (p.length+1+3) => i.val ≤ p.length
        have next (i) (h : D i) : (i+1 : Fin (p.length+1+3)).val = i.val+1 :=
          Fin.val_add_one_of_lt' (by unfold D at h; omega)
        refine strip sp de inj proper cap recur s D (by simp [D]) (by simpa [D,Nat.succ_le_iff] using pos)
          ?_ ?_ ?_ ?_ ?_
        · intro i j di dj h
          exact Fin.ext (hp.getVert_injOn di dj h)
        · intro i di dj
          unfold s
          rw [next i di]
          exact p.adj_getVert_succ (by unfold D at dj; rw [next i di] at dj; omega)
        · intro i di
          by_cases h : i = 0
          · right
            subst i
            simpa [D,Nat.succ_le_iff] using pos
          · left
            unfold D at *
            rw [Fin.val_sub_one_of_ne_zero h]
            omega
        · intro i di no
          by_cases z : i = 0
          · subst i
            change Q.degree (p.getVert 0) = 1
            rwa [p.getVert_zero]
          have e : i.val = p.length := by
            have v := next i di
            unfold D at *
            rw [Fin.val_sub_one_of_ne_zero z,v] at no
            omega
          change Q.degree (p.getVert i.val) = 1
          rwa [e,p.getVert_length]
        · intro i di dj
          have h₁ := next _ di
          rw [sub_add_cancel] at h₁
          have h₂ : (i+1).val = i.val+1 :=
            Fin.val_add_one_of_lt' (by unfold D at di; omega)
          have h₃ : (i+1+1).val = (i+1).val+1 :=
            Fin.val_add_one_of_lt' (by unfold D at di; omega)
          unfold D at *
          omega
      · unfold IsAcyclic at acy
        push Not at acy
        obtain ⟨w,p,hp⟩ := acy
        have h₃ := hp.three_le_length
        obtain ⟨g⟩ := (cycleGraph_isContained_iff (G := Q) (n := p.length - 3 + 3)
          (by omega)).mpr ⟨w,p,hp,by omega⟩
        refine strip sp de inj proper cap recur g.toHom (fun _ => True) trivial trivial
          (fun _ _ _ _ h => g.injective h) (fun i _ _ => g.toHom.map_rel' ?_)
          (fun _ _ => .inl trivial) (fun _ _ h => (h ⟨trivial,trivial⟩).elim)
          (fun _ _ _ => ⟨trivial,trivial⟩)
        rw [cycleGraph_adj]
        exact Or.inr (by simp)
    · exact ⟨fun _ _ _ => 0, fun _ _ => rfl, fun a b h => (he ⟨a,b,h⟩).elim,
        fun a b _ h => (he ⟨a,b,h⟩).elim, fun a b _ _ h => (he ⟨a,b,h⟩).elim⟩

end OnlineLift
open SimpleGraph
variable {V : Type}

theorem onlineGraph [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (r : V → ℕ) (x : V → Option V) (f : V → Option Tint)
    (cap : ∀ v, Q.degree v + (f v).toList.length ≤ 3)
    (sp : ∀ a b k, Q.Adj a b → x a = some k → x b = none ∧ (f b).isSome = true)
    (de : ∀ a k, x a = some k → Q.degree a = 2 ∧ f a = none)
    (inj : ∀ a b v w, x a = some v → x b = some w → r v = r w → a = b)
    (proper : ∀ a b c, Q.Adj a b → f a = some c → f b ≠ some c) :
    ∃ e : V → V → (V → Tint) → Tint, (∀ a b, e a b = e b a) ∧
      (∀ a b, Q.Adj a b → Timely r (x a) (x b) (e a b)) ∧
      (∀ a b h, Q.Adj a b → f a ≠ some (e a b h) ∧ ∀ k, x a = some k → h k ≠ e a b h) ∧
      (∀ a b c h, Q.Adj a b → Q.Adj a c → b ≠ c → e a b h ≠ e a c h) := by
  exact OnlineLift.solve Q r x f cap sp
    (fun a k h => ⟨(de a k h).1.le,(de a k h).2⟩) inj proper
end Astra

/- Filling a clique of order five subject to one boundary edge per vertex. -/

namespace Astra
namespace CliqueFive

abbrev Table := Fin 5 → Fin 5 → Fin 7

def Good (b : Fin 5 → Fin 7) (c : Table) : Prop :=
  (∀ i j, c i j = c j i) ∧
  (∀ i j, c i j ≠ b i) ∧
  (∀ i j, i ≠ j → c i i ≠ c j j) ∧
  (∀ i j k, j ≠ k → c i j ≠ c i k)

def Family (b : Fin 5 → Fin 7) : Prop :=
  ∃ C : Fin 6 → Table, (∀ a, Good b (C a)) ∧
    (∀ i a d, a ≠ d → C a i i ≠ C d i i)

lemma pick {b : Fin 5 → Fin 7} (h : Family b) (n : Fin 5 → Fin 7) :
    ∃ c, Good b c ∧ ∀ i, c i i ≠ n i := by
  obtain ⟨C,hc,hi⟩ := h
  by_contra h
  have bad (a : Fin 6) : ∃ i, C a i i = n i := by
    by_contra hn
    exact h ⟨_, hc a, not_exists.mp hn⟩
  choose r hr using bad
  have inj : Function.Injective r := by
    intro a d had
    by_contra hne
    apply hi (r d) _ _ hne
    have e := hr a
    rw [had] at e
    exact e.trans (hr d).symm
  have := Fintype.card_le_of_injective _ inj
  simp at this

lemma same {a b : Fin 5 → Fin 7} (he : ∀ i j, a i = a j ↔ b i = b j) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ i, σ (a i) = b i := by
  have lift (x : Set.range a) : ∃ i, a i = x.val := x.property
  choose r hr using lift
  have inj : Function.Injective (fun x => b (r x)) := by
    intro x y h
    exact Subtype.ext ((hr x).symm.trans (((he _ _).mpr h).trans (hr y)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : Set.range a => x.val) _ Subtype.val_injective inj
  refine ⟨σ, fun i => ?_⟩
  let x : Set.range a := ⟨a i, i, rfl⟩
  exact (hσ x).trans ((he _ _).mp (hr x))

lemma liftFamily {a b : Fin 5 → Fin 7} (h : Family a)
    (he : ∀ i j, a i = a j ↔ b i = b j) : Family b := by
  obtain ⟨σ,hs⟩ := same he
  obtain ⟨C,hc,hi⟩ := h
  refine ⟨fun d i j => σ (C d i j), fun d => ?_, fun i a d h => σ.injective.ne (hi i a d h)⟩
  obtain ⟨sym,av,vert,edge⟩ := hc d
  exact ⟨fun i j => congrArg σ (sym i j), fun i j => by
    rw [← hs]
    exact σ.injective.ne (av i j), fun i j h => σ.injective.ne (vert i j h),
    fun i j k h => σ.injective.ne (edge i j k h)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family0 : Family ![0,0,0,0,0] := by
  exact ⟨![
    ![![1,3,2,5,4],![3,2,4,1,6],![2,4,3,6,1],![5,1,6,4,2],![4,6,1,2,5]],
    ![![2,3,1,4,5],![3,1,2,5,4],![1,2,4,6,3],![4,5,6,3,1],![5,4,3,1,6]],
    ![![3,1,2,4,5],![1,4,3,2,6],![2,3,5,1,4],![4,2,1,6,3],![5,6,4,3,1]],
    ![![4,1,2,3,5],![1,3,4,2,6],![2,4,6,1,3],![3,2,1,5,4],![5,6,3,4,2]],
    ![![5,1,2,3,4],![1,6,3,4,2],![2,3,1,5,6],![3,4,5,2,1],![4,2,6,1,3]],
    ![![6,1,3,2,5],![1,5,4,3,2],![3,4,2,5,1],![2,3,5,1,6],![5,2,1,6,4]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family1 : Family ![0,1,1,1,1] := by
  exact ⟨![
    ![![1,2,3,4,5],![2,0,4,5,3],![3,4,2,0,6],![4,5,0,3,2],![5,3,6,2,4]],
    ![![2,4,3,6,5],![4,3,5,0,2],![3,5,0,2,4],![6,0,2,5,3],![5,2,4,3,6]],
    ![![3,4,2,5,6],![4,2,5,0,3],![2,5,4,3,0],![5,0,3,6,2],![6,3,0,2,5]],
    ![![4,2,3,5,6],![2,5,0,6,3],![3,0,6,2,5],![5,6,2,0,4],![6,3,5,4,2]],
    ![![5,2,4,3,6],![2,6,0,5,3],![4,0,3,6,5],![3,5,6,4,2],![6,3,5,2,0]],
    ![![6,2,3,4,5],![2,4,0,3,6],![3,0,5,6,2],![4,3,6,2,0],![5,6,2,0,3]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family2 : Family ![0,0,1,1,1] := by
  exact ⟨![
    ![![1,3,2,4,5],![3,2,4,5,6],![2,4,0,6,3],![4,5,6,3,0],![5,6,3,0,4]],
    ![![2,3,4,6,5],![3,1,5,2,4],![4,5,3,0,2],![6,2,0,5,3],![5,4,2,3,6]],
    ![![3,1,4,2,6],![1,4,5,3,2],![4,5,2,0,3],![2,3,0,6,4],![6,2,3,4,5]],
    ![![4,1,2,3,5],![1,5,3,2,4],![2,3,6,4,0],![3,2,4,0,6],![5,4,0,6,2]],
    ![![5,1,2,3,4],![1,6,3,4,2],![2,3,4,0,5],![3,4,0,2,6],![4,2,5,6,3]],
    ![![6,1,2,3,4],![1,3,4,2,5],![2,4,5,0,3],![3,2,0,4,6],![4,5,3,6,0]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family3 : Family ![0,1,2,2,2] := by
  exact ⟨![
    ![![1,2,4,5,3],![2,0,5,3,4],![4,5,3,0,1],![5,3,0,4,6],![3,4,1,6,5]],
    ![![2,4,1,6,3],![4,3,6,5,0],![1,6,0,3,5],![6,5,3,1,4],![3,0,5,4,6]],
    ![![3,4,1,5,6],![4,2,0,3,5],![1,0,5,4,3],![5,3,4,6,0],![6,5,3,0,4]],
    ![![4,2,1,3,5],![2,5,0,4,3],![1,0,6,5,4],![3,4,5,0,6],![5,3,4,6,1]],
    ![![5,2,1,4,3],![2,6,0,5,4],![1,0,4,6,5],![4,5,6,3,1],![3,4,5,1,0]],
    ![![6,2,3,1,4],![2,4,0,3,5],![3,0,1,4,6],![1,3,4,5,0],![4,5,6,0,3]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family4 : Family ![0,0,0,1,1] := by
  exact ⟨![
    ![![1,3,4,2,5],![3,2,1,4,6],![4,1,3,5,2],![2,4,5,0,3],![5,6,2,3,4]],
    ![![2,3,1,4,5],![3,1,5,2,4],![1,5,4,3,2],![4,2,3,5,0],![5,4,2,0,6]],
    ![![3,1,2,4,6],![1,4,5,2,3],![2,5,1,3,4],![4,2,3,6,0],![6,3,4,0,5]],
    ![![4,1,2,3,5],![1,5,3,4,2],![2,3,6,5,4],![3,4,5,2,0],![5,2,4,0,3]],
    ![![5,1,3,2,6],![1,6,4,5,2],![3,4,2,6,5],![2,5,6,3,4],![6,2,5,4,0]],
    ![![6,1,2,3,4],![1,3,4,2,5],![2,4,5,6,3],![3,2,6,4,0],![4,5,3,0,2]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family5 : Family ![0,1,1,2,2] := by
  exact ⟨![
    ![![1,2,3,4,5],![2,0,4,5,3],![3,4,2,0,6],![4,5,0,3,1],![5,3,6,1,4]],
    ![![2,4,5,1,3],![4,3,2,6,5],![5,2,0,3,4],![1,6,3,5,0],![3,5,4,0,6]],
    ![![3,4,2,1,6],![4,2,5,0,3],![2,5,4,3,0],![1,0,3,6,4],![6,3,0,4,5]],
    ![![4,2,3,1,5],![2,5,0,4,3],![3,0,6,5,4],![1,4,5,0,6],![5,3,4,6,1]],
    ![![5,2,4,1,3],![2,6,5,3,4],![4,5,3,0,6],![1,3,0,4,5],![3,4,6,5,0]],
    ![![6,2,3,4,1],![2,4,0,3,5],![3,0,5,6,4],![4,3,6,1,0],![1,5,4,0,3]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family6 : Family ![0,0,1,2,2] := by
  exact ⟨![
    ![![1,3,2,4,5],![3,2,4,1,6],![2,4,0,5,3],![4,1,5,3,0],![5,6,3,0,4]],
    ![![2,3,5,1,4],![3,1,2,4,5],![5,2,3,6,0],![1,4,6,5,3],![4,5,0,3,6]],
    ![![3,1,5,4,6],![1,4,6,5,3],![5,6,2,0,4],![4,5,0,6,1],![6,3,4,1,5]],
    ![![4,1,2,3,5],![1,5,4,6,3],![2,4,6,5,0],![3,6,5,0,4],![5,3,0,4,1]],
    ![![5,1,2,3,4],![1,6,3,4,5],![2,3,4,5,0],![3,4,5,1,6],![4,5,0,6,3]],
    ![![6,1,2,3,4],![1,3,4,5,6],![2,4,5,0,3],![3,5,0,4,1],![4,6,3,1,0]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family7 : Family ![0,1,2,3,3] := by
  exact ⟨![
    ![![1,3,4,5,2],![3,0,5,4,6],![4,5,3,6,0],![5,4,6,2,1],![2,6,0,1,4]],
    ![![2,4,3,1,5],![4,3,5,0,2],![3,5,0,6,1],![1,0,6,5,4],![5,2,1,4,6]],
    ![![3,4,5,1,2],![4,2,3,5,0],![5,3,4,0,1],![1,5,0,6,4],![2,0,1,4,5]],
    ![![4,2,1,5,6],![2,5,0,6,4],![1,0,6,4,5],![5,6,4,0,2],![6,4,5,2,1]],
    ![![5,2,3,1,4],![2,6,4,0,5],![3,4,1,5,6],![1,0,5,4,2],![4,5,6,2,0]],
    ![![6,2,1,4,5],![2,4,0,5,6],![1,0,5,6,4],![4,5,6,1,0],![5,6,4,0,2]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family8 : Family ![0,0,0,0,1] := by
  exact ⟨![
    ![![1,3,2,5,4],![3,2,4,1,6],![2,4,3,6,5],![5,1,6,4,2],![4,6,5,2,0]],
    ![![2,3,1,4,5],![3,1,5,2,4],![1,5,4,6,2],![4,2,6,5,3],![5,4,2,3,6]],
    ![![3,1,2,4,6],![1,4,6,5,3],![2,6,1,3,4],![4,5,3,6,2],![6,3,4,2,5]],
    ![![4,1,2,3,5],![1,5,3,4,2],![2,3,6,1,4],![3,4,1,2,6],![5,2,4,6,3]],
    ![![5,1,3,4,2],![1,6,4,2,3],![3,4,2,1,5],![4,2,1,3,6],![2,3,5,6,4]],
    ![![6,1,2,3,4],![1,3,4,2,6],![2,4,5,6,3],![3,2,6,1,5],![4,6,3,5,2]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family9 : Family ![0,1,1,1,2] := by
  exact ⟨![
    ![![1,2,3,4,5],![2,0,4,6,3],![3,4,2,5,6],![4,6,5,3,0],![5,3,6,0,4]],
    ![![2,4,3,6,1],![4,3,6,0,5],![3,6,0,2,4],![6,0,2,5,3],![1,5,4,3,6]],
    ![![3,4,2,5,1],![4,2,5,0,3],![2,5,4,3,0],![5,0,3,6,4],![1,3,0,4,5]],
    ![![4,2,3,5,6],![2,5,0,6,3],![3,0,6,2,5],![5,6,2,0,4],![6,3,5,4,1]],
    ![![5,2,4,3,1],![2,6,0,5,3],![4,0,3,2,5],![3,5,2,4,6],![1,3,5,6,0]],
    ![![6,2,3,4,1],![2,4,0,3,5],![3,0,5,6,4],![4,3,6,2,0],![1,5,4,0,3]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family10 : Family ![0,0,1,1,2] := by
  exact ⟨![
    ![![1,3,2,4,5],![3,2,4,5,1],![2,4,0,6,3],![4,5,6,3,0],![5,1,3,0,4]],
    ![![2,3,4,6,1],![3,1,6,2,4],![4,6,3,0,5],![6,2,0,5,3],![1,4,5,3,6]],
    ![![3,1,4,2,6],![1,4,6,5,3],![4,6,2,3,0],![2,5,3,6,4],![6,3,0,4,5]],
    ![![4,1,2,3,5],![1,5,3,2,4],![2,3,6,4,0],![3,2,4,0,6],![5,4,0,6,1]],
    ![![5,1,2,3,4],![1,6,3,4,5],![2,3,4,5,0],![3,4,5,2,6],![4,5,0,6,3]],
    ![![6,1,2,3,4],![1,3,4,2,5],![2,4,5,0,3],![3,2,0,4,6],![4,5,3,6,0]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family11 : Family ![0,1,2,2,3] := by
  exact ⟨![
    ![![1,2,4,3,5],![2,0,5,6,4],![4,5,3,0,6],![3,6,0,4,1],![5,4,6,1,2]],
    ![![2,4,1,3,5],![4,3,5,0,2],![1,5,0,6,4],![3,0,6,5,1],![5,2,4,1,6]],
    ![![3,4,1,5,2],![4,2,5,0,6],![1,5,4,3,0],![5,0,3,6,1],![2,6,0,1,5]],
    ![![4,2,1,3,5],![2,5,3,4,0],![1,3,6,5,4],![3,4,5,0,6],![5,0,4,6,1]],
    ![![5,2,3,4,1],![2,6,4,0,5],![3,4,1,5,0],![4,0,5,3,6],![1,5,0,6,4]],
    ![![6,2,3,4,1],![2,4,0,3,6],![3,0,5,6,4],![4,3,6,1,5],![1,6,4,5,0]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family12 : Family ![0,0,0,1,2] := by
  exact ⟨![
    ![![1,3,2,4,5],![3,2,4,5,6],![2,4,3,6,1],![4,5,6,0,3],![5,6,1,3,4]],
    ![![2,3,1,4,5],![3,1,5,2,4],![1,5,4,6,3],![4,2,6,5,0],![5,4,3,0,6]],
    ![![3,1,2,4,6],![1,4,5,2,3],![2,5,1,3,4],![4,2,3,6,0],![6,3,4,0,5]],
    ![![4,1,2,3,5],![1,5,3,4,6],![2,3,6,5,1],![3,4,5,2,0],![5,6,1,0,3]],
    ![![5,1,3,2,4],![1,6,5,4,3],![3,5,2,6,1],![2,4,6,3,5],![4,3,1,5,0]],
    ![![6,1,2,3,4],![1,3,4,2,5],![2,4,5,6,3],![3,2,6,4,0],![4,5,3,0,1]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family13 : Family ![0,1,1,2,3] := by
  exact ⟨![
    ![![1,2,3,4,5],![2,0,4,5,6],![3,4,2,6,0],![4,5,6,3,1],![5,6,0,1,4]],
    ![![2,4,5,6,1],![4,3,6,0,5],![5,6,0,3,2],![6,0,3,5,4],![1,5,2,4,6]],
    ![![3,4,2,5,1],![4,2,5,0,6],![2,5,4,3,0],![5,0,3,6,4],![1,6,0,4,5]],
    ![![4,2,3,1,5],![2,5,0,3,4],![3,0,6,4,2],![1,3,4,0,6],![5,4,2,6,1]],
    ![![5,2,4,1,6],![2,6,0,3,4],![4,0,3,6,2],![1,3,6,4,5],![6,4,2,5,0]],
    ![![6,2,3,4,1],![2,4,0,3,5],![3,0,5,6,4],![4,3,6,1,0],![1,5,4,0,2]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family14 : Family ![0,0,1,2,3] := by
  exact ⟨![
    ![![1,3,2,4,5],![3,2,4,6,1],![2,4,0,5,6],![4,6,5,3,0],![5,1,6,0,4]],
    ![![2,3,5,6,4],![3,1,6,4,5],![5,6,3,0,2],![6,4,0,5,1],![4,5,2,1,6]],
    ![![3,1,5,4,2],![1,4,3,5,6],![5,3,2,0,4],![4,5,0,6,1],![2,6,4,1,5]],
    ![![4,1,2,3,5],![1,5,3,4,2],![2,3,6,5,0],![3,4,5,0,6],![5,2,0,6,1]],
    ![![5,1,2,3,4],![1,6,3,4,2],![2,3,4,0,5],![3,4,0,1,6],![4,2,5,6,0]],
    ![![6,1,2,3,4],![1,3,4,5,6],![2,4,5,6,0],![3,5,6,4,1],![4,6,0,1,2]]], by
    unfold Good
    decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma family15 : Family ![0,1,2,3,4] := by
  exact ⟨![
    ![![1,2,4,5,3],![2,0,5,4,6],![4,5,3,6,0],![5,4,6,2,1],![3,6,0,1,5]],
    ![![2,4,1,6,3],![4,3,6,5,0],![1,6,0,4,5],![6,5,4,1,2],![3,0,5,2,6]],
    ![![3,2,1,5,6],![2,4,6,0,5],![1,6,5,4,3],![5,0,4,6,1],![6,5,3,1,0]],
    ![![4,3,1,2,5],![3,2,5,4,0],![1,5,6,0,3],![2,4,0,5,6],![5,0,3,6,1]],
    ![![5,2,3,1,6],![2,6,0,5,3],![3,0,1,6,5],![1,5,6,4,0],![6,3,5,0,2]],
    ![![6,2,1,4,5],![2,5,3,6,0],![1,3,4,5,6],![4,6,5,0,1],![5,0,6,1,3]]], by
    unfold Good
    decide⟩

def gap (b : Fin 5 → Fin 7) : Bool × Bool × Bool × Bool :=
  (decide (b 0 ≠ b 1), decide (b 1 ≠ b 2), decide (b 2 ≠ b 3), decide (b 3 ≠ b 4))

set_option maxHeartbeats 1200000 in
lemma sameGap {a b : Fin 5 → Fin 7} (ha : Monotone a) (hb : Monotone b)
    (h : gap a = gap b) : ∀ i j, a i = a j ↔ b i = b j := by
  simp only [gap, Prod.mk.injEq, decide_eq_decide, ne_eq, not_iff_not] at h
  have ha₀ := ha (show (0 : Fin 5) ≤ 1 by decide)
  have ha₁ := ha (show (1 : Fin 5) ≤ 2 by decide)
  have ha₂ := ha (show (2 : Fin 5) ≤ 3 by decide)
  have ha₃ := ha (show (3 : Fin 5) ≤ 4 by decide)
  have hb₀ := hb (show (0 : Fin 5) ≤ 1 by decide)
  have hb₁ := hb (show (1 : Fin 5) ≤ 2 by decide)
  have hb₂ := hb (show (2 : Fin 5) ≤ 3 by decide)
  have hb₃ := hb (show (3 : Fin 5) ≤ 4 by decide)
  intro i j
  have cases5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;>
    rcases cases5 j with rfl | rfl | rfl | rfl | rfl <;> omega

set_option maxHeartbeats 1600000 in
lemma sorted (b : Fin 5 → Fin 7) (hb : Monotone b) : Family b := by
  generalize hg : gap b = k
  have useCase {a : Fin 5 → Fin 7} (h : Family a) (ha : Monotone a) (h' : gap a = k) :
      Family b :=
    liftFamily h (sameGap ha hb (h'.trans hg.symm))
  rcases k with ⟨p,q,r,s⟩
  cases s <;> cases r <;> cases q <;> cases p
  · exact useCase family0 (by unfold Monotone; decide) (by decide)
  · exact useCase family1 (by unfold Monotone; decide) (by decide)
  · exact useCase family2 (by unfold Monotone; decide) (by decide)
  · exact useCase family3 (by unfold Monotone; decide) (by decide)
  · exact useCase family4 (by unfold Monotone; decide) (by decide)
  · exact useCase family5 (by unfold Monotone; decide) (by decide)
  · exact useCase family6 (by unfold Monotone; decide) (by decide)
  · exact useCase family7 (by unfold Monotone; decide) (by decide)
  · exact useCase family8 (by unfold Monotone; decide) (by decide)
  · exact useCase family9 (by unfold Monotone; decide) (by decide)
  · exact useCase family10 (by unfold Monotone; decide) (by decide)
  · exact useCase family11 (by unfold Monotone; decide) (by decide)
  · exact useCase family12 (by unfold Monotone; decide) (by decide)
  · exact useCase family13 (by unfold Monotone; decide) (by decide)
  · exact useCase family14 (by unfold Monotone; decide) (by decide)
  · exact useCase family15 (by unfold Monotone; decide) (by decide)

lemma arbitrary (b : Fin 5 → Fin 7) : Family b := by
  let σ := Tuple.sort b
  obtain ⟨C,hc,hi⟩ := sorted (b ∘ σ) (Tuple.monotone_sort b)
  refine ⟨fun d i j => C d (σ.symm i) (σ.symm j), fun d => ?_,
    fun i a d h => hi _ _ _ h⟩
  obtain ⟨sym,av,vert,edge⟩ := hc d
  exact ⟨fun _ _ => sym _ _, fun i j => by
    simpa using av (σ.symm i) (σ.symm j), fun _ _ h => vert _ _ (σ.symm.injective.ne h),
    fun _ _ _ h => edge _ _ _ (σ.symm.injective.ne h)⟩

end CliqueFive

theorem five (b n : Fin 5 → Fin 7) :
    ∃ v : Fin 5 → Fin 7, ∃ e : Fin 5 → Fin 5 → Fin 7,
      (∀ i, v i ≠ b i ∧ v i ≠ n i) ∧ (∀ i j, e i j = e j i) ∧
      (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ e i j ∧ b i ≠ e i j) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → e i j ≠ e i k) := by
  obtain ⟨c,⟨hs,ha,hv,he⟩,hn⟩ := CliqueFive.pick (CliqueFive.arbitrary b) n
  exact ⟨fun i => c i i, c, fun i => ⟨ha i i, hn i⟩, hs,
    fun i j hij => ⟨hv i j hij, he i i j hij, (ha i j).symm⟩,
    fun i j k _ _ => he i j k⟩

end Astra

namespace Astra
open SimpleGraph

def Col {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ v : V → Fin 7, ∃ e : V → V → Fin 7,
    (∀ i j, e i j = e j i) ∧
    (∀ u v', G.Adj u v' → v u ≠ v v' ∧ v u ≠ e u v') ∧
    (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → e u v ≠ e u w)

namespace CliqueFive
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V}

lemma boundaryUnique (dg : ∀ v, G.degree v ≤ 5) (hK : G.IsNClique 5 K)
    {x y z : V} (hx : x ∈ K) (hy : y ∉ K) (hz : z ∉ K)
    (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
  by_contra hne
  have hsub : insert y (insert z (K.erase x)) ⊆ G.neighborFinset x := by
    intro u hu
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_erase] at hu
    rcases hu with rfl | rfl | ⟨h,h'⟩
    · exact xy
    · exact xz
    · exact hK.isClique hx h' h.symm
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne,hy]),
    Finset.card_insert_of_notMem (by simp [hz]), Finset.card_erase_of_mem hx,
    hK.card_eq, card_neighborFinset_eq_degree] at h
  have := dg x
  omega

lemma boundary (dg : ∀ v, G.degree v ≤ 5) (hK : G.IsNClique 5 K)
    (v : V → Fin 7) (e : V → V → Fin 7) (x : V) :
    ∃ b n : Fin 7, x ∈ K → ∀ y, y ∉ K → G.Adj x y → e x y = b ∧ v y = n := by
  by_cases h : ∃ y, y ∉ K ∧ G.Adj x y
  · obtain ⟨y,hy,xy⟩ := h
    refine ⟨e x y,v y,fun hx z hz xz => ?_⟩
    rw [boundaryUnique dg hK hx hz hy xz xy]
    exact ⟨rfl,rfl⟩
  · exact ⟨0,0,fun _ y hy xy => (h ⟨y,hy,xy⟩).elim⟩

set_option maxHeartbeats 800000 in
/-- Remove exactly the ten internal edges, keeping all boundary colours. -/
lemma fill (dg : ∀ v, G.degree v ≤ 5) (hK : G.IsNClique 5 K)
    (ih : ∀ H < G, Col H) : Col G := by
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ¬(x ∈ K ∧ y ∈ K)
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 k.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let r : K ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [hK.card_eq])
  let pt (i : Fin 5) : V := (r.symm i).val
  let ix (x : V) := if hx : x ∈ K then r ⟨x,hx⟩ else 0
  have mem (i) : pt i ∈ K := (r.symm i).property
  have rect (x) (h : x ∈ K) : pt (ix x) = x := by simp [ix, h, pt]
  have sep {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) : ix x ≠ ix y :=
    fun h => hne ((rect x hx).symm.trans ((congrArg pt h).trans (rect y hy)))
  have lt : H < G := by
    refine ⟨fun _ _ h => h.1, fun h => ?_⟩
    have hne : pt 0 ≠ pt 1 := fun h => (show (0 : Fin 5) ≠ 1 by decide)
      (r.symm.injective (Subtype.ext h))
    exact (h _ _ (hK.isClique (mem 0) (mem 1) hne)).2 ⟨mem 0,mem 1⟩
  obtain ⟨v,e,sym,av,inc⟩ := ih _ lt
  choose b n out using boundary dg hK v e
  obtain ⟨w,d,avoid,sd,ad,id'⟩ := five (b ∘ pt) (n ∘ pt)
  have own {x} (hx : x ∈ K) : w (ix x) ≠ b x ∧ w (ix x) ≠ n x := by
    simpa only [Function.comp_apply, rect x hx] using avoid (ix x)
  have inner {x y} (hx : x ∈ K) (hy : y ∈ K) (xy : G.Adj x y) :
      w (ix x) ≠ w (ix y) ∧ w (ix x) ≠ d (ix x) (ix y) ∧ b x ≠ d (ix x) (ix y) := by
    simpa only [Function.comp_apply, rect x hx] using ad _ _ (sep hx hy xy.ne)
  refine ⟨fun x => if x ∈ K then w (ix x) else v x,
    fun x y => if x ∈ K ∧ y ∈ K then d (ix x) (ix y) else e x y, ?_, ?_, ?_⟩
  · intro x y
    simp only [and_comm, sd (ix x) (ix y), sym x y]
  · intro x y xy
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp [hx, hy]
    · exact ⟨(inner hx hy xy).1,(inner hx hy xy).2.1⟩
    · obtain ⟨hb,hn⟩ := out x hx y hy xy
      rw [hb,hn]
      exact (own hx).symm
    · obtain ⟨_,hn⟩ := out y hy x hx xy.symm
      exact ⟨hn.symm ▸ (own hy).2.symm, (av x y ⟨xy,fun h => hx h.1⟩).2⟩
    · exact av x y ⟨xy,fun h => hx h.1⟩
  · intro x y z xy xz yz
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K <;> by_cases hz : z ∈ K <;> simp only [hx,hy,hz,true_and,
        if_true,if_false]
      · exact id' _ _ _ (sep hx hy xy.ne) (sep hx hz xz.ne) (sep hy hz yz)
      · rw [(out x hx z hz xz).1]
        exact (inner hx hy xy).2.2.symm
      · rw [(out x hx y hy xy).1]
        exact (inner hx hz xz).2.2
      · exact (yz (boundaryUnique dg hK hx hy hz xy xz)).elim
    · simp only [hx, false_and, if_false]
      exact inc x y z ⟨xy,fun h => hx h.1⟩ ⟨xz,fun h => hx h.1⟩ yz

end CliqueFive

theorem cliques (base : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ 5) → G.CliqueFree 5 → Col G)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [decG : DecidableRel G.Adj]
    (dg : ∀ v, G.degree v ≤ 5) : Col G := by
  classical
  revert dg decG
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    intro decG dg
    by_cases hk : G.CliqueFree 5
    · exact base G dg hk
    unfold CliqueFree at hk
    push Not at hk
    obtain ⟨K,hK⟩ := hk
    apply CliqueFive.fill dg hK
    intro H lt
    refine @ih H lt (fun _ _ => Classical.propDecidable _) ?_
    exact fun x => (degree_le_of_le lt.le).trans (dg x)

end Astra

namespace Astra
open SimpleGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R2.H2.lean (via LTS Wiki)
namespace Regular
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Duplicate the graph and join the two copies of each deficient vertex. -/
def doubleDeficient : SimpleGraph (Bool × V) where
  Adj x y := (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ G.degree x.2 < 5)
  symm := ⟨by
    rintro x y (⟨hb, ha⟩ | ⟨hb, hv, h⟩)
    · exact Or.inl ⟨hb.symm, ha.symm⟩
    · exact Or.inr ⟨hb.symm, hv.symm, hv ▸ h⟩⟩
  loopless := ⟨by intro x; simp⟩

instance instDecidableDouble [DecidableEq V] : DecidableRel (doubleDeficient G).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _ ∧ _)))

def layer (b : Bool) : V ↪ Bool × V where
  toFun v := (b, v)
  inj' := fun _ _ h => congrArg Prod.snd h

theorem neighbor_double [DecidableEq V] (b : Bool) (v : V) :
    (doubleDeficient G).neighborFinset (b, v) =
      if G.degree v < 5 then insert (!b, v) ((G.neighborFinset v).map (layer b))
      else (G.neighborFinset v).map (layer b) := by
  have applyLayer (c : Bool) (w : V) : layer c w = (c,w) := rfl
  ext ⟨a, u⟩
  rw [SimpleGraph.mem_neighborFinset]
  cases b <;> cases a <;> by_cases h : G.degree v < 5 <;>
    simp [h, doubleDeficient, Finset.mem_map, applyLayer, eq_comm]

theorem degree_double [DecidableEq V] (b : Bool) (v : V) :
    (doubleDeficient G).degree (b, v) =
      if G.degree v < 5 then G.degree v + 1 else G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbor_double]
  have applyLayer (c : Bool) (w : V) : layer c w = (c,w) := rfl
  have hnot : (!b, v) ∉ (G.neighborFinset v).map (layer b) := by
    cases b <;> simp [applyLayer, Finset.mem_map]
  split <;> simp [hnot, SimpleGraph.card_neighborFinset_eq_degree]

/-- Every triangle projects to a triangle, since no new edge has a common neighbour. -/
lemma triangle {x y z : Bool × V} (xy : (doubleDeficient G).Adj x y)
    (xz : (doubleDeficient G).Adj x z) (yz : (doubleDeficient G).Adj y z) :
    G.Adj x.2 y.2 := by
  rcases xy with ⟨_,h⟩ | ⟨hne,heq,_⟩
  · exact h
  rcases xz with ⟨hl,ha⟩ | ⟨hl,ha,_⟩ <;> rcases yz with ⟨hr,hb⟩ | ⟨hr,hb,_⟩
  · exact (hne (hl.trans hr.symm)).elim
  · exact (ha.ne (heq.trans hb)).elim
  · exact (hb.ne (heq.symm.trans ha)).elim
  · exact (hne (by cases hx : x.1 <;> cases hy : y.1 <;> cases hz : z.1 <;> grind)).elim

lemma free_double (free : G.CliqueFree 5) : (doubleDeficient G).CliqueFree 5 := by
  by_contra hn
  let f := topEmbeddingOfNotCliqueFree hn
  have adj (i j : Fin 5) (h : i ≠ j) : (doubleDeficient G).Adj (f i) (f j) :=
    f.map_rel_iff.mpr h
  have proj (i j : Fin 5) (h : i ≠ j) : G.Adj (f i).2 (f j).2 := by
    obtain ⟨k, hk⟩ :=
      OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R2.exists_not_mem_fin
        ({i,j} : Finset (Fin 5)) (lt_of_le_of_lt Finset.card_le_two (by decide))
    exact triangle G (adj i j h) (adj i k (by grind)) (adj j k (by grind))
  refine (not_cliqueFree_iff_top_isContained (G := G) 5).mpr ?_ free
  refine ⟨⟨⟨fun i => (f i).2, fun {i j} h => proj i j h⟩, ?_⟩⟩
  exact fun i j e => Classical.byContradiction fun h => (proj i j h).ne e

lemma pull (h : Col (doubleDeficient G)) : Col G := by
  obtain ⟨v,e,sym,vert,edge⟩ := h
  have lift {x y : V} (xy : G.Adj x y) :
      (doubleDeficient G).Adj (false,x) (false,y) := .inl ⟨rfl,xy⟩
  exact ⟨fun x => v (false,x), fun x y => e (false,x) (false,y),
    fun _ _ => sym _ _, fun _ _ h => vert _ _ (lift h),
    fun _ _ _ h k ne => edge _ _ _ (lift h) (lift k) (fun e => ne (congrArg Prod.snd e))⟩

end Regular
open Regular

theorem close (base : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v = 5) → G.CliqueFree 5 → Col G) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R2.H3 := by
  have fill (s : ℕ) : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ 5) → (∀ v, 5 ≤ H.degree v + s) →
      H.CliqueFree 5 → Col H := by
    induction s with
    | zero =>
      intro W _ _ H _ hi lo
      exact base H (fun v => Nat.le_antisymm (hi v) (by simpa using lo v))
    | succ s ih =>
      intro W _ _ H _ hi lo free
      apply pull H
      apply ih
      · rintro ⟨b, v⟩
        rw [degree_double]
        split <;> have := hi v <;> omega
      · rintro ⟨b, v⟩
        rw [degree_double]
        split <;> have := lo v <;> omega
      · exact free_double H free
  intro V _ _ G _ hmax _ _
  have upper (v) : G.degree v ≤ 5 := (G.degree_le_maxDegree v).trans hmax.le
  obtain ⟨v,e,hs,hv,he⟩ := cliques
    (fun {_} _ _ H _ hi => fill 5 H hi (fun _ => by omega)) G upper
  exact ⟨v,e,hs,fun x y h _ _ => hv x y h, fun x y z h k _ _ _ => he x y z h k⟩

end Astra
/-
For each deletion vertex x select an edge x,t x in a matching. Transfer
its matching colour to x. At t x the two remaining edges in Q depend only
on earlier inputs. They and the vertex colour leave a fourth colour for
the selected edge. Supplying this as the input at x makes both incident
edges in Q avoid it.
-/

namespace Astra
open SimpleGraph

lemma onlineAssign {V : Type} [DecidableEq V] (r : V → ℕ)
    (Valid : V → (V → Tint) → Prop) (X : Finset V) (ri : Set.InjOn r ↑X)
    (choose : ∀ x ∈ X, ∀ h : V → Tint, ∃ c, ∀ h' : V → Tint, h' x = c →
      (∀ y, r y < r x → h' y = h y) → Valid x h')
    (same : ∀ x ∈ X, ∀ h h' : V → Tint, (∀ y, r y ≤ r x → h' y = h y) →
      Valid x h → Valid x h') : ∃ h, ∀ x ∈ X, Valid x h := by
  induction X using Finset.strongInduction with
  | H U ih =>
    by_cases he : U = ∅
    · exact ⟨fun _ => 0, by simp [he]⟩
    obtain ⟨a,ha,max⟩ := Finset.exists_max_image U r (Finset.nonempty_iff_ne_empty.mpr he)
    have ss := Finset.erase_ssubset ha
    obtain ⟨h,hh⟩ := ih _ ss (fun {_} hp {_} hq => ri (ss.1 hp) (ss.1 hq)) (fun x hx => choose x (ss.1 hx)) (fun x hx => same x (ss.1 hx))
    obtain ⟨c,hc⟩ := choose a ha h
    let g (u : V) := if u = a then c else h u
    refine ⟨g,?_⟩
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact hc g (if_pos rfl) (fun y hy => if_neg (fun (e : y = a) => lt_irrefl _ (e ▸ hy : r a < r a)))
    · apply same x hx h g _ (hh x (Finset.mem_erase.mpr ⟨hxa,hx⟩))
      intro y hy
      apply if_neg
      intro e
      subst y
      exact hxa (ri hx ha (le_antisymm (max x hx) hy))

lemma siteInput {V : Type} [Fintype V] [DecidableEq V] (Q : SimpleGraph V)
    [DecidableRel Q.Adj] (X : Finset V) (r : V → ℕ) (ri : Set.InjOn r ↑X)
    (t : V → V) (outside : ∀ x ∈ X, t x ∉ X) (dq : ∀ x ∈ X, Q.degree (t x) = 2)
    (lt : ∀ x ∈ X, ∀ y ∈ X, Q.Adj y (t x) → r y < r x)
    (f : V → Tint) (e : V → V → (V → Tint) → Tint)
    (timely : ∀ a b, Q.Adj a b →
      Timely r (if a ∈ X then some a else none) (if b ∈ X then some b else none) (e a b)) :
    ∃ h : V → Tint, ∀ x ∈ X, h x ≠ f (t x) ∧ ∀ y, Q.Adj (t x) y → h x ≠ e (t x) y h := by
  have agrees (x : V) (hx : x ∈ X) (y : V) (hy : Q.Adj (t x) y)
      (h h' : V → Tint) (he : ∀ z, r z < r x → h' z = h z) :
      e (t x) y h' = e (t x) y h := by
    apply timely _ _ hy
    intro k hk
    simp only [if_neg (outside x hx), Early] at hk
    rcases hk with ⟨_,h,_⟩|⟨v,e,hle⟩
    · cases h
    split_ifs at e with hyX
    · have yv := Option.some.inj e
      subst v
      exact he k (lt_of_le_of_lt hle (lt _ hx _ hyX hy.symm))
  let Valid (x : V) (h : V → Tint) :=
    h x ≠ f (t x) ∧ ∀ y, Q.Adj (t x) y → h x ≠ e (t x) y h
  apply onlineAssign r Valid X ri
  · intro x hx h
    let B := (Q.neighborFinset (t x)).image (fun y => e (t x) y h)
    have hb : B.card ≤ 2 := by
      apply Finset.card_image_le.trans
      rw [card_neighborFinset_eq_degree,dq _ hx]
    obtain ⟨c,hc⟩ :=
      OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R2.exists_not_mem_fin
        (insert (f (t x)) B) (by have := Finset.card_insert_le (f (t x)) B; omega)
    refine ⟨c,?_⟩
    intro h' eh he
    refine ⟨fun eq => hc (by rw [← eh,eq]; exact Finset.mem_insert_self _ _), ?_⟩
    intro y hy eq
    rw [agrees x hx y hy h h' he, eh] at eq
    exact hc (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨y,(Q.mem_neighborFinset _ _).mpr hy,eq.symm⟩))
  · intro x hx h h' he ho
    refine ⟨?_,?_⟩
    · rw [he _ le_rfl]; exact ho.1
    · intro y hy
      rw [he _ le_rfl, agrees x hx y hy h h' (fun z hz => he z hz.le)]
      exact ho.2 y hy

namespace Palettes
abbrev Ink := Tint ⊕ Fin 3
variable {V : Type} [DecidableEq V] {G Q : SimpleGraph V} [DecidableRel Q.Adj]
    (X : Finset V) (t : V → V) (w : V → Option (Fin 3)) (m : V → V → Fin 3)
    (f h : V → Tint) (e : V → V → Tint)

def vertex (u : V) : Ink :=
  if u ∈ X then .inr (m u (t u))
  else match w u with
  | some c => .inr c
  | none => .inl (f u)

def arc (Q : SimpleGraph V) [DecidableRel Q.Adj] (u v : V) : Ink :=
  if Q.Adj u v then .inl (e u v)
  else if u ∈ X ∧ v = t u then .inl (h u)
  else if v ∈ X ∧ u = t v then .inl (h v)
  else .inr (m u v)

lemma vertex_ne (roots : ∀ u ∈ X, ∀ v, G.Adj u v → v ∉ X ∧ w v = none)
    (proper : ∀ u v, u ∉ X → v ∉ X → w u = none → w v = none → G.Adj u v → f u ≠ f v)
    (wp : ∀ u v c, G.Adj u v → w u = some c → w v ≠ some c)
    {u v : V} (uv : G.Adj u v) :
    vertex X t w m f u ≠ vertex X t w m f v := by
  by_cases hu : u ∈ X
  · obtain ⟨hv,hv'⟩ := roots u hu v uv
    simp [vertex,hu,hv,hv']
  by_cases hv : v ∈ X
  · obtain ⟨_,hu'⟩ := roots v hv u uv.symm
    simp [vertex,hu,hv,hu']
  cases hu' : w u with
  | none =>
    cases hv' : w v with
    | none => simpa [vertex,hu,hv,hu',hv'] using proper u v hu hv hu' hv' uv
    | some _ => simp [vertex,hu,hv,hu',hv']
  | some c =>
    cases hv' : w v with
    | none => simp [vertex,hu,hv,hu',hv']
    | some d =>
      have cd : c ≠ d := fun eq => wp u v c uv hu' (eq ▸ hv')
      simp [vertex,hu,hv,hu',hv',cd]

lemma arc_symm (tm : ∀ u ∈ X, t u ∉ X) (sm : ∀ u v, m u v = m v u)
    (se : ∀ u v, e u v = e v u) (u v : V) :
    arc X t m h e Q u v = arc X t m h e Q v u := by
  by_cases adj : Q.Adj u v
  · simp only [arc, if_pos adj, if_pos adj.symm, se u v]
  have na : ¬ Q.Adj v u := fun eq => adj eq.symm
  simp only [arc, if_neg adj, if_neg na, sm u v]
  by_cases hu : u ∈ X ∧ v = t u
  · have hv : v ∉ X := hu.2.symm ▸ tm u hu.1
    rw [if_pos hu,if_neg (show ¬(v ∈ X ∧ u = t v) from fun e => hv e.1),if_pos hu]
  · simp [hu]

lemma point_arc (roots : ∀ u ∈ X, ∀ v, G.Adj u v → v ∉ X ∧ w v = none)
    (site : ∀ x ∈ X, G.Adj x (t x) ∧ ¬ Q.Adj x (t x))
    (minj : ∀ u v z, G.Adj u v → ¬ Q.Adj u v → G.Adj u z → ¬ Q.Adj u z →
      m u v = m u z → v = z)
    (mp : ∀ u v, G.Adj u v → ¬ Q.Adj u v → w u ≠ some (m u v))
    (he : ∀ x ∈ X, h x ≠ f (t x))
    (pe : ∀ u v, Q.Adj u v → u ∉ X → w u = none → f u ≠ e u v)
    {u v : V} (uv : G.Adj u v) :
    vertex X t w m f u ≠ arc X t m h e Q u v := by
  by_cases hu : u ∈ X
  · have hv := (roots u hu v uv).1
    by_cases q : Q.Adj u v
    · simp [vertex,arc,hu,q]
    by_cases eq : v = t u
    · subst v
      simp [vertex,arc,hu,q]
    have ne : m u (t u) ≠ m u v := fun em =>
      eq (minj u _ _ (site u hu).1 (site u hu).2 uv q em).symm
    simp [vertex,arc,hu,hv,q,eq,ne]
  by_cases q : Q.Adj u v
  · cases wu : w u with
    | none => simp [vertex,arc,hu,q,wu,pe u v q hu wu]
    | some _ => simp [vertex,arc,hu,q,wu]
  by_cases hv : v ∈ X ∧ u = t v
  · have wu := (roots v hv.1 u uv.symm).2
    have ne : f u ≠ h v := by rw [hv.2]; exact (he v hv.1).symm
    rcases hv with ⟨hx,rfl⟩
    simp [vertex,arc,hu,q,hx,wu,ne]
  cases wu : w u with
  | none => simp [vertex,arc,hu,q,hv,wu]
  | some c =>
    have ne : c ≠ m u v := fun em => mp u v uv q (em ▸ wu)
    simp [vertex,arc,hu,q,hv,wu,ne]

lemma arc_inj (tm : ∀ u ∈ X, t u ∉ X)
    (ti : Set.InjOn t ↑X)
    (minj : ∀ u v z, G.Adj u v → ¬ Q.Adj u v → G.Adj u z → ¬ Q.Adj u z →
      m u v = m u z → v = z)
    (eij : ∀ u v z, Q.Adj u v → Q.Adj u z → v ≠ z → e u v ≠ e u z)
    (he : ∀ x ∈ X, ∀ y, Q.Adj (t x) y → h x ≠ e (t x) y)
    (root : ∀ x ∈ X, ∀ y, Q.Adj x y → h x ≠ e x y)
    (u v z : V) (uv : G.Adj u v) (uz : G.Adj u z) (vz : v ≠ z) :
    arc X t m h e Q u v ≠ arc X t m h e Q u z := by
  have qn (y w : V) (qy : Q.Adj u y) (nw : ¬ Q.Adj u w) :
      arc X t m h e Q u w ≠ arc X t m h e Q u y := by
    simp only [arc, if_neg nw, if_pos qy]
    split_ifs with p r
    · exact fun eq => root u p.1 y qy (Sum.inl.inj eq)
    · exact fun eq => he w r.1 y (r.2 ▸ qy) (by rw [← r.2]; exact Sum.inl.inj eq)
    · simp
  by_cases qv : Q.Adj u v
  · by_cases qz : Q.Adj u z
    · simp [arc,qv,qz,eij _ _ _ qv qz vz]
    · exact (qn _ _ qv qz).symm
  by_cases qz : Q.Adj u z
  · exact qn _ _ qz qv
  by_cases hu : u ∈ X
  · have out (x : V) : ¬(x ∈ X ∧ u = t x) :=
      fun eq => tm _ eq.1 (eq.2 ▸ hu)
    simp only [arc, if_neg qv, if_neg qz,if_neg (out v),if_neg (out z),hu,true_and]
    split_ifs with a b
    · exact (vz (a.trans b.symm)).elim
    · simp
    · simp
    · exact fun eq => vz (minj _ _ _ uv qv uz qz (Sum.inr.inj eq))
  simp only [arc, if_neg qv, if_neg qz,hu,false_and,if_false]
  split_ifs with a b
  · exact (vz (ti a.1 b.1 (a.2.symm.trans b.2))).elim
  · simp
  · simp
  · exact fun eq => vz (minj _ _ _ uv qv uz qz (Sum.inr.inj eq))

end Palettes
open Palettes

theorem base {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ v, G.degree v = 5) (no : G.CliqueFree 5) :
    Col G := by
  classical
  obtain ⟨Q,m,w,sub,d,sm,mi,wp,mp⟩ := mark G reg
  have deg (v : V) : Q.degree v = 2 + (w v).toList.length := by
    have e := d v
    rwa [Nat.card_eq_fintype_card,Q.card_neighborSet_eq_degree] at e
  obtain ⟨X,f,R,free,neigh,proper,rep,uniq⟩ := roots G reg no (fun v => w v ≠ none)
  have miss (x : V) (hx : x ∈ X) : w x = none := not_not.mp (free x hx)
  have near (x : V) (hx : x ∈ X) (v : V) (xv : G.Adj x v) : v ∉ X ∧ w v = none :=
    ⟨(neigh _ hx _ xv).1,not_not.mp (neigh _ hx _ xv).2⟩
  have dq (x : V) (hx : x ∈ X) : Q.degree x = 2 := by rw [deg,miss x hx]; rfl
  obtain ⟨t,r,tok,lt,ri⟩ := order G Q sub X dq R rep uniq
  have ti : Set.InjOn t ↑X := by
    intro x hx y hy eq
    exact uniq _ hx _ hy _ (tok _ hx).1 (eq.symm ▸ (tok _ hy).1)
  have site (x : V) (hx : x ∈ X) : G.Adj x (t x) ∧ ¬ Q.Adj x (t x) :=
    ⟨(G.mem_neighborFinset _ _).mp ((rep _ hx).1 (tok _ hx).1), (tok _ hx).2⟩
  have tm (x : V) (hx : x ∈ X) := (near x hx _ (site x hx).1).1
  have td (x : V) (hx : x ∈ X) : Q.degree (t x) = 2 := by
    rw [deg,(near x hx _ (site x hx).1).2]; rfl
  let a (v : V) := if v ∈ X then some v else none
  let b (v : V) := if v ∉ X ∧ w v = none then some (f v) else none
  have ax (v k : V) (he : a v = some k) : v ∈ X ∧ v = k := by
    simpa [a] using he
  have bx (v : V) (c : Tint) (he : b v = some c) : v ∉ X ∧ w v = none ∧ f v = c := by
    simpa [b,and_assoc] using he
  have cap (v : V) : Q.degree v + (b v).toList.length ≤ 3 := by
    rw [deg]
    cases h : w v <;> by_cases hv : v ∈ X <;> simp [b,h,hv]
  have sp (u v k : V) (uv : Q.Adj u v) (hu : a u = some k) :
      a v = none ∧ (b v).isSome = true := by
    obtain ⟨hv,hv'⟩ := near _ (ax u k hu).1 _ (sub uv)
    simp [a,b,hv,hv']
  have de (u k : V) (hu : a u = some k) : Q.degree u = 2 ∧ b u = none := by
    have hx := (ax u k hu).1
    exact ⟨dq _ hx, by simp [b,hx]⟩
  have ai (u v p q : V) (hu : a u = some p) (hv : a v = some q) (eq : r p = r q) :
      u = v := by
    obtain ⟨up,rfl⟩ := ax u p hu
    obtain ⟨vq,rfl⟩ := ax v q hv
    exact ri up vq eq
  have bp (u v : V) (c : Tint) (uv : Q.Adj u v) (hu : b u = some c) : b v ≠ some c := by
    intro hv
    obtain ⟨nu,wu,eu⟩ := bx _ _ hu
    obtain ⟨nv,wv,ev⟩ := bx _ _ hv
    exact proper _ _ nu nv (not_not.mpr wu) (not_not.mpr wv) (sub uv) (eu.trans ev.symm)
  obtain ⟨e,es,et,ep,ei⟩ := onlineGraph Q r a b cap sp de ai bp
  obtain ⟨h,hc⟩ := siteInput Q X r ri t tm td lt f e et
  let E (u v : V) := e u v h
  let ps := vertex X t w m f
  let as' := arc X t m h E Q
  let color : Ink → Fin 7 := finSumFinEquiv
  have ci : Function.Injective color := finSumFinEquiv.injective
  refine ⟨fun v => color (ps v), fun u v => color (as' u v), ?_, ?_, ?_⟩
  · intro u v
    exact congrArg color (arc_symm _ _ _ _ _ tm sm
      (fun x y => congrFun (es x y) h) (Q := Q) u v)
  · intro u v uv
    refine ⟨ci.ne (vertex_ne X t w m f near ?_ wp uv),
      ci.ne (point_arc X t w m f h E near site mi mp (fun x hx => (hc _ hx).1) ?_ uv)⟩
    · exact fun p q hp hq wp wq => proper p q hp hq (not_not.mpr wp) (not_not.mpr wq)
    · intro p q pq hp wp eq
      exact (ep p q h pq).1 (by rw [← show f p = e p q h from eq]; simp [b,hp,wp])
  · intro u v z uv uz vz
    exact ci.ne (arc_inj X t m h E tm ti mi
      (fun p q s => ei p q s h) (fun x hx => (hc x hx).2)
      (fun x hx y xy => (ep x y h xy).2 x (by simp [a,hx])) u v z uv uz vz)

end Astra

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R2.H3 := by
  exact Astra.close @Astra.base
