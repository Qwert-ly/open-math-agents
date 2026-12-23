import OMAReductions.R_oeis_a288993_R1_H2_R2

-- Reduction oeis-a288993.R1.H2.R2.H1.R1 of step oeis-a288993.R1.H2.R2.H1
-- Credit: @Qwert-ly

/-!
Polarize the square-square term using the sum and the difference of adjacent
scores. Compare each of their fourth moments with the square of one common
positive length, using at most 5% overhead relative to single blocks.

The comparison length gives A weight 32 and B,C weight 25. We prove an
unconditional 129/20 upper growth bound on its weighted second moment
from depth 16 on. Appending the last phase bit produces a bounded endpoint
fee and a linear drift proportional to the signed score. Pairing the two
last phases controls that drift without assuming score decorrelation.
-/

namespace OMA.R_oeis_a288993_R1_H2_R2_H1_R1

open Filter

section
-- Phase table and weights from the parent reduction by @Qwert-ly
-- https://github.com/lefttosolve2/open-math-agents/pull/338574
private def Phase : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ S => Bool × S)

private instance phaseFinite (k : ℕ) : Fintype (Phase k) :=
  Nat.rec (motive := fun j => Fintype (Phase j)) (inferInstanceAs (Fintype Unit))
    (fun i inst => @instFintypeProd Bool (Phase i) _ inst) k

private abbrev Gate (S : Type) := (S ≃ S) × (S → ℝ)
private abbrev Trio (S : Type) := Gate S × Gate S × Gate S

variable {S : Type}
private noncomputable def link (x y : Gate S) : Gate S :=
  (x.1.trans y.1, fun s => x.2 s + y.2 (x.1 s))

private noncomputable def fork (flip : Bool) (x y : Gate S) : Gate (Bool × S) :=
  ( { toFun := fun z => (z.1 ^^ flip, (if z.1 then y else x).1 z.2)
      invFun := fun z => (z.1 ^^ flip, (if z.1 ^^ flip then y else x).1.symm z.2)
      left_inv := by rintro ⟨b,s⟩; cases b <;> cases flip <;> simp
      right_inv := by rintro ⟨b,s⟩; cases b <;> cases flip <;> simp },
    fun z => (if z.1 then y else x).2 z.2 )

private noncomputable def liftG (t : Trio S) : Trio (Bool × S) :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (fork false (link a c) (link b a), fork true (link a c) b, fork true (link a a) a)

private noncomputable def table (k : ℕ) : Trio (Phase k) :=
  Nat.rec (motive := fun j => Trio (Phase j))
    ((Equiv.refl _, fun _ => 0), (Equiv.refl _, fun _ => 1), (Equiv.refl _, fun _ => -1))
    (fun _ t => liftG t) k

private noncomputable def fourth [Fintype S] (x : Gate S) := ∑ s, (x.2 s)^4
private noncomputable def power4 [Fintype S] (t : Trio S) :=
  5 * fourth t.1 + 2 * fourth t.2.1 + 2 * fourth t.2.2

private noncomputable def overlap4 [Fintype S] (f : ℝ → ℝ → ℝ) (x y : Gate S) :=
  ∑ s, f (x.2 s) (y.2 (x.1 s))
private noncomputable def mix [Fintype S] (f : ℝ → ℝ → ℝ) (t : Trio S) :=
  7 * overlap4 f t.1 t.2.2 + 5 * overlap4 f t.2.1 t.1 + 2 * overlap4 f t.1 t.1

private noncomputable def ev (x y : ℝ) := 6*x^2*y^2
private noncomputable def od (x y : ℝ) := 4*(x^3*y+x*y^3)

private noncomputable def revB : Bool ≃ Bool := ⟨Bool.not,Bool.not,by intro a; cases a <;> rfl,by intro a; cases a <;> rfl⟩

private noncomputable def flipLast (k : ℕ) : Phase (k+1) ≃ Phase (k+1) :=
  Nat.rec (motive := fun i => Phase (i+1) ≃ Phase (i+1))
    (Equiv.prodCongr (revB) (Equiv.refl Unit))
    (fun _ e => Equiv.prodCongr (Equiv.refl Bool) e) k

private noncomputable def obeys (J : S ≃ S) (r : S → ℝ) (m : ℝ) (a : Gate S) : Prop :=
  ∀ s : S, a.1 (J s) = J (a.1 s) ∧
    a.2 (J s) = m * a.2 s + (r s - r (a.1 s))/2

private noncomputable def AllGates (J : S ≃ S) (r : S → ℝ) (m : ℝ) (t : Trio S) : Prop :=
  obeys J r m t.1 ∧ obeys J r m t.2.1 ∧ obeys J r m t.2.2

variable {J : S ≃ S} {r : S → ℝ} {m : ℝ}
private theorem obeys_link {x y : Gate S} (hx : obeys J r m x) (hy : obeys J r m y) :
    obeys J r m (link x y) := by
  intro s
  simp only [link, Equiv.trans_apply, (hx s).1, (hx s).2,
    (hy (x.1 s)).1, (hy (x.1 s)).2, true_and]
  ring

private theorem obeys_fork (b : Bool) {x y : Gate S} (hx : obeys J r m x) (hy : obeys J r m y) :
    obeys (Equiv.prodCongr (Equiv.refl Bool) J) (fun z => r z.2) m (fork b x y) := by
  rintro ⟨p,s⟩
  cases p
  · exact ⟨Prod.ext rfl (hx s).1, (hx s).2⟩
  · exact ⟨Prod.ext rfl (hy s).1, (hy s).2⟩

private theorem lift_obeys {t : Trio S} (h : AllGates J r m t) :
    AllGates (Equiv.prodCongr (Equiv.refl Bool) J) (fun z => r z.2) m (liftG t) := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨obeys_fork false (obeys_link a c) (obeys_link b a),
    obeys_fork true (obeys_link a c) b, obeys_fork true (obeys_link a a) a⟩

private theorem opposite (k : ℕ) :
    AllGates (flipLast k) (fun _ => 0) (-1) (table (k+1)) := by
  induction k with
  | zero =>
    unfold AllGates
    refine ⟨?_,?_,?_⟩ <;> rintro ⟨b,⟨⟩⟩ <;> cases b <;> refine ⟨rfl,?_⟩
    · change ((1 + 0) : ℝ) = (-1)*(0 + (-1)) + (0 - 0)/2
      norm_num
    · change ((0 + (-1)) : ℝ) = (-1)*(1 + 0) + (0 - 0)/2
      norm_num
    · change (1 : ℝ) = (-1)*(0 + (-1)) + (0 - 0)/2
      norm_num
    · change ((0 + (-1)) : ℝ) = (-1)*1 + (0 - 0)/2
      norm_num
    · change (0 : ℝ) = (-1)*(0 + 0) + (0 - 0)/2
      norm_num
    · change ((0 + 0) : ℝ) = (-1)*0 + (0 - 0)/2
      norm_num
  | succ k ih => exact lift_obeys ih

private noncomputable def lengths (k : ℕ) : Trio (Phase k) :=
  Nat.rec (motive := fun j => Trio (Phase j))
    ((Equiv.refl _, fun _ => 32), (Equiv.refl _, fun _ => 25), (Equiv.refl _, fun _ => 25))
    (fun _ t => liftG t) k

private noncomputable def appendBit (k : ℕ) : Phase k × Bool ≃ Phase (k+1) :=
  Nat.rec (motive := fun j => Phase j × Bool ≃ Phase (j+1))
    (Equiv.prodComm Unit Bool)
    (fun _ e => (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl Bool) e)) k

private noncomputable def fee (b : Bool) : ℝ := if b then -8 else 8

variable {S T : Type} {e : S × Bool ≃ T} {a b d f : Gate S} {u v : Gate T}

private structure Coherent (e : S × Bool ≃ T) (a d : Gate S) (u : Gate T) (h : ℝ) : Prop where
  same : a.1 = d.1
  low : ∀ s, h ≤ a.2 s
  lo : ∀ s, -(a.2 s) ≤ 25 * d.2 s
  hi : ∀ s, 25 * d.2 s ≤ a.2 s
  ext : ∀ s, ∃ (m : ℝ) (z : Bool), 0 ≤ m ∧ m ≤ 57/32*a.2 s - 7/2*d.2 s ∧
    ∀ i : Bool, u.1 (e (s,i)) = e (a.1 s, i ^^ z) ∧
      u.2 (e (s,i)) = m + fee i - fee (i ^^ z)

variable {h j : ℝ}

private theorem Coherent.linked (ha : Coherent e a d u h) (hb : Coherent e b f v j) :
    Coherent e (link a b) (link d f) (link u v) (h+j) := by
  constructor
  · simp only [link, ha.same, hb.same]
  · exact fun s => add_le_add (ha.low s) (hb.low (a.1 s))
  · intro s
    simp only [link, ← ha.same]
    linarith only [ha.lo s, hb.lo (a.1 s)]
  · intro s
    simp only [link, ← ha.same]
    linarith only [ha.hi s, hb.hi (a.1 s)]
  · intro s
    obtain ⟨m,z,m0,m1,m2⟩ := ha.ext s
    obtain ⟨n,w,n0,n1,n2⟩ := hb.ext (a.1 s)
    refine ⟨m+n,z ^^ w,add_nonneg m0 n0,?_,?_⟩
    · simp only [link, ← ha.same]
      linarith only [m1,n1]
    intro i
    have assoc : ((i ^^ z) ^^ w) = (i ^^ (z ^^ w)) := by cases i <;> cases z <;> cases w <;> rfl
    simp only [link, Equiv.trans_apply, (m2 i).1, (m2 i).2, (n2 (i ^^ z)).1, (n2 (i ^^ z)).2, assoc, true_and]
    ring

private noncomputable def under (e : S × Bool ≃ T) : (Bool × S) × Bool ≃ Bool × T :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl Bool) e)

private theorem Coherent.forked {l : ℝ} (ha : Coherent e a d u h) (hb : Coherent e b f v j)
    (p : Bool) (hl : l ≤ h) (hl' : l ≤ j) :
    Coherent (under e) (fork p a b) (fork p d f) (fork p u v) l := by
  constructor
  · apply Equiv.ext
    rintro ⟨i,s⟩
    cases i <;> simp [fork,ha.same,hb.same]
  · rintro ⟨i,s⟩
    cases i
    · exact hl.trans (ha.low s)
    · exact hl'.trans (hb.low s)
  · rintro ⟨i,s⟩
    cases i
    · exact ha.lo s
    · exact hb.lo s
  · rintro ⟨i,s⟩
    cases i
    · exact ha.hi s
    · exact hb.hi s
  · rintro ⟨i,s⟩
    cases i
    · obtain ⟨m,z,h0,h1,h2⟩ := ha.ext s
      exact ⟨m,z,h0,h1,fun r => ⟨Prod.ext rfl (h2 r).1,(h2 r).2⟩⟩
    · obtain ⟨m,z,h0,h1,h2⟩ := hb.ext s
      exact ⟨m,z,h0,h1,fun r => ⟨Prod.ext rfl (h2 r).1,(h2 r).2⟩⟩

private theorem coherent (k : ℕ) :
    Coherent (appendBit k) (lengths k).1 (table k).1 (lengths (k+1)).1 (25*(k+1 : ℝ)) ∧
    Coherent (appendBit k) (lengths k).2.1 (table k).2.1 (lengths (k+1)).2.1 25 ∧
    Coherent (appendBit k) (lengths k).2.2 (table k).2.2 (lengths (k+1)).2.2 25 := by
  induction k with
  | zero =>
    refine ⟨⟨rfl,?_,?_,?_,?_⟩,⟨rfl,?_,?_,?_,?_⟩,⟨rfl,?_,?_,?_,?_⟩⟩
    all_goals intro s
    · change 25*((↑(0:ℕ):ℝ)+1) ≤ (32 : ℝ)
      norm_num
    · change -(32 : ℝ) ≤ 25*0
      norm_num
    · change (25 : ℝ)*0 ≤ 32
      norm_num
    · refine ⟨57,false,by norm_num,?_,?_⟩
      · change (57 : ℝ) ≤ 57/32*32-7/2*0
        norm_num
      · intro i
        cases i <;> refine ⟨rfl,?_⟩
        · change (32+25 : ℝ) = 57+8-8
          norm_num
        · change (25+32 : ℝ) = 57+(-8)-(-8)
          norm_num
    · change 25 ≤ (25 : ℝ)
      norm_num
    · change -(25 : ℝ) ≤ 25*1
      norm_num
    · change (25 : ℝ)*1 ≤ 25
      norm_num
    · refine ⟨41,true,by norm_num,?_,?_⟩
      · change (41 : ℝ) ≤ 57/32*25-7/2*1
        norm_num
      · intro i
        cases i <;> refine ⟨rfl,?_⟩
        · change (32+25 : ℝ) = 41+8-(-8)
          norm_num
        · change (25 : ℝ) = 41+(-8)-8
          norm_num
    · change 25 ≤ (25 : ℝ)
      norm_num
    · change -(25 : ℝ) ≤ 25*(-1)
      norm_num
    · change (25 : ℝ)*(-1) ≤ 25
      norm_num
    · refine ⟨48,true,by norm_num,?_,?_⟩
      · change (48 : ℝ) ≤ 57/32*25-7/2*(-1)
        norm_num
      · intro i
        cases i <;> refine ⟨rfl,?_⟩
        · change (32+32 : ℝ) = 48+8-(-8)
          norm_num
        · change (32 : ℝ) = 48+(-8)-8
          norm_num
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih
    refine ⟨(a.linked c).forked (b.linked a) false ?_ ?_,
      (a.linked c).forked b true ?_ le_rfl,
      (a.linked a).forked a true ?_ ?_⟩ <;> push_cast <;> linarith [(Nat.cast_nonneg (α := ℝ) k)]

private theorem lastBit (k : ℕ) (s : Phase k) (i : Bool) :
    flipLast k (appendBit k (s,i)) = appendBit k (s,!i) := by
  induction k with
  | zero => rfl
  | succ k ih => exact Prod.ext rfl (ih s.2)

private theorem Coherent.spread {k : ℕ} {a d : Gate (Phase k)} {u : Gate (Phase (k+1))}
    (hu : Coherent (appendBit k) a d u h) (s : Phase (k+1)) :
    -32 ≤ u.2 s - u.2 (flipLast k s) ∧ u.2 s - u.2 (flipLast k s) ≤ 32 := by
  obtain ⟨⟨t,i⟩,rfl⟩ := (appendBit k).surjective s
  obtain ⟨m,z,_,_,hu⟩ := hu.ext t
  rw [lastBit, (hu i).2, (hu (!i)).2]
  cases z <;> cases i <;> norm_num [fee] <;> constructor <;> linarith

private noncomputable def sqMass [Fintype S] (a : Gate S) : ℝ := ∑ s, (a.2 s)^2

private noncomputable def power2 [Fintype S] (t : Trio S) : ℝ :=
  5 * sqMass t.1 + 2 * sqMass t.2.1 + 2 * sqMass t.2.2

private noncomputable def cost (x d : ℝ) := 2*(57/32*x-7/2*d)^2+512

private theorem Coherent.estimate (ha : Coherent e a d u h) (s : S) :
    ∑ i : Bool, (u.2 (e (s,i)))^2 ≤ cost (a.2 s) (d.2 s) := by
  obtain ⟨m,z,m0,m1,m2⟩ := ha.ext s
  have hm := pow_le_pow_left₀ m0 m1 2
  rw [Fintype.sum_bool,(m2 true).2,(m2 false).2]
  cases z <;> norm_num [fee,cost] <;> linarith only [hm]

private theorem cost_pair (x y d : ℝ)
    (x0 : -x ≤ 25*d) (x1 : 25*d ≤ x)
    (y0 : -y ≤ 25*(-d)) (y1 : 25*(-d) ≤ y)
    (h0 : -32 ≤ x-y) (h1 : x-y ≤ 32) :
    cost x d + cost y (-d) ≤ 32/5*(x^2+y^2) + 10000 := by
  have hx : 625*d^2 ≤ x^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr x0)]
  have hy : 625*d^2 ≤ y^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr y1) (sub_nonneg.mpr y0)]
  unfold cost
  rcases le_total 0 d with t|t
  · linarith only [hx,hy,mul_le_mul_of_nonneg_right h0 t, sq_nonneg (3*d-133/2),sq_nonneg d]
  · linarith only [hx,hy,mul_le_mul_of_nonpos_right h1 t, sq_nonneg (3*d+133/2),sq_nonneg d]

private theorem Coherent.upper [Fintype S] [Fintype T] {J : S ≃ S}
    (ha : Coherent e a d u h) (hd : obeys J (fun _ => 0) (-1) d)
    (hs : ∀ s, -32 ≤ a.2 s - a.2 (J s) ∧ a.2 s - a.2 (J s) ≤ 32) :
    sqMass u ≤ 32/5 * sqMass a + 5000 * (Fintype.card S : ℝ) := by
  let g (s : S) := ∑ i : Bool, (u.2 (e (s,i)))^2
  have step (s : S) :
      g s + g (J s) ≤ 32/5 * ((a.2 s)^2 + (a.2 (J s))^2) + 10000 := by
    have hj : d.2 (J s) = -d.2 s := by rw [(hd s).2]; ring
    apply (add_le_add (ha.estimate s) (ha.estimate (J s))).trans
    have p := ha.lo (J s)
    have q := ha.hi (J s)
    rw [hj] at p q ⊢
    exact cost_pair _ _ _ (ha.lo s) (ha.hi s) p q (hs s).1 (hs s).2
  have all := Finset.sum_le_sum (s := Finset.univ) fun s _ => step s
  have e1 := Equiv.sum_comp J g
  have e2 := Equiv.sum_comp J (fun s => (a.2 s)^2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at all
  have e3 : sqMass u = ∑ s, g s := by
    unfold sqMass
    rw [← Equiv.sum_comp e (fun s => (u.2 s)^2), Fintype.sum_prod_type]
  rw [e3]
  unfold sqMass
  linarith only [all]

private theorem length_upper (k : ℕ) (hk : 16 ≤ k) :
    power2 (lengths (k+1)) ≤ 129/20 * power2 (lengths k) := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨a,b,c⟩ := coherent (n+1)
    obtain ⟨a',b',c'⟩ := coherent n
    obtain ⟨da,db,dc⟩ := opposite n
    have ha := a.upper da a'.spread
    have hb := b.upper db b'.spread
    have hc := c.upper dc c'.spread
    have lower : 425^2 * (Fintype.card (Phase (n+1)) : ℝ) ≤ sqMass (lengths (n+1)).1 := by
      have q : (16 : ℝ) ≤ ↑(n+1) := by exact_mod_cast hk
      have aux (s : Phase (n+1)) : (425 : ℝ)^2 ≤ ((lengths (n+1)).1.2 s)^2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [a.low s,q]) _
      have sum := Finset.sum_le_sum (s := Finset.univ) fun s _ => aux s
      simpa only [sqMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_comm (Fintype.card (Phase (n+1)) : ℝ)] using sum
    have nn (w : Gate (Phase (n+1))) : 0 ≤ sqMass w :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold power2
    linarith only [ha,hb,hc,lower,nn (lengths (n+1)).2.1,nn (lengths (n+1)).2.2,
      Nat.cast_nonneg (α := ℝ) (Fintype.card (Phase (n+1)))]

variable {S : Type} [Fintype S]

private noncomputable def plus4 (x y : ℝ) := (x+y)^4
private noncomputable def minus4 (x y : ℝ) := (x-y)^4
private noncomputable def plus2 (x y : ℝ) := (x+y)^2

private theorem parity_sum (a b : Gate S) :
    overlap4 plus4 a b + overlap4 minus4 a b =
      2 * (fourth a + fourth b + overlap4 ev a b) ∧
    overlap4 plus4 a b - overlap4 minus4 a b = 2 * overlap4 od a b := by
  unfold fourth overlap4
  rw [← Equiv.sum_comp a.1 (fun z => (b.2 z)^4)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  constructor <;> apply Finset.sum_congr rfl <;> intro s _ <;>
    unfold plus4 minus4 <;> simp only [ev,od] <;> ring

private theorem parity (t : Trio S) :
    mix plus4 t + mix minus4 t =
      2*(16*fourth t.1 + 5*fourth t.2.1 + 7*fourth t.2.2 + mix ev t) ∧
    mix plus4 t - mix minus4 t = 2*mix od t := by
  obtain ⟨a,b⟩ := parity_sum t.1 t.2.2
  obtain ⟨c,d⟩ := parity_sum t.2.1 t.1
  obtain ⟨e,f⟩ := parity_sum t.1 t.1
  unfold mix
  constructor <;> linarith

private theorem forkSq (p : Bool) (a b : Gate S) :
    sqMass (fork p a b) = sqMass a + sqMass b := by
  unfold sqMass
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

private theorem length_identity (k : ℕ) :
    power2 (lengths (k+1)) =
      mix plus2 (lengths k) + 2*sqMass (lengths k).1 + 2*sqMass (lengths k).2.1 := by
  change power2 (liftG (lengths k)) = _
  have eq (a b : Gate (Phase k)) : sqMass (link a b) = overlap4 plus2 a b := rfl
  simp only [power2,liftG,forkSq,mix,eq]
  ring

-- The smallest of the three one-block fourth moment to length-squared
-- ratios. Both signs of a two-block score use the same positive length.
private noncomputable def floorRatio (k : ℕ) : ℝ :=
  let t := table k
  let l := lengths k
  min (fourth t.1 / sqMass l.1)
    (min (fourth t.2.1 / sqMass l.2.1) (fourth t.2.2 / sqMass l.2.2))

private theorem floor_le (k : ℕ) :
    0 ≤ floorRatio k ∧
    floorRatio k * sqMass (lengths k).1 ≤ fourth (table k).1 ∧
    floorRatio k * sqMass (lengths k).2.1 ≤ fourth (table k).2.1 ∧
    floorRatio k * sqMass (lengths k).2.2 ≤ fourth (table k).2.2 := by
  have nn (a : Gate (Phase k)) : 0 ≤ fourth a :=
    Finset.sum_nonneg fun _ _ => by positivity
  have sq (a : Gate (Phase k)) : 0 ≤ sqMass a :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have aux (a b : Gate (Phase k)) (h : floorRatio k ≤ fourth a / sqMass b) :
      floorRatio k * sqMass b ≤ fourth a := by
    rcases (sq b).eq_or_lt with hz|hp
    · rw [← hz, mul_zero]
      exact nn a
    exact (le_div_iff₀ hp).mp h
  refine ⟨?_,aux _ _ (min_le_left _ _),aux _ _ ((min_le_right _ _).trans (min_le_left _ _)),
     aux _ _ ((min_le_right _ _).trans (min_le_right _ _))⟩
  exact le_min (div_nonneg (nn _) (sq _))
    (le_min (div_nonneg (nn _) (sq _)) (div_nonneg (nn _) (sq _)))

private theorem compare_scalar (a b d p m x u v w r : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : r + 2*u + 2*v ≤ 129/20*(5*u+2*v+2*w))
    (ha : u ≤ a) (hb : v ≤ b) (hd : w ≤ d)
    (hp : 20*p ≤ 21*r) (hm : 20*m ≤ 21*r)
    (hx : p + m = 2*(16*a+5*b+7*d+x)) :
    10*x ≤ 33*(5*a+2*b+2*d) := by
  linarith

end

/-- Upper comparison for ordinary adjacent sums. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, 20 * mix plus4 (table k) ≤
    21 * (floorRatio k * mix plus2 (lengths k))

/-- Upper comparison for the difference across an adjacent boundary. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, 20 * mix minus4 (table k) ≤
    21 * (floorRatio k * mix plus2 (lengths k))

theorem main : H1 → H2 → OMA.R_oeis_a288993_R1_H2_R2.H1 := by
  intro hp hm
  change ∀ᶠ k : ℕ in atTop, 10 * mix ev (table k) ≤ 33 * power4 (table k)
  filter_upwards [hp,hm,eventually_ge_atTop 16] with k p m hk
  obtain ⟨c0,a,b,d⟩ := floor_le k
  have nn (t : Gate (Phase k)) : 0 ≤ floorRatio k * sqMass t :=
    mul_nonneg c0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have le := length_upper k hk
  rw [length_identity] at le
  unfold power2 at le
  exact compare_scalar _ _ _ _ _ _ _ _ _ _
    (nn _) (nn _) (nn _) (by linarith only [mul_le_mul_of_nonneg_left le c0])
    a b d p m (parity (table k)).1

end OMA.R_oeis_a288993_R1_H2_R2_H1_R1
