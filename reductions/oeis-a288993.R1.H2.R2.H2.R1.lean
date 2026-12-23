import OMAReductions.R_oeis_a288993_R1_H2_R2

-- Reduction oeis-a288993.R1.H2.R2.H2.R1 of step oeis-a288993.R1.H2.R2.H2
-- Credit: @Qwert-ly

/-!
Reduce cubic-linear interactions to quadratic sign balance and an unsigned tail.

Average each score over the penultimate phase. Its change under the phase flip
is a difference of endpoint signs divided by two. When both adjacent scores
change they move in opposite directions. The resulting loss is bounded by
three times the uncentered quadratic mass in the doubled target.

For centered adjacent scores x,y put m=x²+y². Bound 2xy on superlevel sets of
m up to eight times the uncentered mean. A finite layer-cake argument sums
these quadratic estimates, leaving only the unsigned excess m (m-T)₊ and
the quadratic cost of removing one phase. All estimates use the weights 7,5,2.
-/

namespace OMA.R_oeis_a288993_R1_H2_R2_H2_R1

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

private noncomputable def od (x y : ℝ) := 4*(x^3*y+x*y^3)

private noncomputable def revB : Bool ≃ Bool := ⟨Bool.not,Bool.not,by intro a; cases a <;> rfl,by intro a; cases a <;> rfl⟩

private noncomputable def flipPrior (k : ℕ) : Phase (k+2) ≃ Phase (k+2) :=
  Nat.rec (motive := fun i => Phase (i+2) ≃ Phase (i+2))
    (Equiv.prodCongr (revB) (Equiv.refl (Bool × Unit)))
    (fun _ e => Equiv.prodCongr (Equiv.refl Bool) e) k

private noncomputable def signEnd (k : ℕ) : Phase (k+2) → ℝ :=
  Nat.rec (motive := fun i => Phase (i+2) → ℝ)
    (fun z : Bool × Bool × Unit => if z.1 = z.2.1 then 1 else -1)
    (fun _ f z => f z.2) k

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

private theorem coboundary (k : ℕ) :
    AllGates (flipPrior k) (signEnd k) 1 (table (k+2)) := by
  induction k with
  | zero =>
    unfold AllGates
    refine ⟨?_,?_,?_⟩ <;> rintro ⟨b,c,⟨⟩⟩ <;> cases b <;> cases c <;> refine ⟨rfl,?_⟩
    · change (((0 + (-1)) + (1 + 0)) : ℝ) = 1*((0 + (-1)) + (0 + 0)) + (1 - (-1))/2
      norm_num
    · change ((1 + (0 + (-1))) : ℝ) = 1*((1 + 0) + 0) + ((-1) - 1)/2
      norm_num
    · change (((0 + (-1)) + (0 + 0)) : ℝ) = 1*((0 + (-1)) + (1 + 0)) + ((-1) - 1)/2
      norm_num
    · change (((1 + 0) + 0) : ℝ) = 1*(1 + (0 + (-1))) + (1 - (-1))/2
      norm_num
    · change ((0 + (-1)) : ℝ) = 1*((0 + (-1)) + (0 + 0)) + (1 - 1)/2
      norm_num
    · change (1 : ℝ) = 1*((1 + 0) + 0) + ((-1) - (-1))/2
      norm_num
    · change (((0 + (-1)) + (0 + 0)) : ℝ) = 1*(0 + (-1)) + ((-1) - (-1))/2
      norm_num
    · change (((1 + 0) + 0) : ℝ) = 1*1 + (1 - 1)/2
      norm_num
    · change ((0 + (-1)) : ℝ) = 1*((0 + (-1)) + (0 + (-1))) + (1 - (-1))/2
      norm_num
    · change ((1 + 0) : ℝ) = 1*((1 + 0) + (1 + 0)) + ((-1) - 1)/2
      norm_num
    · change (((0 + (-1)) + (0 + (-1))) : ℝ) = 1*(0 + (-1)) + ((-1) - 1)/2
      norm_num
    · change (((1 + 0) + (1 + 0)) : ℝ) = 1*(1 + 0) + (1 - (-1))/2
      norm_num
  | succ k ih => exact lift_obeys ih

private theorem sign_end (k : ℕ) (s : Phase (k+2)) :
    signEnd k s = 1 ∨ signEnd k s = -1 := by
  induction k with
  | zero => rcases s with ⟨x,y,⟨⟩⟩; cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
  | succ k ih => exact ih s.2

end

section
variable {S : Type} {J : S ≃ S} {r : S → ℝ} {a b : Gate S}

private noncomputable def avg (x y : ℝ) := (x+y)/2

private noncomputable def center (J : S ≃ S) (a : Gate S) : Gate S :=
  (a.1, fun s => avg (a.2 s) (a.2 (J s)))

private noncomputable def smooth (J : S ≃ S) (t : Trio S) : Trio S :=
  (center J t.1,center J t.2.1,center J t.2.2)

private noncomputable def mass2 (x y : ℝ) := x^2+y^2

set_option maxHeartbeats 1600000 in
private theorem cell (u v p q w : ℝ) (hp : p=1 ∨ p= -1) (hq : q=1 ∨ q= -1)
    (hw : w=1 ∨ w= -1) :
    let u' := u+(p-q)/2
    let v' := v+(q-w)/2
    let x := avg u u'
    let y := avg v v'
    let z := avg (mass2 u v) (mass2 u' v')
    2 * (avg (od u v) (od u' v') - od x y) ≤ 3*z := by
  dsimp only [avg, mass2, od]
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> rcases hw with rfl|rfl
  all_goals
    linarith only [sq_nonneg u, sq_nonneg v, sq_nonneg (u+v), sq_nonneg (u-v),
        sq_nonneg (u-v-1), sq_nonneg (u-v+1),
        sq_nonneg (u+1/2), sq_nonneg (u-1/2), sq_nonneg (v+1/2), sq_nonneg (v-1/2),
        sq_nonneg (u-v-1/2), sq_nonneg (u-v+1/2)]

variable [Fintype S]

private theorem pair_avg (J : S ≃ S) (f : ℝ → ℝ → ℝ) (a b : Gate S) :
    (∑ s, avg (f (a.2 s) (b.2 (a.1 s))) (f (a.2 (J s)) (b.2 (a.1 (J s))))) =
    overlap4 f a b := by
  have eq := Equiv.sum_comp J (fun s => f (a.2 s) (b.2 (a.1 s)))
  unfold avg overlap4
  rw [← Finset.sum_div, Finset.sum_add_distrib, eq]
  ring

private theorem cells (ha : obeys J r 1 a) (hb : obeys J r 1 b)
    (hs : ∀ s, r s=1 ∨ r s= -1) :
    2 * (overlap4 od a b - overlap4 od (center J a) (center J b)) ≤
      3 * overlap4 mass2 a b := by
  have step (s : S) :
      let g := fun (f : ℝ → ℝ → ℝ) =>
        avg (f (a.2 s) (b.2 (a.1 s))) (f (a.2 (J s)) (b.2 (a.1 (J s))))
      let x := (center J a).2 s
      let y := (center J b).2 (a.1 s)
      2 * (g od - od x y) ≤ 3 * g mass2 := by
    simp only [center, (ha s).1, (ha s).2, (hb (a.1 s)).2, one_mul]
    exact cell _ _ _ _ _ (hs s) (hs (a.1 s)) (hs (b.1 (a.1 s)))
  rw [← pair_avg J od a b, ← pair_avg J mass2 a b]
  unfold overlap4
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => step s

private theorem aggregate {t : Trio S} (h : AllGates J r 1 t)
    (hs : ∀ s, r s=1 ∨ r s= -1) :
    2 * (mix od t - mix od (smooth J t)) ≤ 3 * mix mass2 t := by
  have a := cells h.1 h.2.2 hs
  have b := cells h.2.1 h.1 hs
  have c := cells h.1 h.1 hs
  simp only [smooth,mix]
  linarith

private noncomputable def mid (k : ℕ) := smooth (flipPrior k) (table (k+2))
private noncomputable def error2 (k : ℕ) := mix mass2 (table (k+2))

private theorem atDepth (k : ℕ) :
    2*(mix od (table (k+2)) - mix od (mid k)) ≤ 3 * error2 k :=
  aggregate (coboundary k) (sign_end k)

end

section
variable {I S : Type}

/-- Finite layer cake. An upper bound on all positive superlevel sums
controls the corresponding height-weighted sum. -/
private theorem slices (s : Finset I) (p f : I → ℝ) (hn : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ r : ℝ, 0 < r → (∑ i ∈ s, if r ≤ f i then p i else 0) ≤ 0) :
    ∑ i ∈ s, p i * f i ≤ 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing f
  rename_i s ih
  by_cases hs : s.Nonempty
  · obtain ⟨j,hj,hm⟩ := Finset.exists_min_image s f hs
    have first : (∑ i ∈ s, p i) * f j ≤ 0 := by
      rcases (hn j hj).eq_or_lt with e|e
      · rw [← e,mul_zero]
      have eq : ∑ i ∈ s, p i = ∑ i ∈ s, if f j ≤ f i then p i else 0 :=
        Finset.sum_congr rfl fun i hi => (if_pos (hm i hi)).symm
      rw [eq]
      exact mul_nonpos_of_nonpos_of_nonneg (h _ e) e.le
    have second : ∑ i ∈ s.erase j, p i * (f i - f j) ≤ 0 := by
      refine ih _ (Finset.erase_ssubset hj) (fun i => f i-f j)
        (fun i hi => sub_nonneg.mpr (hm i (Finset.mem_of_mem_erase hi))) ?_
      intro r hr
      have e := h (r+f j) (add_pos_of_pos_of_nonneg hr (hn j hj))
      rw [← Finset.sum_erase_add _ _ hj, if_neg (show ¬ r+f j ≤ f j by linarith),add_zero] at e
      simpa only [le_sub_iff_add_le] using e
    have eq : ∑ i ∈ s, p i * (f i-f j) = ∑ i ∈ s.erase j, p i * (f i-f j) := by
      rw [← Finset.sum_erase_add _ _ hj,sub_self,mul_zero,add_zero]
    rw [← eq] at second
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at second
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private noncomputable def energy (x y : ℝ) := x^2+y^2
private noncomputable def cross (x y : ℝ) := 2*x*y
private noncomputable def tailTerm (T x y : ℝ) := energy x y * (energy x y - min (energy x y) T)
private noncomputable def bias (r x y : ℝ) := if r ≤ energy x y then 112*cross x y - energy x y else 0

private theorem clipped (T x y w : ℝ) (hw : 0 ≤ w) :
    56 * (w * od x y) ≤ 2*(w*(x^4+y^4)) + 112*(w*tailTerm T x y) +
      w*(112*cross x y - energy x y)*min (energy x y) T := by
  have le : cross x y ≤ energy x y := by unfold cross energy; linarith [sq_nonneg (x-y)]
  have h₁ := mul_nonneg hw (sq_nonneg (x^2-y^2))
  have h₂ := mul_nonneg hw (mul_nonneg (sub_nonneg.mpr le)
    (sub_nonneg.mpr (min_le_left (energy x y) T)))
  have h₃ := mul_nonneg hw (mul_nonneg (show 0 ≤ energy x y by unfold energy; positivity)
    (sub_nonneg.mpr (min_le_left (energy x y) T)))
  unfold tailTerm od
  unfold cross energy at *
  linarith only [h₁,h₂,h₃]

variable [Fintype S]

private noncomputable def leftG (t : Trio S) (j : Fin 3) : Gate S := if j = 1 then t.2.1 else t.1
private noncomputable def rightG (t : Trio S) (j : Fin 3) : Gate S := if j = 0 then t.2.2 else t.1
private noncomputable def wt3 (j : Fin 3) : ℝ := if j = 0 then 7 else if j = 1 then 5 else 2
private noncomputable def X (t : Trio S) (p : Fin 3 × S) := (leftG t p.1).2 p.2
private noncomputable def Y (t : Trio S) (p : Fin 3 × S) := (rightG t p.1).2 ((leftG t p.1).1 p.2)

private theorem mix_expr (t : Trio S) (f : ℝ → ℝ → ℝ) :
    mix f t = ∑ p : Fin 3 × S, wt3 p.1 * f (X t p) (Y t p) := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp [X,Y,leftG,rightG,wt3,mix,overlap4,← Finset.mul_sum,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem clipped_mix (t : Trio S) (T : ℝ) (hT : 0 ≤ T)
    (h : ∀ r : ℝ, 0 < r → r ≤ T → mix (bias r) t ≤ 0) :
    56 * mix od t ≤ 2 * mix (fun x y => x^4+y^4) t + 112 * mix (tailTerm T) t := by
  let f (p : Fin 3 × S) := min (energy (X t p) (Y t p)) T
  let g (p : Fin 3 × S) := wt3 p.1*(112*cross (X t p) (Y t p) - energy (X t p) (Y t p))
  have hs : ∑ p, g p * f p ≤ 0 := by
    apply slices
    · intro p _
      exact le_min (by unfold energy; positivity) hT
    · intro r hr
      by_cases h' : r ≤ T
      · have aux := h r hr h'
        rw [mix_expr] at aux
        simpa only [f,g,le_min_iff,h',and_true,bias,mul_ite,mul_zero] using aux
      have aux (p : Fin 3 × S) : ¬ r ≤ f p := fun e => h' (e.trans (min_le_right _ _))
      simp [aux]
  have hq (p : Fin 3 × S) : 0 ≤ wt3 p.1 := by unfold wt3; split_ifs <;> norm_num
  have hr := Finset.sum_le_sum (s := Finset.univ) fun p _ =>
    clipped T (X t p) (Y t p) (wt3 p.1) (hq p)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hr
  rw [mix_expr, mix_expr, mix_expr]
  unfold g f at hs
  linarith only [hr,hs]

private theorem centeredFourth (x y : ℝ) :
    (avg x y)^4 ≤ (x^4+y^4)/2 := by
  unfold avg
  linarith only [sq_nonneg ((x-y)*(x+y)),sq_nonneg ((x-y)^2)]

private theorem center_le (J : S ≃ S) (a : Gate S) : fourth (center J a) ≤ fourth a := by
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => centeredFourth (a.2 i) (a.2 (J i))
  rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp J (fun i => (a.2 i)^4)] at s
  unfold fourth center
  linarith only [s]

private theorem pair_mass (a b : Gate S) :
    overlap4 (fun x y => x^4+y^4) a b = fourth a + fourth b := by
  unfold overlap4 fourth
  rw [Finset.sum_add_distrib,Equiv.sum_comp a.1 (fun i => (b.2 i)^4)]

private theorem center_mass (k : ℕ) :
    2 * mix (fun x y => x^4+y^4) (mid k) ≤ 7 * power4 (table (k+2)) := by
  let t := table (k+2)
  let J := flipPrior k
  have nn (a : Gate (Phase (k+2))) : 0 ≤ fourth a :=
    Finset.sum_nonneg fun _ _ => by positivity
  change 2 * mix (fun x y => x^4+y^4) (smooth J t) ≤ 7 * power4 t
  simp only [mix, smooth, pair_mass, power4]
  linarith only [center_le J t.1,center_le J t.2.1,center_le J t.2.2,nn t.1,nn t.2.1]

private noncomputable def cutoff (k : ℕ) := 8*error2 k / (14*2^(k+2))

private theorem cutoff_nn (k : ℕ) : 0 ≤ cutoff k := by
  have nn (a b : Gate (Phase (k+2))) : 0 ≤ overlap4 mass2 a b :=
    Finset.sum_nonneg fun _ _ => by unfold mass2; positivity
  have h : 0 ≤ error2 k :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (nn _ _))
      (mul_nonneg (by norm_num) (nn _ _))) (mul_nonneg (by norm_num) (nn _ _))
  unfold cutoff
  positivity

end

/-- One-sided quadratic sign balance on each upper level set up to the cutoff. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ cutoff k → mix (bias r) (mid k) ≤ 0

/-- Unsigned contribution above eight times the mean uncentered pair energy. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, 8 * mix (tailTerm (cutoff k)) (mid k) ≤ power4 (table (k+2))

/-- Quadratic budget for the two end phases. -/
def H3 : Prop :=
  ∀ᶠ k : ℕ in atTop, 12 * error2 k ≤ power4 (table (k+2))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a288993_R1_H2_R2.H2 := by
  intro hs ht he
  change ∀ᶠ k : ℕ in atTop, 2 * mix od (table k) ≤ power4 (table k)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and (ht.and he))
  refine eventually_atTop.2 ⟨N+2,fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  obtain ⟨s,t,e⟩ := hN k (by omega)
  have q := clipped_mix (mid k) (cutoff k) (cutoff_nn k) s
  linarith only [q,center_mass k,atDepth k,t,e]

end OMA.R_oeis_a288993_R1_H2_R2_H2_R1
