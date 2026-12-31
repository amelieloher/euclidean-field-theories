module

public import SigmaModel.Statements.Grad.Chain
public import SigmaModel.Statements.Grad.Weights
public import SigmaModel.Statements.Stiff.Grids
public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Statements.Pred.Assembly
public import SigmaModel.Statements.Pred.Forms

/-!
# Assembly of l.grad.weights on both grids of the actual chain (P2:L3216–3298)
The prediction and grid comparison statements of Sections 4 and 6, the reference and strip
estimates of Section 7 and the diagonal correction are named hypotheses.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

noncomputable section

theorem gradEuclNormLe (x : Lattice) : euclNorm x ≤ (stepNorm x : ℝ) := by
  unfold euclNorm
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  rw [← sq_abs (x 0 : ℝ), ← sq_abs (x 1 : ℝ)]
  nlinarith [mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 1 : ℝ))]

theorem gradSummableExp {r : ℝ} (hr : 0 < r) :
    Summable (fun x : Lattice => Real.exp (-r * euclNorm x)) := by
  let f (n : ℤ) := Real.exp (-(r / 2) * |(n : ℝ)|)
  have hn : Summable (fun n : ℕ => Real.exp (-(r / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm (-(r / 2))] using hn
  have hp := hf.mul_of_nonneg hf (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have he := ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun p : ℤ × ℤ => f p.1 * f p.2)).mpr hp
  apply he.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro x
  have h : ∀ j : Fin 2, |(x j : ℝ)| ≤ euclNorm x := by
    intro j
    apply Real.abs_le_sqrt
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  change Real.exp (-r * euclNorm x) ≤ f (x 0) * f (x 1)
  dsimp only [f]
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (h 0) hr.le, mul_le_mul_of_nonneg_left (h 1) hr.le]

theorem gradFoldConv {G : Type} [AddCommGroup G] (T : Periods G) (κ : Lattice → ℝ) (x y : G) :
    foldKernel T.lift T.proj (convKer κ) x y =
      ∑' z : {z : Lattice // T.proj z = y - x}, κ z := by
  let e : {z : Lattice // T.proj z = y} ≃ {z : Lattice // T.proj z = y - x} :=
    { toFun := fun z => ⟨z.val - T.lift x, by simp [z.property, T.proj_lift]⟩
      invFun := fun z => ⟨z.val + T.lift x, by simp [z.property, T.proj_lift]⟩
      left_inv := fun z => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }
  exact e.tsum_eq (fun z => κ z)

/-- On an equal grid a decaying lift inverse is the covariance relation of Paper 1; then
`CutEqualGrid` gives its translation covariance. P2:L3226, L3238. -/
theorem gradEqualInverse (eqg : CutEqualGrid.Stmt) :
    ∀ φ, IsBump φ → ∀ g : Grid, g.Legal → 10 ≤ g.L → g.remainder = 0 →
    ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (a B : ℝ), 0 < a →
      Summable (fun x => |κ x|) → g.IsLiftInverse φ (convKer κ) C →
      (∀ x y, |C x y| ≤ B * Real.exp (-a * stepNorm (x-y))) →
      (ordinaryGrid φ g.L).IsCovariance κ C := by
  intro φ hφ g hg hL hr κ C a B ha hκ hi hC
  obtain ⟨-,-,hA,-,-⟩ := eqg φ hφ g hg hL hr
  have hsum := gradSummableExp (half_pos ha)
  have hB : 0 ≤ B := by
    have h := (abs_nonneg _).trans (hC 0 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hterm : ∀ x y : Lattice, Real.exp (a/2 * euclNorm (x-y)) * |C x y| ≤
      B * Real.exp (-(a/2) * euclNorm (x-y)) := by
    intro x y
    have h1 := hC x y
    have h2 : Real.exp (-a * stepNorm (x-y)) ≤ Real.exp (-a * euclNorm (x-y)) := by
      apply Real.exp_le_exp.2
      have := gradEuclNormLe (x-y)
      nlinarith
    calc _ ≤ Real.exp (a/2 * euclNorm (x-y)) * (B * Real.exp (-a * euclNorm (x-y))) := by
          gcongr; exact h1.trans (by gcongr)
      _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
  let S := ∑' x : Lattice, Real.exp (-(a/2) * euclNorm x)
  have hrow : ∀ x : Lattice, Summable (fun y => B * Real.exp (-(a/2) * euclNorm (x-y))) ∧
      (∑' y, B * Real.exp (-(a/2) * euclNorm (x-y))) = B*S := by
    intro x
    let e : Lattice ≃ Lattice := Equiv.subLeft x
    refine ⟨(e.summable_iff.mpr hsum).mul_left B,?_⟩
    rw [tsum_mul_left]
    congr 1
    exact e.tsum_eq (fun z => Real.exp (-(a/2) * euclNorm z))
  have hcol : ∀ y : Lattice, Summable (fun x => B * Real.exp (-(a/2) * euclNorm (x-y))) ∧
      (∑' x, B * Real.exp (-(a/2) * euclNorm (x-y))) = B*S := by
    intro y
    let e : Lattice ≃ Lattice := Equiv.subRight y
    refine ⟨(e.summable_iff.mpr hsum).mul_left B,?_⟩
    rw [tsum_mul_left]
    congr 1
    exact e.tsum_eq (fun z => Real.exp (-(a/2) * euclNorm z))
  refine ⟨⟨a/2,B*S,half_pos ha,?_⟩,?_,?_⟩
  · refine ⟨fun x => ?_,fun y => ?_⟩
    · have hs := (hrow x).1.of_nonneg_of_le (fun _ => by positivity) (hterm x)
      refine ⟨by simpa using hs,?_⟩
      have := hs.tsum_le_tsum (hterm x) (hrow x).1
      rw [(hrow x).2] at this
      simpa using this
    · have hs := (hcol y).1.of_nonneg_of_le (fun _ => by positivity) (fun x => hterm x y)
      refine ⟨by simpa using hs,?_⟩
      have := hs.tsum_le_tsum (fun x => hterm x y) (hcol y).1
      rw [(hcol y).2] at this
      simpa using this
  · funext x y
    have h := (hi x y).2.tsum_eq
    simp only [hA] at h
    unfold kerMul kerOne
    rw [h]
    split_ifs <;> rfl
  · funext x y
    have h := (hi x y).1.tsum_eq
    simp only [hA] at h
    unfold kerMul kerOne
    rw [h]
    split_ifs <;> rfl


theorem gradRemainderTrue (s : Schedule) (hs : s.Valid) (i : Fin s.J) :
    (s.grid hs true i).remainder = 0 := by
  have h : i.val + 1 ≤ s.J := i.isLt
  change s.sideAt true i - s.L * s.sideAt true (i+1) = 0
  simp only [Schedule.sideAt, ite_true, referenceSide]
  have : s.J - i.val = (s.J - (i.val+1)) + 1 := by omega
  rw [this, pow_succ]
  apply Nat.sub_eq_zero_of_le
  apply le_of_eq; ring

theorem gradFineLe (s : Schedule) (hs : s.Valid) (i : Fin s.J) :
    (s.grid hs false i).fine ≤ (s.grid hs true i).fine := by
  change s.sideAt false i ≤ s.sideAt true i
  have hL : 0 < s.L := by have := hs.2.1; omega
  have hm : 0 < s.mesh := hs.2.2.2.1
  simp only [Schedule.sideAt, ite_true, referenceSide, side, Bool.false_eq_true, ite_false]
  have hi : i.val ≤ s.J := i.isLt.le
  have h1 : s.R / s.L^i.val < (s.R / s.L^s.J + 1) * s.L^(s.J-i.val) := by
    apply Nat.div_lt_of_lt_mul
    have h := Nat.lt_div_mul_add (a := s.R) (pow_pos hL s.J)
    have he : s.L^s.J = s.L^i.val * s.L^(s.J-i.val) := by rw [← pow_add]; congr 1; omega
    calc s.R < s.R / s.L^s.J * s.L^s.J + s.L^s.J := h
      _ = s.L^i.val * ((s.R / s.L^s.J + 1) * s.L^(s.J-i.val)) := by
        conv_lhs => rw [show s.R / s.L^s.J * s.L^s.J + s.L^s.J =
          (s.R / s.L^s.J + 1) * s.L^s.J by ring]
        generalize s.R / s.L^s.J = q
        rw [he]; ring
  refine h1.le.trans (Nat.mul_le_mul_right _ ?_)
  simp only [referenceTerminal, side]
  have h2 := Nat.lt_div_mul_add (a := 4 * (s.R / s.L^s.J + 1) + s.mesh - 1) hm
  have : s.mesh * ((4 * (s.R / s.L ^ s.J + 1) + s.mesh - 1) / s.mesh) =
    (4 * (s.R / s.L ^ s.J + 1) + s.mesh - 1) / s.mesh * s.mesh := mul_comm _ _
  omega

theorem gradStripBound_mono {R : ℕ} {L : ℕ} {α α' A D r : ℝ} {K K' : Matrix (Site R R) (Site R R) ℝ}
    (hα : α' ≤ α) (hA : 0 ≤ A) (hD : 0 ≤ D) (h : StripBound L α A D r K K') :
    StripBound L α' A D r K K' := by
  intro x y
  refine (h x y).trans ?_
  unfold stripWeight
  gcongr

theorem gradPlaneForm_mono {c B B' r : ℝ} {K : Lattice → Lattice → ℝ} (hB : B ≤ B')
    (h : PlaneForm c B r K) : PlaneForm c B' r K := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨h1,h2,fun x y => (h3 x y).trans (by gcongr),fun f hf => ⟨(h4 f hf).1,
    (h4 f hf).2.trans ?_⟩⟩
  have : 0 ≤ planeDirichlet f := tsum_nonneg fun _ => sq_nonneg _
  gcongr

theorem gradPlanePred_mono {g : Grid} {φ : ℝ → ℝ} {C : Lattice → Lattice → ℝ} {a a' B B' : ℝ}
    (ha : a' ≤ a) (hB0 : 0 ≤ B) (hB : B ≤ B') (h : PlanePredictionBound g φ C a B) :
    PlanePredictionBound g φ C a' B' := by
  intro x Y μ
  refine (h x Y μ).trans ?_
  have := hB0.trans hB
  gcongr

theorem gradFoldedShift {R : ℕ} [NeZero R] (κ : Lattice → ℝ) (x y s : Site R R) :
    planeFold R (convKer κ) (x+s) (y+s) = planeFold R (convKer κ) x y := by
  simp only [planeFold, gradFoldConv]
  rw [show y+s-(x+s) = y-x by abel]

theorem gradInvariantConv {W : Lattice → Lattice → ℝ} (h : ∀ x y z, W (x+z) (y+z) = W x y) :
    W = convKer (W 0) := by
  funext x y
  have := h 0 (y-x) x
  simpa [convKer] using this

theorem gradLiftedRef {R : ℕ} [NeZero R] (κ : Lattice → ℝ) :
    liftedK R κ (planeFold R (convKer κ)) = convKer κ := by
  funext x y
  simp [liftedK, shortestLift]

theorem gradPosDef_of_quad {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ)
    (hs : A.transpose = A) (h : ∀ f : X → ℝ, f ≠ 0 → 0 < quadratic A f) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs
  · refine lt_of_lt_of_eq (h x hx) ?_
    simp only [quadratic, dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- One step: the plane data of either grid from l.clk.pred. -/
theorem gradPlaneInput_of {g : Grid} {φ : ℝ → ℝ} {κ : Lattice → ℝ} {K : Matrix g.X g.X ℝ}
    {c₁ a C r D a' B' : ℝ} (hc₁ : 0 < c₁) (hg : g.Legal) (hKs : K.transpose = K)
    (ha : a' ≤ a) (hr : a' ≤ r) (hC : C ≤ B') (hD0 : 0 ≤ D) (hD : D ≤ B')
    (hcoer : ∀ f, c₁ * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤ quadratic (g.A φ K) f)
    (hper : PlanePeriodic g (liftedK g.fine κ K))
    (hfold : planeFold g.fine (liftedK g.fine κ K) = K)
    (G : Lattice → Lattice → ℝ) (hG : g.IsLiftInverse φ (liftedK g.fine κ K) G)
    (hGp : PlanePeriodic g G)
    (hGb : ∀ x y, |G x y| ≤ C * (g.L : ℝ)^2 * Real.exp (-a * stepNorm (x-y) / g.L))
    (hP : PlanePredictionBound g φ G r D) (hP1 : ∀ x, HasSum (g.liftP φ G x) 1)
    (hGf : planeFold g.fine G = g.C φ K)
    (hPf : foldKernel (Periods.square g.fine g.fine).lift
          (Periods.square g.coarse g.coarse).proj (g.liftP φ G) = g.P φ K) :
    GradPlaneInput g φ K (liftedK g.fine κ K) G a' B' := by
  have hL : (0:ℝ) < g.L := by have := hg.2.1; exact_mod_cast (by omega : 0 < g.L)
  refine ⟨hg,hper,hGp,hfold.symm,hG,fun x y => (hGb x y).trans ?_,
    gradPlanePred_mono hr hD0 hD hP,hP1,hGf,?_,hPf⟩
  · have hB' : 0 ≤ B' := hD0.trans hD
    have : Real.exp (-a * stepNorm (x-y) / g.L) ≤ Real.exp (-a' * stepNorm (x-y) / g.L) := by
      apply Real.exp_le_exp.2
      gcongr
    exact mul_le_mul (by gcongr) this (Real.exp_pos _).le (by positivity)
  · have hA : (g.A φ K).PosDef := by
      refine gradPosDef_of_quad _ (by simp [Grid.A, Matrix.transpose_mul, hKs]) fun f hf => ?_
      refine lt_of_lt_of_le ?_ (hcoer f)
      obtain ⟨y,hy⟩ := Function.ne_iff.1 hf
      have h1 : 0 < ∑ x, f x^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨y,Finset.mem_univ _,by have : f y ≠ 0 := hy; positivity⟩
      have h2 : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    exact hA.inv


theorem gradReferenceShift (eqg : CutEqualGrid.Stmt)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L) (hr : g.remainder = 0)
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {a B : ℝ} (ha : 0 < a)
    (hκ : Summable (fun x => |κ x|)) (hi : g.IsLiftInverse φ (convKer κ) C)
    (hC : ∀ x y, |C x y| ≤ B * Real.exp (-a * stepNorm (x-y))) (x Y z : Lattice) :
    g.liftP φ C (x + g.L • z) (Y + z) = g.liftP φ C x Y := by
  obtain ⟨-,hQ,-,-,h⟩ := eqg φ hφ g hg hL hr
  obtain ⟨-,hs,-,-⟩ := h κ C hκ (gradEqualInverse eqg φ hφ g hg hL hr κ C a B ha hκ hi hC)
  have hm : ∀ w : Lattice, (ordinaryGrid φ g.L).mat *ᵥ w = g.L • w := by
    intro w
    funext j
    fin_cases j <;> simp [StepGrid.mat, ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold Grid.liftP
  rw [← (Equiv.addRight (g.L • z)).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, hs, hQ]
  congr 1
  unfold StepGrid.avg
  congr 1
  rw [hm, hm, smul_add]
  abel

/-- A periodic kernel on the plane which is invariant under block translations folds to a
kernel with the same invariance. -/
theorem gradPeriodicShift {g : Grid} (G : Lattice → Lattice → ℝ) (hp : PlanePeriodic g G)
    (hs : ∀ x y z, G (x + g.L • z) (y + g.L • z) = G x y) (z : g.Y) (x y : g.X) :
    let shift : g.X := ((g.L*z.1.val : ZMod g.fine),(g.L*z.2.val : ZMod g.fine))
    planeFold g.fine G (x+shift) (y+shift) = planeFold g.fine G x y := by
  intro shift
  let T := Periods.square g.fine g.fine
  let w : Lattice := g.L • ![(z.1.val : ℤ), (z.2.val : ℤ)]
  have hw : T.proj w = shift := by
    change (((w 0 : ℤ) : ZMod g.fine), ((w 1 : ℤ) : ZMod g.fine)) = shift
    simp [w, shift]
  have hker : T.proj (T.lift (x+shift) - T.lift x - w) = 0 := by
    rw [map_sub, map_sub, T.proj_lift, T.proj_lift, hw]
    abel
  have h0 : ∀ j, ((g.fine : ℕ) : ℤ) ∣ (T.lift (x+shift) - T.lift x - w) j := by
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases j
    · exact congrArg Prod.fst hker
    · exact congrArg Prod.snd hker
  choose m hm using h0
  have hl : T.lift (x+shift) = T.lift x + w + g.fine • (m : Lattice) := by
    funext j
    have h : T.lift (x+shift) j - T.lift x j - w j = (g.fine : ℤ) * m j := hm j
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    linarith
  have hm0 : T.proj (g.fine • (m : Lattice)) = 0 := by
    rw [map_nsmul]
    exact Prod.ext (by simp) (by simp)
  let e : {v : Lattice // T.proj v = y} ≃ {v : Lattice // T.proj v = y+shift} :=
    { toFun := fun v => ⟨v.val + w + g.fine • (m : Lattice), by
        rw [map_add, map_add, v.property, hw, hm0, add_zero]⟩
      invFun := fun v => ⟨v.val - w - g.fine • (m : Lattice), by
        rw [map_sub, map_sub, v.property, hw, hm0, sub_zero, add_sub_cancel_right]⟩
      left_inv := fun v => Subtype.ext (by simp only; abel)
      right_inv := fun v => Subtype.ext (by simp only; abel) }
  change (∑' v : {v : Lattice // T.proj v = y+shift}, G (T.lift (x+shift)) v) =
    ∑' v : {v : Lattice // T.proj v = y}, G (T.lift x) v
  rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  change G (T.lift (x+shift)) (v.val + w + g.fine • (m : Lattice)) = _
  rw [hl, hp]
  exact hs _ _ _


theorem gradChainWeights_of (crf : CutReferenceForm.Stmt) (cgp : CutGridPrediction.Stmt)
    (gpc : GridPredictionComparison.Stmt) (eqg : CutEqualGrid.Stmt)
    (rwt : GradReferenceWeights.Stmt) (iwt : GradIrregularWeights.Stmt)
    (dc : GradDiagonalCorrection.Stmt) (rs : GradReferenceSigma.Stmt) :
    GradChainWeights.Stmt := by
  intro n hn φ hφ F h cK csp α A E hh hhF hcsp hcspK hcKh hα hαK hA hE
  have hcK : 0 < cK := by linarith
  obtain ⟨c,B,hc,hB,crf⟩ := crf F h hh hhF
  obtain ⟨c₁,B₁,a,C,r,Dp,hc₁,hB₁,ha,hC,hr,hDp,cgp⟩ := cgp φ hφ c B h hc hB hh
  let a₀ := min a r
  let Bm := max B (2*C + Dp)
  have ha₀ : 0 < a₀ := lt_min ha hr
  have hBm : 0 < Bm := hB.trans_le (le_max_left _ _)
  have hCBm : 2*C ≤ Bm := le_trans (by linarith) (le_max_right _ _)
  have hDBm : Dp ≤ Bm := le_trans (by linarith) (le_max_right _ _)
  obtain ⟨rate,hrate,gpc⟩ := gpc φ hφ c Bm a₀ h hc hBm ha₀ hh
  let α' := min α (rate/2)
  have hα' : 0 < α' := lt_min hα (by positivity)
  have hα'2 : α' < min (cK/8) rate :=
    lt_min ((min_le_left _ _).trans_lt hαK) ((min_le_right _ _).trans_lt (by linarith))
  obtain ⟨Bp,hBp,Lp,hLp,gpc⟩ := gpc cK α' A E hcK hcKh hα' hα'2 hA hE
  let a₁ := min a₀ rate
  have ha₁ : 0 < a₁ := lt_min ha₀ hrate
  obtain ⟨aW,Cst,haW,hCst,Lr,hLr,rwt⟩ := rwt n hn φ hφ F a₁ Bm h ha₁ hBm hh
  obtain ⟨a',Cst',ha',hCst',Li,hLi,iwt⟩ := iwt n hn φ hφ a₁ Bm A E α' cK aW Cst Bp
    ha₁ hBm hA hE hα' hcK haW hCst hBp
  obtain ⟨Lg,hLg,cgp⟩ := cgp cK csp α A E 1 hcsp hcspK hcKh hα hαK hA hE.le one_pos
  refine ⟨min aW a',max Cst Cst',lt_min haW ha',hCst.trans_le (le_max_left _ _),
    max (max Lp Lr) (max Li Lg),hLp.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro L hL CL C₁ cρ ρ hCL
  have hL1 : Lp ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL2 : Lr ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL3 : Li ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL4 : Lg ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨b₀,hb₀,crf⟩ := crf CL hCL
  let B₀ := max 1 (max CL (CL*CL))
  obtain ⟨Ctr,Hr,hCtr,hHr,rwt⟩ := rwt L hL2 B₀ (le_max_left _ _)
  obtain ⟨Hi,hHi,iwt⟩ := iwt L hL3 Ctr hCtr
  refine ⟨Ctr,max b₀ (max Hr Hi),hCtr,hb₀.trans (le_max_left _ _),?_⟩
  intro s hs Dc hsn hsL hH κ₀ C₀ hκ0 hform htower t η M M' p s₀ hlev hclock hsym hleg
  subst hsn
  subst hsL
  have hH1 : b₀ ≤ s.H := (le_max_left _ _).trans hH
  have hH2 : Hr ≤ s.H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hH3 : Hi ≤ s.H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have hbH : ∀ i ≤ s.J, s.H ≤ Dc.b (i:ℕ) := hclock.2.2.1
  have hHpos : 0 < s.H := by linarith
  have hbpos : ∀ i ≤ s.J, 0 < Dc.b (i:ℕ) := fun i hi => hHpos.trans_le (hbH i hi)
  have hcomp : ∀ i j : ℕ, j ≤ i → i ≤ s.J → Dc.b (i:ℕ) ≤ B₀ * Dc.b (j:ℕ) := by
    intro i j hji hi
    have h1 := (hclock.2.2.2.2.1 i hi).2.2
    have h2 := (hclock.2.2.2.2.1 j (hji.trans hi)).2.1
    rw [div_le_iff₀ hCL] at h2
    have h3 : ((s.J-i : ℕ):ℝ) ≤ ((s.J-j : ℕ):ℝ) := by exact_mod_cast (by omega : s.J-i ≤ s.J-j)
    calc Dc.b (i:ℕ) ≤ CL*(s.H+(s.J-i:ℕ)) := h1
      _ ≤ CL*(s.H+(s.J-j:ℕ)) := by gcongr
      _ ≤ CL*(Dc.b (j:ℕ)*CL) := by gcongr
      _ = CL*CL*Dc.b (j:ℕ) := by ring
      _ ≤ _ := by
        have := hbpos j (hji.trans hi)
        have : CL*CL ≤ B₀ := (le_max_right _ _).trans (le_max_right _ _)
        gcongr
  have hKtrue : ∀ i : Fin (s.J+1), Dc.K true i =
      planeFold (s.sideAt true i) (convKer (Dc.κ i)) := fun i => (hlev i).2.2.2.1
  have hRB : ∀ i : Fin (s.J+1), ReferenceBound F h CL (Dc.b i.val) (Dc.κ i) (κ₀ i.val) :=
    fun i => (hlev i).2.2.1
  have hPF : ∀ i : Fin (s.J+1), PlaneForm c B (h/2) (convKer (Dc.κ i)) := fun i =>
    (crf (Dc.b i.val) (Dc.κ i) (κ₀ i.val) (hH1.trans (hbH i.val (by omega))) (hRB i)).1
  have hsumκ : ∀ i : Fin (s.J+1), Summable (fun x => |Dc.κ i x|) := by
    intro i
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) (hRB i).2.2.1
    have : 1 ≤ Real.exp (h*stepNorm x) := Real.one_le_exp (by positivity)
    nlinarith [abs_nonneg (Dc.κ i x)]
  have hlift : ∀ i : Fin s.J, liftedK (s.grid hs true i).fine (Dc.κ i.castSucc)
      (Dc.K true i.castSucc) = convKer (Dc.κ i.castSucc) := by
    intro i
    have := hKtrue i.castSucc
    rw [this]
    let _ := s.levelNeZero hs true i.castSucc
    exact gradLiftedRef (R := s.sideAt true i.castSucc) (Dc.κ i.castSucc)
  have hstrip : ∀ i : Fin s.J, StripBound s.L α A E cK (Dc.K false i.castSucc)
      (planeFold (s.sideAt false i.castSucc) (convKer (Dc.κ i.castSucc))) :=
    fun i => (hlev i.castSucc).2.2.2.2.1
  have data : ∀ (ref : Bool) (i : Fin s.J), ∃ G : Lattice → Lattice → ℝ,
      let g := s.grid hs ref i
      let K : Matrix g.X g.X ℝ := Dc.K ref i.castSucc
      GradPlaneInput g φ K (liftedK g.fine (Dc.κ i.castSucc) K) G a₁ Bm ∧
      g.IsLiftInverse φ (liftedK g.fine (Dc.κ i.castSucc) K) G ∧
      PlanePredictionBound g φ G a₀ Bm ∧
      ∀ x y, |G x y| ≤ C*(g.L : ℝ)^2*Real.exp (-a₀*stepNorm (x-y)/g.L) := by
    intro ref i
    have hst : StripBound s.L α A E cK (Dc.K ref i.castSucc)
        (planeFold (s.sideAt ref i.castSucc) (convKer (Dc.κ i.castSucc))) := by
      cases ref with
      | false => exact hstrip i
      | true =>
        intro x y
        rw [hKtrue i.castSucc]
        simp only [sub_self, abs_zero]
        unfold stripWeight
        positivity
    obtain ⟨-,-,-,-,-,hper,hfold,hcoer,-,-,-,-,-,-,-,-,G,hG1,hG2,hG3,hG4,hG5,hG6,hG7,-⟩ :=
      cgp (s.grid hs ref i) (hleg ref i) hL4 (Dc.κ i.castSucc) (Dc.K ref i.castSucc)
        (hPF i.castSucc) (hsym ref i.castSucc).1 (hsym ref i.castSucc).2 hst
    have hLr : (0:ℝ) < (s.grid hs ref i).L := by
      have := (hleg ref i).2.1; exact_mod_cast (by omega : 0 < (s.grid hs ref i).L)
    refine ⟨G,gradPlaneInput_of hc₁ (hleg ref i) (hsym ref i.castSucc).1
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      (by linarith) hDp.le hDBm hcoer hper hfold G hG1 hG2 hG3 hG4 hG5 hG6 hG7,hG1,
      gradPlanePred_mono (min_le_right _ _) hDp.le hDBm hG4,fun x y => (hG3 x y).trans ?_⟩
    have : a₀ ≤ a := min_le_left _ _
    gcongr
  choose G hG1 hG2 hG3 hG4 using data
  -- reference
  let κ' : ℕ → Lattice → ℝ := fun j => if hj : j < s.J+1 then Dc.κ ⟨j,hj⟩ else 0
  let C' : ℕ → Lattice → Lattice → ℝ := fun j => if hj : j < s.J then G true ⟨j,hj⟩ else 0
  have hκ' : ∀ i : Fin s.J, κ' i = Dc.κ i.castSucc := by
    intro i
    simp only [κ']
    rw [dite_eq_left (by omega)]
    rfl
  have hC' : ∀ i : Fin s.J, C' i = G true i := by
    intro i
    simp only [C']
    rw [dite_eq_left i.isLt]
  have hshift : ∀ (i : Fin s.J) (x Y z : Lattice),
      (s.grid hs true i).liftP φ (G true i) (x+s.L • z) (Y+z) =
        (s.grid hs true i).liftP φ (G true i) x Y := by
    intro i x Y z
    have hg := hG2 true i
    have hL10 : 10 ≤ (s.grid hs true i).L := hLp.trans hL1
    have hLr : (0:ℝ) < (s.grid hs true i).L := by
      exact_mod_cast (by omega : 0 < (s.grid hs true i).L)
    refine gradReferenceShift eqg hφ (hleg true i) hL10
      (gradRemainderTrue s hs i) (κ := Dc.κ i.castSucc) (a := a₀/(s.grid hs true i).L)
      (B := C*((s.grid hs true i).L:ℝ)^2) (by positivity) (hsumκ _) ?_ ?_ x Y z
    · rw [← hlift i]; exact hg
    · intro x y
      refine (hG4 true i x y).trans (le_of_eq ?_)
      congr 2
      ring
  have href := rwt s hs rfl rfl hH2 Dc.b hbH hcomp (Dc.incoming true) κ' κ₀ C' C₀ htower hκ0 hform
    (by
      intro i
      refine ⟨?_,?_,?_⟩
      · rw [hκ',hC',← hlift i]; exact hG1 true i
      · rw [hκ']
        obtain ⟨r1,r2,r3,r4,r5,r6⟩ := hRB i.castSucc
        refine ⟨r1,r2,r3,r4,r5,r6.trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have h0 := hbpos i.val i.isLt.le
        have : CL ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
        exact div_le_div_of_nonneg_right this h0.le
      · intro x Y z; rw [hC']; exact hshift i x Y z)
  have hWp : (fun i : Fin s.J => C' i.val) = G true := funext hC'
  rw [hWp] at href
  obtain ⟨hr1,hr2,hr3⟩ := href
  have hirr := iwt s hs rfl rfl hH3 Dc.b hbH (Dc.incoming false) (Dc.incoming true)
    Dc.κ (G false) (G true) (by
      intro i
      refine ⟨gradFineLe s hs i,gradRemainderTrue s hs i,hG1 false i,?_,hshift i,hsumκ _,?_,?_,
        (hr3 i).1,(hr3 i).2.1,(hr3 i).2.2.2⟩
      · rw [← hlift i]; exact hG1 true i
      · exact gradStripBound_mono (min_le_left _ _) hA.le hE.le (hstrip i)
      · have hcmp := gpc (s.grid hs false i) (s.grid hs true i) (hleg false i) (hleg true i) rfl
          (gradRemainderTrue s hs i) hL1 (Dc.K false i.castSucc) (Dc.κ i.castSucc)
          (gradPlaneForm_mono (le_max_left _ _) (hPF i.castSucc)) (hsym false i.castSucc).1
          (hsym false i.castSucc).2 (gradStripBound_mono (min_le_left _ _) hA.le hE.le (hstrip i))
          (G false i) (G true i) (hG2 false i) (by rw [← hlift i]; exact hG2 true i)
          (hG3 false i) (hG3 true i) (by
            intro x y
            have h1 := hG4 false i x y
            have h2 := hG4 true i x y
            have h3 : (0:ℝ) ≤ ((s.grid hs false i).L:ℝ)^2 *
              Real.exp (-a₀*stepNorm (x-y)/(s.grid hs false i).L) := by positivity
            have h4 : |G true i x y| ≤ C*((s.grid hs false i).L:ℝ)^2 *
              Real.exp (-a₀*stepNorm (x-y)/(s.grid hs false i).L) := h2
            nlinarith)
        intro x Y
        refine (hcmp x Y).trans ?_
        have h1 : a₁ ≤ rate := min_le_right _ _
        gcongr)
    hr1
  have hm1 : ∀ {R : ℕ} [hR : NeZero R] (W : Matrix (Site R R) (Site R R) ℝ) (r Cs : ℝ),
      min aW a' ≤ r → Cs ≤ max Cst Cst' →
      (∀ x, ∑ y, Real.exp (r*siteDist x y)*|W x y| ≤ Cs) →
      ∀ x, ∑ y, Real.exp (min aW a'*siteDist x y)*|W x y| ≤ max Cst Cst' := by
    intro R _ W r Cs hr hCs h x
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) ((h x).trans hCs)
    gcongr
  have hrows : ∀ ref (i : Fin (s.J+1)), letI := s.levelNeZero hs ref i
      (∀ x, ∑ y, Real.exp (min aW a'*siteDist x y)*|chainWeights Dc φ ref i x y| ≤ max Cst Cst') ∧
      ∀ x, 3/4 ≤ rowMass (chainWeights Dc φ ref i) x ∧
        rowMass (chainWeights Dc φ ref i) x ≤ 5/4 := by
    intro ref i
    cases ref with
    | true =>
      have h := hr2 i
      refine ⟨hm1 (hR := s.levelNeZero hs true i) _ aW Cst (min_le_left _ _) (le_max_left _ _)
        fun x => (h.2 x).2,fun x => ?_⟩
      let _ := s.levelNeZero hs true i
      have h1 : rowMass (chainWeights Dc φ true i) x = 1 := (h.2 x).1
      rw [h1]; norm_num
    | false =>
      have h := hirr i
      exact ⟨hm1 (hR := s.levelNeZero hs false i) _ a' Cst' (min_le_right _ _) (le_max_right _ _)
        fun x => (h.2.2.2 x).1,fun x => (h.2.2.2 x).2⟩
  refine ⟨hrows,fun i => hr3 i,?_⟩
  have hsymW : ∀ ref (i : Fin (s.J+1)),
      (chainWeights Dc φ ref i).transpose = chainWeights Dc φ ref i := by
    intro ref i
    cases ref with
    | false => exact (hirr i).2.1
    | true =>
      have h := (hr2 i).1.1
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  intro ref i g
  have hb0 : 0 < Dc.b i.val := hbpos i.val i.isLt.le
  have hlam : 1/2 ≤ lambda s.n (Dc.b i.val) (chainTrace Dc φ i) := (hr3 i).2.2.2
  refine ⟨hsymW ref i.castSucc,hsymW ref i.succ,(hrows ref i.castSucc).2,(hrows ref i.succ).2,?_⟩
  cases ref with
  | false =>
    have h := dc g s.n (Dc.b i.val) (chainTrace Dc φ i) hn hb0 (by linarith)
      (g.P φ (Dc.incoming false i).K) (g.C φ (Dc.incoming false i).K)
      (chainWeights Dc φ false i.castSucc)
    exact ⟨h.1,h.2.1⟩
  | true =>
    have hW' : chainWeights Dc φ true i.succ =
        pushWeight g.L (g.P φ (Dc.incoming true i).K) (chainWeights Dc φ true i.castSucc) := rfl
    refine ⟨fun Y Z _ => by rw [hW'],fun Y => ?_⟩
    have hmass1 : rowMass (pushWeight g.L (g.P φ (Dc.incoming true i).K)
        (chainWeights Dc φ true i.castSucc)) Y = 1 := ((hr2 i.succ).2 Y).1
    have hKt : (Dc.incoming true i).K = planeFold g.fine (convKer (Dc.κ i.castSucc)) :=
      hKtrue i.castSucc
    have hsig := rs g (hleg true i) (gradRemainderTrue s hs i) (chainWeights Dc φ true i.castSucc)
      (g.C φ (Dc.incoming true i).K) (hsymW true i.castSucc) (by
        unfold Grid.C
        rw [Matrix.transpose_nonsing_inv]
        congr 1
        have := (hsym true i.castSucc).1
        have h' : (Dc.incoming true i).K.transpose = (Dc.incoming true i).K := this
        simp [Grid.A, Matrix.transpose_mul, h'])
      (fun x => ((hr2 i.castSucc).2 x).1) (by
        intro z x y shift
        refine ⟨?_,?_⟩
        · have h1 := (hr1 i.castSucc).1
          have h2 := gradInvariantConv (hr1 i.castSucc).2.1
          rw [h2] at h1
          have h3 : chainWeights Dc φ true i.castSucc = _ := h1.symm
          rw [h3]
          exact gradFoldedShift (R := g.fine) _ x y shift
        · obtain ⟨-,-,hGper,-,-,-,-,-,hGf,-⟩ := hG1 true i
          have hL10 : 10 ≤ (s.grid hs true i).L := hLp.trans hL1
          have hinv : (s.grid hs true i).IsLiftInverse φ
              (convKer (Dc.κ i.castSucc)) (G true i) := by
            rw [← hlift i]; exact hG2 true i
          have hdec : ∀ x y, |G true i x y| ≤ C*((s.grid hs true i).L:ℝ)^2 *
              Real.exp (-(a₀/(s.grid hs true i).L) * stepNorm (x-y)) := by
            intro x y
            refine (hG4 true i x y).trans (le_of_eq ?_)
            congr 2
            ring
          have hLr : (0:ℝ) < (s.grid hs true i).L := by
            exact_mod_cast (by omega : 0 < (s.grid hs true i).L)
          have hcov := gradEqualInverse eqg φ hφ _ (hleg true i) hL10
            (gradRemainderTrue s hs i) (Dc.κ i.castSucc) (G true i) _ _ (div_pos ha₀ hLr)
            (hsumκ i.castSucc) hinv hdec
          have hGs := ((eqg φ hφ _ (hleg true i) hL10
            (gradRemainderTrue s hs i)).2.2.2.2 _ _ (hsumκ i.castSucc) hcov).2.1
          have hf := gradPeriodicShift (G true i) hGper hGs z x y
          dsimp only at hf
          rw [hGf] at hf
          exact hf) Y
    rw [hW',hmass1,hsig]
    change 1 + ((s.n : ℝ)-2) * (-(chainTrace Dc φ i)) / Dc.b i.val ≤
      (1 - ((s.n : ℝ)-2) * chainTrace Dc φ i / Dc.b i.val) * 1
    apply le_of_eq
    ring

end
end SigmaModel
