module

public import SigmaModel.Proofs.Mob.TrialDifference.Projection
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub
public import SigmaModel.Proofs.Screen.HoleLabel.Rotation
public import SigmaModel.Proofs.FormCalc.Score.ComplexPair
public import SigmaModel.Proofs.Cost.ExteriorTwo.RotationCostTrace

/-! Subdivision of a complex rotation profile (L5541–L5545). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobTrialDifference

open FormCalc Bg

variable {n R : ℕ}

/-- A form class identified by its array is the class constructed from that array. -/
theorem cls_eq_of_class {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {p : ℕ}
    {ν : Measure (Config ι n)} {W : Config ι n → Idx ι n p → 𝕜}
    {V : FormSp 𝕜 ν p} (hV : IsClass V W) : cls ν W = V := by
  have hf : ∀ᵐ q ∂ν, arr (W q) ∈ fibre 𝕜 q p := by
    filter_upwards [hV, V.property] with q hq hf
    rwa [← hq]
  exact Subtype.ext (Lp.ext (((FieldClass.proof 𝕜 ι n p ν).1 _
    (FormCalc.Subdivision.class_memLp hV) hf).trans hV.symm))

theorem real_box_rotation_class (hn : 0 < n) (β : ℝ) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f : Site R R → ℝ) :
    IsClass (boxCls β Q (rotArr f fun _ => A) η)
      (boxArr Q (rotArr f fun _ => A) η) := by
  let := isProbabilityMeasure_condLaw hn β Q η
  have he : boxArr Q (rotArr f fun _ => A) η =
      rotArr (fun x : Q => f x) (fun _ => A) := by
    funext q I
    simp [boxArr, rotArr, oneArr, glue, (I 0).1.property]
  unfold boxCls
  rw [he]
  exact ScreenHoleLabelEnergy.rotation_class _ A hA _

private theorem complex_box_rotation_class (hComplex : FormComplexify.Stmt) (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site R R)) (η : Config (Site R R) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (f : Site R R → ℂ) :
    let W := boxArr Q (rotArr f fun _ => A) η
    let V := boxCls β Q (rotArr f fun _ => A) η
    let X := boxCls β Q (rotArr (fun x => (f x).re) fun _ => A) η
    let Y := boxCls β Q (rotArr (fun x => (f x).im) fun _ => A) η
    IsClass V W ∧ ∀ᵐ q ∂condLaw β Q η, ∀ I : Idx Q n 1,
      V.val q I = (X.val q I : ℂ) + Complex.I * (Y.val q I : ℂ) := by
  dsimp only
  let ν := condLaw β Q η
  let := isProbabilityMeasure_condLaw hn β Q η
  obtain ⟨C, _, hC, _, _⟩ := hComplex Q n 1 ν
  let X := boxCls β Q (rotArr (fun x => (f x).re) fun _ => A) η
  let Y := boxCls β Q (rotArr (fun x => (f x).im) fun _ => A) η
  have hXY : IsClass (C 1 (X, Y)) (boxArr Q (rotArr f fun _ => A) η) := by
    filter_upwards [hC 1 (X, Y), real_box_rotation_class hn β Q η A hA (fun x => (f x).re),
      real_box_rotation_class hn β Q η A hA (fun x => (f x).im)] with q hc hx hy
    apply PiLp.ext
    intro I
    rw [hc I, show X.val q = _ from hx, show Y.val q = _ from hy]
    simp only [arr, WithLp.ofLp_toLp, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
      inv_one, RCLike.ofReal_one, one_mul, boxArr, rotArr, oneArr, RCLike.ofReal_real_eq_id]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    have he := Complex.re_add_im (f (I 0).1)
    conv_rhs => rw [← he]
    simp only [id_eq]
    rw [add_mul]
    congr 1
    ac_rfl
  have he : boxCls β Q (rotArr f fun _ => A) η = C 1 (X, Y) := cls_eq_of_class hXY
  rw [he]
  exact ⟨hXY, hC 1 (X, Y)⟩

/-- On a disjoint family of cells, the gradient projection of a constant-on-cell
complex coefficient is bounded by the sum of the child rotation costs. -/
theorem complex_subdivision (hComplex : FormComplexify.Stmt) (hn : 0 < n)
    (β h : ℝ) (hβ : 0 < β) (hh : 0 < h) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (I : Type) [Fintype I]
    (E : I → Finset (Site R R)) (hdis : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hE : ∀ i, E i ⊆ Q ∧ (E i).Nonempty) (r : I → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i ≤ h) (a : I → ℂ) (f : Site R R → ℂ)
    (hf : ∀ i, ∀ x ∈ E i, f x = a i) (hz : ∀ x, (∀ i, x ∉ E i) → f x = 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    let cost := fun (i : I) (q : Config Q n) =>
      rotCost (condLaw β (E i) (glue Q q η)) (β / r i ^ 2) A
    ‖mobProjectGradient (condLaw β Q η) (boxCls β Q (rotArr f fun _ => A) η)‖ ^ 2 ≤
      ∑ i, ‖a i‖ ^ 2 * ((E i).card * ∫ q, cost i q ∂condLaw β Q η) := by
  let ν := condLaw β Q η
  let := isProbabilityMeasure_condLaw hn β Q η
  let V := boxCls β Q (rotArr f fun _ => A) η
  have hproj := gradient_projection_le_pair ν (h / Real.sqrt β) (by positivity) V
  have hcl := (complex_box_rotation_class hComplex hn β Q η A hA f).2
  have hc := minPair_complex_sq hComplex (fun _ : Q => h / Real.sqrt β) _ _ _ hcl
  have hre := CostSub.proof n R R hn β h hβ hh Q η I E hdis hE r (fun i => (a i).re)
    hr (fun x => (f x).re) (fun i x hx => congrArg Complex.re (hf i x hx))
    (fun x hx => by rw [hz x hx]; simp) A hA
  have him := CostSub.proof n R R hn β h hβ hh Q η I E hdis hE r (fun i => (a i).im)
    hr (fun x => (f x).im) (fun i x hx => congrArg Complex.im (hf i x hx))
    (fun x hx => by rw [hz x hx]; simp) A hA
  refine (pow_le_pow_left₀ (norm_nonneg _) hproj 2).trans ?_
  rw [hc]
  refine (add_le_add hre.2 him.2).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply]
  ring

/-- The projected trial is linear in its complex profile. -/
theorem projected_sub (hComplex : FormComplexify.Stmt) (hn : 0 < n)
    (β t : ℝ) (Q : Finset (Site R R)) (η : Config (Site R R) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f g : Site R R → ℂ) :
    mobTrialProjected β t Q η A f - mobTrialProjected β t Q η A g =
      mobTrialProjected β t Q η A (fun x => f x - g x) := by
  let ν := condLaw β Q η
  let U (f : Site R R → ℂ) := boxCls β Q (rotArr f fun _ => A) η
  have hclass (f : Site R R → ℂ) :=
    (complex_box_rotation_class hComplex hn β Q η A hA f).1
  have hc : IsClass (U f - U g) (boxArr Q (rotArr (fun x => f x - g x) fun _ => A) η) := by
    filter_upwards [hclass f, hclass g, Lp.coeFn_sub (U f).val (U g).val] with q hf hg hsub
    change ((U f).val - (U g).val) q = _
    rw [hsub]
    change (U f).val q - (U g).val q = _
    rw [show (U f).val q = _ from hf, show (U g).val q = _ from hg]
    apply PiLp.ext
    intro I
    simp [arr, boxArr, rotArr, oneArr, sub_mul]
  have he : U (fun x => f x - g x) = U f - U g := cls_eq_of_class hc
  unfold mobTrialProjected
  change _ • mobProjectGradient ν (U f) - _ • mobProjectGradient ν (U g) =
    _ • mobProjectGradient ν (U fun x => f x - g x)
  rw [he]
  unfold mobProjectGradient
  simp only [map_sub, Submodule.coe_sub, smul_sub]

/-- Only the restriction of a profile to its box contributes to the trial. -/
theorem projected_congr (β t : ℝ) (Q : Finset (Site R R)) (η : Config (Site R R) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (f g : Site R R → ℂ)
    (h : ∀ x ∈ Q, f x = g x) :
    mobTrialProjected β t Q η A f = mobTrialProjected β t Q η A g := by
  have he : boxArr Q (rotArr f fun _ => A) η = boxArr Q (rotArr g fun _ => A) η := by
    funext q I
    simp [boxArr, rotArr, oneArr, h _ (I 0).1.property]
  unfold mobTrialProjected boxCls
  rw [he]

/-- The norm of the unit-coordinate wedge is at most one for a vector of
norm at most one. -/
theorem trial_rotation_norm {n : ℕ} (hn : 0 < n) (e : Amb n) (he : ‖e‖ ≤ 1) :
    soNormSq (mobTrialRotation e) ≤ 1 := by
  let v : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0
  have hv : v ⬝ᵥ v = 1 := by
    have hh (i : Fin n) : i.val = 0 ↔ i = ⟨0, hn⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    simp [v, dotProduct, hh]
  have he' : e.ofLp ⬝ᵥ e.ofLp ≤ 1 := by
    have he2 : ‖e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e]
    rw [EuclideanSpace.norm_sq_eq] at he2
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, pow_two] using he2
  have hd : v ⬝ᵥ e.ofLp = e.ofLp ⬝ᵥ v := dotProduct_comm _ _
  change soNormSq (Matrix.vecMulVec v e.ofLp - Matrix.vecMulVec e.ofLp v) ≤ 1
  simp only [soNormSq, Matrix.transpose_sub, Matrix.transpose_vecMulVec, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_sub,
    Matrix.trace_vecMulVec, hv, hd, dotProduct_smul, one_smul, smul_eq_mul]
  nlinarith [sq_nonneg (e.ofLp ⬝ᵥ v)]

/-- The cost of a unit skew matrix in an embedded square is bounded by the trace. -/
theorem rotation_cost_le_trace [NeZero R] (hn : 3 ≤ n) {β h : ℝ} (hβ : 0 < β)
    (hh : 0 < h) (a : Site R R) (s : ℕ) (hs : 0 < s) (hR : s ≤ R)
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hN : soNormSq A ≤ 1) :
    rotCost (condLaw β (square a s) η) (β / h ^ 2) A ≤
      ((n : ℝ) - 1) * traceRatio β h a s η := by
  let Q := square a s
  have hc : Q.card = s ^ 2 := (SquareGeometry.proof R s a hR).1
  have hQ : Q.Nonempty := Finset.card_pos.mp (hc ▸ pow_pos hs _)
  have he : boxArr Q (CostTraceLow.rotationOn Q A) η =
      boxArr Q (rotArr (fun _ => (1 : ℝ)) fun _ => A) η := by
    funext q I
    simp [boxArr, CostTraceLow.rotationOn, rotArr, oneArr, (I 0).1.property]
  have hb := CostExteriorTwo.rotation_pair_le_trace (by omega : 0 < n) β h Q Q η A hA hN
  rw [CostTraceLow.tracePart_full BoxCost.proof hn hs hR hβ hh] at hb
  unfold boxPair boxCls at hb
  rw [he] at hb
  have hp := (BoxCost.proof n R R (by omega) β h hβ hh Q hQ η A hA).2.1
  unfold boxPair boxCls at hp
  rw [← hp, hc, Nat.cast_pow, mul_assoc] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

end SigmaModel.MobTrialDifference

