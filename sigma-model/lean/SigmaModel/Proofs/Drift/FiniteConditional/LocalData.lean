module

public import SigmaModel.Proofs.Drift.FiniteConditional.Action
public import SigmaModel.Proofs.Drift.FiniteConditional.Cumulants
public import SigmaModel.Proofs.Drift.FiniteConditional.Density

/-! # DriftFiniteConditional, L2250–2263.
Smoothness of the finite conditional action and its polynomial moments. -/

public section

open Filter MeasureTheory Finset MvPolynomial Matrix
open scoped Topology Matrix Kronecker

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

structure Data (d : ℕ) (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] where
  Q : Matrix Y X ℝ
  T : ℝ → DriftTensors d X
  rows : ∀ y, ∑ x, Q y x = 1
  smoothK : ∀ x y, ContDiffAt ℝ 2 (fun t => (T t).K x y) 0
  smoothF : ∀ I w, ContDiffAt ℝ 2 (fun t => (T t).F I w) 0
  smoothG : ∀ I w, ContDiffAt ℝ 2 (fun t => (T t).G I w) 0
  symm : ∀ t, (Matrix.of (T t).K).IsSymm
  multiF : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
    ∀ w, (T t).F I w = A w
  multiG : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
    ∀ w, (T t).G I w = A w
  positive : (Matrix.of (T 0).K + Qᵀ * Q).PosDef

namespace Data

variable {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

@[expose] def K (D : Data d X Y) (t : ℝ) : Matrix X X ℝ := Matrix.of (D.T t).K
@[expose] def H (D : Data d X Y) (t : ℝ) : Matrix X X ℝ := D.K t + D.Qᵀ * D.Q
@[expose] def C (D : Data d X Y) (t : ℝ) : Matrix X X ℝ := (D.H t)⁻¹
@[expose] def P (D : Data d X Y) (t : ℝ) : Matrix X Y ℝ := D.C t * D.Qᵀ
@[expose] def S (D : Data d X Y) (t : ℝ) : Matrix Y Y ℝ := 1 - D.Q * D.P t

@[expose] def cov (D : Data d X Y) (t : ℝ) : Matrix (X × Fin d) (X × Fin d) ℝ :=
  D.C t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

@[expose] def prec (D : Data d X Y) (t : ℝ) : Matrix (X × Fin d) (X × Fin d) ℝ :=
  D.H t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

@[expose] def ν (D : Data d X Y) (t : ℝ) : Measure ((X × Fin d) → ℝ) :=
  Bg.gaussianCoords 0 (D.cov t)

@[expose] def u (D : Data d X Y) (t : ℝ) (v : Y → Amb d) (z : X × Fin d → ℝ) :
    X → Amb d := prediction (D.P t) v + field z

@[expose] def R (D : Data d X Y) (t : ℝ) (v : Y → Amb d) (z : X × Fin d → ℝ) :
    ℝ × ℝ := driftActionTerms D.Q (D.T t) (D.u t v z) v

@[expose] def f (D : Data d X Y) (t : ℝ) : ℝ :=
  (d : ℝ) / 2 * Real.log (D.H t).det

@[expose] def a (D : Data d X Y) (v : Y → Amb d) (t : ℝ) : ℝ :=
  (driftGaussianTerms D.Q (D.T t) (D.C t) v).1

@[expose] def b (D : Data d X Y) (v : Y → Amb d) (t : ℝ) : ℝ :=
  (driftGaussianTerms D.Q (D.T t) (D.C t) v).2

@[expose] def e (D : Data d X Y) (v : Y → Amb d) (t : ℝ) : ℝ :=
  D.f t + driftFiniteQuadratic (D.S t) v + driftFiniteAreaAction t v +
    t * D.a v t + t ^ 2 * D.b v t

omit [DecidableEq Y] in
theorem smoothH (D : Data d X Y) (i j : X) :
    ContDiffAt ℝ 2 (fun t => D.H t i j) 0 :=
  (D.smoothK i j).add contDiffAt_const

omit [DecidableEq Y] in
theorem positive_near (D : Data d X Y) : ∀ᶠ t in 𝓝 0, (D.H t).PosDef := by
  apply precision_positive D.H D.positive
  · intro t
    change (D.K t + D.Qᵀ * D.Q).IsSymm
    exact (D.symm t).add (by simp [Matrix.IsSymm, Matrix.transpose_mul])
  · intro i j
    exact (D.smoothH i j).continuousAt

omit [DecidableEq Y] in
theorem smoothC (D : Data d X Y) (i j : X) :
    ContDiffAt ℝ 2 (fun t => D.C t i j) 0 :=
  inv_smooth D.H D.smoothH D.positive.det_pos.ne' i j

omit [DecidableEq Y] in
theorem smoothP (D : Data d X Y) (i : X) (j : Y) :
    ContDiffAt ℝ 2 (fun t => D.P t i j) 0 := by
  change ContDiffAt ℝ 2 (fun t => ∑ x, D.C t i x * D.Q j x) 0
  exact ContDiffAt.sum fun x _ => (D.smoothC i x).mul contDiffAt_const

theorem smoothS (D : Data d X Y) (i j : Y) :
    ContDiffAt ℝ 2 (fun t => D.S t i j) 0 := by
  change ContDiffAt ℝ 2 (fun t => (1 : Matrix Y Y ℝ) i j - ∑ x, D.Q i x * D.P t x j) 0
  exact contDiffAt_const.sub (ContDiffAt.sum fun x _ => contDiffAt_const.mul (D.smoothP x j))

omit [DecidableEq Y] in
theorem cov_inv (D : Data d X Y) (t : ℝ) : D.cov t = (D.prec t)⁻¹ := by
  simp only [cov, prec, C, inv_kronecker, inv_one]

omit [DecidableEq Y] in
theorem cov_apply (D : Data d X Y) (t : ℝ) (i j : X × Fin d) :
    D.cov t i j = if i.2 = j.2 then D.C t i.1 j.1 else 0 := by
  by_cases h : i.2 = j.2 <;> simp [cov, Matrix.one_apply, h]

omit [DecidableEq Y] in
theorem cov_eq_noise (D : Data d X Y) (t : ℝ) :
    D.cov t = (fun i j => if i.2 = j.2 then D.C t i.1 j.1 else 0) := by
  ext i j
  exact D.cov_apply t i j

omit [DecidableEq Y] in
theorem smoothCov (D : Data d X Y) (i j : X × Fin d) :
    ContDiffAt ℝ 2 (fun t => D.cov t i j) 0 := by
  simp only [cov_apply]
  split
  · exact D.smoothC _ _
  · exact contDiffAt_const

omit [DecidableEq Y] in
theorem cov_pos (D : Data d X Y) : ∀ᶠ t in 𝓝 0, (D.cov t).PosSemidef :=
  D.positive_near.mono fun _t ht => (ht.inv.kronecker Matrix.PosDef.one).posSemidef

omit [DecidableEq Y] in
theorem prec_pos (D : Data d X Y) {t : ℝ} (ht : (D.H t).PosDef) : (D.prec t).PosDef :=
  ht.kronecker Matrix.PosDef.one

omit [DecidableEq Y] in
theorem smoothf (D : Data d X Y) : ContDiffAt ℝ 2 D.f 0 := by
  unfold f
  exact contDiffAt_const.mul ((det_smooth D.H D.smoothH).log D.positive.det_pos.ne')

omit [DecidableEq Y] in
theorem u_path (D : Data d X Y) (v : Y → Amb d) (x : X) (i : Fin d) :
    PolyPath 2 (fun t z => D.u t v z x i) := by
  change PolyPath 2 (fun t z => prediction (D.P t) v x i + z (x,i))
  exact (prediction_path D.P (fun _ _ => v) D.smoothP
    (fun y j => PolyPath.const (v y j)) x i).add (PolyPath.coord (x,i))

theorem R_path (D : Data d X Y) (v : Y → Amb d) :
    PolyPath 2 (fun t z => (D.R t v z).1) ∧
      PolyPath 2 (fun t z => (D.R t v z).2) :=
  action_terms_path D.Q D.rows D.T D.smoothF D.smoothG D.multiF D.multiG
    (fun t z => D.u t v z) (fun _ _ => v) (D.u_path v) (fun y i => PolyPath.const (v y i))

private theorem moment_smooth {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (h : PolyPath 2 F) (S : ℝ → Matrix ι ι ℝ)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun t => S t i j) 0)
    (hpos : ∀ᶠ t in 𝓝 0, (S t).PosSemidef) :
    ContDiffAt ℝ 2 (fun t => ∫ z, F t z ∂Bg.gaussianCoords 0 (S t)) 0 := by
  obtain ⟨κ, p, a, ha, he⟩ := h.parameters
  obtain ⟨q, hq⟩ := DriftMapRegularity.gaussian_integral_polynomial p
  let b (t : ℝ) (_ : Unit → ℝ) : κ ⊕ (ι × ι) → ℝ :=
    Sum.elim (a t) (fun ij => S t ij.1 ij.2)
  have hb : PolyPath 2 (fun t z => q.eval (b t z)) := by
    apply PolyPath.eval
    rintro (i | ⟨i,j⟩)
    · exact PolyPath.scalar _ (ha i)
    · exact PolyPath.scalar _ (hs i j)
  apply (hb.smooth 0).congr_of_eventuallyEq
  filter_upwards [hpos] with t ht
  rw [show (fun z => F t z) = fun z => p.eval (Sum.elim (a t) z) from funext (he t)]
  exact hq (a t) (S t) ht

omit [DecidableEq Y] in
theorem a_eq (D : Data d X Y) (v : Y → Amb d) (t : ℝ) :
    D.a v t = ∫ z, (D.R t v z).1 ∂D.ν t := by
  unfold a driftGaussianTerms R ν u prediction
  rw [D.cov_eq_noise]
  rfl

theorem b_eq (D : Data d X Y) (v : Y → Amb d) (t : ℝ) :
    D.b v t = (∫ z, (D.R t v z).2 ∂D.ν t) -
      ((∫ z, (D.R t v z).1 ^ 2 ∂D.ν t) - (D.a v t) ^ 2) / 2 := by
  obtain ⟨p, hp⟩ := (D.R_path v).1.polynomial t
  have hi : Integrable (fun z => (D.R t v z).1) (D.ν t) :=
    (Bg.WickStep.integrableEval (D.cov t) p).congr (Eventually.of_forall fun z => (hp z).symm)
  have hi₂ : Integrable (fun z => (D.R t v z).1 ^ 2) (D.ν t) :=
    (Bg.WickStep.integrableEval (D.cov t) (p ^ 2)).congr (Eventually.of_forall fun z =>
      by simp only [map_pow, hp])
  have hprob : IsProbabilityMeasure (D.ν t) := Bg.WickStep.coordsProbability _ _
  have hb := centered_square (D.ν t) _ hi hi₂
  dsimp only at hb
  rw [← D.a_eq v t] at hb
  rw [← hb]
  unfold b driftGaussianTerms R ν u prediction a
  rw [D.cov_eq_noise]
  rfl

theorem smootha (D : Data d X Y) (v : Y → Amb d) : ContDiffAt ℝ 2 (D.a v) 0 := by
  rw [show D.a v = fun t => ∫ z, (D.R t v z).1 ∂D.ν t from funext (D.a_eq v)]
  exact moment_smooth (D.R_path v).1 D.cov D.smoothCov D.cov_pos

theorem smoothb (D : Data d X Y) (v : Y → Amb d) : ContDiffAt ℝ 2 (D.b v) 0 := by
  rw [show D.b v = fun t => (∫ z, (D.R t v z).2 ∂D.ν t) -
    ((∫ z, (D.R t v z).1 ^ 2 ∂D.ν t) - (D.a v t) ^ 2) / 2 from funext (D.b_eq v)]
  exact (moment_smooth (D.R_path v).2 D.cov D.smoothCov D.cov_pos).sub
    (((moment_smooth ((D.R_path v).1.pow 2) D.cov D.smoothCov D.cov_pos).sub
      ((D.smootha v).pow 2)).div_const 2)

theorem smoothSchur (D : Data d X Y) (v : Y → Amb d) :
    ContDiffAt ℝ 2 (fun t => driftFiniteQuadratic (D.S t) v) 0 := by
  unfold driftFiniteQuadratic
  exact (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ =>
    (D.smoothS x y).mul contDiffAt_const).div_const 2

omit [DecidableEq Y] in
theorem smoothArea (v : Y → Amb d) : ContDiffAt ℝ 2 (fun t => driftFiniteAreaAction t v) 0 := by
  unfold driftFiniteAreaAction
  fun_prop

theorem smoothEffective (D : Data d X Y) (v : Y → Amb d) :
    ContDiffAt ℝ 2 (fun t => driftFiniteEffectiveAction D.Q (D.T t) t v) 0 := by
  unfold driftFiniteEffectiveAction
  simp only [Matrix.mul_assoc]
  change ContDiffAt ℝ 2 (fun t => driftFiniteQuadratic (D.S t) v +
    t * D.a v t + t ^ 2 * D.b v t) 0
  exact ((D.smoothSchur v).add (contDiffAt_id.mul (D.smootha v))).add
    ((contDiffAt_id.pow 2).mul (D.smoothb v))

theorem e_eq (D : Data d X Y) (v : Y → Amb d) (t : ℝ) :
    D.e v t = D.f t + driftFiniteEffectiveAction D.Q (D.T t) t v +
      driftFiniteAreaAction t v := by
  unfold e driftFiniteEffectiveAction S P a b
  dsimp only
  rw [Matrix.mul_assoc]
  change D.f t + driftFiniteQuadratic (1 - D.Q * (D.C t * D.Qᵀ)) v +
    driftFiniteAreaAction t v + t * D.a v t + t ^ 2 * D.b v t =
    D.f t + (driftFiniteQuadratic (1 - D.Q * (D.C t * D.Qᵀ)) v +
      t * D.a v t + t ^ 2 * D.b v t) + driftFiniteAreaAction t v
  ring

end Data

end

end SigmaModel.DriftFiniteConditionalAux


