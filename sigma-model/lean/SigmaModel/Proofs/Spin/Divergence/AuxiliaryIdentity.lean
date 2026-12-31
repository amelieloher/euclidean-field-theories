module

public import SigmaModel.Proofs.Spin.Divergence.TransferIdentity
public import SigmaModel.Proofs.Spin.Divergence.PotentialSetup

/-!
# Fixed-output residual for the auxiliary law

L3358–L3364. The chart inverse and the returned sphere field have the
same divergence up to the explicitly controlled terms.
-/

public section

open scoped RealInnerProductSpace Matrix
open MeasureTheory

namespace SigmaModel.SpinDivergence

open Bg ChartTransfer SpinOutput LiftPushforward LiftFlatScore

noncomputable section

variable {L r n : ℕ} [NeZero L] {G : Type} [Fintype G]

/-- Fixed-output chart data and the regularity estimates used by the inverse. -/
structure AuxiliaryTransfer (D : SpinAuxiliary L r n) (g : StepGrid)
    (V : Config ((spinAux L r).Grp 1) n) where
  chart : ChartTransfer ((spinAux L r).Grp 0) G n
  pole_eq : chart.pole = SpinAuxiliary.pole V
  noise_eq : chart.noise = spinNoise D.b
  sigma_eq : chart.σ = D.σ
  exact_step : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀
  potential_smooth : ContDiff ℝ 2 (D.potential g V)
  potential_bound : ℝ
  potential_bounded : ∀ z, |D.potential g V z| ≤ potential_bound
  s : (spinAux L r).Grp 0 × Fin n → ℝ
  H : Matrix ((spinAux L r).Grp 0 × Fin n) ((spinAux L r).Grp 0 × Fin n) ℝ
  score_bound : ∀ z i, |coordDeriv i (D.potential g V) z| ≤ s i
  hess_bound : ∀ z i j, |coordDeriv j (coordDeriv i (D.potential g V)) z| ≤ H i j

namespace AuxiliaryTransfer

variable {D : SpinAuxiliary L r n} {g : StepGrid}
variable {V : Config ((spinAux L r).Grp 1) n}
variable (B : AuxiliaryTransfer (G := G) D g V)

@[expose] def source (F : Config ((spinAux L r).Grp 0) n → ℝ)
    (z : (spinAux L r).Grp 0 × Fin n → ℝ) : ℝ :=
  F (spinChartReadAmbient B.chart.pole B.chart.noise B.chart.σ z)

@[expose] def inverse (F : Config ((spinAux L r).Grp 0) n → ℝ) (J : ℕ)
    (z : (spinAux L r).Grp 0 × Fin n → ℝ) : (spinAux L r).Grp 0 × Fin n → ℝ :=
  fun i => spinInverse (spinCovCoords n D.ops.cov) (D.mean V)
    (D.potential g V) (B.source F) J z i

@[expose] def residual (F : Config ((spinAux L r).Grp 0) n → ℝ) (J : ℕ) :
    ((spinAux L r).Grp 0 × Fin n → ℝ) → ℝ :=
  (spinInverseStep (spinCovCoords n D.ops.cov) (D.mean V) (D.potential g V))^[J+1]
    (B.source F)

include B in
omit [Fintype G] in
theorem cov_posDef : (spinCovCoords n D.ops.cov).PosDef :=
  covariance_coords_posDef (covariance_posDef B.exact_step) n

omit [Fintype G] in
theorem source_normal (F : Config ((spinAux L r).Grp 0) n → ℝ)
    (x : (spinAux L r).Grp 0) (z : (spinAux L r).Grp 0 × Fin n → ℝ) (t : ℝ) :
    B.source F (z + t • siteEmbed x (B.chart.pole : Amb n)) = B.source F z := by
  unfold source
  rw [read_normal_translate]

omit [Fintype G] in
theorem inverse_normal (F : Config ((spinAux L r).Grp 0) n → ℝ) (J : ℕ)
    (x : (spinAux L r).Grp 0) (z : (spinAux L r).Grp 0 × Fin n → ℝ) (t : ℝ) :
    B.inverse F J (z + t • siteEmbed x (B.chart.pole : Amb n)) = B.inverse F J z := by
  funext i
  rw [B.pole_eq]
  exact spin_inverse_translate_invariant _ _ _ _
    (B.potential_smooth.differentiable (by decide)) _ (chart_potential_normal_translate D g V x)
    (fun z t => by simpa only [B.pole_eq] using B.source_normal F x z t) J z t i

omit [Fintype G] in
theorem score_tangent (z : (spinAux L r).Grp 0 × Fin n → ℝ)
    (hz : ∀ x, inner ℝ (B.chart.pole : Amb n) (siteVector x z) = 0) (x : (spinAux L r).Grp 0) :
    inner ℝ (B.chart.pole : Amb n) (siteVector x (fun i =>
      gaussianScore (D.mean V) (spinCovCoords n D.ops.cov) z i + coordDeriv i (D.potential g V) z))
      = 0 := by
  rw [B.pole_eq]
  change inner ℝ (SpinAuxiliary.pole V : Amb n) (siteVector x
    (gaussianScore (D.mean V) (spinCovCoords n D.ops.cov) z +
      fun i => coordDeriv i (D.potential g V) z)) = 0
  rw [map_add, inner_add_right, gaussian_score_tangent D B.exact_step V z
    (fun x => by simpa only [B.pole_eq] using hz x),
    normal_invariant_score _ _ (B.potential_smooth.differentiable (by decide))
      (chart_potential_normal_translate D g V) z x, add_zero]

omit [Fintype G] in
theorem source_inverse_smooth (F : Config ((spinAux L r).Grp 0) n → ℝ)
    (hF : ContDiff ℝ 1 (B.source F)) (Mf : ℝ) (a : (spinAux L r).Grp 0 × Fin n → ℝ)
    (hMf : ∀ z, |B.source F z| ≤ Mf)
    (ha : ∀ z i, |coordDeriv i (B.source F) z| ≤ a i) (J : ℕ) :
    ContDiff ℝ 1 (B.inverse F J) :=
  spin_inverse_cOne _ _ _ _ B.cov_posDef B.potential_smooth hF Mf B.potential_bound
    B.s a B.H hMf B.potential_bounded B.score_bound B.hess_bound ha J

@[expose] def action (z : (spinAux L r).Grp 0 × Fin n → ℝ) : ℝ :=
  let q := spinChartReadAmbient B.chart.pole B.chart.noise B.chart.σ z
  D.action q - Real.log ((spinAux L r).locTransition (fun _ => g) (fun _ => D.b) 0 q V)

omit [Fintype G] in
private theorem action_quad_eq (z : (spinAux L r).Grp 0 × Fin n → ℝ) :
    D.potential g V z = B.action z + B.chart.chartArea z -
      spinChartQuadratic (spinCovCoords n (D.ops.gram ((spinAux L r).per 0).step D.c₀))
        (fun i => ∑ y, D.ops.avg y i.1 * D.coords V y i.2)
        (fun k => (spinChartClip D.σ (spinChartProject (SpinAuxiliary.pole V) z k.1) :
          Amb n) k.2) := by
  simp only [action, SpinAuxiliary.potential, spinChartPotentialAmbient, ChartTransfer.chartArea,
    B.pole_eq, B.noise_eq, B.sigma_eq, sub_eq_add_neg]
  rw [B.pole_eq]

omit [Fintype G] in
theorem score_eq (hA : ContDiff ℝ 1 B.action) (q : Config G n)
    (hχ : B.chart.cutoff (B.chart.coords (ambientConfig q)) ≠ 0)
    (i : (spinAux L r).Grp 0 × Fin n) :
    let z := B.chart.coords (ambientConfig q)
    coordDeriv i (fun w => B.action w + B.chart.chartArea w) z =
      gaussianScore (D.mean V) (spinCovCoords n D.ops.cov) z i +
        coordDeriv i (D.potential g V) z := by
  intro z
  let A := fun w => B.action w + B.chart.chartArea w
  let Q := fun w => A w - D.potential g V w
  have hA' : Differentiable ℝ A :=
    (hA.add B.chart.chart_area_smooth).differentiable one_ne_zero
  have hQ : Differentiable ℝ Q := hA'.sub (B.potential_smooth.differentiable (by decide))
  have hQeq (w : (spinAux L r).Grp 0 × Fin n → ℝ) : Q w = spinChartQuadratic
      (spinCovCoords n (D.ops.gram ((spinAux L r).per 0).step D.c₀))
      (fun i => ∑ y, D.ops.avg y i.1 * D.coords V y i.2)
      (fun k => (spinChartClip D.σ (spinChartProject (SpinAuxiliary.pole V) w k.1) :
        Amb n) k.2) := by
    dsimp only [Q, A]
    rw [B.action_quad_eq]
    ring
  apply auxiliary_score_eq D g V B.exact_step (by linarith [B.chart.sigma_ge, B.sigma_eq])
    A Q hA' hQ (fun w => by dsimp [Q]; ring) hQeq
  · intro x
    rw [← B.pole_eq]
    exact B.chart.coords_tangent q x
  · intro x
    have hx := B.chart.cutoff_support hχ x
    have hs : 2 ≤ D.σ := B.sigma_eq ▸ B.chart.sigma_ge
    rw [B.sigma_eq] at hx
    refine hx.trans_le ?_
    rw [show (20 : ℕ) = 16 + 4 by decide, pow_add, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (by norm_num : (2 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hs _)

/-- The exact active-field identity before taking norms of its three errors. -/
theorem active_identity (A : (G → Amb n) → ℝ) (hA : ContDiff ℝ 1 B.action)
    (F : Config ((spinAux L r).Grp 0) n → ℝ) (hF : ContDiff ℝ 1 (B.source F))
    (Mf : ℝ) (a : (spinAux L r).Grp 0 × Fin n → ℝ)
    (hMf : ∀ z, |B.source F z| ≤ Mf)
    (ha : ∀ z i, |coordDeriv i (B.source F) z| ≤ a i) (J : ℕ)
    (q : Config G n) (hχ : B.chart.cutoff (B.chart.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (B.chart.pole : Amb n) (q (B.chart.label x) : Amb n)) :
    let z := B.chart.coords (ambientConfig q)
    let μ := spinChartLaw (spinCovCoords n D.ops.cov) (D.mean V) (D.potential g V)
    let u := B.inverse F J
    let ε := B.residual F J
    let v := B.chart.cutoff z • projectedCoords B.chart.pole (u z)
    B.chart.returnedDivergence A u q =
      B.chart.cutoff z * ((B.source F z - ∫ y, B.source F y ∂μ) -
        (ε z - ∫ y, ε y ∂μ)) -
        fderiv ℝ B.chart.cutoff z (projectedCoords B.chart.pole (u z)) +
        (fderiv ℝ A (ambientConfig q) (B.chart.field u (ambientConfig q)) -
          fderiv ℝ B.action z v) := by
  intro z μ u ε v
  let s := fun w i => gaussianScore (D.mean V) (spinCovCoords n D.ops.cov) w i +
    coordDeriv i (D.potential g V) w
  have hu := B.source_inverse_smooth F hF Mf a hMf ha J
  have heq : (fun a b : (spinAux L r).Grp 0 => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ((spinAux L r).Grp 0)) := Subsingleton.elim _ _
  have h := B.chart.returned_active A B.action hA u hu (B.inverse_normal F J) q hχ hpos s
    (fun i => by rw [heq]; exact B.score_eq hA q hχ i)
    (B.score_tangent z (B.chart.coords_tangent q))
  rw [heq] at h
  have hd := inverse_pointwise (spinCovCoords n D.ops.cov) (D.mean V) (D.potential g V)
    (B.source F) B.cov_posDef B.potential_smooth hF Mf B.potential_bound B.s a B.H
    hMf B.potential_bounded B.score_bound B.hess_bound ha J z
  change coordDiv s u z = (B.source F z - ∫ y, B.source F y ∂μ) -
    (ε z - ∫ y, ε y ∂μ) at hd
  change B.chart.returnedDivergence A u q = _ at h
  rw [h]
  rw [show coordDiv s u (B.chart.coords (ambientConfig q)) = coordDiv s u z from rfl, hd]

end AuxiliaryTransfer

end

end SigmaModel.SpinDivergence
