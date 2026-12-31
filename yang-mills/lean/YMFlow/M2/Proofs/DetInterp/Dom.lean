module

public import YMFlow.M2.Proofs.DetInterp.Psd

/-!
# x.detinterp, helper: the domain of the path (11:350-356), for abstract `𝒜`, `ℬ`, `𝒬`, `𝒢`

For `𝒜`, `ℬ` covariant with covariant inverses, `𝒬` self-adjoint covariant with `𝒬̂ ≥ 0` and `𝒢` covariant:
with `𝒜_ϑ = Re((1-ϑ) + ϑ(𝒜𝒜*)⁻¹)^{-1/2}`, `ℬ_ϑ` likewise, `𝒦_ϑ = 𝒜_ϑ*𝒬𝒜_ϑ` and `∇_ϑ = 𝒜_ϑ⁻¹𝒢ℬ_ϑ`, all the
clauses of `PathDomain`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

/-- `z^{-1/2}`. -/
abbrev rsq : ℂ → ℂ := fun z => z ^ (-(1 / 2 : ℂ))

section Gen

variable {ιP ιT ιF ιG : Type} [Fintype ιP] [DecidableEq ιP] [Fintype ιT] [DecidableEq ιT]
  [Fintype ιF] [DecidableEq ιF] [Fintype ιG] [DecidableEq ιG]
  {adP : Matrix ιP ιP ℝ} {adT : Matrix ιT ιT ℝ} {adF : Matrix ιF ιF ℝ} {adG : Matrix ιG ιG ℝ}

/-- The path `𝒜_ϑ = Re((1-ϑ) + ϑ(𝒜𝒜*)⁻¹)^{-1/2}`. -/
abbrev pathA {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] (A : TKernel ι ι') (θ : ℝ) :
    TKernel ι ι :=
  ((pathK (A.mul A.adj).inv θ).holoC rsq).re

theorem posCov_W (hP : adP.transpose = -adP) (hT : adT.transpose = -adT) {A : TKernel ιP ιT}
    (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) : M2.IsPosCov adP (A.mul A.adj).inv :=
  posCov_inv (posCov_AA hP hT hA hAi)

theorem posCov_pathA [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : M2.IsPosCov adP (pathK (A.mul A.adj).inv θ) ∧ M2.IsPosCov adP (pathA A θ) := by
  obtain ⟨δ, hδ, hpos⟩ := pathK_pd (posCov_W hP hT hA hAi)
  have h1 := hpos θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨h1, ?_⟩
  obtain ⟨Oz, hOc, hOa, hOp⟩ := h1
  exact posCov_holo hOc hOp hOa diff_rsqrt conj_rsqrt pos_rsqrt

/-- **The domain of the path**, for abstract `𝒜`, `ℬ`, `𝒬`, `𝒢`. -/
theorem pathDomain_gen [Nonempty ιP] [Nonempty ιF] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    (hF : adF.transpose = -adF) (hG : adG.transpose = -adG)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A)
    {B : TKernel ιF ιG} (hB : M2.IsCov adF adG B) (hBi : M2.HasCovInv adF adG B)
    {Q : TKernel ιP ιP} (hQ : M2.IsCov adP adP Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adP adP Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    {Gr : TKernel ιP ιF} (hGr : M2.IsCov adP adF Gr) {η : ℝ} (hη : 0 < η) :
    M2.IsCovDiffFamily adP adP (pathA A) (M2.tkDeriv (pathA A)) (Icc 0 1) ∧
    M2.IsCovDiffFamily adF adF (pathA B) (M2.tkDeriv (pathA B)) (Icc 0 1) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, (∀ n y y' i j, DifferentiableAt ℝ (fun s => pathA A s n y y' i j) θ) ∧
      ∀ n y y' i j, DifferentiableAt ℝ (fun s => pathA B s n y y' i j) θ) ∧
    ∀ θ ∈ Icc (0 : ℝ) 1,
      M2.IsPosCov adP (pathK (A.mul A.adj).inv θ) ∧ M2.IsPosCov adF (pathK (B.mul B.adj).inv θ) ∧
      M2.IsPosCov adP (pathA A θ) ∧ M2.IsPosCov adF (pathA B θ) ∧
      M2.IsPosCov adP ((pathA A θ).adj.mul (Q.mul (pathA A θ)) +
        ((pathA A θ).inv.mul (Gr.mul (pathA B θ))).mul ((pathA A θ).inv.mul (Gr.mul (pathA B θ))).adj +
        (η ^ 2) • TKernel.one) ∧
      M2.IsPosCov adF (((pathA A θ).inv.mul (Gr.mul (pathA B θ))).adj.mul
        ((pathA A θ).inv.mul (Gr.mul (pathA B θ))) + (η ^ 2) • TKernel.one) := by
  have fA := path_family (posCov_W hP hT hA hAi) diff_rsqrt
  have fB := path_family (posCov_W hF hG hB hBi) diff_rsqrt
  refine ⟨fA.1, fB.1, fun θ hθ => ⟨fA.2 θ hθ, fB.2 θ hθ⟩, fun θ hθ => ?_⟩
  obtain ⟨hpA, hAθ⟩ := posCov_pathA hP hT hA hAi hθ
  obtain ⟨hpB, hBθ⟩ := posCov_pathA hF hG hB hBi hθ
  have hAinv := (inv_props ⟨_, hAθ.choose_spec.1⟩ (posCov_pd hAθ)).1
  have hD : M2.IsCov adP adF ((pathA A θ).inv.mul (Gr.mul (pathA B θ))) := by
    obtain ⟨_, h1⟩ := hAinv
    obtain ⟨_, h2⟩ := hGr
    exact ⟨_, cov_mul_real h1 (cov_mul_real h2 hBθ.choose_spec.1)⟩
  exact ⟨hpA, hpB, hAθ, hBθ, posCov_box hP hF ⟨_, hAθ.choose_spec.1⟩ hQ hQa hQp hD hη.ne',
    posCov_lap hP hF hD hη.ne'⟩

end Gen

end YMFlow.M2.Proofs.DetInterp
