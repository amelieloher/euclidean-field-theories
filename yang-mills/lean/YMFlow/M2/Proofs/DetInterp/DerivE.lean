module

public import YMFlow.M2.Proofs.DetInterp.Deriv

/-!
# x.detinterp, helper: (e.variation) along the path (11:356-366)

The families `𝒦_ϑ`, `∇_ϑ`, `□_ϑ + η²`, `∇_ϑ*∇_ϑ + η²` with `∂𝒦 = 𝒳*𝒦 + 𝒦𝒳`, `∂∇ = ∇𝒵 - 𝒳∇`, and the derivative
`∂_ϑ(2[t²]𝔈_ϑ - 2[t²]𝔧(𝒜_ϑ) + 2[t²]𝔧(ℬ_ϑ)) = -2η²[t²]Tr(𝒪𝒳 - 𝒪'𝒵)` (trace derivatives of l.covariant,
`dom8`, `dom9`, and the trace identity `variation_trace`).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Resolvent Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section Gen

variable {ιP ιT ιF ιG : Type} [Fintype ιP] [DecidableEq ιP] [Fintype ιT] [DecidableEq ιT]
  [Fintype ιF] [DecidableEq ιF] [Fintype ιG] [DecidableEq ιG]
  {adP : Matrix ιP ιP ℝ} {adT : Matrix ιT ιT ℝ} {adF : Matrix ιF ιF ℝ} {adG : Matrix ιG ιG ℝ}

theorem isCov_deriv [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : M2.IsCov adP adP (M2.tkDeriv (pathA A) θ) := by
  obtain ⟨_, _, hc, -, -⟩ := famA hP hT hA hAi
  exact ⟨_, (hc θ hθ).2⟩

/-- The family `𝒦_ϑ`, `∂𝒦 = 𝒳*𝒦 + 𝒦𝒳`. -/
theorem famK [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A)
    {Q : TKernel ιP ιP} (hQ : M2.IsCov adP adP Q) :
    M2.IsCovDiffFamilyLoc adP adP (Kth Q A)
      (fun θ => (Xg A θ).adj.mul (Kth Q A θ) + (Kth Q A θ).mul (Xg A θ)) (Icc 0 1) := by
  have fA := famA hP hT hA hAi
  obtain ⟨Qz, hQz⟩ := hQ
  have h := family_mul (convex_Icc 0 1) (family_adj hP hP fA)
    (family_mul (convex_Icc 0 1) (family_const (S := Icc 0 1) hQz) fA)
  refine family_congr h (fun _ _ => rfl) (fun θ hθ => ?_)
  obtain ⟨hAc, hAa, hIc, hIa, h1, h2⟩ := pathA_props hP hT hA hAi hθ
  obtain ⟨e1, e2⟩ := alg_K hAc hIc (isCov_deriv hP hT hA hAi hθ) ⟨Qz, hQz⟩ hAa hIa h1 h2
  dsimp only [Xg, Kth]
  rw [e1, e2, tkernel_zero_mul, zero_add]

/-- The family `∇_ϑ`, `∂∇ = ∇𝒵 - 𝒳∇`. -/
theorem famD [Nonempty ιP] [Nonempty ιF] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    (hF : adF.transpose = -adF) (hG : adG.transpose = -adG)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A)
    {B : TKernel ιF ιG} (hB : M2.IsCov adF adG B) (hBi : M2.HasCovInv adF adG B)
    {Gr : TKernel ιP ιF} (hGr : M2.IsCov adP adF Gr) :
    M2.IsCovDiffFamilyLoc adP adF (Dth Gr A B)
      (fun θ => (Dth Gr A B θ).mul (Xg B θ) - (Xg A θ).mul (Dth Gr A B θ)) (Icc 0 1) := by
  have fI := famAi hP hT hA hAi
  have fB := famA hF hG hB hBi
  obtain ⟨Gz, hGz⟩ := hGr
  have h := family_mul (convex_Icc 0 1) fI
    (family_mul (convex_Icc 0 1) (family_const (S := Icc 0 1) hGz) fB)
  refine family_congr h (fun _ _ => rfl) (fun θ hθ => ?_)
  obtain ⟨-, -, hIc, -, -, -⟩ := pathA_props hP hT hA hAi hθ
  obtain ⟨hBc, -, hBIc, -, hb1, -⟩ := pathA_props hF hG hB hBi hθ
  rw [deriv_inv hP hT hA hAi hθ]
  exact alg_D hIc (isCov_deriv hP hT hA hAi hθ) ⟨Gz, hGz⟩ hBc hBIc (isCov_deriv hF hG hB hBi hθ) hb1

/-- **(e.variation) along the path**: the derivative of `2[t²]𝔈_ϑ - 2[t²]𝔧(𝒜_ϑ) + 2[t²]𝔧(ℬ_ϑ)`. -/
theorem deriv_energy [Nonempty ιP] [Nonempty ιF] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    (hF : adF.transpose = -adF) (hG : adG.transpose = -adG)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A)
    {B : TKernel ιF ιG} (hB : M2.IsCov adF adG B) (hBi : M2.HasCovInv adF adG B)
    {Q : TKernel ιP ιP} (hQ : M2.IsCov adP adP Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adP adP Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    {Gr : TKernel ιP ιF} (hGr : M2.IsCov adP adF Gr) (hQG : Q.mul Gr = 0) {η : ℝ} (hη : 0 < η)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => 2 * regEnergy (Kth Q A s) (Dth Gr A B s) η 2 - 2 * jfrak (pathA A s) 2 +
        2 * jfrak (pathA B s) 2)
      (-(2 * η ^ 2) * (((Kth Q A θ + (Dth Gr A B θ).mul (Dth Gr A B θ).adj + (η ^ 2) • TKernel.one).inv.mul
          (Xg A θ)).Tr 2 -
        (((Dth Gr A B θ).adj.mul (Dth Gr A B θ) + (η ^ 2) • TKernel.one).inv.mul (Xg B θ)).Tr 2))
      (Icc 0 1) θ := by
  have hS : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  have fK := famK hP hT hA hAi hQ
  have fD := famD hP hT hF hG hA hAi hB hBi hGr
  have fbox := family_add (family_add fK (family_mul hS fD (family_adj hP hF fD)))
    (family_const (S := Icc 0 1) (cov_smul (η ^ 2) (cov_one adP (ι := ιP))))
  have flap := family_add (family_mul hS (family_adj hP hF fD) fD)
    (family_const (S := Icc 0 1) (cov_smul (η ^ 2) (cov_one adF (ι := ιF))))
  have hdom := pathDomain_gen hP hT hF hG hA hAi hB hBi hQ hQa hQp hGr hη
  have d1 := dom8 ιP adP hP _ _ _ hS fbox (fun s hs => ⟨((hdom.2.2.2 s hs).2.2.2.2.1).choose_spec.2.1,
    posCov_pd (hdom.2.2.2 s hs).2.2.2.2.1⟩) θ hθ 2
  have d2 := dom8 ιF adF hF _ _ _ hS flap (fun s hs => ⟨((hdom.2.2.2 s hs).2.2.2.2.2).choose_spec.2.1,
    posCov_pd (hdom.2.2.2 s hs).2.2.2.2.2⟩) θ hθ 2
  have d3 := dom9 ιP ιP adP adP hP hP _ _ (fun s => (pathA A s).inv) _ hS (famA hP hT hA hAi)
    (fun s hs => ⟨(pathA_props hP hT hA hAi hs).2.2.1, (pathA_props hP hT hA hAi hs).2.2.2.2.1,
      (pathA_props hP hT hA hAi hs).2.2.2.2.2⟩) θ hθ 2
  have d4 := dom9 ιF ιF adF adF hF hF _ _ (fun s => (pathA B s).inv) _ hS (famA hF hG hB hBi)
    (fun s hs => ⟨(pathA_props hF hG hB hBi hs).2.2.1, (pathA_props hF hG hB hBi hs).2.2.2.2.1,
      (pathA_props hF hG hB hBi hs).2.2.2.2.2⟩) θ hθ 2
  have d := ((((d1.const_mul (1 / 2)).sub d2).const_mul 2).sub (d3.const_mul 2)).add (d4.const_mul 2)
  refine d.congr_deriv ?_
  -- the trace identity
  obtain ⟨hAc, -, hIc, -, h1, -⟩ := pathA_props hP hT hA hAi hθ
  obtain ⟨hBc, -, hBIc, -, -, -⟩ := pathA_props hF hG hB hBi hθ
  have hbox := (hdom.2.2.2 θ hθ).2.2.2.2.1
  have hlap := (hdom.2.2.2 θ hθ).2.2.2.2.2
  obtain ⟨hOc, hO1, hO2⟩ := inv_props ⟨_, hbox.choose_spec.1⟩ (posCov_pd hbox)
  obtain ⟨hOc', hO1', hO2'⟩ := inv_props ⟨_, hlap.choose_spec.1⟩ (posCov_pd hlap)
  have hD : M2.IsCov adP adF (Dth Gr A B θ) := isCov_mul hIc (isCov_mul hGr hBc)
  have hv := variation_trace hP hF hOc hOc' (isCov_mul (isCov_adj hP hP hAc) (isCov_mul hQ hAc)) hD
    (isCov_mul hIc (isCov_deriv hP hT hA hAi hθ)) (isCov_mul hBIc (isCov_deriv hF hG hB hBi hθ))
    (alg_KD hAc hIc hQ hGr hBc h1 hQG) (posCov_inv hbox).choose_spec.2.1 (posCov_inv hlap).choose_spec.2.1
    hO2 hO1 hO2' hO1' 2
  simp only [add_zero]
  rw [hv]
  ring

end Gen

end YMFlow.M2.Proofs.DetInterp
