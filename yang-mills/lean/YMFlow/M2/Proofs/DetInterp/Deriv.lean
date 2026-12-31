module

public import YMFlow.M2.Proofs.DetInterp.Fam2
public import YMFlow.Lib.Resolvent.XM1

/-!
# x.detinterp, helper: the derivative of the energy along the path (11:356-366)

For abstract `𝒜`, `ℬ`, `𝒬`, `𝒢` (as in `Dom`): the families `𝒜_ϑ`, `𝒜_ϑ⁻¹`, `𝒦_ϑ = 𝒜_ϑ*𝒬𝒜_ϑ`,
`∇_ϑ = 𝒜_ϑ⁻¹𝒢ℬ_ϑ`, with `∂𝒦 = 𝒳*𝒦 + 𝒦𝒳` and `∂∇ = ∇𝒵 - 𝒳∇`; then
`∂_ϑ(2[t²]𝔈_ϑ - 2[t²]𝔧(𝒜_ϑ) + 2[t²]𝔧(ℬ_ϑ)) = -2η²[t²]Tr(𝒪𝒳 - 𝒪'𝒵)` on `[0,1]`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Resolvent Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

/-- `Re((1-ϑ) + ϑ(𝒜𝒜*)⁻¹)^{1/2}`, the inverse of `𝒜_ϑ`. -/
abbrev pathAi {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] (A : TKernel ι ι') (θ : ℝ) :
    TKernel ι ι :=
  ((pathK (A.mul A.adj).inv θ).holoC fun z => z ^ (((1 / 2 : ℝ)) : ℂ)).re

/-- `𝒦_ϑ = 𝒜_ϑ*𝒬𝒜_ϑ`. -/
abbrev Kth {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] (Q : TKernel ι ι) (A : TKernel ι ι')
    (θ : ℝ) : TKernel ι ι :=
  (pathA A θ).adj.mul (Q.mul (pathA A θ))

/-- `∇_ϑ = 𝒜_ϑ⁻¹𝒢ℬ_ϑ`. -/
abbrev Dth {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype κ] [DecidableEq κ]
    [Fintype κ'] (Gr : TKernel ι κ) (A : TKernel ι ι') (B : TKernel κ κ') (θ : ℝ) : TKernel ι κ :=
  (pathA A θ).inv.mul (Gr.mul (pathA B θ))

/-- `𝒳 = 𝒜_ϑ⁻¹∂𝒜_ϑ`. -/
abbrev Xg {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] (A : TKernel ι ι') (θ : ℝ) :
    TKernel ι ι :=
  (pathA A θ).inv.mul (M2.tkDeriv (pathA A) θ)

section Gen

variable {ιP ιT : Type} [Fintype ιP] [DecidableEq ιP] [Fintype ιT] [DecidableEq ιT]
  {adP : Matrix ιP ιP ℝ} {adT : Matrix ιT ιT ℝ}

/-- The family `𝒜_ϑ`. -/
theorem famA [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) :
    M2.IsCovDiffFamilyLoc adP adP (pathA A) (M2.tkDeriv (pathA A)) (Icc 0 1) :=
  loc_of_family (path_family (posCov_W hP hT hA hAi) diff_rsqrt).1

/-- The family `𝒜_ϑ⁻¹`. -/
theorem famAi [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) :
    M2.IsCovDiffFamilyLoc adP adP (fun θ => (pathA A θ).inv) (M2.tkDeriv (pathAi A)) (Icc 0 1) := by
  have h := loc_of_family (path_family (posCov_W hP hT hA hAi) (diff_cpow (1 / 2))).1
  refine family_congr h (fun θ hθ => ?_) (fun _ _ => rfl)
  have hpos := (posCov_pathA hP hT hA hAi hθ).1
  show _ = (((pathK (A.mul A.adj).inv θ).holoC rsq).re).inv
  rw [rsq_eq]
  exact (inv_rsq hpos).symm

/-- The properties of `𝒜_ϑ` and `𝒜_ϑ⁻¹` at one `ϑ ∈ [0,1]`. -/
theorem pathA_props [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    M2.IsCov adP adP (pathA A θ) ∧ (pathA A θ).adj = pathA A θ ∧ M2.IsCov adP adP (pathA A θ).inv ∧
      (pathA A θ).inv.adj = (pathA A θ).inv ∧ (pathA A θ).mul (pathA A θ).inv = TKernel.one ∧
      (pathA A θ).inv.mul (pathA A θ) = TKernel.one := by
  have hp := (posCov_pathA hP hT hA hAi hθ).2
  have hq := posCov_inv hp
  obtain ⟨hIc, h1, h2⟩ := inv_props ⟨_, hp.choose_spec.1⟩ (posCov_pd hp)
  exact ⟨⟨_, hp.choose_spec.1⟩, hp.choose_spec.2.1, hIc, hq.choose_spec.2.1, h1, h2⟩

/-- **`∂(𝒜⁻¹) = -𝒜⁻¹(∂𝒜)𝒜⁻¹`.** -/
theorem deriv_inv [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    M2.tkDeriv (pathAi A) θ =
      -(((pathA A θ).inv.mul (M2.tkDeriv (pathA A) θ)).mul (pathA A θ).inv) := by
  have fA := famA hP hT hA hAi
  have fI := famAi hP hT hA hAi
  have fP := family_mul (convex_Icc 0 1) fI fA
  obtain ⟨-, -, -, -, -, h2⟩ := pathA_props hP hT hA hAi hθ
  obtain ⟨Iz, Iz', hIc, -, -⟩ := fI
  obtain ⟨Az, Az', hAc, -, -⟩ := fA
  obtain ⟨-, -, -, -, hd⟩ := fP
  have hz : (M2.tkDeriv (pathAi A) θ).mul (pathA A θ) +
      (pathA A θ).inv.mul (M2.tkDeriv (pathA A) θ) = 0 := by
    funext n y y'
    ext i j
    have e1 := hd θ hθ n y y' i j
    have e2 : HasDerivWithinAt (fun s => ((pathA A s).inv.mul (pathA A s)) n y y' i j) 0 (Icc 0 1) θ :=
      (hasDerivWithinAt_const θ (Icc (0 : ℝ) 1) ((TKernel.one : TKernel ιP ιP) n y y' i j)).congr
        (fun s hs => by rw [(pathA_props hP hT hA hAi hs).2.2.2.2.2])
        (by rw [(pathA_props hP hT hA hAi hθ).2.2.2.2.2])
    exact (uniqueDiffOn_Icc zero_lt_one θ hθ).eq_deriv _ e1 e2
  have kA := kbt_of_cov (hAc θ hθ).1
  have kA' := kbt_of_cov (hAc θ hθ).2
  have kI := kbt_of_cov (hIc θ hθ).1
  have kI' := kbt_of_cov (hIc θ hθ).2
  have h1 := (pathA_props hP hT hA hAi hθ).2.2.2.2.1
  have e : (M2.tkDeriv (pathAi A) θ).mul (pathA A θ) =
      -((pathA A θ).inv.mul (M2.tkDeriv (pathA A) θ)) := eq_neg_of_add_eq_zero_left hz
  calc M2.tkDeriv (pathAi A) θ = (M2.tkDeriv (pathAi A) θ).mul ((pathA A θ).mul (pathA A θ).inv) := by
        rw [h1, rmul_one kI']
    _ = ((M2.tkDeriv (pathAi A) θ).mul (pathA A θ)).mul (pathA A θ).inv := (rmul_assoc kI' kA kI).symm
    _ = _ := by
        have kP := isCov_kbt (isCov_mul ⟨_, (hIc θ hθ).1⟩ ⟨_, (hAc θ hθ).2⟩)
        rw [e, ← neg_one_smul ℝ ((pathA A θ).inv.mul (M2.tkDeriv (pathA A) θ)), rsmul_mul (-1) kP kI,
          neg_one_smul]

end Gen

section Alg

variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ']
  {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ} {adF' : Matrix κ' κ' ℝ}

omit [DecidableEq κ] in
/-- `𝒳*𝒦 = (∂𝒜)*𝒬𝒜` and `𝒦𝒳 = 𝒜*𝒬∂𝒜`. -/
theorem alg_K {A Ai A' Q : TKernel ι ι} (hA : M2.IsCov adE adE A) (hAi : M2.IsCov adE adE Ai)
    (hA' : M2.IsCov adE adE A') (hQ : M2.IsCov adE adE Q) (hAa : A.adj = A) (hAia : Ai.adj = Ai)
    (h1 : A.mul Ai = TKernel.one) (h2 : Ai.mul A = TKernel.one) :
    (Ai.mul A').adj.mul (A.adj.mul (Q.mul A)) = A'.adj.mul (Q.mul A) ∧
      (A.adj.mul (Q.mul A)).mul (Ai.mul A') = A.adj.mul (Q.mul A') := by
  have kA := isCov_kbt hA
  have kAi := isCov_kbt hAi
  have kA' := isCov_kbt hA'
  have kQ := isCov_kbt hQ
  have kQA := isCov_kbt (isCov_mul hQ hA)
  have kAQA := isCov_kbt (isCov_mul hA (isCov_mul hQ hA))
  have kAiA' := isCov_kbt (isCov_mul hAi hA')
  have kA'a : KBt A'.adj.toC := by rw [toC_adj]; exact kbt_adjC kA'
  constructor
  · rw [YMFlow.Lib.SUChart.adj_mul, hAia, hAa, rmul_assoc kA'a kAi kAQA, ← rmul_assoc kAi kA kQA, h2,
      rone_mul kQA]
  · rw [hAa, rmul_assoc kA kQA kAiA', rmul_assoc kQ kA kAiA', ← rmul_assoc kA kAi kA', h1, rone_mul kA']

omit [DecidableEq ι] in
/-- `∂∇ = ∇𝒵 - 𝒳∇` for `∇ = 𝒜⁻¹𝒢ℬ`, `∂(𝒜⁻¹) = -𝒜⁻¹(∂𝒜)𝒜⁻¹`. -/
theorem alg_D {Ai A' : TKernel ι ι} {Gr : TKernel ι κ} {B Bi B' : TKernel κ κ}
    (hAi : M2.IsCov adE adE Ai) (hA' : M2.IsCov adE adE A') (hGr : M2.IsCov adE adF Gr)
    (hB : M2.IsCov adF adF B) (hBi : M2.IsCov adF adF Bi) (hB' : M2.IsCov adF adF B')
    (hb : B.mul Bi = TKernel.one) :
    (-((Ai.mul A').mul Ai)).mul (Gr.mul B) + Ai.mul ((0 : TKernel ι κ).mul B + Gr.mul B') =
      (Ai.mul (Gr.mul B)).mul (Bi.mul B') - (Ai.mul A').mul (Ai.mul (Gr.mul B)) := by
  have kAi := isCov_kbt hAi
  have kGr := isCov_kbt hGr
  have kB := isCov_kbt hB
  have kBi := isCov_kbt hBi
  have kB' := isCov_kbt hB'
  have kGB := isCov_kbt (isCov_mul hGr hB)
  have kX := isCov_kbt (isCov_mul hAi hA')
  have kXA := isCov_kbt (isCov_mul (isCov_mul hAi hA') hAi)
  have kZ := isCov_kbt (isCov_mul hBi hB')
  rw [tkernel_zero_mul, zero_add, rmul_assoc kAi kGB kZ, rmul_assoc kGr kB kZ, ← rmul_assoc kB kBi kB', hb,
    rone_mul kB', ← rmul_assoc kX kAi kGB, ← neg_one_smul ℝ ((Ai.mul A').mul Ai), rsmul_mul (-1) kXA kGB,
    neg_one_smul]
  abel

omit [DecidableEq κ] in
/-- `𝒦∇ = 0` from `𝒬𝒢 = 0`. -/
theorem alg_KD {A Ai Q : TKernel ι ι} {Gr : TKernel ι κ} {B : TKernel κ κ'} (hA : M2.IsCov adE adE A)
    (hAi : M2.IsCov adE adE Ai) (hQ : M2.IsCov adE adE Q) (hGr : M2.IsCov adE adF Gr)
    (hB : M2.IsCov adF adF' B) (h1 : A.mul Ai = TKernel.one) (hQG : Q.mul Gr = 0) :
    (A.adj.mul (Q.mul A)).mul (Ai.mul (Gr.mul B)) = 0 := by
  have kA := isCov_kbt hA
  have kAi := isCov_kbt hAi
  have kQ := isCov_kbt hQ
  have kGr := isCov_kbt hGr
  have kB := isCov_kbt hB
  have kA'a : KBt A.adj.toC := by rw [toC_adj]; exact kbt_adjC kA
  have kQA := isCov_kbt (isCov_mul hQ hA)
  have kGB := isCov_kbt (isCov_mul hGr hB)
  have kD := isCov_kbt (isCov_mul hAi (isCov_mul hGr hB))
  rw [rmul_assoc kA'a kQA kD, rmul_assoc kQ kA kD, ← rmul_assoc kA kAi kGB, h1, rone_mul kGB,
    ← rmul_assoc kQ kGr kB, hQG, tkernel_zero_mul, tkernel_mul_zero]

end Alg

end YMFlow.M2.Proofs.DetInterp
