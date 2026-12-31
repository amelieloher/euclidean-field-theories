module

public import YMFlow.M2.Proofs.DetInterp.Hess

/-!
# x.detinterp, helper: Step 1, `2[t²]𝔈(𝒦̃, ∇̃; η) = 𝔈₂(η)` (11:346-349)

`𝒦̃ + ∇̃∇̃* + η² = Φ(𝒦 + ∇∇* + η²)` and `∇̃*∇̃ + η² = Φ'(∇*∇ + η²)` with the blocking maps of `Conj` for the
rotations `dG`, `dV` (`grad_eq`, `hess_eq`), and `[t²]Tr log` is invariant under them (`trLog_bconj`).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Taylor Matrix

namespace YMFlow.M2.Proofs.DetInterp

variable {N : ℕ} {ε : ℝ}

theorem kbt_add' {ι ι' : Type} {A B : TKernel ι ι'} (hA : KBt A.toC) (hB : KBt B.toC) : KBt (A + B).toC := by
  rw [toC_add]; exact KBt_add hA hB

theorem kbt_smul' {ι ι' : Type} (r : ℝ) {A : TKernel ι ι'} (hA : KBt A.toC) : KBt (r • A).toC := by
  rw [toC_smul]; exact KBt_smul _ hA

/-- **Step 1**. -/
theorem step1 (K : Construction N ε) (hCV : M2.ChangeVariables.Stmt N ε K) (hCO : M2.CovOps.Stmt N ε K)
    {q : ℕ} (hq : 1 ≤ q) (Fd : M2.PertFlow K q) (X : Lie N) (hX : ‖X‖ = 1) {η : ℝ} (hη : 0 < η) :
    2 * regEnergy (Ktilde K.b (Fd.Winf 0) X) (gradTilde K.b X) η 2 = regEnergy2 (Fd.Winf 0) X η := by
  obtain ⟨-, -, hQp, -, ⟨hKt, hKta, hGt, -⟩, -, ⟨hKc, hKca, hKp, hGc⟩⟩ := inst_facts K hCV hCO hq Fd X hX
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hC1 := adCell_transpose X 1
  have hCb := adCell_transpose X K.b
  have hF1 := adFun_transpose X 1
  have hFb := adFun_transpose X K.b
  obtain ⟨pG, uG, uG'⟩ := dG_props X hb
  obtain ⟨pV, uV, uV'⟩ := dV_props X hb
  have kK := isCov_kbt hKc
  have kG := isCov_kbt hGc
  have kGa := isCov_kbt (isCov_adj hC1 hF1 hGc)
  have k1 := isCov_kbt (isCov_one (adE := M2.adCell X 1))
  have k1' := isCov_kbt (isCov_one (adE := M2.adFun X 1))
  have hgrad := grad_eq hb X
  have e1 : Ktilde K.b (Fd.Winf 0) X + (gradTilde K.b X).mul (gradTilde K.b X).adj + (η ^ 2) • TKernel.one =
      bconj K.b ((K.b : ℝ) ^ 2)⁻¹ (dG X K.b) (dG X K.b) (Kcoarse (Fd.Winf 0) X +
        (gradCoarse X).mul (gradCoarse X).adj + (η ^ 2) • TKernel.one) := by
    rw [hgrad, bconj_adj hb pG pV kG, bconj_mul hb pG pV pG uV kG kGa, hess_eq (Fd.Winf 0) X,
      bconj_add hb pG pG (kbt_add' kK (kbt_mul' kG kGa)) (kbt_smul' _ k1),
      bconj_add hb pG pG kK (kbt_mul' kG kGa), bconj_smul hb pG pG _ k1, bconj_one hb pG uG']
  have e2 : (gradTilde K.b X).adj.mul (gradTilde K.b X) + (η ^ 2) • TKernel.one =
      bconj K.b ((K.b : ℝ) ^ 2)⁻¹ (dV X K.b) (dV X K.b) ((gradCoarse X).adj.mul (gradCoarse X) +
        (η ^ 2) • TKernel.one) := by
    rw [hgrad, bconj_adj hb pG pV kG, bconj_mul hb pV pG pV uG kGa kG,
      bconj_add hb pV pV (kbt_mul' kGa kG) (kbt_smul' _ k1'), bconj_smul hb pV pV _ k1', bconj_one hb pV uV']
  have t1 := trLog_bconj hb pG uG uG' hC1 hCb (posCov_shift hC1 hF1 hKc hKca hKp hGc hη.ne')
    (posCov_shift hCb hFb hKt hKta (psd_first hQp) hGt hη.ne') e1
  have t2 := trLog_bconj hb pV uV uV' hF1 hFb (posCov_lap hC1 hF1 hGc hη.ne') (posCov_lap hCb hFb hGt hη.ne') e2
  unfold regEnergy2 regEnergy
  rw [t1, t2]

end YMFlow.M2.Proofs.DetInterp
