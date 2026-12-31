module

public import SigmaModel.Proofs.Exp.TransferBound.StepIntegral
public import SigmaModel.Proofs.Exp.TransferBound.UniformBudget
public import SigmaModel.Proofs.Exp.TransferBound.MeanBudget
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Exp.CentreRows.Proof

/-!
# DensityTransferBound (paper L1487–L1491, L1507–L1514)

Only the Gaussian marginal on the read sites enters. The chart transport holds the
physical spins fixed where required, and its relative factorial jets are polynomial
in the projected reference noise and the local window and rotation budgets.
-/

public section

namespace SigmaModel

open MeasureTheory GaussianCoordinates Matrix Bg Classical
open scoped Matrix Topology
open DensityTransferBound

private theorem rotationJet_mono {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u a b : ℝ} {f : Config G n → W} {V : Config G n}
    (h : JetAt r u f V a) (hab : a ≤ b) : JetAt r u f V b :=
  ⟨h.1, fun k hk A hA => (h.2 k hk A hA).trans hab⟩

private theorem rotationJet_scale_mono {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {G : Type} {n r m m' : ℕ} {u v K K' b : ℝ}
    {f : Config G n → W} {V : Config G n} (hK : 1 ≤ K) (hKK : K ≤ K')
    (hb : 1 ≤ b) (hm : m ≤ m') (h : JetAt r v f V (K * b ^ m * u)) :
    JetAt r v f V (K' * b ^ m' * u) := by
  have hρ : 0 ≤ K * b ^ m * u :=
    (norm_nonneg _).trans (h.2 0 (Nat.zero_le r) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right hρ (by positivity)
  apply rotationJet_mono h
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hKK (pow_le_pow_right₀ hb hm) (pow_nonneg (zero_le_one.trans hb) _)
      (zero_le_one.trans (hK.trans hKK))) hu

private theorem combined_inputs (hS : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X =>
      (X.toStepData.IsNormal ∧ 0 < X.eps ∧ 0 < X.u ∧ X.u ≤ X.u' ∧ X.u' ≤ 2 * X.u ∧
        1 ≤ X.p ∧ X.u ≤ 2 * (X.eps * X.p) ∧ X.u' ≤ 1 / 8 ∧
        0 ≤ 3 * X.Kc * X.u ∧ 3 * X.Kc * X.u ≤ 1 / 8 ∧
        ∀ B μ, (∀ x y, |X.covK B μ x y| ≤ K) ∧
          ∀ f : G → ℝ, K⁻¹ * ∑ x ∈ X.free B μ, f x ^ 2 ≤
            ∑ x ∈ X.free B μ, ∑ y ∈ X.free B μ, f x * X.covK B μ x y * f y) ∧
      ∀ (s : StepState n G G') (o : G'),
        wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
          (∀ x ∈ X.free s.B s.m, X.T.blockOf X.g X.T' x = o →
            JetAt 8 X.u' (fun V => X.mu { s with V := V } x) s.V (K * X.big ^ m * X.u)) ∧
          ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
            JetAt 8 X.u' (fun V => X.affine { s with V := V } h) s.V (K * X.big ^ m * X.u) ∧
            JetAt 8 X.u' (fun V => X.resid { s with V := V } h) s.V (K * X.big ^ m * X.u) := by
  have hCov := covariance_scales_uniform PrecisionAt.proof hS n Cl hn hCl
  have hCentre := CentreBounds.proof n Cl hn hCl
  apply ForDiskSteps.and (by omega : 2 ≤ n) hCov hCentre
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hReg hm hK hKK
    rintro ⟨hN',hg,hu,huu',hu'u,hp,hscale,hsmall,hcap₀,hcap,hcov⟩
    refine ⟨hN',hg,hu,huu',hu'u,hp,hscale,hsmall,hcap₀,hcap,fun B μ => ?_⟩
    refine ⟨fun x y => ((hcov B μ).1 x y).trans hKK, fun f => ?_⟩
    exact (mul_le_mul_of_nonneg_right
      (inv_anti₀ (zero_lt_one.trans_le hK) hKK)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ((hcov B μ).2 f)
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hReg hm hK hKK hC s o ho hgood
    obtain ⟨hμ,hrows⟩ := hC s o ho hgood
    exact ⟨fun x hx hxo => rotationJet_scale_mono hK hKK hN.big hm (hμ x hx hxo),
      fun h hh hho => ⟨rotationJet_scale_mono hK hKK hN.big hm (hrows h hh hho).1,
        rotationJet_scale_mono hK hKK hN.big hm (hrows h hh hho).2⟩⟩

private theorem principal_covariance {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (B : Finset G')
    (μ : Finset (Mark G G')) (I : Finset G) (hI : I ⊆ X.free B μ)
    (K : ℝ) (hK : 1 ≤ K)
    (hquad : ∀ f : G → ℝ, K⁻¹ * ∑ x ∈ X.free B μ, f x ^ 2 ≤
      ∑ x ∈ X.free B μ, ∑ y ∈ X.free B μ, f x * X.covK B μ x y * f y) :
    (X.matC B μ).PosSemidef ∧
      (marginalCov X B μ I hI - K⁻¹ • (1 : Matrix I I ℝ)).PosSemidef := by
  have h := window_covariance_lower X.prec X.T.dist (X.free B μ) X.range K⁻¹ hquad
  change (X.matC B μ - K⁻¹ • 1).PosSemidef at h
  have h₁ : (K⁻¹ • (1 : Matrix (X.free B μ) (X.free B μ) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr (zero_le_one.trans hK))
  refine ⟨?_, ?_⟩
  · convert h.add h₁ using 1
    abel
  · have he := (freeEmbedding X B μ I hI).injective
    have hh := h.submatrix (freeEmbedding X B μ I hI)
    rw [Matrix.submatrix_sub, Matrix.submatrix_smul] at hh
    change (marginalCov X B μ I hI - K⁻¹ •
      (1 : Matrix (X.free B μ) (X.free B μ) ℝ).submatrix
        (freeEmbedding X B μ I hI) (freeEmbedding X B μ I hI)).PosSemidef at hh
    rw [Matrix.submatrix_one _ he] at hh
    exact hh

/-- The relative derivative bound under the currently open scale input. -/
theorem DensityTransferBound.proof_of (hS : LargeStep.Stmt) : DensityTransferBound.Stmt := by
  intro n Cl hn hCl
  obtain ⟨a,F,hF,hweight⟩ := uniform_weight_budget n
  apply diskSteps_enlarge (combined_inputs hS n Cl hn hCl)
    (fun m => max 16 (a * (m + 4))) (fun _ K => max K ((Nat.factorial 8 : ℝ) * 9 ^ (9 : ℕ) * F K))
    (fun m K hK => le_max_left _ _)
  intro 𝕜 _ G G' _ _ X m K r δ κ hK hReg hInputs
  obtain ⟨⟨hN,hg,hu,huu',hu'u,hp,hscale,hsmall,hcap₀,hcap,hcov⟩,hCentre⟩ := hInputs
  intro B μ η I₀ I Ψ Φ V Good Ftest Unit D Y hI₀ hI hGood hdepV hΨ hdepq
    hCap hs hb hΦ hInt j hj A hA
  have hj' := hj.trans hReg.order
  have hu' : 0 < X.u' := hu.trans_le huu'
  have hbig : 1 ≤ X.big := hN.big
  have hbig₀ : 0 ≤ X.big := zero_le_one.trans hbig
  obtain ⟨hC,hCl'⟩ := principal_covariance X B μ I hI K hK (hcov B μ).2
  let b := stepMean X B μ η I V A
  let Q := marginalCov X B μ I hI
  let T := stepPoles X I V
  let S := heldSites I₀ I
  let R := stepFrames X I A
  have hM (i : I) : LiftFlatScore.JetAt 8 (fun z => b z i) 0
      (9 ^ (8 : ℕ) * K * X.big ^ m * X.u) := by
    have h := hGood i i.property
    let s : StepState n G G' := ⟨B,μ,V,X.withFixed B μ V η⟩
    have hμ := (hCentre s (X.T.blockOf X.g X.T' i) h.1 h.2).1
      i (hI i.property) rfl
    have hM := withFixed_mean_pointJet X B μ V η i j hj' A
      (C := K * X.big ^ m * X.u) (by positivity) hu'.le hA hμ
    simpa only [b, stepMean, mul_assoc] using hM
  have hmSmooth : ContDiffAt ℝ r b 0 := by
    rw [contDiffAt_pi]
    exact fun i => (hM i).smooth.of_le (by exact_mod_cast hReg.order)
  have hR (i : I) : ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0 := by
    simp_rw [R, stepFrames, inverseFrame_eq_exp]
    have hExp : ContDiff ℝ r (NormedSpace.exp : ObsJets.SpinEnd n → ObsJets.SpinEnd n) :=
      contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
    exact (hExp.comp ((frameGenerator A (X.T.blockOf X.g X.T' i)).contDiff.neg)).contDiffAt
  let L := F K * (X.big + I.card) ^ (a * (m + 4))
  have hL : 0 ≤ L := mul_nonneg (hF K hK) (by positivity)
  have hWeight (v : I → Amb n) (hv : v ∈ transportDomain T S) :
      jetNorm r (movingWeight T S R b X.eps Q v) 0 ≤
        L * movingWeight T S R b X.eps Q v 0 *
          (1 + ∑ i, (flatten (standardizedCoordinate T S R b X.eps v 0) i) ^ 2) ^ 16 := by
    apply (jetNorm_mono_order r 8 hReg.order _ _).trans
    exact hweight X I S T (X.T.blockOf X.g X.T') j hj' A b Q m K hK hN.big
      (zero_le_one.trans hp) hg hu.le hu'.le hsmall hscale hu'u hA hCl'
      (fun i j => (hcov B μ).1 i j) hM (stepMean_tangent X B μ η I V A) v hv
  have hG := good_along_rotation X B μ I V A hGood
  have h := step_relative_integral X B μ η I₀ I V A r (max 16 (a * (m + 4)))
    hReg.order hj (le_max_left _ _) hI₀ hI hg hu' hcap₀ hcap K⁻¹
    (inv_pos.mpr (zero_lt_one.trans_le hK)) (inv_le_one_of_one_le₀ hK)
    hC hCl' hmSmooth hR hA Ψ Φ Good hGood hG hdepV hdepq hΨ hCap hs hb hΦ hInt
    L hL hWeight
  refine h.trans ?_
  have hΦ₀ (Z : X.free B μ × Fin n → ℝ) : 0 ≤ Φ Z :=
    (norm_nonneg _).trans (hΦ Z 0 (Nat.zero_le r) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i))
  have hI₀ : 0 ≤ ∫ Z, Φ Z * (1 + Y Z) ^ max 16 (a * (m + 4)) ∂X.noise n B μ :=
    integral_nonneg fun Z => mul_nonneg (hΦ₀ Z) (by dsimp [Y]; positivity)
  have hW : 1 ≤ X.big + I.card := by linarith [hN.big, Nat.cast_nonneg (α := ℝ) I.card]
  calc
    _ = ((Nat.factorial 8 : ℝ) * 9 ^ (9 : ℕ) * F K) *
        (X.big + I.card) ^ (a * (m + 4)) *
          ∫ Z, Φ Z * (1 + Y Z) ^ max 16 (a * (m + 4)) ∂X.noise n B μ := by
      dsimp only [L]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hW (le_max_right _ _))
        (pow_nonneg (zero_le_one.trans hW) _) (le_trans (zero_le_one.trans hK) (le_max_left _ _)))
      hI₀

end SigmaModel

