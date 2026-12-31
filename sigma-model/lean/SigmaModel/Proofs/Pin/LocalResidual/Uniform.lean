module

public import SigmaModel.Proofs.Pin.LocalResidual.TensorGrowth
public import SigmaModel.Proofs.Pin.LocalResidual.KernelData
public import SigmaModel.Proofs.Pin.LocalResidual.Step
public import SigmaModel.Proofs.Pin.Patch.Proof
public import SigmaModel.Proofs.Pin.SourceModerate.Proof
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Lift.OneRange.Proof

/-! Uniform selection of the coefficient estimates for L4551–L4569. -/

public section

open scoped Matrix
namespace SigmaModel.PinLocalResidual

open Filter LiftErrorApproxProof LiftGrowth

/-- Deterministic coefficients on one step, before the actual action is inserted. -/
structure CoefficientControl {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (X : TorusChain) (i order : ℕ) (M B Cy N : ℝ) : Prop where
  source : SourceData D X i M
  patch : PinPatchCoefficients D order X i
  major : PinLocalMajorized D order X i B
  smooth : LiftSmoothKernel (D.kernel X i)
  tensor : ∀ S x y q V, |D.pinLocalTensor order X i q V S x y| ≤ M
  tensorDeriv : ∀ S x y a q V,
    |liftBasisDeriv a (fun r => D.pinLocalTensor order X i r V S x y) q| ≤ M
  column : ∀ a : LiftLabel (X.Grp (i+1)) n,
    ((columnSupport X D.grid i (Real.log D.strength) a).card:ℝ) ≤ M
  row : ∀ x, ((inputSupport X i (Real.log D.strength) x).card:ℝ) ≤ M
  rowCount : ∀ x, ((inputSupport X i (Real.log D.strength) x).card:ℝ) ≤ Cy*D.strength
  sourceCount : ∀ x, ((sourceSupport D X i x).card:ℝ) ≤ N*D.strength

theorem uniform_coefficients (hMajor : PinLocalBounds.Stmt)
    (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) (hpoly : 0 < Bpoly)
    (hc : 0 < c) (hcC : c ≤ C) (J J' : ℕ) (Cjet : ℕ → ℝ)
    (Ka : ℝ) (Ea : ℕ) (hKa : 0 < Ka) :
    ∃ M b₀ B Cy N : ℝ, ∃ E : ℕ,
      1 ≤ M ∧ Real.exp 1 < b₀ ∧ 0 < B ∧ 0 < Cy ∧ 0 < N ∧ Ka ≤ M ∧ Ea ≤ E ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
      D.strength/2 ≤ D.nextStrength → D.nextStrength ≤ 2*D.strength →
      ∀ X i, LiftPatchPeriod D X i →
        CoefficientControl D X i J' (M*D.strength^E) B Cy N := by
  obtain ⟨B,hB,hmajor⟩ := hMajor n L hn hL φ A F σpoly Bpoly d c C hσ hpoly hc hcC
  obtain ⟨bm,hbm,hmajor⟩ := hmajor J J' Cjet
  obtain ⟨bp,hbp,hpatch⟩ := PinPatchTensor.proof n L hn hL φ A F σpoly Bpoly d c C
    hpoly hc hcC J J' Cjet
  obtain ⟨bt, hbt, hrange⟩ := LiftOneRange.proof n hn L hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨E0,hsm0⟩ := LiftOneSmooth.proof n hn L hL φ A F σpoly Bpoly d c C 2 hc hcC
    (by norm_num) 0
  obtain ⟨E1,hsm1⟩ := LiftOneSmooth.proof n hn L hL φ A F σpoly Bpoly d c C 2 hc hcC
    (by norm_num) 1
  obtain ⟨K0,b0,hK0,hb0,hsm0⟩ := hsm0 J Cjet
  obtain ⟨K1,b1,hK1,hb1,hsm1⟩ := hsm1 J Cjet
  obtain ⟨Kt,bT,Et,hKt,hbT,htensor⟩ := tensorGrowth PinSourceModerate.proof n L hn hL
    φ A F σpoly Bpoly d c C hσ hpoly hc hcC J J' Cjet
  obtain ⟨Cy,hCy,hrow⟩ := inputSupport_card
  obtain ⟨N,hN,hsource⟩ := sourceSupport_card n L
  obtain ⟨Nc,hNc,hcolumn⟩ := columnSupport_log_card n
  obtain ⟨bl,hbl⟩ := eventually_atTop.mp
    (LocNear.log_bounded_by_strength 88 (by norm_num : 0 < (1:ℝ)))
  classical
  let thresholds : Finset ℝ := {bm,bp,bt,b0,b1,bT,bl}
  let b₀ := Real.exp 2 + ∑ t ∈ thresholds, |t|
  have hb₀ : Real.exp 2 ≤ b₀ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hth (t : ℝ) (ht : t ∈ thresholds) : t ≤ b₀ :=
    (le_abs_self t).trans ((Finset.single_le_sum (fun _ _ => abs_nonneg _) ht).trans
      (le_add_of_nonneg_left (Real.exp_nonneg _)))
  let E := max Ea (max 1 (max E0 (max E1 Et)))
  let M := 1+Ka+K0+K1+Kt+Cy+Nc
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hKaM : Ka ≤ M := by dsimp [M]; linarith
  have hM0 : K0 ≤ M := by dsimp [M]; linarith
  have hM1 : K1 ≤ M := by dsimp [M]; linarith
  have hMt : Kt ≤ M := by dsimp [M]; linarith
  have hMy : Cy ≤ M := by dsimp [M]; linarith
  have hMc : Nc ≤ M := by dsimp [M]; linarith
  refine ⟨M,b₀,B,Cy,N,E,hM,(Real.exp_lt_exp.mpr (by norm_num)).trans_le hb₀,
    hB,hCy,hN,hKaM,le_max_left ..,?_⟩
  intro D hb hJ hl hupper hspec hnext hnext' X i hperiod
  have hbpos := (Real.exp_pos _).trans_le (hb₀.trans hb)
  have hs : 2 ≤ Real.log D.strength := (Real.le_log_iff_exp_le hbpos).mpr (hb₀.trans hb)
  have hb1' : 1 ≤ D.strength := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)).trans
    (hb₀.trans hb)
  have hscale : Real.log D.strength^88 ≤ D.strength := by
    simpa using hbl D.strength ((hth bl (by simp [thresholds])).trans hb)
  have hlogpow (k : ℕ) (hk : k ≤ 88) : Real.log D.strength^k ≤ D.strength :=
    (pow_le_pow_right₀ (by linarith) hk).trans hscale
  have hbudget (A : ℝ) (k : ℕ) (hA : A ≤ M) (hk : k ≤ E) :
      A*D.strength^k ≤ M*D.strength^E :=
    mul_le_mul hA (pow_le_pow_right₀ hb1' hk) (by positivity) (by linarith)
  have hcov V : (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef := by
    rw [hupper]
    exact (LiftGaussian.proof c C hc hcC _ _ (hspec V)).1
  have hR := hrange D ((hth bt (by simp [thresholds])).trans hb) hJ hl hcov X i hperiod
  have ⟨_,hv⟩ := hsm0 D ((hth b0 (by simp [thresholds])).trans hb) hJ hl hupper hspec
    (by linarith) hnext' X i hperiod
  have ⟨hsm,hd⟩ := hsm1 D ((hth b1 (by simp [thresholds])).trans hb) hJ hl hupper hspec
    (by linarith) hnext' X i hperiod
  have hsrc := range_and_jet_data D X i (M*D.strength^E)
    (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hb1')) hR
    (fun w hw hu x a q => (hv w hw hu x a q).trans
      (hbudget K0 E0 hM0 (by dsimp [E]; omega)))
    (fun w hw hu x a q => (hd w hw hu x a q).trans
      (hbudget K1 E1 hM1 (by dsimp [E]; omega)))
  have hpa := hpatch D ((hth bp (by simp [thresholds])).trans hb) hJ hupper hl hspec
    X i hperiod hnext hnext'
  have hmaj := hmajor D ((hth bm (by simp [thresholds])).trans hb) hJ hupper hl hspec
    X i hperiod hnext hnext'
  have hT := htensor D ((hth bT (by simp [thresholds])).trans hb) hJ hl hupper hspec
    hnext hnext' X i hperiod
  have hTen (S x y q V) := hT S x y q V
  have hbud := hbudget Kt Et hMt (by dsimp [E]; omega)
  have hside : D.grid.side = L := by rw [hl.1]; rfl
  have hcol' a := (hcolumn X D.grid i hperiod.1 (Real.log D.strength) (by linarith) a).trans
    (mul_le_mul_of_nonneg_left (hlogpow 36 (by decide)) hNc.le)
  have hrow' x := (hrow X i (Real.log D.strength) (by linarith) x).trans
    (mul_le_mul_of_nonneg_left (hlogpow 26 (by decide)) hCy.le)
  exact ⟨hsrc,hpa,hmaj,hsm,fun S x y q V => (hTen S x y q V).1.trans hbud,
    fun S x y a q V => ((hTen S x y q V).2 a).trans hbud,
    fun a => (hcol' a).trans (by simpa using hbudget Nc 1 hMc (by dsimp [E]; omega)),
    fun x => (hrow' x).trans (by simpa using hbudget Cy 1 hMy (by dsimp [E]; omega)),
    hrow',fun x => (hsource D X i hl.2.1.lawful hside hperiod.1 (by linarith) x).trans
      (mul_le_mul_of_nonneg_left hscale hN.le)⟩

end SigmaModel.PinLocalResidual
