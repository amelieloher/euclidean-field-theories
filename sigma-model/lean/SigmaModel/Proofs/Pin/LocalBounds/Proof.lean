module

public import SigmaModel.Proofs.Pin.LocalBounds.Tensor
public import SigmaModel.Proofs.Pin.LocalBounds.Bracket
public import SigmaModel.Proofs.Pin.UncutLocal.Proof
public import SigmaModel.Proofs.Pin.ZeroSums.Proof
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.Velocity.Closed.LiftVelocityExpansion
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-! PinLocalBounds, L4389–L4394 and L4528–L4549.
Common completions, folded coefficient decay, two spatial differences and row summation. -/

public section

namespace SigmaModel

open PinLocalBoundsAux LiftEdge LiftOneProof Tools Filter
open scoped Matrix

private theorem local_coefficients {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {X : TorusChain} {i : ℕ} (H : Patch D X i) {J' : ℕ}
    {Kt aT K't Et M Ak Bk : ℝ} {rt : ℕ}
    (hM : 0 ≤ M) (hAk : 0 ≤ Ak) (hBk : 0 ≤ Bk)
    (hT : TensorControl H J' Kt aT K't Et M rt)
    (hK : KernelBounds H Ak Bk)
    (hm : ∀ o, ∑ y, radial H.U o y 10 ≤ M) :
    CoefficientBounds D J' X i (tensorBudget n L Kt Et M + bracketBudget n L Ak Bk M + 1) := by
  have hTb : 0 ≤ tensorBudget n L Kt Et M := by
    unfold tensorBudget
    positivity [hT.lead,hT.poly]
  have hBb : 0 ≤ bracketBudget n L Ak Bk M := by
    unfold bracketBudget
    positivity
  refine ⟨?_,?_,?_⟩
  · intro q V x y a
    refine (TensorControl.single H hT q V x y a).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
        (radial_nonneg _ _ _ _)) (radial_nonneg _ _ _ _)
  · intro q V x y a b
    refine (TensorControl.pair H hT q V x y a b).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
        (radial_nonneg _ _ _ _)) (radial_nonneg _ _ _ _)) (radial_nonneg _ _ _ _)
  · intro q V x a b hg
    refine (bracket_coefficient H Ak Bk M hAk hBk hK hm q V x a b hg).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (radial_nonneg _ _ _ _)) (radial_nonneg _ _ _ _)

private theorem step_scales (b : ℝ) (hb : Real.exp 1 < b)
    (hs : 16 ≤ Real.log b) (hg : spinNoise b * Real.log b^60 ≤ 1/4) :
    Real.log b^45 ≤ Real.sqrt b ∧ spinNoise b*(2*Real.log b^60) < 1 := by
  have hp : 0 < b := (Real.exp_pos _).trans hb
  have hs' : 1 ≤ Real.log b := by linarith
  have hsmall : Real.log b^60 ≤ Real.sqrt b := by
    have hh := hg
    rw [spinNoise, ← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos.2 hp)] at hh
    linarith [Real.sqrt_nonneg b]
  exact ⟨(pow_le_pow_right₀ hs' (by decide : 45 ≤ 60)).trans hsmall,
    by nlinarith only [hg]⟩

/-- PinLocalBounds with the open tensor leading-coefficient statement as input. -/
theorem PinLocalBounds.proof_of (hLeading : PinTensorLeading.Stmt) : PinLocalBounds.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨Kt, aT, hKt, hat, hLT⟩ := hLeading n L hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨av, Bv, hav, hBv, rv, hLV⟩ := LiftVelocityExpansion.proof n hn φ A F L hL
    σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨ap, Bp, hap, hBp, hPred⟩ := LiftSource.fixed_side_prediction A F L
  obtain ⟨Cq, hCq, hCoord⟩ := ambientCoords_jets_sharp n 1
  obtain ⟨Me, hMe, hExpMass⟩ := Tools.sum_exp_dist (a := av/4) (by positivity)
  obtain ⟨M, hM, hMass⟩ := exists_radial_mass
  obtain ⟨Et, hEt, hPolyT⟩ := SpinErrorFieldsBounds.polynomial_le_exp aT hat 52
  obtain ⟨Ep, hEp, hPolyP⟩ := SpinErrorFieldsBounds.polynomial_le_exp ap hap 52
  obtain ⟨Ed, hEd, hPolyD⟩ := SpinErrorFieldsBounds.polynomial_le_exp (av/4) (by positivity) 52
  let Pbudget := (1+Real.exp (ap*L))*Bp
  let Ak := Pbudget*Real.exp (ap*L)*Ep+1
  let Bk := Cq*Bv*Real.exp (3*av*L/2)*Me*Ed+1
  let A₀ := tensorBudget n L Kt Et M + bracketBudget n L Ak Bk M + 1
  let C₀ := A₀*((Fintype.card (Bg.RotPlane n) : ℝ)+1)^4*(M+1)
  have hPbudget : 0 < Pbudget := by dsimp [Pbudget]; positivity
  have hAk : 0 ≤ Ak := by dsimp [Ak]; positivity
  have hBk : 0 ≤ Bk := by dsimp [Bk]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀,tensorBudget,bracketBudget]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀*M+C₀*(2*M)^2+1, by positivity, ?_⟩
  intro J J' Cjet
  obtain ⟨K't, bt, rt, hK't, hbt, hTensor⟩ := hLT J J' Cjet
  obtain ⟨Kv, bv, hKv, hbv, hVelocity⟩ := hLV J Cjet
  obtain ⟨bu, hbu, hUncut⟩ := PinUncutLocal.proof n L hn hL φ A F σpoly Bpoly d c C
    hBpoly hc hcC J J' Cjet
  obtain ⟨bz, hbz, hZero⟩ := PinPatchZeroSums.proof n L hn hL φ A F σpoly Bpoly d c C
    hBpoly hc hcC J J' Cjet
  obtain ⟨br, hbr, hRange⟩ := LiftOneRange.proof n hn L hL φ A F σpoly Bpoly d Cjet J
  have ht : ∀ᶠ b : ℝ in atTop, Real.exp 1 < b ∧ bt ≤ b ∧ bv ≤ b ∧ bu ≤ b ∧
      bz ≤ b ∧ br ≤ b ∧ 16 ≤ Real.log b ∧ (L:ℝ) ≤ Real.log b ∧
      (n+1:ℝ) ≤ Real.log b ∧ spinNoise b*Real.log b^60 ≤ 1/4 ∧
      K't*spinNoise b*Real.log b^rt*((1+(L:ℝ))^52*(1+Real.log b^13)^52) ≤ 1 ∧
      4*(Kv+128*Bv)*spinNoise b*Real.log b^(max 110 rv+80)*(1+Real.log b^26)^52 ≤ 1 ∧
      4*Cq*(Kv+64*Bv)*spinNoise b*Real.log b^(max 110 rv+80)*(1+Real.log b^26)^52 ≤ 1 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1), eventually_ge_atTop bt,
      eventually_ge_atTop bv, eventually_ge_atTop bu, eventually_ge_atTop bz,
      eventually_ge_atTop br, Real.tendsto_log_atTop.eventually_ge_atTop (16:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (L:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (n+1:ℝ),
      Tools.eventually_noise_log_pow_small 60 (ε := 1/4) (by norm_num),
      eventually_decay_error K't L hK't (Nat.cast_nonneg _) rt,
      eventually_wide_error (4*(Kv+128*Bv)) (by positivity) (max 110 rv+80),
      eventually_wide_error (4*Cq*(Kv+64*Bv)) (by positivity) (max 110 rv+80)]
      with b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀.2,h₁₁,h₁₂,h₁₃⟩
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp ht
  refine ⟨b₀,(hb₀ b₀ le_rfl).1,?_⟩
  intro D hb hJ hC hlocal hspec X i hperiod hnext hnext'
  obtain ⟨hb',hbt',hbv',hbu',hbz',hbr',hs,hsL,hsn,hg,herrT,herrV,herrD⟩ :=
    hb₀ D.strength hb
  obtain ⟨hscale,hsmall⟩ := step_scales D.strength hb' hs hg
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  let H : Patch D X i := ⟨φ,hlocal.1,hperiod,hL',hs,hnext,hscale⟩
  have hpos (V : Config (AuxCoarse D) n) :
      (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef := by
    rw [hC]
    exact (LiftGaussian.proof c C hc hcC _ _ (hspec V)).1
  have hU := hUncut D hbu' hJ hC hlocal hspec
  have hLead := hTensor D hbt' hJ hC hlocal hspec
  have hest : TensorEstimate D J' Kt aT K't rt := by
    refine ⟨hLead,?_⟩
    intro S x y hz e q V hcoh
    exact ((hU S).2 x y).1 hz e q V hcoh
  have hvelocity : VelocityEstimate D av Bv Kv rv :=
    ⟨hVelocity D hbv' hlocal hJ hC hspec⟩
  have hrange : KernelRange D X i := by
    have hR := hRange D hbr' hJ hlocal hpos X i hperiod
    exact ⟨fun x y => (hR x y).1, fun x y => (hR x y).2⟩
  have hzero : ZeroMarginals D J' X i := by
    have hZ := hZero D hbz' hJ hC hlocal hspec X i hperiod hnext hnext'
    exact ⟨fun q V x y a b u => ((hZ q V a b u u).1 x y).2,
      fun q V x y a b v => ((hZ q V a b v v).1 x y).1,
      fun q V x a b u => ((hZ q V a b u u).2 x).2,
      fun q V x a b v => ((hZ q V a b v v).2 x).1⟩
  let Tc : TensorControl H J' Kt aT K't Et M rt :=
    ⟨hat,hKt.le,hK't.le,hEt.le,hM.le,hPolyT,herrT,hsL,hsn,hsmall,hest,
      (hMass H.B 0).1⟩
  have hpred0 := hPred hlocal.2.1 H.side_eq hlocal.2.2.1 hlocal.2.2.2.1
  have hpredAt : KernelLe (X.liftParentDist D.grid i) ap
      (foldKernel H.T.lift H.U.proj (liftTruncatedPred D.grid D.covariance H.s)) Pbudget
      ((L:ℝ)^2*Pbudget) := by
    have hreg := hlocal.2.1
    have hcov := hlocal.2.2.2.1
    have hcoarse := hperiod.1
    have hgrid := hlocal.1
    rw [hgrid] at hreg hcov hcoarse hpred0
    have hh := (LiftSource.folded_compensated_prediction hreg hlocal.2.2.1
      hcov hap.le hpred0 X i hcoarse H.s).1
    simpa only [← hgrid, Pbudget] using hh
  let Kc : KernelControl H av Bv Kv Cq Me ap Pbudget Ep Ed rv :=
    ⟨hav,hBv.le,hKv.le,by linarith,hMe.le,hap,hPbudget.le,hEp.le,hEd.le,hsL,hvelocity,
      hrange,hCoord L D,hExpMass H.B 0,hpredAt,hPolyP,hPolyD,herrV,herrD⟩
  have hcoeff : CoefficientBounds D J' X i A₀ :=
    local_coefficients H hM.le hAk hBk Tc (Kc.bounds H) (fun o => (hMass H.U o).1)
  exact majorized_of_coefficients J' A₀ M hA₀ hM.le hcoeff hzero
    (fun x => (hMass H.T x).1) (fun o => (hMass H.U o).2) (fun o => (hMass H.U o).1)

end SigmaModel

