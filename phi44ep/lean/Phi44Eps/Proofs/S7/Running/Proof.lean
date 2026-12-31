module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Length.Proof
import Phi44Eps.Proofs.S7.Running.Derivative
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The equations of the two-point function, of `χ`, `y` and `g`

Paper `paper/phi44eps.tex`, lines 1748–1767. The equation of `G_R` is the equation in `R` of Proposition 7.1 for `n = 1`. The equations of `χ_R` and `g_R` are its sums for `n = 1` and `n = 2`
(`hasDerivAt_cumulantSum`), where the products give `2χ_R²` and `8χ_R ∑ V₂`; that of `y_R = d_R χ_R` follows. The bound `ρ_R ≤ α y_R` is e.ferro.leb, summed.

* `twoPointFlow`, `runningEquations`: the targets.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FlowRunning

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The family `(0,x)`. -/
private def pinned (x : Site) : PinnedFamily Site (2 * 1) := ⟨(![0, x] : Fin 2 → Site), fun i hi => by
  have h : i = (0 : Fin 2) := Fin.ext hi
  rw [h]
  rfl⟩

/-- The products for `n = 1` give the convolution `G_R * K_R * G_R`. -/
private theorem tsum_products (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site)
    (hs : Summable fun p : Site × Site => smoothingKernel R (p.1 - p.2) * insertionPairs (cutLaw ε g lam R 0) ![0, x] p.1 p.2) :
    ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) * insertionPairs (cutLaw ε g lam R 0) ![0, x] p.1 p.2 =
      2 * siteConv (siteConv (twoPoint (cutLaw ε g lam R 0)) (smoothingKernel R)) (twoPoint (cutLaw ε g lam R 0)) x := by
  set G := twoPoint (cutLaw ε g lam R 0) with hG
  have hG0 (z : Site) : 0 ≤ G z := twoPoint_nonneg hp hR z
  -- `f(y,z) = K(y-z) G(z) G(x-y)`
  let f : Site × Site → ℝ := fun p => smoothingKernel R (p.1 - p.2) * (G p.2 * G (x - p.1))
  have hf0 (p : Site × Site) : 0 ≤ f p := mul_nonneg (smoothingKernel_nonneg R _) (mul_nonneg (hG0 _) (hG0 _))
  have e (p : Site × Site) : smoothingKernel R (p.1 - p.2) * insertionPairs (cutLaw ε g lam R 0) ![0, x] p.1 p.2 = f p.swap + f p := by
    have hGe (a b : Site) : G (a - b) = G (b - a) := by
      rw [hG, ← pairMoment_cut hp hR, ← pairMoment_cut hp hR, pairMoment_comm]
    have h1 : insertionPairs (cutLaw ε g lam R 0) ![0, x] p.1 p.2 = G p.1 * G (x - p.2) + G (x - p.1) * G p.2 := by
      rw [insertionPairs_two hp hR]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pairMoment_cut hp hR, sub_zero, ← hG]
      rw [hGe p.2 x, hGe p.1 x]
    simp only [f, Prod.fst_swap, Prod.snd_swap]
    rw [h1, ← smoothingKernel_neg R (p.2 - p.1), neg_sub]
    ring
  simp only [e] at hs ⊢
  have hf : Summable f := .of_nonneg_of_le hf0 (fun p => le_add_of_nonneg_left (hf0 _)) hs
  have hf' : Summable fun p : Site × Site => f p.swap := (Equiv.prodComm Site Site).summable_iff.2 hf
  rw [hf'.tsum_add hf, show ∑' p : Site × Site, f p.swap = ∑' p, f p from (Equiv.prodComm Site Site).tsum_eq f, ← two_mul, hf.tsum_prod]
  refine congrArg (2 * ·) (tsum_congr fun y => ?_)
  rw [siteConv, ← tsum_mul_right]
  exact tsum_congr fun z => by simp only [f]; ring

private theorem hasDerivAt_rpow_const (p : ℝ) (hR : 0 < R) : HasDerivAt (fun r : ℝ => r ^ p) (R⁻¹ * (p * R ^ p)) R := by
  refine (Real.hasDerivAt_rpow_const (p := p) (Or.inl hR.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hR.ne']
  ring

end FlowRunning

open FlowRunning

/-- **The equation of the two-point function** (e.flow.G, line 1748). -/
theorem twoPointFlow : Phi44Eps.TwoPointFlow.Stmt := by
  intro ε g lam R hp hR hχ
  refine ⟨shapeSeries ε g lam R hp hR hχ, fun x => ?_⟩
  obtain ⟨-, hs2, hs3⟩ := summable_sums hp hR hχ le_rfl
  have h2 : Summable fun p : Site × Site => smoothingKernel R (p.1 - p.2) * insertionPairs (cutLaw ε g lam R 0) ![0, x] p.1 p.2 := hs2.prod_factor (pinned x)
  have h3 : Summable fun p : Site × Site => smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2] :=
    (hs3.prod_factor (pinned x)).congr fun p => congrArg (_ * ·) (cumulant_four _ ![0, x] p.1 p.2)
  refine ⟨h3, ?_⟩
  have h : HasDerivAt (fun r => signedCumulant (cutLaw ε g lam r 0) ![0, x])
      (R⁻¹ * insertionDeriv (fun a b => flowKernel ε R (a - b)) (cutLaw ε g lam R 0) ![0, x]) R := flowEquationLength ε g lam R hp hR hχ 1 le_rfl ![0, x]
  have h4 : (fun r => twoPoint (cutLaw ε g lam r 0) x) =ᶠ[𝓝 R] fun r => signedCumulant (cutLaw ε g lam r 0) ![0, x] :=
    (lt_mem_nhds hR).mono fun r hr => (cumulant_pair hp hr ![0, x]).symm
  refine (h.congr_of_eventuallyEq h4).congr_deriv ?_
  have h5 : ∑' p : Site × Site, flowKernel ε R (p.1 - p.2) * (insertionPairs (cutLaw ε g lam R 0) ![0, x] p.1 p.2 -
      signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite ![0, x] p.1) p.2)) = alphaExp ε * cutMass ε R *
        (2 * siteConv (siteConv (twoPoint (cutLaw ε g lam R 0)) (smoothingKernel R)) (twoPoint (cutLaw ε g lam R 0)) x -
          ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2]) := by
    rw [← tsum_products hp hR x h2, ← h2.tsum_sub h3, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [cumulant_four, flowKernel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [insertionDeriv, h5]
  ring

/-- **The equations of `χ_R`, `y_R` and `g_R`** (e.flow.chi, e.flow.y, e.flow.g, lines 1759–1767). -/
theorem runningEquations : Phi44Eps.RunningEquations.Stmt := by
  intro ε g lam R hp hR hχ
  have hs := shapeSeries ε g lam R hp hR hχ
  have hX := hs.chi_pos
  have hg := hs.coupling_pos
  have hF : 0 < alphaExp ε * cutMass ε R := FlowSeries.flowFactor_pos ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hR
  have hL (n : ℕ) : 0 ≤ loopSum ε g lam R n := tsum_nonneg fun t => mul_nonneg (smoothingKernel_nonneg R _)
    (cumulant_nonneg hp hR (Option (Option (Fin (2 * n)))) (by simp [Nat.even_add_one]) (by simp) _)
  -- e.ferro.leb, summed
  have hle : loopSum ε g lam R 1 ≤ 2 * cutChi ε g lam R ^ 2 := by
    obtain ⟨-, hs2, hs3⟩ := summable_sums hp hR hχ le_rfl
    rw [← pairSum_one hp hR]
    exact hs3.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (cumulant_four_le hp hR t.1.1 t.2.1 t.2.2) (smoothingKernel_nonneg R _)) hs2
  -- the sums of the equation of the flow
  have hχ' : HasDerivAt (cutChi ε g lam) (R⁻¹ * ((alphaExp ε * runningMass ε g lam R - massLoop ε g lam R) * cutChi ε g lam R)) R := by
    refine ((hasDerivAt_cumulantSum hp hR hχ le_rfl).congr_of_eventuallyEq ((lt_mem_nhds hR).mono fun r hr => (cumulantSum_one hp hr).symm)).congr_deriv ?_
    rw [pairSum_one hp hR, runningMass, massLoop]
    field_simp
  have hS := hasDerivAt_cumulantSum hp hR hχ (n := 2) (by norm_num)
  rw [pairSum_two hp hR] at hS
  have hd : HasDerivAt (cutMass ε) (R⁻¹ * (-alphaExp ε * cutMass ε R)) R := by
    refine ((hasDerivAt_rpow_const (-alphaExp ε) hR).div_const _).congr_deriv ?_
    rw [cutMass]
    ring
  refine ⟨hs, ?_, ?_, ?_, hχ', ?_, ?_⟩
  · exact mul_nonneg (div_nonneg hF.le (by positivity)) (hL 1)
  · rw [massLoop, runningMass, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc alphaExp ε * cutMass ε R * loopSum ε g lam R 1 ≤ alphaExp ε * cutMass ε R * (2 * cutChi ε g lam R ^ 2) := mul_le_mul_of_nonneg_left hle hF.le
      _ = _ := by ring
  · exact mul_nonneg (div_nonneg (mul_nonneg hF.le (Real.rpow_nonneg hR.le _)) (by positivity)) (hL 2)
  · refine (hd.mul hχ').congr_deriv ?_
    rw [runningMass]
    ring
  · have h1 : HasDerivAt (runningCoupling ε g lam) _ R :=
      (((hasDerivAt_rpow_const ε hR).div ((hχ'.pow 4).const_mul 6) (mul_pos (by norm_num) (pow_pos hX 4)).ne').mul hS).congr_of_eventuallyEq
        (Eventually.of_forall fun r => coupling_eq ε g lam r)
    refine h1.congr_deriv ?_
    have h2 : couplingLoop ε g lam R * runningCoupling ε g lam R = alphaExp ε * cutMass ε R * R ^ ε / (12 * cutChi ε g lam R ^ 4) * loopSum ε g lam R 2 := by
      rw [couplingLoop]
      field_simp
    have hX0 := hX.ne'
    rw [sub_mul (ε + 4 * massLoop ε g lam R), h2, coupling_eq, runningMass, massLoop]
    simp only [Pi.pow_apply, Pi.div_apply]
    field_simp
    ring

end Phi44Eps.Proofs
