module

public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepA.Contraction
import Phi44.Proofs.S8a.StepA.Envelope
import Phi44.Proofs.S8a.StepA.Expansion
import Phi44.Proofs.S8a.StepA.ExpClass
import Phi44.Proofs.S8a.StepA.FitAssembly
import Phi44.Proofs.S8a.StepA.ConditionalReadout
import Phi44.Proofs.S8a.StepA.FitRows
import Phi44.Proofs.S8a.StepA.FittedSymmetry
import Phi44.Proofs.S8a.StepA.GaussianGrowth
import Phi44.Proofs.S8a.StepA.HessianExpansion
import Phi44.Proofs.S8a.StepA.HessianGrowth
import Phi44.Proofs.S8a.StepA.HigherAssembly
import Phi44.Proofs.S8a.StepA.Interpolation
import Phi44.Proofs.S8a.StepA.MassSubtract
import Phi44.Proofs.S8a.StepA.Move
import Phi44.Proofs.S8a.StepA.OutputSymmetry
import Phi44.Proofs.S8a.StepA.LaplacianActions
import Phi44.Proofs.S8a.StepA.Quadratic
import Phi44.Proofs.S8a.StepA.QuarticBound
import Phi44.Proofs.S8a.StepA.ReferenceBand
import Phi44.Proofs.S8a.StepA.Rows
import Phi44.Proofs.S8a.StepA.Schedule
import Phi44.Proofs.S8a.StepA.Shape
import Phi44.Proofs.S8a.StepA.StiffnessErrors
import Phi44.Proofs.S8a.StepA.TrialMoves
import Phi44.Proofs.S8a.StepA.Transport
import Phi44.Proofs.S8a.StepA.Window
import Phi44.Proofs.S8a.StepA.Symmetry
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Ref.RealSymbol

/-!
# Steps 1–3 of the RG step

Theorem 8.10(a), proof on paper lines 2031–2074. The second-order
expansion controls the higher derivatives, which permit fitting the
coordinates and moving the reference averages to the fitted stiffness.
-/

open Filter MeasureTheory Topology Matrix
open scoped ContDiff

namespace Phi44.Proofs

private theorem stepA_double_tendsto :
    Tendsto (fun u : ℝ => 2 * u) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hh : Continuous (fun u : ℝ => 2 * u) := by fun_prop
    have hh' : Tendsto (fun u : ℝ => 2 * u) (𝓝 0) (𝓝 (2 * 0)) := hh.continuousAt
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [mul_zero] using hh')
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with u hu
    exact mul_pos (by norm_num) hu

/-- Steps 1–3 of the one-step theorem, conditional on the eleven
inputs of Theorem 8.10(a). -/
public theorem oneStepPartA_of (h1 : InterpolatedStep.Stmt) (h2 : PerturbationCumulants.Stmt)
    (h3 : JContraction.partI.Stmt) (h4 : JContraction.partII.Stmt) (h5 : EnergyExpansion.Stmt)
    (h6 : GaussianStepTerms.Stmt) (h7 : FittedEquation.Stmt) (h8 : ReferenceTotals.partRef.Stmt)
    (h9 : ReferenceTotals.partEnergy.Stmt) (h10 : StepKernels.Stmt) (h11 : GaussianReference.Stmt) :
    OneStep.partA.Stmt := by
  have he := stepA_interpolationError_of h1 h2
  obtain ⟨cR, hcR, CR, hCR, hRef⟩ := h8
  obtain ⟨cG, hcG, CG, hCG, hGauss⟩ := h11
  have hEn := stepA_double_tendsto.eventually h9
  filter_upwards [he] with ϱ he
  filter_upwards [he] with κ he
  filter_upwards [he] with δ he
  filter_upwards [he] with Λ he
  filter_upwards [he, h3, h4, h5, h7, hEn, h10, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < cG / 2 by positivity))]
    with ϱ' he hj hJ hX hFit hEn hKer hϱ hϱG
  have hr : 0 < ϱ' := hϱ
  obtain ⟨Cj, hCj, hj⟩ := hj ϱ' ⟨hr, le_rfl⟩
  obtain ⟨CJ, hCJ, hJ⟩ := hJ
  obtain ⟨CE, hCE, hEn⟩ := hEn
  filter_upwards [he, hj, hJ, eventually_ge_atTop (3 : ℕ)] with b he hj hJ hb
  intro _ hodd
  have hB : 0 < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  obtain ⟨CJ', hCJ', hJ⟩ := hJ hodd
  obtain ⟨CX, hCX, hX⟩ := hX b hb hodd
  obtain ⟨cP, hcP, CP, hCP, hKer⟩ := hKer b hb hodd
  let Rw := (convexExpMass ϱ')^2
  let Av := 2 * Real.exp (CG / 2) * convexExpMass (2 * ϱ')
  let Bp := (2 / ϱ'^2 + 4 * CR) * Rw
  let BR := CR * (1 + 24 / cR^4)
  let BM := CR / 2 * (2 * Real.exp (CG / 2)) * (convexExpMass (2 * ϱ'))^3
  let CjMax := ∑ k ∈ Finset.range 9, Cj k * (b : ℝ)^((4 : ℤ) - k)
  have hRw : 0 ≤ Rw := by dsimp [Rw]; positivity
  have hAv : 0 ≤ Av := by dsimp only [Av]; exact mul_nonneg (by positivity) (convexExpMass_pos (by positivity)).le
  have hBp : 0 ≤ Bp := by dsimp only [Bp]; positivity
  have hBR : 0 < BR := by dsimp only [BR]; positivity
  have hBM : 0 ≤ BM := by
    dsimp only [BM]
    exact mul_nonneg (by positivity) (pow_nonneg (convexExpMass_pos (by positivity)).le _)
  have hjMax : 0 ≤ CjMax := by
    dsimp only [CjMax]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hCj k).le (zpow_nonneg hB.le _)
  refine ⟨2 * CJ', by positivity, ?_⟩
  let θ₀ := min (1 / 8 : ℝ) (1 / (2 * (1 + BR)))
  have hθ₀ : 0 < θ₀ := lt_min (by norm_num) (by positivity)
  filter_upwards [he hodd, hFit b hb hodd, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hθ₀)] with θ he hFit hθ hθs
  obtain ⟨ε, hε, hFit⟩ := hFit
  have hθsmall : θ ≤ 1 / 8 := (le_of_lt (show θ < θ₀ from hθs)).trans (min_le_left _ _)
  have hθ1 : θ ≤ 1 := hθsmall.trans (by norm_num)
  have hθR : BR * θ^2 ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (1 + BR) by positivity)).mp
      ((le_of_lt (show θ < θ₀ from hθs)).trans (min_le_right _ _))
    have ht := mul_le_mul_of_nonneg_left hθ1 (show 0 ≤ θ from hθ.le)
    have hh' := mul_le_mul_of_nonneg_left ht hBR.le
    linarith only [hh, hh', hθ.le]
  filter_upwards [he] with Λ' he
  filter_upwards [he] with ς he
  intro Q _ hQ
  obtain ⟨CV, hCV, he⟩ := he Q hQ
  let CH := 24 * CP + CjMax * CX + CV / 2 + 1
  let C₁ := CH * (1 + CE + BM)
  have hCH : 0 < CH := by dsimp only [CH]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro K hK A hA
  obtain ⟨CAe, hCAe, he⟩ := he K hK A hA
  let CB := 2 * (b : ℝ)^2 * (1 + A) * CG * Rw + CJ * b + 96 * CP * Rw + Av * Rw
  let CS := 96 * CP * Bp
  let CA := CAe + 2 * (CS + Bp * Av * CAe * (1 + A)) + 1
  let CL := CE * (CH + CB + 2 * Rw * CE * CH)
  have hCB : 0 ≤ CB := by dsimp only [CB]; positivity
  have hCS : 0 ≤ CS := by dsimp only [CS]; positivity
  have hCA : 0 < CA := by dsimp only [CA]; positivity
  have hCL : 0 ≤ CL := by dsimp only [CL]; positivity
  have hCAeCA : CAe ≤ CA := by
    dsimp only [CA]
    linarith only [hCS, show 0 ≤ Bp * Av * CAe * (1 + A) by positivity]
  have hC₁low : CH ≤ C₁ := by
    dsimp only [C₁]
    nlinarith only [mul_nonneg hCH.le (add_nonneg hCE.le hBM)]
  refine ⟨CA, hCA, ?_⟩
  filter_upwards [he, eventually_ge_atTop (max 1 (2 * CAe * A))] with K' he hK'
  have hK'₁ : 1 ≤ K' := (le_max_left _ _).trans hK'
  have hK'₀ : 0 < K' := zero_lt_one.trans_le hK'₁
  have hKA : 2 * CAe * A ≤ K' := (le_max_right _ _).trans hK'
  let C₂ := 2 * (Bp * Av * CAe * (K' + 1) + CJ' * K') +
    4 * CS * (CL + 2 * BR * (b : ℝ)^4) + 1
  refine ⟨C₂, by dsimp only [C₂]; positivity, ?_⟩
  let g₀ := min (1 / (4 * (1 + CAe))) (min (1 / (2 * K')) (ε / (2 * (1 + CB + CH))))
  have hg₀ : 0 < g₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  filter_upwards [he, nhdsWithin_le_nhds (Iio_mem_nhds hg₀)]
    with g he hgs
  intro M s m hm H ν r gm a ha hag hw
  dsimp only
  let N := levelSide Q b M (m + 1)
  let t := s.sched m
  let T := s.sched (m + 1)
  let H' := rgStep b N H
  let μ := fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z
  let V := stepV b m (b * N) ν t H
  let P := quarticPart b m (b * N) ν t gm
  let R := stepVr b m (b * N) ν t r gm H
  let W := fun z => jointCumulant (μ z) ![P, P]
  let E := fun z => H' z - refQuad b (m + 1) N ν ((b : ℝ)^2 * t) z - (∫ φ, V φ ∂μ z) + (1 / 2) * W z
  let E₀ := CAe * (K' * gm^3 + a * gm)
  have hg : 0 < gm := hw.2.2.2.2.1
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hKga : 0 ≤ K' * gm^3 + a * gm := by positivity
  have hEp : E₀ ≤ CA * (K' * gm^3 + a * gm) := mul_le_mul_of_nonneg_right hCAeCA hKga
  have hFinalError : 0 ≤ CA * (K' * gm^3 + a * gm) := mul_nonneg hCA.le hKga

  have hgm : gm ≤ 2 * g := hw.2.2.2.2.2.1
  have hνFit : ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
    have hh := abs_le.mp hw.2.2.2.2.2.2.1
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  have hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2 := Set.Icc_subset_Icc (by norm_num) (by norm_num) hνFit
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have htEq : T = (b : ℝ)^2 * t := s.sched_succ (NeZero.ne b) m
  have ⟨htθ, hsize⟩ := stepA_outputMass s hQ hm
  have hT1 : T ∈ Set.Ioc (0 : ℝ) 1 := ⟨htθ.1, htθ.2.trans hθ1⟩
  have hN : Even N := hQ.2.2.1.mul_right _
  have hbN : Even (b * N) := hN.mul_left _
  have hfsize : 1 ≤ t * ((b * N : ℕ) : ℝ)^2 := by
    change 1 ≤ T * (N : ℝ)^2 at hsize
    rw [htEq] at hsize
    simpa only [Nat.cast_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm] using hsize
  have ht : t ∈ Set.Ioc (0 : ℝ) ((b : ℝ)^2)⁻¹ := by
    refine ⟨s.sched_pos m, ?_⟩
    rw [← one_div, le_div_iff₀ (pow_pos hB _), mul_comm, ← htEq]
    exact hT1.2
  have hci := hw.2.2.1
  have hrem := hw.2.2.2.1
  have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, hci.1.1.2.trans hθ1⟩
  have hRefF := hRef b hb hodd (b * N) hbN m ν hν t ht1 hfsize
  have hRefT (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) := hRef b hb hodd N hN (m + 1) u hu T hT1 hsize
  have hGaussT (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) := (hGauss b hb hodd).1 N hN (m + 1) u hu T hT1
  have hWick := h6 b hb hodd N hN m ν hν t ht hfsize r gm
  have hstep := hKer N hN m ν hν t ht hfsize
  have hErr := he M s m hm H ν r gm a ha hag hw
  have hgg : g ≤ g₀ := le_of_lt (show g < g₀ from hgs)
  have ⟨hgm1, hsmallFit, hKg, hEsmall⟩ :=
    stepA_window_small hg hgm hCAe hCB hCH hK'₁ hKA hag hgg
  rcases hErr with ⟨hdomain, hH', hEc, hDom, hEb, hWc, hWb, hIntPQ, hMeanId⟩
  rcases hstep with ⟨hcf, hcT, _, _, _, hprof, hSker⟩
  rcases hWick with ⟨hWdom, hMass, hQuart, _, hP4, _, hWH, _⟩
  have hSymT (u : ℝ) (hu : 0 < u) (L : ℕ) [NeZero L] (j : ℕ) (v : ℝ) (hv : 0 < v) :
      (refInvDerivT b j L u v)ᵀ = refInvDerivT b j L u v :=
    stepA_massDirection_symm ((show ∀ᶠ v' : ℝ in 𝓝 v, 0 < v' from Ioi_mem_nhds hv).mono fun v' hv' =>
      ((referenceMatricesPosDef L).2 b j u v' hu hv').2)
  have hTF : matrixTotal (refInvDerivT b m (b * N) ν t) ≠ 0 := by
    rw [hRefF.2.2.2.2.1]
    have hh : 0 < 1 + t * tau b m := by
      linarith only [mul_nonneg ht.1.le (tau_mem_Icc hb m).1]
    positivity
  have hQF : matrixTotal (refCov b m (b * N) ν t)⁻¹ ≠ 0 := by
    rw [hRefF.2.2.2.1]
    have hh : 0 < 1 + t * tau b m := by
      linarith only [mul_nonneg ht.1.le (tau_mem_Icc hb m).1]
    exact (mul_pos ht.1 (inv_pos.mpr hh)).ne'
  have hSc : ContDiff ℝ 8 H := hci.1.2.2.1
  have hRc : ContDiff ℝ 8 R := stepA_stepVr_smooth hSc
  have hRrem := stepA_massSub_remainder hrem (hSymT ν hν₀ (b * N) m t ht.1) (stepA_massQuad_lattice b m ν t) hTF
  have hRb (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 8) : DerivBound ϱ' k R (CX * K' * gm^2) :=
    (hX θ ⟨hθ, hθ1⟩ K' hK'₀.le (b * N) hbN m t
      (fun φ => H φ - ν * r * massQuad b m (b * N) ν t φ) ν 0 gm
      hRrem.1.2.2.2.2 hg hgm1 hRrem (by simp; positivity)).2.1 k hk hk'
  have hMean (k : ℕ) (hk : k ≤ 8) :=
    hMeanId k R (stepA_hasExpGrowth_through (hRc.of_le (by exact_mod_cast hk))
      (hRc.of_le (by norm_num)) hr.le (show 0 ≤ CX * K' * gm^2 by positivity)
      (hRb 1 le_rfl (by decide)) (fun j hj hj' => hRb j hj (hj'.trans hk)))
  obtain ⟨c, hExpansion⟩ := stepA_expansion_split (H := H) (g := gm)
    (fun z => ⟨(hIntPQ z).2, (hIntPQ z).1, (hMean 2 (by decide)).1 z⟩) hMass hQuart
  have hprof' (xs : Fin 4 → TorusSite N) :
      |quarticProfile b (m + 1) N ν ((b : ℝ)^2 * t) xs| ≤ CP * env (2 * ϱ') 1 xs :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hprof xs)
  have ⟨hH₃₄, hH₅₈⟩ := stepA_high_jet_bounds Cj hCj hCX hCV hCP hg hν hK'₁ hKg hEsmall
    H' W E R hRc hWc hEc hRb hWb hEb hMean
    (fun k hk G hG hGb z ys => (((hj hodd N hN m ν hν t ht hfsize).2.1 k hk (CX * K' * gm^2)
      (by positivity)).1 G hG hGb z ys).2) hprof' hP4 _ c hExpansion
  let F := coordF2 b m (b * N) t H ν r
  let J := (refJ b m N ν t)ᵀ * F * refJ b m N ν t
  let S := stepS b m N ν t
  let Ea := refAvgHessian b (m + 1) N ν T E
  let Lt := refInvDerivT b (m + 1) N ν T
  have hDiag (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (x : TorusSite N) :
      refCov b (m + 1) N u T x x ≤ CG := by
    obtain ⟨_, _, _, _, _, _, _, hCov, _⟩ := hGaussT u hu
    have hh := hCov hsize x x
    have heq : torusDist x x = 0 := by simp [torusDist, cdist]
    rw [heq, add_zero, one_pow, div_one] at hh
    exact (le_abs_self _).trans hh
  have hEavg (x y : TorusSite N) :
      Integrable (fun φ => hessian E φ x y) (refLaw b (m + 1) N ν T) ∧
        |Ea x y| ≤ (Av * E₀) * env (2 * ϱ') 1 ![x, y] := by
    have hh := stepA_refAvgDeriv_le (by positivity : 0 < 2 * ϱ')
      (hRefT ν hν).1 (hDiag ν hν) hE₀ (hEc.of_le (by norm_num))
      (hEb 2 (by decide) (by decide)) ![x, y]
    simpa only [Ea, refAvgHessian, hessian, Matrix.of_apply, Av, mul_comm E₀] using hh
  have hB' : coordB b (m + 1) N T H' ν = ((b : ℝ)^2 * ν * r) • Lt + J +
      (-6 * ν^4 * gm^2) • S + Ea := by
    have hh := stepA_conditional_readout R W E _ c hcf hcT (hSymT ν hν₀ (b * N) m t ht.1)
      (hSymT ν hν₀ N (m + 1) ((b : ℝ)^2 * t) (mul_pos (pow_pos hB _) ht.1)) rfl hRc hWc hEc hMean
      (fun x y => ⟨(hWdom.2.2.2.2.1 x y).1, (hWdom.2.2.2.2.1 x y).2.1,
        by rw [← htEq]; exact (hEavg x y).1⟩) hWH rfl hExpansion
    simpa only [Lt, Ea, htEq] using hh
  have ⟨hFtrans, hFlat⟩ := stepA_coordF2_lattice (ν := ν) (t := t) (r := r)
    hcf (hSc.of_le (by norm_num)) hci.1.2.2.2.2.1
  have ⟨hF₀, hF₂⟩ := stepA_coordF2_zero hci hTF
  have hJ₀ : matrixTotal J = 0 := stepA_contractJ_total hodd hν₀ ht.1 hQF hFtrans hF₀
  have ⟨hJrow, hJmom⟩ := hJ N hN m ν hν t ht hfsize (K' * gm^2) F hFtrans hF₀ hrem.2.1
  have hJ₂ : |secondMoment J| ≤ CJ' * t^2 * (K' * gm^2) := (hJmom hFlat hF₂).2
  have hLt (x y : TorusSite N) : |Lt x y| ≤ CG * env (2 * ϱ') 1 ![x, y] := by
    obtain ⟨_, _, _, _, _, hdec, _⟩ := hGaussT ν hν
    have hh := hdec x y
    have hL : |Lt x y| ≤ CG * Real.exp (-cG * torusDist x y) := by
      change |deriv (fun t' => (refCov b (m + 1) N ν t')⁻¹ x y) T| ≤ _
      linarith only [hh, abs_nonneg ((refCov b (m + 1) N ν T)⁻¹ x y),
        abs_nonneg (deriv (fun v => (refCov b (m + 1) N v T)⁻¹ x y) ν)]
    exact hL.trans (mul_le_mul_of_nonneg_left
      (stepA_exp_le_env (by linarith only [show ϱ' < cG / 2 from hϱG]) x y) hCG.le)
  have hBrow := stepA_fitRows hr hν hg hgm1 hKg hag
    hw.2.2.2.2.2.2.2 hCG.le hCJ.le hCP.le hAv hE₀ hEsmall J S Ea hJrow hSker
    (fun x y => (hEavg x y).2) hLt hB'
  have hT8 : T ∈ Set.Ioc (0 : ℝ) (1 / 8) := ⟨htθ.1, htθ.2.trans hθsmall⟩
  have hTR : BR * T^2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htθ.1.le htθ.2 2) hBR.le).trans hθR
  have ⟨hDen, hAvg46, hCoords, hD, hShift⟩ := stepA_fit_assembly hr hνFit hg ha hag
    (zero_le_one.trans hA) hK'₀ hKg hCH hCB hCE hCAe hCJ' hCP hcR hCR hε hsmallFit
    htEq htθ hT1 hT8 hsize (tau_mem_Icc hb (m + 1)) hTR (hH'.of_le (by simp))
    (stepA_rgStep_even hci.1.2.2.2.1) (stepA_rgStep_lattice hci.1.2.2.2.2.1)
    hH₃₄ hH₅₈ hBrow hRefT hDiag (hEn b hb hodd N hN (m + 1) T H')
    (hFit N hN (m + 1) T H') Ea J hJ₀ hJ₂
    (show E₀ = CAe * (K' * gm^3 + a * gm) from rfl) (fun x y => (hEavg x y).2) hSker hB'
  have hD₀ : 0 < -secondMoment (refInvDerivNu b (m + 1) N ν ((b : ℝ)^2 * t)) :=
    htEq ▸ hDen
  have hErrPub (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 8) :
      DerivBound (2 * ϱ') k E (CA * (K' * gm^3 + a * gm)) :=
    stepA_derivBound_mono (hEb k hk hk')
      (show E₀ ≤ CA * (K' * gm^3 + a * gm) from hEp) hFinalError le_rfl
  refine ⟨⟨hdomain, hcf, hcT, hDom, hEc, hD₀⟩, hErrPub, ?_, ?_, hAvg46,
    hCoords, hD, hShift⟩
  · intro k hk
    exact stepA_derivBound_mono (hH₃₄ k hk) (mul_le_mul_of_nonneg_right hC₁low hg.le) (by positivity) le_rfl
  · intro k hk hk'
    exact stepA_derivBound_mono (hH₅₈ k hk hk') (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁low hK'₀.le) (sq_nonneg gm)) (by positivity) le_rfl

end Phi44.Proofs
