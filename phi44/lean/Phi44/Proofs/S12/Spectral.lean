module

public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Proofs.S12.Spectral.Response
import Phi44.Proofs.S12.Spectral.Estimates
import Phi44.Proofs.S12.Spectral.Symmetry
public import Phi44.Proofs.S12.Spectral.SectorCore
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Exist.Symmetry
import Phi44.Proofs.S8b.Exports.WaveGenerator

/-! Comparison of two lengths (Lemma 12.4, paper lines 4120–4149).
The two mass parameters are compared in the centered weak form. -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology ComplexConjugate

namespace Phi44.Proofs.S12Spectral

open S12Exist

private theorem responseForce {L : ℕ} [NeZero L]
    (h1 : ResponseIdentities.Stmt) (h2 : ResponseFamily.ExistsUnique.Stmt)
    (hD : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g) (k : TorusSite L) {A Z G}
    (h : IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G)
    {r : ℝ} (hr : 0 < r) :
    let μ := torusGibbs L mass g
    let X := wave k
    let α := responseCoeff μ X (Z r)
    let W := nonlinearResponse μ X (Z r)
    let F (φ : TorusField L) := -generator (gibbsEnergy L mass g) X φ -
      (((sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * X φ
    MemLp F 2 μ ∧ α - 1 = -(⟪scalar μ F, scalar μ W⟫_ℂ).re := by
  intro μ X α W F
  have hd := torusDensity hD mass g hg (L := L)
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hX := (h2 L mass g hg k).1
  let V := nonlinearResponseGrad μ X (Z r) (G r) (waveCoeff k)
  have hw : IsWeakGrad μ W V := weakGradSub (h r hr).2.1 (weakGrad_const_mul (waveWeakGrad hX) (α : ℂ))
  have hs := nonlinearSector h2 mass g hg k h hr
  have hp := (h1 L mass g hg k A Z G h r hr).2.1
  obtain ⟨hF, hFgrad⟩ := wave_force_meanGradient mass g hg hd k hX hw hs hp
  have hm : meanField μ V = fun i => (1 - (α : ℂ)) * waveCoeff k i := by
    funext i
    change (∫ φ, G r φ i - (α : ℂ) * waveCoeff k i ∂μ) = _
    rw [integral_sub (((h r hr).2.1.2.1 i).integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_mul, one_mul]
    change meanField μ (G r) i - _ = _
    rw [(h r hr).2.2.1]
  have he := congrFun (hm.symm.trans hFgrad) (0 : TorusSite L)
  have hpair : 1 - (α : ℂ) = l2Inner μ F W := mul_right_cancel₀ (waveCoeff_ne_zero k 0) he
  rw [pairing hF hw.1] at hpair
  exact ⟨hF, by
    have hh := congrArg Complex.re hpair
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hh
    linarith only [hh]⟩

private theorem forceNorm {L : ℕ} [NeZero L]
    (hD : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g) (k : TorusSite L)
    (hX : MemLp (wave k) 2 (torusGibbs L mass g)) :
    let μ := torusGibbs L mass g
    let F (φ : TorusField L) := -generator (gibbsEnergy L mass g) (wave k) φ -
      (((sqNorm μ (wave k)).toReal⁻¹ : ℝ) : ℂ) * wave k φ
    sqNorm μ F = sqNorm μ (perpPart μ (wave k) (generator (gibbsEnergy L mass g) (wave k))) := by
  intro μ F
  let H := gibbsEnergy L mass g
  let J := generator H (wave k)
  have hd := torusDensity hD mass g hg (L := L)
  have hpair := exports_wave_generator_pair H ((smoothEnergy mass g).differentiable (by simp))
    hd k hX (score_memLp mass g hg hd)
  have he : l2Inner μ (wave k) J = -1 := by
    change l2Inner μ (wave k) (-J) = 1 at hpair
    rw [show -J = fun φ => (-1 : ℂ) * J φ by ext φ; simp, pairing_const_mul, neg_one_mul] at hpair
    exact neg_eq_iff_eq_neg.mp hpair
  have hF : F = -perpPart μ (wave k) J := by
    funext φ
    change -J φ - _ = -(perpPart μ (wave k) J φ)
    rw [perpPart, he]
    simp only [neg_div, one_div, Complex.ofReal_inv]
    ring
  rw [hF]
  simp only [sqNorm, Pi.neg_apply, enorm_neg, J, H]

private theorem gradientPairing {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    {U V : TorusField L → TorusSite L → ℂ}
    (hu : ∀ i, MemLp (fun φ => U φ i) 2 μ) (hv : ∀ i, MemLp (fun φ => V φ i) 2 μ) :
    ⟪grad μ U, grad μ V⟫_ℂ = l2InnerField μ U V := by
  rw [PiLp.inner_apply, l2InnerField_toLp hu hv]
  simp only [grad_apply hu, grad_apply hv]

private theorem meanPairing {L : ℕ} [NeZero L] {μ : Measure (TorusField L)} [IsProbabilityMeasure μ]
    {U : TorusField L → TorusSite L → ℂ} (hu : ∀ i, MemLp (fun φ => U φ i) 2 μ)
    (a : TorusSite L → ℂ) :
    ⟪grad μ (fun _ => a), grad μ U⟫_ℂ = ∑ i, conj (a i) * meanField μ U i := by
  rw [gradientPairing (fun i => memLp_const (a i)) hu]
  unfold l2InnerField
  rw [integral_finsetSum]
  · simp only [meanField, integral_const_mul]
  · exact fun i _ => ((hu i).integrable (by norm_num)).const_mul _

private theorem centeredPairing {L : ℕ} [NeZero L] {μ : Measure (TorusField L)} [IsProbabilityMeasure μ]
    {U V : TorusField L → TorusSite L → ℂ} (hu : ∀ i, MemLp (fun φ => U φ i) 2 μ)
    (hv : ∀ i, MemLp (fun φ => V φ i) 2 μ) :
    ⟪grad μ U - grad μ (fun _ => meanField μ U),
      grad μ V - grad μ (fun _ => meanField μ V)⟫_ℂ =
    l2InnerField μ U V - ∑ i, conj (meanField μ U i) * meanField μ V i := by
  have hc : ⟪grad μ U, grad μ (fun _ => meanField μ V)⟫_ℂ =
      ∑ i, conj (meanField μ U i) * meanField μ V i := by
    rw [← inner_conj_symm, meanPairing hu]
    simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, gradientPairing hu hv, hc,
    meanPairing hv, meanPairing (fun i => memLp_const (meanField μ V i))]
  simp only [meanField, integral_const, probReal_univ, one_smul, sub_self, sub_zero]

/-- The massive centered-form resolvent in the momentum sector. -/
noncomputable def waveResolvent {L : ℕ} [NeZero L] (mass g : ℝ) (k : TorusSite L)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) (s : ℝ) :
    ScalarL2 (torusGibbs L mass g) →L[ℂ] ScalarL2 (torusGibbs L mass g) :=
  formResolvent (H := ScalarL2 (gibbsLaw (gibbsEnergy L mass g)))
    (V := GradientL2 (gibbsLaw (gibbsEnergy L mass g)))
    (torusCenteredGraph (smoothEnergy mass g (L := L)).continuous hd k)
    (torusCenteredGraph_closed (smoothEnergy mass g (L := L)).continuous hd k) s

private theorem centeredResponseTest {L : ℕ} [NeZero L]
    (mass g : ℝ) (hg : 0 < g) (k : TorusSite L)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) {A Z G}
    (h : IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G)
    {r : ℝ} (hr : 0 < r)
    (hX : MemLp (wave k) 2 (torusGibbs L mass g))
    {f K} (hf : IsWeakGrad (torusGibbs L mass g) f K)
    (hfs : InSector (torusGibbs L mass g) k f)
    (hfx : ⟪scalar (torusGibbs L mass g) (wave k), scalar (torusGibbs L mass g) f⟫_ℂ = 0) :
    let μ := torusGibbs L mass g
    let X := wave k
    let W := nonlinearResponse μ X (Z r)
    let D := nonlinearResponseGrad μ X (Z r) (G r) (waveCoeff k)
    let F (φ : TorusField L) := -generator (gibbsEnergy L mass g) X φ -
      (((sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * X φ
    ⟪grad μ K - grad μ (fun _ => meanField μ K), grad μ D - grad μ (fun _ => meanField μ D)⟫_ℂ +
      (((r ^ 2)⁻¹ : ℝ) : ℂ) * ⟪scalar μ f, scalar μ W⟫_ℂ = ⟪scalar μ f, -scalar μ F⟫_ℂ := by
  intro μ X W D F
  let : IsProbabilityMeasure (torusGibbs L mass g) := hd.isProbabilityMeasure
  let α := responseCoeff μ X (Z r)
  let m := (r ^ 2)⁻¹
  have hz := (h r hr).2.1
  have hW : IsWeakGrad μ W D := weakGradSub hz (weakGrad_const_mul (waveWeakGrad hX) (α : ℂ))
  have hs (i : TorusSite L) : MemLp (fun φ : TorusField L => (φ i : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (by simpa only [pow_one] using torusPower_memLp mass g hg hd i 1)
  have hfx' : l2Inner μ X f = 0 := (pairing hX hf.1).trans hfx
  obtain ⟨hF, hmean⟩ := wave_force_meanGradient mass g hg hd k hX hf hfs
    (sectorOrthogonalSpins mass g k hf.1 hs hfs hfx')
  have hμD : meanField μ D = fun i => (1 - (α : ℂ)) * waveCoeff k i := by
    funext i
    change ∫ φ, G r φ i - (α : ℂ) * waveCoeff k i ∂μ = _
    rw [integral_sub ((hz.2.1 i).integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_mul, one_mul]
    change meanField μ (G r) i - _ = _
    rw [(h r hr).2.2.1]
  change MemLp F 2 μ at hF
  have hsum : ∑ i, conj (meanField μ K i) * waveCoeff k i = ⟪scalar μ f, scalar μ F⟫_ℂ := by
    change meanField μ K = fun i => l2Inner μ F f * waveCoeff k i at hmean
    rw [hmean, pairing hF hf.1, ← inner_conj_symm (scalar μ f) (scalar μ F)]
    simp only [map_mul, mul_assoc, ← Finset.mul_sum, waveGrad_sum, mul_one]
  have hKX : l2InnerField μ K (fun _ => waveCoeff k) = ⟪scalar μ f, scalar μ F⟫_ℂ := by
    rw [← gradientPairing hf.2.1 (fun i => memLp_const (waveCoeff k i)), ← inner_conj_symm,
      meanPairing hf.2.1]
    simpa only [map_sum, map_mul, starRingEnd_self_apply, mul_comm] using hsum
  have he := (h r hr).2.2.2 f K hf
  have hfx'' : l2Inner μ f X = 0 := by
    rw [pairing hf.1 hX]
    exact inner_eq_zero_symm.mp hfx
  rw [hfx'', mul_zero] at he
  have hD₁ (i : TorusSite L) :
      Integrable (fun φ => conj (K φ i) * G r φ i) μ := integrableL2Inner (hf.2.1 i) (hz.2.1 i)
  have hD₂ (i : TorusSite L) :
      Integrable (fun φ => conj (K φ i) * waveCoeff k i) μ :=
    integrableL2Inner (hf.2.1 i) (memLp_const (waveCoeff k i))
  have hDsplit : l2InnerField μ K D =
      l2InnerField μ K (G r) - (α : ℂ) * l2InnerField μ K (fun _ => waveCoeff k) := by
    have hfun : (fun φ => ∑ i, conj (K φ i) * D φ i) =
        fun φ => (∑ i, conj (K φ i) * G r φ i) -
          (α : ℂ) * ∑ i, conj (K φ i) * waveCoeff k i := by
      funext φ
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change conj (K φ i) * (G r φ i - (α : ℂ) * waveCoeff k i) = _
      ring
    simp only [l2InnerField]
    rw [hfun, integral_sub (integrable_finsetSum _ fun i _ => hD₁ i)
      ((integrable_finsetSum _ fun i _ => hD₂ i).const_mul _), integral_const_mul]
  have hWsplit : l2Inner μ f W = l2Inner μ f (Z r) := by
    have hfun : (fun φ => conj (f φ) * W φ) = fun φ =>
        conj (f φ) * Z r φ - (α : ℂ) * (conj (f φ) * X φ) := by
      funext φ
      dsimp only [W, nonlinearResponse]
      ring
    rw [l2Inner, hfun, integral_sub (integrableL2Inner hf.1 hz.1)
      ((integrableL2Inner hf.1 hX).const_mul _), integral_const_mul]
    change l2Inner μ f (Z r) - (α : ℂ) * l2Inner μ f X = _
    rw [hfx'', mul_zero, sub_zero]
  change ⟪grad μ K - grad μ (fun _ => meanField μ K),
      grad μ D - grad μ (fun _ => meanField μ D)⟫_ℂ +
      (m : ℂ) * ⟪scalar μ f, scalar μ W⟫_ℂ = ⟪scalar μ f, -scalar μ F⟫_ℂ
  rw [centeredPairing hf.2.1 hW.2.1, hDsplit, hKX, hμD, ← pairing hf.1 hW.1, hWsplit,
    inner_neg_right]
  have hh : ∑ i, conj (meanField μ K i) * ((1 - (α : ℂ)) * waveCoeff k i) =
      (1 - (α : ℂ)) * (∑ i, conj (meanField μ K i) * waveCoeff k i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hh, hsum]
  change _ + (m : ℂ) * l2Inner μ f (Z r) = _
  linear_combination he

/-- The nonlinear response is the centered-form resolvent of the negative force. -/
theorem waveResponse_resolvent {L : ℕ} [NeZero L]
    (h2 : ResponseFamily.ExistsUnique.Stmt)
    (mass g : ℝ) (hg : 0 < g) (k : TorusSite L)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) {A Z G}
    (h : IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G)
    {r : ℝ} (hr : 0 < r) :
    let H := gibbsEnergy L mass g
    let μ := torusGibbs L mass g
    let F (φ : TorusField L) := -generator H (wave k) φ -
      (((sqNorm μ (wave k)).toReal⁻¹ : ℝ) : ℂ) * wave k φ
    scalar μ (nonlinearResponse μ (wave k) (Z r)) =
      waveResolvent mass g k hd ((r ^ 2)⁻¹) (-scalar μ F) := by
  intro H μ F
  let hc : Continuous (gibbsEnergy L mass g) := (smoothEnergy mass g).continuous
  let B : Submodule ℂ (TorusFormCoordinates μ) := torusCenteredGraph hc hd k
  have hB : IsClosed (B : Set (TorusFormCoordinates μ)) := torusCenteredGraph_closed hc hd k
  let : IsProbabilityMeasure (torusGibbs L mass g) := hd.isProbabilityMeasure
  let X := wave k
  let α := responseCoeff μ X (Z r)
  let W := nonlinearResponse μ X (Z r)
  let D := nonlinearResponseGrad μ X (Z r) (G r) (waveCoeff k)
  let m := (r ^ 2)⁻¹
  have hm : 0 < m := inv_pos.mpr (sq_pos_of_pos hr)
  have hX := (h2 L mass g hg k).1
  have hpos := (h2 L mass g hg k).2.1
  have hsc := score_memLp mass g hg hd
  have hz := (h r hr).2.1
  have hW : IsWeakGrad μ W D := weakGradSub hz (weakGrad_const_mul (waveWeakGrad hX) (α : ℂ))
  have hsec := nonlinearSector h2 mass g hg k h hr
  let u := (WithLp.toLp 2 (scalar μ W, grad μ D - grad μ (fun _ => meanField μ D)) :
    TorusFormCoordinates μ)
  have hU : u ∈ B := torusCenteredGraph_mem (smoothEnergy mass g) hd hsc k hW hsec
    (responsePerpWave hX hpos h hr)
  have hsolve : SolvesForm B m (-scalar μ F) u := by
    unfold SolvesForm
    refine ⟨hU, fun v hv => ?_⟩
    obtain ⟨f, K, hf, hfs, hfx, rfl⟩ :=
      torusCenteredGraph_test (smoothEnergy mass g) hd hsc k hv
    exact centeredResponseTest mass g hg k hd h hr hX hf hfs hfx
  have hspec : SolvesForm B m (-scalar μ F) (formSolution B hB m (-scalar μ F)) :=
    formSolution_spec B hB hm _
  have he := congrArg (fun v : TorusFormCoordinates μ => v.ofLp.1)
    (formSolution_unique hm hsolve hspec)
  rw [← formResolvent_apply B hB m (-scalar μ F)] at he
  unfold waveResolvent
  exact he

private theorem waveResolvent_norm {L : ℕ} [NeZero L] (mass g : ℝ) (k : TorusSite L)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) {s : ℝ} (hs : 0 < s) :
    ‖waveResolvent mass g k hd s‖ ≤ s⁻¹ := by
  unfold waveResolvent
  exact formResolvent_norm _ _ hs

private theorem energyAt {L : ℕ} [NeZero L] {μ : Measure (TorusField L)} [IsProbabilityMeasure μ]
    {k : TorusSite L} {A Z G} (hX : MemLp (wave k) 2 μ) (hpos : 0 < sqNorm μ (wave k))
    (h : IsResponseFamily μ (wave k) (waveCoeff k) A Z G)
    (F : ScalarL2 μ) (r : ℝ) (hr : 0 < r)
    (ha : responseCoeff μ (wave k) (Z r) - 1 =
      -(⟪F, scalar μ (nonlinearResponse μ (wave k) (Z r))⟫_ℂ).re) :
    let w := scalar μ (nonlinearResponse μ (wave k) (Z r))
    let d := grad μ (G r) - grad μ (fun _ => waveCoeff k)
    ‖w‖ ≤ ‖F‖ * r ^ 2 ∧
    ‖d‖ ^ 2 ≤ responseCoeff μ (wave k) (Z r) - 1 ∧
    responseCoeff μ (wave k) (Z r) - 1 ≤ ‖F‖ ^ 2 * r ^ 2 := by
  intro w d
  let s := (r ^ 2)⁻¹
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hr)
  have he : ‖d‖ ^ 2 + s * ‖w‖ ^ 2 = responseCoeff μ (wave k) (Z r) - 1 :=
    (centeredEnergy (responseForm hX hpos h) hr hr hs.le le_rfl).1
  have hcs : responseCoeff μ (wave k) (Z r) - 1 ≤ ‖F‖ * ‖w‖ := by
    rw [ha]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have hw : ‖w‖ ≤ ‖F‖ * r ^ 2 := by
    by_cases hz : ‖w‖ = 0
    · rw [hz]
      positivity
    apply (le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))
    have hh : s * (‖w‖ * ‖w‖) ≤ ‖F‖ * ‖w‖ := by
      rw [← sq]
      linarith only [he, hcs, sq_nonneg ‖d‖]
    have hi := mul_le_mul_of_nonneg_left hh (sq_nonneg r)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul,
      mul_left_comm (r ^ 2) ‖F‖, ← mul_assoc] at hi
    exact hi
  refine ⟨hw, ?_, hcs.trans ?_⟩
  · linarith only [he, mul_nonneg hs.le (sq_nonneg ‖w‖)]
  · rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg F)

theorem _root_.Phi44.Proofs.responseComparison_of (h1 : ResponseIdentities.Stmt)
    (h2 : ResponseFamily.ExistsUnique.Stmt) (h3 : FlowExports.Stmt)
    (_h4 : TunedMass.Stmt) (h5 : FlowDomain.Stmt) : ResponseComparison.Stmt := by
  obtain ⟨_, _, hflow⟩ := h3
  obtain ⟨ρ, hflow⟩ := hflow.exists
  unfold ResponseComparison.Stmt TunedSetup.Eventually
  filter_upwards [] with κ
  filter_upwards [hflow, eventually_ge_atTop (3 : ℕ)] with b hbflow hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hbflow hodd] with θ hθflow
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθflow Q hratio] with Cbar hCflow
  filter_upwards [hCflow] with K' hKflow
  obtain ⟨C, hC, hflow⟩ := hKflow
  let B := max C (C ^ 2)
  have hB : 0 < B := hC.trans_le (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hflow, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with g hgflow hg0
  have hg : 0 < g := hg0
  intro T M hM k A Z G h r t ht htr
  let S := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨rem, hcoords⟩ := T.isFlowCoords M hM
  have hE := hgflow M S (T.lam M) (T.isTunedMass M hM)
    (fun m _ => T.nu M m) rem (fun m _ => T.coup M m) hcoords 0 (Nat.zero_le _)
  obtain ⟨hX, hpos, hforce, _⟩ := hE.2.2.2.2.1 k
  let L := levelSide Q b M 0
  let mass := T.lam M
  let μ := torusGibbs L mass g
  let : IsProbabilityMeasure μ := hE.2.1
  let X := wave k
  change IsResponseFamily μ X (waveCoeff k) A Z G at h
  change MemLp X 2 μ at hX
  change 0 < sqNorm μ X at hpos
  let W := fun u => nonlinearResponse μ X (Z u)
  let α := fun u => responseCoeff μ X (Z u)
  let F (φ : TorusField L) := -generator (gibbsEnergy L mass g) X φ -
    (((sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * X φ
  have hr := ht.trans_le htr
  have hlf (u : ℝ) (hu : 0 < u) : MemLp F 2 μ ∧ α u - 1 = -(⟪scalar μ F, scalar μ (W u)⟫_ℂ).re :=
    responseForce h1 h2 h5 mass g hg k h hu
  have hfn : ‖scalar μ F‖ ≤ C * g := by
    have hf : sqNorm μ F ≤ ENNReal.ofReal ((C * g) ^ 2) :=
      (forceNorm h5 mass g hg k hX).trans_le hforce
    rw [scalarNorm (hlf r hr).1, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hf
    exact le_of_sq_le_sq hf (mul_nonneg hC.le hg.le)
  let w (u : ℝ) := scalar μ (W u)
  let d (u : ℝ) := grad μ (G u) - grad μ (fun _ => waveCoeff k)
  let s (u : ℝ) := (u ^ 2)⁻¹
  have hmass : s r ≤ s t := inv_anti₀ (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le htr 2)
  have hsr : 0 < s r := inv_pos.mpr (sq_pos_of_pos hr)
  have hnorm (u : ℝ) (hu : 0 < u) : sqNorm μ (W u) = ENNReal.ofReal (‖w u‖ ^ 2) :=
    scalarNorm (nonlinearMemLp hX (h u hu).2.1.1)
  have hwbound : ‖w r‖ ≤ ‖scalar μ F‖ * r ^ 2 := by
    have hd := torusDensity h5 mass g hg (L := L)
    let K := waveResolvent mass g k hd (s r)
    have hw : w r = K (-scalar μ F) := waveResponse_resolvent h2 mass g hg k hd h hr
    have hK : ‖K‖ ≤ r ^ 2 := by
      simpa only [s, inv_inv] using waveResolvent_norm mass g k hd hsr
    rw [hw, mul_comm, ← norm_neg (scalar μ F)]
    exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have ha := energyAt hX hpos h (scalar μ F) r hr (hlf r hr).2
  obtain ⟨_, hinc⟩ := centeredEnergy (responseForm hX hpos h) hr ht hsr.le hmass
  have hinc' : ‖d r - d t‖ ^ 2 ≤ α r - α t := by
    change ‖d r - d t‖ ^ 2 ≤ (α r - 1) - (α t - 1) at hinc
    linarith only [hinc]
  have he : α r - α t = (s t - s r) * (⟪w t, w r⟫_ℂ).re := by
    have he := scalarResolventIdentity (responseForm hX hpos h) hr ht
    change (α r - 1) - (α t - 1) = (s t - s r) * (⟪w t, w r⟫_ℂ).re at he
    linear_combination he
  have hdiff : ‖w r - w t‖ ≤ (s t - s r) * ‖w t‖ / s r := by
    have hh := resolventDifference (responseForm hX hpos h) hr ht hsr
    change ‖w r - w t‖ ≤ |s t - s r| * ‖w t‖ / s r at hh
    rwa [abs_of_nonneg (sub_nonneg.mpr hmass)] at hh
  have hratio' : ‖w r‖ ≤ (r / t) ^ 2 * ‖w t‖ := by
    calc
      ‖w r‖ = ‖w r - w t + w t‖ := by rw [sub_add_cancel]
      _ ≤ ‖w r - w t‖ + ‖w t‖ := norm_add_le _ _
      _ ≤ (s t - s r) * ‖w t‖ / s r + ‖w t‖ := add_le_add_left hdiff _
      _ = _ := by
        dsimp only [s]
        field_simp
        ring
  have hα : α t ≤ α r := sub_nonneg.mp ((sq_nonneg _).trans hinc')
  have hα1 : 1 ≤ α r := sub_nonneg.mp ((sq_nonneg _).trans ha.2.1)
  have hGr := (h r hr).2.1.2.1
  have hGt := (h t ht).2.1.2.1
  have hDX (i : TorusSite L) : MemLp (fun _ : TorusField L => waveCoeff k i) 2 μ := memLp_const _
  change sqNorm μ (W r) ≤ ENNReal.ofReal ((B * g * r ^ 2) ^ 2) ∧
    sqNorm μ (W r) ≤ ENNReal.ofReal ((r / t) ^ 4) * sqNorm μ (W t) ∧
    sqNormField μ (fun φ x => G r φ x - G t φ x) ≤ ENNReal.ofReal (α r - α t) ∧
    α t ≤ α r ∧ α r - α t ≤ ((r / t) ^ 2 - 1) * (sqNorm μ (W t)).toReal / t ^ 2 ∧
    1 ≤ α r ∧ sqNormField μ (fun φ x => G r φ x - waveCoeff k x) ≤ ENNReal.ofReal (α r - 1) ∧
    α r - 1 ≤ B * g ^ 2 * r ^ 2
  refine ⟨?_, ?_, ?_, hα, ?_, hα1, ?_, ?_⟩
  · rw [hnorm r hr]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hwbound.trans
      (mul_le_mul_of_nonneg_right (hfn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg.le))
        (sq_nonneg r))) 2)
  · rw [hnorm r hr, hnorm t ht, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) hratio' 2
  · have hh (i : TorusSite L) : MemLp (fun φ => G r φ i - G t φ i) 2 μ := (hGr i).sub (hGt i)
    rw [gradNorm hh, gradSub hGr hGt]
    have hd : grad μ (G r) - grad μ (G t) = d r - d t := by dsimp only [d]; abel
    rw [hd]
    exact ENNReal.ofReal_le_ofReal hinc'
  · rw [hnorm t ht, ENNReal.toReal_ofReal (sq_nonneg _), he]
    calc
      _ ≤ (s t - s r) * (‖w t‖ * ‖w r‖) :=
        mul_le_mul_of_nonneg_left (re_inner_le_norm (𝕜 := ℂ) _ _) (sub_nonneg.mpr hmass)
      _ ≤ (s t - s r) * (‖w t‖ * ((r / t) ^ 2 * ‖w t‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio' (norm_nonneg _))
          (sub_nonneg.mpr hmass)
      _ = ((r / t) ^ 2 - 1) * ‖w t‖ ^ 2 / t ^ 2 := by
        dsimp only [s]
        field_simp
  · have hh (i : TorusSite L) : MemLp (fun φ => G r φ i - waveCoeff k i) 2 μ := (hGr i).sub (hDX i)
    rw [gradNorm hh, gradSub hGr hDX]
    exact ENNReal.ofReal_le_ofReal ha.2.1
  · calc
      _ ≤ ‖scalar μ F‖ ^ 2 * r ^ 2 := ha.2.2
      _ ≤ (C * g) ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfn 2) (sq_nonneg _)
      _ ≤ B * g ^ 2 * r ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
          (sq_nonneg _)

end Phi44.Proofs.S12Spectral
