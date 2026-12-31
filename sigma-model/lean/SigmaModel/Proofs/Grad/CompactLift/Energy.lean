module

public import SigmaModel.Proofs.Grad.CompactLift.Approx
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# GradCompactLift: the energy identity of a weak solution

A locally square integrable weak solution of the homogeneous vector equation, square
integrable for the Gibbs weight, is closed and coclosed. No convexity is used: this is
the Bochner identity with a cutoff. It enters the uniqueness of the response of
P2:L3184–3188.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace SigmaModel.GradCompactLift

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option hygiene false in
local notation "X" => EuclidCoords ι d
set_option hygiene false in
local notation "κ" => EuclidCoord ι d
local notation "∂" => Bg.coordDeriv

variable {b : ℝ} {W : X → ℝ} {δ : κ → X → ℝ} {D : κ → κ → X → ℝ}

/-! ## Weighted integrals with compact supports -/

omit [DecidableEq ι] in
/-- A continuous coefficient keeps an `L²` limit with a common compact support. -/
theorem L2Tendsto.coeff_compact {f : ℕ → X → ℝ} {g c : X → ℝ} (h : L2Tendsto volume f g)
    (hc : Continuous c) {K : Set X} (hK : IsCompact K) (hf : ∀ n z, z ∉ K → f n z = 0)
    (hg : ∀ z, z ∉ K → g z = 0) :
    L2Tendsto volume (fun n z => c z * f n z) (fun z => c z * g z) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have h' := h.coeff (c := K.indicator c)
    (hc.aestronglyMeasurable.indicator hK.measurableSet) (M := |M|) fun z => by
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz]
        exact (show |c z| ≤ M from hM z hz).trans (le_abs_self M)
      · rw [indicator_of_notMem hz, abs_zero]
        exact abs_nonneg M
  have he (u : X → ℝ) (hu : ∀ z, z ∉ K → u z = 0) :
      (fun z => K.indicator c z * u z) = fun z => c z * u z := by
    funext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
    · rw [hu z hz, mul_zero, mul_zero]
  have he1 : (fun n z => K.indicator c z * f n z) = fun n z => c z * f n z :=
    funext fun n => he (f n) (hf n)
  rw [he1, he g hg] at h'
  exact h'

theorem coordDeriv_zero_off {f : X → ℝ} {K : Set X} (hK : IsClosed K)
    (hf : ∀ z, z ∉ K → f z = 0) (a : κ) : ∀ z, z ∉ K → ∂ a f z = 0 := by
  intro z hz
  have h : f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hz] with y hy using hf y hy
  unfold Bg.coordDeriv
  rw [h.fderiv_eq]
  simp

/-! ## The Bochner identity for smooth compact fields -/

private noncomputable def adj (b : ℝ) (W : X → ℝ) (a : κ) (g : X → ℝ) (z : X) : ℝ :=
  -∂ a g z + b * ∂ a W z * g z

omit [DecidableEq ι] in
private theorem weight_smooth (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (weight b W) :=
  (contDiff_const.mul hW).exp

private theorem weight_deriv (hW : ContDiff ℝ ∞ W) (a : κ) (z : X) :
    ∂ a (weight b W) z = -b * ∂ a W z * weight b W z := by
  have hg := (hW.differentiable (by simp) z).hasFDerivAt
  have he := (hg.const_mul (-b)).exp
  change fderiv ℝ (weight b W) z (Pi.single a 1) = _
  unfold weight
  rw [he.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [← Bg.coordDeriv]
  ring

private theorem weighted_ibp (hW : ContDiff ℝ ∞ W) {f g : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (a : κ) :
    ∫ z, weight b W z * (∂ a f z * g z) = ∫ z, weight b W z * (f z * adj b W a g z) := by
  have hρ := weight_smooth (b := b) hW
  let G : X → ℝ := fun z => weight b W z * g z
  have hG : ContDiff ℝ ∞ G := hρ.mul hg
  have hGc : HasCompactSupport G := hgc.mul_left
  have i1 : Integrable (fun z => ∂ a f z * G z) :=
    ((contDiff_coordDeriv hf a).continuous.mul hG.continuous).integrable_of_hasCompactSupport
      hGc.mul_left
  have i2 : Integrable (fun z => f z * ∂ a G z) :=
    (hf.continuous.mul (contDiff_coordDeriv hG a).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordDeriv hGc a).mul_left
  have i3 : Integrable (fun z => f z * G z) :=
    (hf.continuous.mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := G)
    (v := Pi.single a 1) i1 i2 i3 (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hG.differentiable (by simp) x)
  change ∫ z, f z * ∂ a G z = -∫ z, ∂ a f z * G z at h
  have hGd (z : X) : ∂ a G z = -(weight b W z * adj b W a g z) := by
    rw [coordDeriv_mul (hρ.differentiable (by simp) z) (hg.differentiable (by simp) z),
      weight_deriv hW]
    simp only [adj]
    ring
  simp only [hGd] at h
  have h1 : (fun z => f z * -(weight b W z * adj b W a g z)) =
      fun z => -(weight b W z * (f z * adj b W a g z)) := by
    funext z
    ring
  rw [h1, integral_neg, neg_inj] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [G]
  ring

private theorem coordDeriv_comm {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (a c : κ) (z : X) :
    ∂ a (∂ c f) z = ∂ c (∂ a f) z := by
  have hsymm : IsSymmSndFDerivAt ℝ f z :=
    (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
  have he (u v : κ) : ∂ u (∂ v f) z = fderiv ℝ (fderiv ℝ f) z (Pi.single u 1) (Pi.single v 1) := by
    unfold Bg.coordDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he]
  exact hsymm _ _

private theorem bochner (hW : ContDiff ℝ ∞ W) {w : κ → X → ℝ} (hw : ∀ c, ContDiff ℝ ∞ (w c))
    (hwc : ∀ c, HasCompactSupport (w c)) :
    ∫ z, weight b W z * ((∑ c, ∑ a, ∂ a (w c) z ^ 2) +
        b * ∑ c, ∑ a, ∂ a (∂ c W) z * w a z * w c z) =
      ∫ z, weight b W z * ((∑ a, adj b W a (w a) z) ^ 2 +
        (1 / 2) * ∑ c, ∑ a, (∂ a (w c) z - ∂ c (w a) z) ^ 2) := by
  have hρ : Continuous (weight b W) := (weight_smooth hW).continuous
  have hdW (a : κ) : ContDiff ℝ ∞ (∂ a W) := contDiff_coordDeriv hW a
  have hdw (a c : κ) : ContDiff ℝ ∞ (∂ a (w c)) := contDiff_coordDeriv (hw c) a
  have hdwc (a c : κ) : HasCompactSupport (∂ a (w c)) := hasCompactSupport_coordDeriv (hwc c) a
  have hadj (a : κ) : ContDiff ℝ ∞ (adj b W a (w a)) :=
    (hdw a a).neg.add ((contDiff_const.mul (hdW a)).mul (hw a))
  let S : X → ℝ := fun z => ∑ a, adj b W a (w a) z
  have hS : ContDiff ℝ ∞ S := ContDiff.sum fun a _ => hadj a
  have int {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
      Integrable (fun z => weight b W z * f z) :=
    (hρ.mul hf).integrable_of_hasCompactSupport hfc.mul_left
  -- the three kinds of terms
  have i1 (c a : κ) : Integrable (fun z => weight b W z * (∂ a (w c) z * ∂ a (w c) z)) :=
    int ((hdw a c).continuous.mul (hdw a c).continuous) (hdwc a c).mul_left
  have i2 (c a : κ) : Integrable (fun z => weight b W z * (∂ c (w a) z * ∂ a (w c) z)) :=
    int ((hdw c a).continuous.mul (hdw a c).continuous) (hdwc a c).mul_left
  have i3 (c a : κ) :
      Integrable (fun z => weight b W z * (∂ a (∂ c W) z * w a z * w c z)) :=
    int (((contDiff_coordDeriv (hdW c) a).continuous.mul (hw a).continuous).mul
      (hw c).continuous) (hwc c).mul_left
  -- the square of the adjoint divergence
  have hsq : ∫ z, weight b W z * S z ^ 2 =
      ∑ a, ∑ c, ((∫ z, weight b W z * (∂ c (w a) z * ∂ a (w c) z)) +
        b * ∫ z, weight b W z * (∂ a (∂ c W) z * w a z * w c z)) := by
    have h1 : ∫ z, weight b W z * S z ^ 2 = ∑ a, ∫ z, weight b W z * (∂ a S z * w a z) := by
      have he : (fun z => weight b W z * S z ^ 2) =
          fun z => ∑ a, weight b W z * (S z * adj b W a (w a) z) := by
        funext z
        rw [← Finset.mul_sum, ← Finset.mul_sum, sq]
      rw [he, integral_finsetSum]
      · exact Finset.sum_congr rfl fun a _ => (weighted_ibp hW hS (hw a) (hwc a) a).symm
      · intro a _
        refine int (hS.continuous.mul (hadj a).continuous) ?_
        exact ((((hdwc a a).comp_left (g := Neg.neg) neg_zero).add ((hwc a).mul_left)).mul_left)
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hSd (z : X) : ∂ a S z =
        ∑ c, (adj b W c (∂ a (w c)) z + b * ∂ a (∂ c W) z * w c z) := by
      have hsum : ∂ a S z = ∑ c, ∂ a (adj b W c (w c)) z := by
        unfold Bg.coordDeriv
        change fderiv ℝ (fun z => ∑ c, adj b W c (w c) z) z _ = _
        rw [fderiv_fun_sum fun c _ => (hadj c).differentiable (by simp) z, sum_apply]
      rw [hsum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hA : DifferentiableAt ℝ (∂ c (w c)) z := (hdw c c).differentiable (by simp) z
      have hB : DifferentiableAt ℝ (fun z => b * ∂ c W z) z :=
        ((hdW c).differentiable (by simp) z).const_mul b
      have hC : DifferentiableAt ℝ (w c) z := (hw c).differentiable (by simp) z
      have hsplit : ∂ a (adj b W c (w c)) z =
          -∂ a (∂ c (w c)) z + ∂ a (fun z => b * ∂ c W z * w c z) z := by
        change fderiv ℝ (fun z => -∂ c (w c) z + b * ∂ c W z * w c z) z (Pi.single a 1) = _
        rw [(hA.hasFDerivAt.fun_neg.fun_add (hB.fun_mul hC).hasFDerivAt).fderiv]
        rfl
      have hconst : ∂ a (fun z => b * ∂ c W z) z = b * ∂ a (∂ c W) z := by
        change fderiv ℝ (fun z => b * ∂ c W z) z (Pi.single a 1) = _
        rw [(((hdW c).differentiable (by simp) z).hasFDerivAt.const_mul b).fderiv]
        rfl
      rw [hsplit, coordDeriv_mul hB hC, hconst, coordDeriv_comm (hw c)]
      simp only [adj]
      ring
    have j1 (c : κ) : Integrable (fun z => weight b W z * (adj b W c (∂ a (w c)) z * w a z)) := by
      have hc : Continuous (adj b W c (∂ a (w c))) :=
        ((contDiff_coordDeriv (hdw a c) c).continuous.neg).add
          ((continuous_const.mul (hdW c).continuous).mul (hdw a c).continuous)
      exact int (hc.mul (hw a).continuous) (hwc a).mul_left
    have j2 (c : κ) : Integrable
        (fun z => b * (weight b W z * (∂ a (∂ c W) z * w a z * w c z))) := (i3 c a).const_mul b
    have he : (fun z => weight b W z * (∂ a S z * w a z)) = fun z => ∑ c,
        (weight b W z * (adj b W c (∂ a (w c)) z * w a z) +
          b * (weight b W z * (∂ a (∂ c W) z * w a z * w c z))) := by
      funext z
      rw [hSd, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [he, integral_finsetSum _ (f := fun c z =>
      weight b W z * (adj b W c (∂ a (w c)) z * w a z) +
        b * (weight b W z * (∂ a (∂ c W) z * w a z * w c z)))
      fun c _ => (j1 c).add (j2 c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_add (j1 c) (j2 c), integral_const_mul]
    congr 1
    rw [weighted_ibp hW (hw a) (hdw a c) (hdwc a c) c]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ring
  -- assemble
  have hL : ∫ z, weight b W z * ((∑ c, ∑ a, ∂ a (w c) z ^ 2) +
        b * ∑ c, ∑ a, ∂ a (∂ c W) z * w a z * w c z) =
      (∑ c, ∑ a, ∫ z, weight b W z * (∂ a (w c) z * ∂ a (w c) z)) +
        b * ∑ c, ∑ a, ∫ z, weight b W z * (∂ a (∂ c W) z * w a z * w c z) := by
    have he : (fun z => weight b W z * ((∑ c, ∑ a, ∂ a (w c) z ^ 2) +
        b * ∑ c, ∑ a, ∂ a (∂ c W) z * w a z * w c z)) = fun z => ∑ c, ∑ a,
        (weight b W z * (∂ a (w c) z * ∂ a (w c) z) +
          b * (weight b W z * (∂ a (∂ c W) z * w a z * w c z))) := by
      funext z
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
    have i13 (c a : κ) : Integrable
        (fun z => weight b W z * (∂ a (w c) z * ∂ a (w c) z) +
          b * (weight b W z * (∂ a (∂ c W) z * w a z * w c z))) :=
      (i1 c a).add ((i3 c a).const_mul b)
    rw [he, integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => i13 c a]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun a _ => i13 c a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_add (i1 c a) ((i3 c a).const_mul b), integral_const_mul]
  have hR : ∫ z, weight b W z * (S z ^ 2 +
        (1 / 2) * ∑ c, ∑ a, (∂ a (w c) z - ∂ c (w a) z) ^ 2) =
      (∫ z, weight b W z * S z ^ 2) +
        ((∑ c, ∑ a, ∫ z, weight b W z * (∂ a (w c) z * ∂ a (w c) z)) -
          ∑ c, ∑ a, ∫ z, weight b W z * (∂ c (w a) z * ∂ a (w c) z)) := by
    have j0 : Integrable (fun z => weight b W z * S z ^ 2) := by
      refine int (hS.continuous.pow 2) (HasCompactSupport.intro
        (isCompact_iUnion fun a => (hwc a).isCompact) fun z hz => ?_)
      have h0 : S z = 0 := Finset.sum_eq_zero fun a _ => by
        have ha : z ∉ tsupport (w a) := fun h => hz (mem_iUnion.mpr ⟨a, h⟩)
        simp only [adj, coordDeriv_eq_zero_of_notMem ha, image_eq_zero_of_notMem_tsupport ha,
          neg_zero, mul_zero, add_zero]
      change S z ^ 2 = 0
      rw [h0, zero_pow two_ne_zero]
    have i12 (c a : κ) : Integrable (fun z => weight b W z * (∂ a (w c) z * ∂ a (w c) z) -
        weight b W z * (∂ c (w a) z * ∂ a (w c) z)) := (i1 c a).sub (i2 c a)
    have j1 : Integrable (fun z => ∑ c, ∑ a, (weight b W z * (∂ a (w c) z * ∂ a (w c) z) -
        weight b W z * (∂ c (w a) z * ∂ a (w c) z))) :=
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => i12 c a
    have hhalf (z : X) : (1 / 2) * ∑ c, ∑ a, (∂ a (w c) z - ∂ c (w a) z) ^ 2 =
        ∑ c, ∑ a, (∂ a (w c) z * ∂ a (w c) z - ∂ c (w a) z * ∂ a (w c) z) := by
      have hsw : ∑ c, ∑ a, ∂ c (w a) z ^ 2 = ∑ c, ∑ a, ∂ a (w c) z ^ 2 := Finset.sum_comm
      have he : ∑ c, ∑ a, (∂ a (w c) z - ∂ c (w a) z) ^ 2 =
          (∑ c, ∑ a, ∂ a (w c) z ^ 2) + (∑ c, ∑ a, ∂ c (w a) z ^ 2) -
            2 * ∑ c, ∑ a, ∂ c (w a) z * ∂ a (w c) z := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      rw [he, hsw]
      simp only [Finset.sum_sub_distrib, ← sq]
      ring
    have he : (fun z => weight b W z * (S z ^ 2 +
        (1 / 2) * ∑ c, ∑ a, (∂ a (w c) z - ∂ c (w a) z) ^ 2)) = fun z =>
        weight b W z * S z ^ 2 + ∑ c, ∑ a, (weight b W z * (∂ a (w c) z * ∂ a (w c) z) -
          weight b W z * (∂ c (w a) z * ∂ a (w c) z)) := by
      funext z
      rw [mul_add, hhalf]
      simp only [Finset.mul_sum, mul_sub]
    rw [he, integral_add j0 j1]
    congr 1
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => i12 c a,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun a _ => i12 c a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => integral_sub (i1 c a) (i2 c a)
  change _ = ∫ z, weight b W z * (S z ^ 2 +
    (1 / 2) * ∑ c, ∑ a, (∂ a (w c) z - ∂ c (w a) z) ^ 2)
  rw [hL, hR, hsq]
  have hcomm : ∑ a, ∑ c, ((∫ z, weight b W z * (∂ c (w a) z * ∂ a (w c) z)) +
        b * ∫ z, weight b W z * (∂ a (∂ c W) z * w a z * w c z)) =
      (∑ c, ∑ a, ∫ z, weight b W z * (∂ c (w a) z * ∂ a (w c) z)) +
        b * ∑ c, ∑ a, ∫ z, weight b W z * (∂ a (∂ c W) z * w a z * w c z) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hcomm]
  ring

/-! ## The energy identity of a cutoff -/

private theorem energy (h : HomSol b W δ D) {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∫ z, weight b W z * ((-∑ a, (χ z * D a a z + ∂ a χ z * δ a z) +
          b * ∑ a, ∂ a W z * (χ z * δ a z)) ^ 2 +
        (1 / 2) * ∑ c, ∑ a, ((χ z * D c a z + ∂ a χ z * δ c z) -
          (χ z * D a c z + ∂ c χ z * δ a z)) ^ 2) =
      ∫ z, weight b W z * ∑ c, ∑ a, (∂ a χ z * δ c z) ^ 2 := by
  obtain ⟨w, K, hK, hχK, hw, hw0, hlim, hdlim⟩ := exists_approx h hχ hc
  have hwc (n : ℕ) (c : κ) : HasCompactSupport (w n c) :=
    HasCompactSupport.intro hK (hw0 n c)
  have hρ : Continuous (weight b W) := (weight_smooth h.smooth).continuous
  have hdW (a : κ) : Continuous (∂ a W) := (contDiff_coordDeriv h.smooth a).continuous
  have hH (c a : κ) : Continuous (∂ a (∂ c W)) :=
    (contDiff_coordDeriv (contDiff_coordDeriv h.smooth c) a).continuous
  have hχ0 : ∀ z, z ∉ K → χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h' => hz (hχK h')
  have hχ'0 (a : κ) : ∀ z, z ∉ K → ∂ a χ z = 0 := fun z hz =>
    coordDeriv_eq_zero_of_notMem (fun h' => hz (hχK h')) a
  let u : κ → X → ℝ := fun c z => χ z * δ c z
  let du : κ → κ → X → ℝ := fun c a z => χ z * D c a z + ∂ a χ z * δ c z
  have hu0 (c : κ) : ∀ z, z ∉ K → u c z = 0 := fun z hz => by simp [u, hχ0 z hz]
  have hdu0 (c a : κ) : ∀ z, z ∉ K → du c a z = 0 := fun z hz => by
    simp [du, hχ0 z hz, hχ'0 a z hz]
  have hdw0 (n : ℕ) (c a : κ) : ∀ z, z ∉ K → ∂ a (w n c) z = 0 :=
    coordDeriv_zero_off hK.isClosed (hw0 n c) a
  -- limits of the basic products
  have T {f f' : ℕ → X → ℝ} {g g' c : X → ℝ} (hf : L2Tendsto volume f g)
      (hf' : L2Tendsto volume f' g') (hcc : Continuous c) (h0 : ∀ n z, z ∉ K → f n z = 0)
      (h0' : ∀ z, z ∉ K → g z = 0) :
      Tendsto (fun n => ∫ z, c z * f n z * f' n z) atTop (𝓝 (∫ z, c z * g z * g' z)) :=
    (hf.coeff_compact hcc hK h0 h0').integral_mul hf'
  have I {f g c : X → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hcc : Continuous c)
      (h0 : ∀ z, z ∉ K → f z = 0) : Integrable (fun z => c z * f z * g z) := by
    have h1 := (l2Tendsto_const hf).coeff_compact hcc hK (fun _ => h0) h0
    exact L2Tendsto.integrable_mul h1.memLim hg
  have hu (c : κ) : MemLp (u c) 2 volume := (hlim c).memLim
  have hdu (c a : κ) : MemLp (du c a) 2 volume := (hdlim c a).memLim
  -- the two sides of the Bochner identity
  have tA (c a : κ) : Tendsto (fun n => ∫ z, weight b W z * ∂ a (w n c) z * ∂ a (w n c) z)
      atTop (𝓝 (∫ z, weight b W z * du c a z * du c a z)) :=
    T (hdlim c a) (hdlim c a) hρ (fun n => hdw0 n c a) (hdu0 c a)
  have tB (c a : κ) : Tendsto
      (fun n => ∫ z, (weight b W z * ∂ a (∂ c W) z) * w n a z * w n c z) atTop
      (𝓝 (∫ z, (weight b W z * ∂ a (∂ c W) z) * u a z * u c z)) :=
    T (hlim a) (hlim c) (hρ.mul (hH c a)) (fun n => hw0 n a) (hu0 a)
  let S : ℕ → X → ℝ := fun n z => ∑ a, (-∂ a (w n a) z + b * (∂ a W z * w n a z))
  let S0 : X → ℝ := fun z => ∑ a, (-du a a z + b * (∂ a W z * u a z))
  have hS : L2Tendsto volume S S0 := by
    refine l2Tendsto_sum _ fun a _ => ?_
    have h1 := (hdlim a a).const_mul (-1)
    have h2 := ((hlim a).coeff_compact (hdW a) hK (fun n => hw0 n a) (hu0 a)).const_mul b
    simpa only [neg_one_mul] using h1.add h2
  have hS0K : ∀ z, z ∉ K → S0 z = 0 := fun z hz => by
    simp [S0, hdu0 _ _ z hz, hu0 _ z hz]
  have hSK (n : ℕ) : ∀ z, z ∉ K → S n z = 0 := fun z hz => by
    simp [S, hdw0 n _ _ z hz, hw0 n _ z hz]
  have tS : Tendsto (fun n => ∫ z, weight b W z * S n z * S n z) atTop
      (𝓝 (∫ z, weight b W z * S0 z * S0 z)) := T hS hS hρ hSK hS0K
  have hR (c a : κ) : L2Tendsto volume (fun n z => ∂ a (w n c) z - ∂ c (w n a) z)
      (fun z => du c a z - du a c z) := (hdlim c a).sub (hdlim a c)
  have tR (c a : κ) : Tendsto (fun n => ∫ z, weight b W z *
        (∂ a (w n c) z - ∂ c (w n a) z) * (∂ a (w n c) z - ∂ c (w n a) z)) atTop
      (𝓝 (∫ z, weight b W z * (du c a z - du a c z) * (du c a z - du a c z))) :=
    T (hR c a) (hR c a) hρ (fun n z hz => by rw [hdw0 n c a z hz, hdw0 n a c z hz, sub_zero])
      (fun z hz => by rw [hdu0 c a z hz, hdu0 a c z hz, sub_zero])
  -- integrability of the smooth and limit products
  have Is (n : ℕ) {f g c : X → ℝ} (hf : Continuous f) (hfK : ∀ z, z ∉ K → f z = 0)
      (hg : Continuous g) (hcc : Continuous c) : Integrable (fun z => c z * f z * g z) :=
    ((hcc.mul hf).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz => by
        change c z * f z * g z = 0
        rw [hfK z hz, mul_zero, zero_mul])
  have hwcont (n : ℕ) (c : κ) : Continuous (w n c) := (hw n c).continuous
  have hdwcont (n : ℕ) (c a : κ) : Continuous (∂ a (w n c)) :=
    (contDiff_coordDeriv (hw n c) a).continuous
  have hScont (n : ℕ) : Continuous (S n) := continuous_finsetSum _ fun a _ =>
    ((hdwcont n a a).neg).add (continuous_const.mul ((hdW a).mul (hwcont n a)))
  have splitL {f g : κ → κ → X → ℝ} (hf : ∀ c a, Integrable (f c a))
      (hg : ∀ c a, Integrable (g c a)) (k : ℝ) :
      ∫ z, ((∑ c, ∑ a, f c a z) + k * ∑ c, ∑ a, g c a z) =
        (∑ c, ∑ a, ∫ z, f c a z) + k * ∑ c, ∑ a, ∫ z, g c a z := by
    have hs {f : κ → κ → X → ℝ} (hf : ∀ c a, Integrable (f c a)) :
        Integrable (fun z => ∑ c, ∑ a, f c a z) ∧
          ∫ z, ∑ c, ∑ a, f c a z = ∑ c, ∑ a, ∫ z, f c a z := by
      refine ⟨integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => hf c a, ?_⟩
      rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => hf c a]
      exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun a _ => hf c a
    rw [integral_add (hs hf).1 ((hs hg).1.const_mul k), integral_const_mul, (hs hf).2, (hs hg).2]
  have hseq (n : ℕ) :
      (∑ c, ∑ a, ∫ z, weight b W z * ∂ a (w n c) z * ∂ a (w n c) z) +
          b * ∑ c, ∑ a, ∫ z, (weight b W z * ∂ a (∂ c W) z) * w n a z * w n c z =
        (∫ z, weight b W z * S n z * S n z) +
          (1 / 2) * ∑ c, ∑ a, ∫ z, weight b W z *
            (∂ a (w n c) z - ∂ c (w n a) z) * (∂ a (w n c) z - ∂ c (w n a) z) := by
    have hA (c a : κ) := Is n (g := ∂ a (w n c)) (c := weight b W) (hdwcont n c a)
      (hdw0 n c a) (hdwcont n c a) hρ
    have hB (c a : κ) := Is n (g := w n c) (c := fun z => weight b W z * ∂ a (∂ c W) z)
      (hwcont n a) (hw0 n a) (hwcont n c) (hρ.mul (hH c a))
    have hSS := Is n (g := S n) (c := weight b W) (hScont n) (hSK n) (hScont n) hρ
    have hRR (c a : κ) := Is n (f := fun z => ∂ a (w n c) z - ∂ c (w n a) z)
      (g := fun z => ∂ a (w n c) z - ∂ c (w n a) z) (c := weight b W)
      ((hdwcont n c a).sub (hdwcont n a c))
      (fun z hz => by rw [hdw0 n c a z hz, hdw0 n a c z hz, sub_zero])
      ((hdwcont n c a).sub (hdwcont n a c)) hρ
    have h1 := bochner (b := b) h.smooth (hw n) (hwc n)
    have e1 : (∫ z, weight b W z * ((∑ c, ∑ a, ∂ a (w n c) z ^ 2) +
          b * ∑ c, ∑ a, ∂ a (∂ c W) z * w n a z * w n c z)) =
        ∫ z, ((∑ c, ∑ a, weight b W z * ∂ a (w n c) z * ∂ a (w n c) z) +
          b * ∑ c, ∑ a, (weight b W z * ∂ a (∂ c W) z) * w n a z * w n c z) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [mul_add, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
    have hAdj : ∀ z, (∑ a, adj b W a (w n a) z) = S n z := fun z =>
      Finset.sum_congr rfl fun a _ => by simp only [adj]; ring
    have e2 : (∫ z, weight b W z * ((∑ a, adj b W a (w n a) z) ^ 2 +
          (1 / 2) * ∑ c, ∑ a, (∂ a (w n c) z - ∂ c (w n a) z) ^ 2)) =
        (∫ z, weight b W z * S n z * S n z) + (1 / 2) * ∑ c, ∑ a, ∫ z, weight b W z *
            (∂ a (w n c) z - ∂ c (w n a) z) * (∂ a (w n c) z - ∂ c (w n a) z) := by
      have hs : Integrable (fun z => ∑ c, ∑ a, weight b W z *
          (∂ a (w n c) z - ∂ c (w n a) z) * (∂ a (w n c) z - ∂ c (w n a) z)) :=
        integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => hRR c a
      have he : (fun z => weight b W z * ((∑ a, adj b W a (w n a) z) ^ 2 +
          (1 / 2) * ∑ c, ∑ a, (∂ a (w n c) z - ∂ c (w n a) z) ^ 2)) = fun z =>
          weight b W z * S n z * S n z + (1 / 2) * ∑ c, ∑ a, weight b W z *
            (∂ a (w n c) z - ∂ c (w n a) z) * (∂ a (w n c) z - ∂ c (w n a) z) := by
        funext z
        rw [hAdj, mul_add, mul_left_comm (weight b W z), sq, ← mul_assoc]
        simp only [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      rw [he, integral_add hSS (hs.const_mul _), integral_const_mul,
        integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => hRR c a]
      congr 2
      exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun a _ => hRR c a
    rw [e1, e2, splitL hA hB] at h1
    exact h1
  have hlimit : (∑ c, ∑ a, ∫ z, weight b W z * du c a z * du c a z) +
        b * ∑ c, ∑ a, ∫ z, (weight b W z * ∂ a (∂ c W) z) * u a z * u c z =
      (∫ z, weight b W z * S0 z * S0 z) + (1 / 2) * ∑ c, ∑ a, ∫ z, weight b W z *
        (du c a z - du a c z) * (du c a z - du a c z) := by
    have h1 := (tendsto_finsetSum Finset.univ fun c _ =>
        tendsto_finsetSum Finset.univ fun a _ => tA c a).add
      ((tendsto_finsetSum Finset.univ fun c _ =>
        tendsto_finsetSum Finset.univ fun a _ => tB c a).const_mul b)
    have h2 := tS.add ((tendsto_finsetSum Finset.univ fun c _ =>
        tendsto_finsetSum Finset.univ fun a _ => tR c a).const_mul (1 / 2))
    exact tendsto_nhds_unique (h1.congr hseq) h2
  -- the weak equation
  have hχd (a : κ) : Continuous (∂ a χ) := (contDiff_coordDeriv hχ a).continuous
  have hχD (c a : κ) : MemLp (fun z => χ z * D c a z) 2 volume :=
    h.memD c a χ hχ.continuous hc
  have hχ'D (c a : κ) : MemLp (fun z => ∂ a χ z * D c a z) 2 volume :=
    h.memD c a _ (hχd a) (hasCompactSupport_coordDeriv hc a)
  have hb0 : b ≠ 0 := h.pos.ne'
  have heq : (∑ c, ∑ a, ((∫ z, (b⁻¹ * weight b W z) * du c a z * (χ z * D c a z)) +
        (∫ z, (b⁻¹ * weight b W z) * u c z * (∂ a χ z * D c a z)) +
        ∫ z, (weight b W z * ∂ a (∂ c W) z) * u c z * u a z)) = 0 := by
    have t1 (c a : κ) := T (c := fun z => b⁻¹ * weight b W z) (hdlim c a)
      (l2Tendsto_const (hχD c a)) (continuous_const.mul hρ) (fun n => hdw0 n c a) (hdu0 c a)
    have t2 (c a : κ) := T (c := fun z => b⁻¹ * weight b W z) (hlim c)
      (l2Tendsto_const (hχ'D c a)) (continuous_const.mul hρ) (fun n => hw0 n c) (hu0 c)
    have t3 (c a : κ) := T (c := fun z => weight b W z * ∂ a (∂ c W) z) (hlim c)
      (l2Tendsto_const (hu a)) (hρ.mul (hH c a)) (fun n => hw0 n c) (hu0 c)
    have hlim' := tendsto_finsetSum Finset.univ fun c _ =>
      tendsto_finsetSum Finset.univ fun a _ => ((t1 c a).add (t2 c a)).add (t3 c a)
    refine tendsto_nhds_unique hlim' (tendsto_const_nhds.congr fun n => ?_)
    have hv := h.eq (fun c z => χ z * w n c z) (fun c => hχ.mul (hw n c))
      (fun c => hc.mul_right)
    have i1 (c a : κ) := I (f := ∂ a (w n c)) (g := fun z => χ z * D c a z)
      (c := fun z => b⁻¹ * weight b W z)
      ((hdlim c a).mem n) (hχD c a) (continuous_const.mul hρ) (hdw0 n c a)
    have i2 (c a : κ) := I (f := w n c) (g := fun z => ∂ a χ z * D c a z)
      (c := fun z => b⁻¹ * weight b W z)
      ((hlim c).mem n) (hχ'D c a) (continuous_const.mul hρ) (hw0 n c)
    have i3 (c a : κ) := I (f := w n c) (g := u a)
      (c := fun z => weight b W z * ∂ a (∂ c W) z)
      ((hlim c).mem n) (hu a) (hρ.mul (hH c a)) (hw0 n c)
    have he : (fun z => weight b W z *
        (b⁻¹ * (∑ c, ∑ a, D c a z * ∂ a (fun z => χ z * w n c z) z) +
          ∑ c, ∑ a, ∂ a (∂ c W) z * δ a z * (χ z * w n c z))) = fun z =>
        ∑ c, ∑ a, ((b⁻¹ * weight b W z) * ∂ a (w n c) z * (χ z * D c a z) +
          (b⁻¹ * weight b W z) * w n c z * (∂ a χ z * D c a z) +
          (weight b W z * ∂ a (∂ c W) z) * w n c z * u a z) := by
      funext z
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      rw [coordDeriv_mul (hχ.differentiable (by simp) z) ((hw n c).differentiable (by simp) z)]
      simp only [u]
      ring
    have i12 (c a : κ) : Integrable
        (fun z => (b⁻¹ * weight b W z) * ∂ a (w n c) z * (χ z * D c a z) +
          (b⁻¹ * weight b W z) * w n c z * (∂ a χ z * D c a z)) := (i1 c a).add (i2 c a)
    have i123 (c a : κ) : Integrable
        (fun z => (b⁻¹ * weight b W z) * ∂ a (w n c) z * (χ z * D c a z) +
          (b⁻¹ * weight b W z) * w n c z * (∂ a χ z * D c a z) +
          (weight b W z * ∂ a (∂ c W) z) * w n c z * u a z) := (i12 c a).add (i3 c a)
    rw [he, integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => i123 c a] at hv
    rw [← hv]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun a _ => i123 c a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_add (i12 c a) (i3 c a), integral_add (i1 c a) (i2 c a)]
  -- the difference is the square of the gradient of the cutoff
  have hdiff : (∑ c, ∑ a, ∫ z, weight b W z * du c a z * du c a z) +
        b * ∑ c, ∑ a, ∫ z, (weight b W z * ∂ a (∂ c W) z) * u a z * u c z =
      ∫ z, weight b W z * ∑ c, ∑ a, (∂ a χ z * δ c z) ^ 2 := by
    have hv (c a : κ) : MemLp (fun z => ∂ a χ z * δ c z) 2 volume :=
      h.memδ c _ (hχd a) (hasCompactSupport_coordDeriv hc a)
    have hv0 (c a : κ) : ∀ z, z ∉ K → ∂ a χ z * δ c z = 0 := fun z hz => by
      rw [hχ'0 a z hz, zero_mul]
    have iA (c a : κ) := I (f := du c a) (g := du c a) (c := weight b W) (hdu c a) (hdu c a) hρ
      (hdu0 c a)
    have iB (c a : κ) := I (f := u a) (g := u c)
      (c := fun z => weight b W z * ∂ a (∂ c W) z) (hu a) (hu c) (hρ.mul (hH c a)) (hu0 a)
    have iC (c a : κ) := I (f := du c a) (g := fun z => χ z * D c a z)
      (c := fun z => b⁻¹ * weight b W z)
      (hdu c a) (hχD c a) (continuous_const.mul hρ) (hdu0 c a)
    have iD (c a : κ) := I (f := u c) (g := fun z => ∂ a χ z * D c a z)
      (c := fun z => b⁻¹ * weight b W z)
      (hu c) (hχ'D c a) (continuous_const.mul hρ) (hu0 c)
    have iE (c a : κ) := I (f := u c) (g := u a)
      (c := fun z => weight b W z * ∂ a (∂ c W) z) (hu c) (hu a) (hρ.mul (hH c a)) (hu0 c)
    have iV (c a : κ) : Integrable (fun z => weight b W z * (∂ a χ z * δ c z) ^ 2) := by
      refine (I (f := fun z => ∂ a χ z * δ c z) (g := fun z => ∂ a χ z * δ c z)
        (c := weight b W) (hv c a) (hv c a) hρ (hv0 c a)).congr
        (Eventually.of_forall fun z => ?_)
      ring
    have hpt (c a : κ) :
        (∫ z, weight b W z * du c a z * du c a z) +
          b * (∫ z, (weight b W z * ∂ a (∂ c W) z) * u a z * u c z) =
        (∫ z, weight b W z * (∂ a χ z * δ c z) ^ 2) +
          b * ((∫ z, (b⁻¹ * weight b W z) * du c a z * (χ z * D c a z)) +
            (∫ z, (b⁻¹ * weight b W z) * u c z * (∂ a χ z * D c a z)) +
            ∫ z, (weight b W z * ∂ a (∂ c W) z) * u c z * u a z) := by
      have iCD : Integrable (fun z => (b⁻¹ * weight b W z) * du c a z * (χ z * D c a z) +
          (b⁻¹ * weight b W z) * u c z * (∂ a χ z * D c a z)) := (iC c a).add (iD c a)
      have iCDE : Integrable (fun z => (b⁻¹ * weight b W z) * du c a z * (χ z * D c a z) +
          (b⁻¹ * weight b W z) * u c z * (∂ a χ z * D c a z) +
          (weight b W z * ∂ a (∂ c W) z) * u c z * u a z) := iCD.add (iE c a)
      rw [← integral_add (iC c a) (iD c a), ← integral_add iCD (iE c a),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add (iA c a) ((iB c a).const_mul b),
        ← integral_add (iV c a) (iCDE.const_mul b)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [du, u]
      field_simp
      ring
    have hsum : ∫ z, weight b W z * ∑ c, ∑ a, (∂ a χ z * δ c z) ^ 2 =
        ∑ c, ∑ a, ∫ z, weight b W z * (∂ a χ z * δ c z) ^ 2 := by
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => iV c a]
      exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun a _ => iV c a
    rw [hsum]
    conv_lhs => rw [Finset.mul_sum]
    simp only [Finset.mul_sum (s := Finset.univ) (a := b)]
    rw [← Finset.sum_add_distrib]
    have : ∀ c : κ, (∑ a, ∫ z, weight b W z * du c a z * du c a z) +
          ∑ a, b * ∫ z, (weight b W z * ∂ a (∂ c W) z) * u a z * u c z =
        (∑ a, ∫ z, weight b W z * (∂ a χ z * δ c z) ^ 2) +
          b * ∑ a, ((∫ z, (b⁻¹ * weight b W z) * du c a z * (χ z * D c a z)) +
            (∫ z, (b⁻¹ * weight b W z) * u c z * (∂ a χ z * D c a z)) +
            ∫ z, (weight b W z * ∂ a (∂ c W) z) * u c z * u a z) := by
      intro c
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => hpt c a
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, heq, mul_zero, add_zero]
  -- conclusion
  rw [← hdiff, hlimit]
  have iS := I (f := S0) (g := S0) (c := weight b W) hS.memLim hS.memLim hρ hS0K
  have iR (c a : κ) := I (f := fun z => du c a z - du a c z)
    (g := fun z => du c a z - du a c z) (c := weight b W) (hR c a).memLim (hR c a).memLim hρ
    (fun z hz => by rw [hdu0 c a z hz, hdu0 a c z hz, sub_zero])
  have hsR : Integrable (fun z => ∑ c, ∑ a, weight b W z *
      (du c a z - du a c z) * (du c a z - du a c z)) :=
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => iR c a
  have he : (fun z => weight b W z * ((-∑ a, (χ z * D a a z + ∂ a χ z * δ a z) +
        b * ∑ a, ∂ a W z * (χ z * δ a z)) ^ 2 +
      (1 / 2) * ∑ c, ∑ a, ((χ z * D c a z + ∂ a χ z * δ c z) -
        (χ z * D a c z + ∂ c χ z * δ a z)) ^ 2)) = fun z =>
      weight b W z * S0 z * S0 z + (1 / 2) * ∑ c, ∑ a, weight b W z *
        (du c a z - du a c z) * (du c a z - du a c z) := by
    funext z
    have hS0 : -∑ a, (χ z * D a a z + ∂ a χ z * δ a z) + b * ∑ a, ∂ a W z * (χ z * δ a z) =
        S0 z := by
      simp only [S0, du, u, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    rw [hS0, mul_add, mul_left_comm (weight b W z), sq, ← mul_assoc]
    simp only [Finset.mul_sum, du]
    congr 1
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  rw [he, integral_add iS (hsR.const_mul _), integral_const_mul,
    integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => iR c a]
  congr 2
  exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun a _ => iR c a

/-! ## Cutoffs -/

/-- Smooth compact cutoffs equal to one on growing balls, with derivatives `O(1/R)`. -/
theorem exists_cutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∃ χ : X → ℝ,
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
    (∀ z, ‖z‖ < R → χ =ᶠ[𝓝 z] 1) ∧ ∀ a z, |∂ a χ z| ≤ M / R := by
  let β : ContDiffBump (0 : X) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hb (a : κ) : ∃ M, ∀ z, |∂ a β z| ≤ M := by
    obtain ⟨M, hM⟩ := (contDiff_coordDeriv hβ a).continuous.bounded_above_of_compact_support
      (hasCompactSupport_coordDeriv β.hasCompactSupport a)
    exact ⟨M, hM⟩
  choose M hM using hb
  refine ⟨∑ a, |M a|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun R hR => ?_⟩
  refine ⟨fun z => β (R⁻¹ • z), hβ.comp (contDiff_const_smul R⁻¹),
    β.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')),
    fun z => ⟨β.nonneg, β.le_one⟩, fun z hz => ?_, fun a z => ?_⟩
  · have h1 : R⁻¹ • z ∈ Metric.ball (0 : X) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_lt_iff₀ hR, mul_one]
      exact hz
    exact (β.eventuallyEq_one_of_mem_ball h1).comp_tendsto
      (continuous_const_smul R⁻¹).continuousAt
  · have hd : ∂ a (fun z => β (R⁻¹ • z)) z = R⁻¹ * ∂ a β (R⁻¹ • z) := by
      unfold Bg.coordDeriv
      rw [fderiv_comp_smul]
      rfl
    rw [hd, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((hM a _).trans ((le_abs_self _).trans ?_))
      (inv_nonneg.mpr hR.le)
    exact Finset.single_le_sum (f := fun a => |M a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)

/-- A square integrable weak solution is closed and coclosed. -/
theorem HomSol.closed_coclosed (h : HomSol b W δ D)
    (hint : ∀ c, Integrable (fun z => weight b W z * δ c z ^ 2)) :
    ∀ᵐ z : X, (∀ a c, D c a z = D a c z) ∧ ∑ a, D a a z = b * ∑ a, ∂ a W z * δ a z := by
  obtain ⟨M, hM0, hcut⟩ := exists_cutoff (ι := ι) (d := d)
  have hρ : Continuous (weight b W) := (weight_smooth h.smooth).continuous
  have hρ0 (z : X) : 0 < weight b W z := Real.exp_pos _
  have hball (r : ℕ) : ∀ᵐ z : X, z ∈ Metric.closedBall (0 : X) r →
      (∀ a c, D c a z = D a c z) ∧ ∑ a, D a a z = b * ∑ a, ∂ a W z * δ a z := by
    let B : Set X := Metric.closedBall 0 r
    let F : X → ℝ := fun z => weight b W z *
      ((-∑ a, D a a z + b * ∑ a, ∂ a W z * δ a z) ^ 2 +
        (1 / 2) * ∑ c, ∑ a, (D c a z - D a c z) ^ 2)
    have hF0 (z : X) : 0 ≤ F z := mul_nonneg (hρ0 z).le (add_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        sq_nonneg _)))
    let N : ℝ := ∫ z, weight b W z * ∑ c, ∑ _a : κ, δ c z ^ 2
    have hN : Integrable (fun z => weight b W z * ∑ c, ∑ _a : κ, δ c z ^ 2) := by
      simp only [Finset.mul_sum]
      exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun _ _ => hint c
    have hbound : ∀ R : ℝ, (r : ℝ) < R → IntegrableOn F B ∧ ∫ z in B, F z ≤ (M / R) ^ 2 * N := by
      intro R hR
      have hR0 : 0 < R := lt_of_le_of_lt (Nat.cast_nonneg r) hR
      obtain ⟨χ, hχ, hχc, -, hχ1, hχd⟩ := hcut R hR0
      let G : X → ℝ := fun z => weight b W z *
        ((-∑ a, (χ z * D a a z + ∂ a χ z * δ a z) + b * ∑ a, ∂ a W z * (χ z * δ a z)) ^ 2 +
          (1 / 2) * ∑ c, ∑ a, ((χ z * D c a z + ∂ a χ z * δ c z) -
            (χ z * D a c z + ∂ c χ z * δ a z)) ^ 2)
      have hG0 (z : X) : 0 ≤ G z := mul_nonneg (hρ0 z).le (add_nonneg (sq_nonneg _)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          sq_nonneg _)))
      have hGi : Integrable G := by
        -- every term is a weighted square of an `L²` field with compact support
        have hK := hχc.isCompact
        have hχd' (a : κ) := (contDiff_coordDeriv hχ a).continuous
        have hdu (c a : κ) : MemLp (fun z => χ z * D c a z + ∂ a χ z * δ c z) 2 volume :=
          (h.memD c a χ hχ.continuous hχc).add
            (h.memδ c _ (hχd' a) (hasCompactSupport_coordDeriv hχc a))
        have hdu0 (c a : κ) : ∀ z, z ∉ tsupport χ → χ z * D c a z + ∂ a χ z * δ c z = 0 := by
          intro z hz
          rw [image_eq_zero_of_notMem_tsupport hz, coordDeriv_eq_zero_of_notMem hz, zero_mul,
            zero_mul, add_zero]
        have Isq {f : X → ℝ} (hf : MemLp f 2 volume) (h0 : ∀ z, z ∉ tsupport χ → f z = 0) :
            Integrable (fun z => weight b W z * f z ^ 2) := by
          have h1 := (l2Tendsto_const hf).coeff_compact hρ hK (fun _ => h0) h0
          exact (L2Tendsto.integrable_mul h1.memLim hf).congr
            (Eventually.of_forall fun z => by ring)
        have hS : MemLp (fun z => -∑ a, (χ z * D a a z + ∂ a χ z * δ a z) +
            b * ∑ a, ∂ a W z * (χ z * δ a z)) 2 volume := by
          have h1 : L2Tendsto volume (fun (_ : ℕ) z => ∑ a,
              (-1 * (χ z * D a a z + ∂ a χ z * δ a z) + b * (∂ a W z * (χ z * δ a z))))
              (fun z => ∑ a, (-1 * (χ z * D a a z + ∂ a χ z * δ a z) +
                b * (∂ a W z * (χ z * δ a z)))) := by
            refine l2Tendsto_sum _ fun a _ => ?_
            refine ((l2Tendsto_const (hdu a a)).const_mul (-1)).add
              (((l2Tendsto_const (h.memδ a χ hχ.continuous hχc)).coeff_compact
                (contDiff_coordDeriv h.smooth a).continuous hK (fun _ z hz => ?_)
                (fun z hz => ?_)).const_mul b) <;>
              rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
          refine h1.memLim.congr_norm ?_ (ae_of_all _ fun z => ?_) |>.congr_norm ?_
            (ae_of_all _ fun z => rfl)
          · refine h1.memLim.aestronglyMeasurable.congr (Eventually.of_forall fun z => ?_)
            simp only [neg_one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
              ← Finset.mul_sum]
          · simp only [neg_one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
              ← Finset.mul_sum]
          · refine h1.memLim.aestronglyMeasurable.congr (Eventually.of_forall fun z => ?_)
            simp only [neg_one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
              ← Finset.mul_sum]
        have i1 := Isq hS fun z hz => by
          simp [image_eq_zero_of_notMem_tsupport hz, coordDeriv_eq_zero_of_notMem hz]
        have i2 (c a : κ) := Isq ((hdu c a).sub (hdu a c)) fun z hz => by
          simp only [Pi.sub_apply, hdu0 _ _ z hz, sub_zero]
        have hsum : Integrable (fun z => ∑ c, ∑ a, weight b W z *
            ((χ z * D c a z + ∂ a χ z * δ c z) - (χ z * D a c z + ∂ c χ z * δ a z)) ^ 2) :=
          integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => i2 c a
        refine (i1.add (hsum.const_mul (1 / 2))).congr (Eventually.of_forall fun z => ?_)
        simp only [G, Pi.add_apply, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      have hGF : ∀ z ∈ B, G z = F z := by
        intro z hz
        have hzR : ‖z‖ < R := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hR
        have h1 := hχ1 z hzR
        have hv : χ z = 1 := h1.self_of_nhds
        have hd (a : κ) : ∂ a χ z = 0 := by
          unfold Bg.coordDeriv
          rw [h1.fderiv_eq]
          simp [Pi.one_def]
        simp only [G, F, hv, hd, one_mul, zero_mul, add_zero]
      have hFB : IntegrableOn F B :=
        hGi.integrableOn.congr_fun hGF Metric.isClosed_closedBall.measurableSet
      refine ⟨hFB, ?_⟩
      have h1 : ∫ z in B, F z ≤ ∫ z, G z := by
        rw [← setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hGF]
        exact setIntegral_le_integral hGi (Eventually.of_forall hG0)
      refine h1.trans ?_
      rw [show (∫ z, G z) = _ from energy h hχ hχc]
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hN.const_mul _)
        (Eventually.of_forall fun z => ?_)
      · exact mul_nonneg (hρ0 z).le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          sq_nonneg _)
      · change weight b W z * (∑ c, ∑ a, (∂ a χ z * δ c z) ^ 2) ≤
          (M / R) ^ 2 * (weight b W z * ∑ c, ∑ _a : κ, δ c z ^ 2)
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (hρ0 z).le
        simp only [Finset.mul_sum (s := Finset.univ) (a := (M / R) ^ 2)]
        refine Finset.sum_le_sum fun c _ => ?_
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact sq_le_sq' (neg_le_of_abs_le (hχd a z)) (le_of_abs_le (hχd a z))
    have hzero : ∫ z in B, F z = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet
        fun z _ => hF0 z)
      have ht : Tendsto (fun R : ℝ => (M / R) ^ 2 * N) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ => M / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using (h1.pow 2).mul_const N
      exact ge_of_tendsto ht (by
        filter_upwards [eventually_gt_atTop (r : ℝ)] with R hR using (hbound R hR).2)
    have hFB := (hbound (r + 1) (by linarith)).1
    have hae := (integral_eq_zero_iff_of_nonneg_ae (μ := volume.restrict B)
      (Eventually.of_forall hF0) hFB).mp hzero
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp ?_
    filter_upwards [hae] with z hz
    have h0 : (-∑ a, D a a z + b * ∑ a, ∂ a W z * δ a z) ^ 2 +
        (1 / 2) * ∑ c, ∑ a, (D c a z - D a c z) ^ 2 = 0 := by
      have : F z = 0 := hz
      exact (mul_eq_zero.mp this).resolve_left (hρ0 z).ne'
    have hR0 : 0 ≤ ∑ c, ∑ a, (D c a z - D a c z) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (-∑ a, D a a z + b * ∑ a, ∂ a W z * δ a z) ^ 2 = 0 := by
      nlinarith [sq_nonneg (-∑ a, D a a z + b * ∑ a, ∂ a W z * δ a z)]
    have h2 : ∑ c, ∑ a, (D c a z - D a c z) ^ 2 = 0 := by linarith
    refine ⟨fun a c => ?_, ?_⟩
    · have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        Finset.sum_nonneg fun a _ => sq_nonneg (D c a z - D a c z)).mp h2 c (Finset.mem_univ _)
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        sq_nonneg (D c a z - D a c z)).mp h3 a (Finset.mem_univ _)
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
    · have := pow_eq_zero_iff two_ne_zero |>.mp h1
      linarith
  have hall := ae_all_iff.mpr hball
  filter_upwards [hall] with z hz
  obtain ⟨r, hr⟩ := exists_nat_ge ‖z‖
  exact hz r (mem_closedBall_zero_iff.mpr hr)

end SigmaModel.GradCompactLift
