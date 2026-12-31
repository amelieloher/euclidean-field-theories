module

public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S9.Chain.Main
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S16.Masses.Heat
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Sizes in a block

The estimates (e.exist.V) and (e.exist.var), paper lines 7616–7624.
The semigroup reduces the norm and variance to heat kernels at twice the heat time.
The conditional variance is bounded using the zero-source covariance.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace BlockSizeProof

variable {N : ℕ} [NeZero N] {ε lam : ℝ} {g : ℝ≥0∞}

private theorem heat_symm (t : ℝ) (x : TorusSite N) :
    torusHeatKernel N t (-x) = torusHeatKernel N t x :=
  (torusFourier N).2.2.2.2.2.1 _ x

private theorem heat_le_origin {s t : ℝ} (hst : s ≤ t) (x : TorusSite N) :
    torusHeatKernel N t x ≤ torusHeatKernel N s 0 := by
  have h0 : torusRep (0 : TorusSite N) = 0 := by
    funext i
    simp [torusRep]
  simp only [torusHeatKernel, torusLaplaceKernel, h0]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
  have h1 : momentumDot (torusMomentum k) 0 = 0 := by simp [momentumDot]
  rw [h1, Real.cos_zero, mul_one]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hst) (Fourier.lapSymbol_nonneg _)

private theorem norm_heat (t : ℝ) :
    sqNorm (torusHeatKernel N t) = torusHeatKernel N (t + t) 0 := by
  rw [← Kernels.torusHeatKernel_mul N t t 0, sqNorm]
  exact sum_congr rfl fun x _ => by rw [zero_sub, heat_symm, pow_two]

private theorem wave_identity (M : ObsModel) (R : ℝ) :
    farWave M.N R = M.smooth R *ᵥ halfSmoothKernel M.N R := by
  funext x
  change torusHeatKernel M.N (R ^ 2) x =
    ∑ y, torusHeatKernel M.N (R ^ 2 / 2) (x - y) * torusHeatKernel M.N (R ^ 2 / 2) y
  simp_rw [mul_comm (torusHeatKernel M.N (R ^ 2 / 2) (_ - _))]
  rw [Kernels.torusHeatKernel_mul]
  congr 2
  ring

private theorem heat_lower (L : ℝ) (hL : 0 < L) :
    ∃ b > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R →
      ∀ x : TorusSite N, torusNorm x ≤ L * R →
        b * R ^ (-3 : ℝ) ≤ torusHeatKernel N (R ^ 2 + R ^ 2) x := by
  obtain ⟨b, hb, H⟩ := KernelBounds.exists_le_heatKernel L hL
  refine ⟨b * 2 ^ (-(3 / 2) : ℝ), by positivity, fun N _ R hR x hx => ?_⟩
  have hR0 : 0 < R := by linarith
  have ht : 1 ≤ R ^ 2 + R ^ 2 := by nlinarith
  have hs : R ≤ √(R ^ 2 + R ^ 2) := by
    calc R = √(R ^ 2) := (Real.sqrt_sq hR0.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg R])
  have hx' : siteNorm (torusRep x) ≤ L * √(R ^ 2 + R ^ 2) :=
    hx.trans (mul_le_mul_of_nonneg_left hs hL.le)
  have hpow : (R ^ 2 + R ^ 2) ^ (-(3 / 2) : ℝ) =
      2 ^ (-(3 / 2) : ℝ) * R ^ (-3 : ℝ) := by
    rw [show R ^ 2 + R ^ 2 = 2 * R ^ 2 by ring, Real.mul_rpow (by norm_num) (sq_nonneg _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  have hh := H _ ht _ hx'
  rw [hpow, ← mul_assoc] at hh
  refine hh.trans ?_
  have hsum := (torusKernelPeriodisation N x).1 _ (by positivity : 0 ≤ R ^ 2 + R ^ 2)
  have hterm := hsum.summable.sum_le_tsum {0} (fun z _ => Kernels.heatKernel_nonneg (by positivity) _)
  rw [hsum.tsum_eq] at hterm
  simpa using hterm

private theorem wave_norm (R : ℝ) :
    sqNorm (farWave N R) = torusHeatKernel N (R ^ 2 + R ^ 2) 0 :=
  norm_heat _

private theorem half_norm (R : ℝ) :
    sqNorm (halfSmoothKernel N R) = torusHeatKernel N (R ^ 2) 0 := by
  rw [halfSmoothKernel, norm_heat]
  congr 2
  ring

private theorem heat_form (t : ℝ) (G : TorusField N) :
    (∑ x, ∑ y, torusHeatKernel N t x * G (y - x) * torusHeatKernel N t y) =
      ∑ z, G z * torusHeatKernel N (t + t) z := by
  calc
    _ = ∑ x, ∑ z, torusHeatKernel N t x * G z * torusHeatKernel N t (z + x) := by
      refine sum_congr rfl fun x _ => ?_
      simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
        (Equiv.sum_comp (Equiv.addRight x) (fun y => torusHeatKernel N t x * G (y - x) * torusHeatKernel N t y)).symm
    _ = ∑ z, G z * ∑ x, torusHeatKernel N t x * torusHeatKernel N t (z - x) := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]
      rw [← Equiv.sum_comp (Equiv.neg (TorusSite N)) (fun x => torusHeatKernel N t x * G z * torusHeatKernel N t (z + x))]
      refine sum_congr rfl fun x _ => ?_
      simp only [Equiv.neg_apply, heat_symm, sub_eq_add_neg]
      ring
    _ = _ := by simp only [Kernels.torusHeatKernel_mul]

/-! The covariance of a linear observable and its conditional variance. -/

private theorem pairing_eq (v : TorusField N) : fieldPairing v = fun φ => v ⬝ᵥ φ := by
  funext φ
  exact tsum_fintype _

private theorem spin_memLp (hg : 0 < g) (r : ℝ) (k : TorusField N) (x : TorusSite N) :
    MemLp (fun φ : TorusField N => φ x) 2 (torusCutLaw N ε g lam r k) := by
  classical
  have h : MemLp (fieldPairing (Pi.single x 1 : TorusField N)) 2 (torusCutLaw N ε g lam r k) :=
    Variational.memLp_pairing hg _ _ _ _
  have e : fieldPairing (Pi.single x 1 : TorusField N) = fun φ => φ x := by
    funext φ
    simp [fieldPairing, tsum_fintype, Pi.single_apply]
  rwa [e] at h

private theorem cov_pairing (hg : 0 < g) (r : ℝ) (k v : TorusField N) :
    cov[fieldPairing v, fieldPairing v; torusCutLaw N ε g lam r k] =
      ∑ x, ∑ y, v x * fieldCov (torusCutLaw N ε g lam r k) x y * v y := by
  have hp : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hL (x : TorusSite N) : MemLp (fun φ : TorusField N => v x * φ x) 2 (torusCutLaw N ε g lam r k) :=
    (spin_memLp hg r k x).const_mul _
  have e : fieldPairing v = fun φ => ∑ x, v x * φ x := funext fun φ => tsum_fintype _
  rw [e, covariance_fun_sum_left hL (memLp_finsetSum _ fun x _ => hL x)]
  refine sum_congr rfl fun x _ => ?_
  rw [covariance_fun_sum_right hL (hL x)]
  refine sum_congr rfl fun y _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, fieldCov]
  ring

private theorem zero_mean (hg : 0 < g) (r : ℝ) (v : TorusField N) :
    ∫ φ, fieldPairing v φ ∂torusCutLaw N ε g lam r 0 = 0 := by
  have h := integral_map (μ := torusCutLaw N ε g lam r 0) (φ := fun φ : TorusField N => -φ)
    measurable_neg.aemeasurable (f := fieldPairing v) (Variational.continuous_pairing v).measurable.aestronglyMeasurable
  simp only [torusCutLaw, torusLaw, Sources.ferroLaw_map_neg hg, neg_zero] at h
  simp only [fieldPairing, Pi.neg_apply, mul_neg, tsum_neg, integral_neg] at h
  simp only [torusCutLaw, torusLaw, fieldPairing]
  linarith only [h]

private theorem cov_zero (hg : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r)
    (x y : TorusSite N) :
    fieldCov (torusCutLaw N ε g lam r 0) x y = twoPoint (torusCutLaw N ε g lam r 0) (y - x) := by
  rw [SourceTangent.fieldCov_zero_eq_pairMoment hg]
  rw [← ObsLaws.cutLawTop_ofReal hr]
  exact FiniteSet.torus_pairMoment_eq x y

private theorem variance_heat (hg : IsFerroParam g (-lam)) {R : ℝ} (hR : 0 < R) :
    Var[fun φ => farWave N R ⬝ᵥ φ; torusCutLaw N ε g lam R 0] =
      ∑ z, twoPoint (torusCutLaw N ε g lam R 0) z * torusHeatKernel N (R ^ 2 + R ^ 2) z := by
  rw [← pairing_eq, ← covariance_self (Variational.continuous_pairing (farWave N R)).measurable.aemeasurable,
    cov_pairing hg.1]
  simp_rw [cov_zero hg hR]
  exact heat_form _ _

private theorem mean_pairing (hg : 0 < g) (r : ℝ) (k v : TorusField N) :
    ∫ φ, fieldPairing v φ ∂torusCutLaw N ε g lam r k =
      v ⬝ᵥ fieldMean (torusCutLaw N ε g lam r k) := by
  simp only [fieldPairing, tsum_fintype, dotProduct, fieldMean]
  have hp : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
  rw [integral_finsetSum _ fun x _ => ((spin_memLp (ε := ε) (lam := lam) hg r k x).integrable one_le_two).const_mul _]
  exact sum_congr rfl fun x _ => integral_const_mul _ _

private theorem row_form_le (G : TorusField N) (hG : ∀ x, 0 ≤ G x) (v : TorusField N) :
    (∑ x, ∑ y, v x * G (y - x) * v y) ≤ (∑ z, G z) * sqNorm v := by
  have row (x : TorusSite N) : ∑ y, G (y - x) = ∑ z, G z := Equiv.sum_comp (Equiv.subRight x) G
  have col (y : TorusSite N) : ∑ x, G (y - x) = ∑ z, G z := Equiv.sum_comp (Equiv.subLeft y) G
  calc
    _ ≤ ∑ x, ∑ y, (v x ^ 2 * G (y - x) + v y ^ 2 * G (y - x)) / 2 :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => by
        nlinarith only [mul_nonneg (hG (y - x)) (sq_nonneg (v x - v y))]
    _ = _ := by
      simp only [← sum_div, sum_add_distrib, ← mul_sum, row]
      rw [sum_comm (f := fun x y => v y ^ 2 * G (y - x))]
      simp only [← mul_sum, col, ← sum_mul, sqNorm]
      ring

private theorem conditional_bound (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5)
    (hg : IsFerroParam g (-lam)) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (v : TorusField N) (hv : ∀ x, 0 ≤ v x) :
    let V := Var[fun φ => v ⬝ᵥ φ; torusCutLaw N ε g lam R 0]
    let Ef := ∫ k, (v ⬝ᵥ fieldMean (torusCutLaw N ε g lam r k)) ^ 2 ∂blockObsLaw N ε g lam r R
    0 ≤ V - Ef ∧ V - Ef ≤ (∑ z, twoPoint (torusCutLaw N ε g lam r 0) z) * sqNorm v := by
  have hR : 0 < R := hr.trans_le hrR
  have hb : IsChainBase (ENNReal.ofReal R) (0 : TorusField N) :=
    ⟨ENNReal.ofReal_pos.2 hR, fun h => absurd h ENNReal.ofReal_ne_top⟩
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam _ 0 hε hε1 hg hb
  have hrc := (mem_chainLengths_ofReal hR).2 ⟨hr, hrR⟩
  have hXm := (Variational.continuous_pairing v).measurable
  have hX : MemLp (fieldPairing v) 2 (torusCutLaw N ε g lam R 0) :=
    Variational.memLp_pairing hg.1 _ _ _ _
  have hX' : MemLp (fieldPairing v) 2 (torusCutLawTop N ε g lam (.ofReal R) 0) := by
    rwa [ObsLaws.cutLawTop_ofReal hR]
  obtain ⟨-, hI, hcond, hV⟩ := meanConditionalCovariance N ε g lam _ 0 hε hε1 hg hb Ω P φ H hch r hrc _ _ hXm hXm hX' hX'
  have hobs := Fluctuations.chain_map_obs hε hε1 hg hb hch hrc
  have hHm : AEMeasurable (H r) P := (hch.measurable_obs r hrc).aemeasurable
  have hp : IsProbabilityMeasure (torusCutLaw N ε g lam R 0) :=
    isProbabilityMeasure_ferroLaw hg.1 _ _ _
  have hμ : IsProbabilityMeasure (torusObsLaw N ε g lam r (.ofReal R) 0) :=
    ObsLaws.isProbabilityMeasure_obsLaw hg.1 _ _ _
  have eV : Var[fun φ => v ⬝ᵥ φ; torusCutLaw N ε g lam R 0] =
      ∫ ω, fieldPairing v (φ ω) * fieldPairing v (φ ω) ∂P := by
    rw [← pairing_eq, variance_eq_sub hX, zero_mean hg.1, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      ← ObsLaws.cutLawTop_ofReal hR, ← hch.field_law]
    change (∫ x, fieldPairing v x ^ 2 ∂P.map φ) = _
    rw [integral_map hch.measurable_field.aemeasurable (hXm.pow_const 2).aestronglyMeasurable]
    simp only [pow_two]
  have hF : StronglyMeasurable (fun k : TorusField N => ∫ ψ, fieldPairing v ψ ∂torusCutLaw N ε g lam r k) :=
    hXm.stronglyMeasurable.integral_kernel (κ := Chain.fieldKernel N ε g lam r)
  have eF : (∫ k, (v ⬝ᵥ fieldMean (torusCutLaw N ε g lam r k)) ^ 2 ∂blockObsLaw N ε g lam r R) =
      ∫ ω, (P[fun ω => fieldPairing v (φ ω) | MeasurableSpace.comap (H r) inferInstance]) ω *
        (P[fun ω => fieldPairing v (φ ω) | MeasurableSpace.comap (H r) inferInstance]) ω ∂P := by
    simp only [blockObsLaw, ← mean_pairing hg.1, ← hobs]
    rw [integral_map hHm (hF.measurable.pow_const 2).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hcond] with ω hω
    simp only [hω, pow_two]
  dsimp only
  rw [eV, eF, ← hV, meanCondCov]
  have h0 (k : TorusField N) : 0 ≤ cov[fieldPairing v, fieldPairing v; torusCutLaw N ε g lam r k] := by
    rw [cov_pairing hg.1]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hv x)
      (SourceTangent.fieldCov_bounds hε hε1 hg hr k x y).1) (hv y)
  refine ⟨integral_nonneg h0, ?_⟩
  have hle (k : TorusField N) :
      cov[fieldPairing v, fieldPairing v; torusCutLaw N ε g lam r k] ≤
        (∑ z, twoPoint (torusCutLaw N ε g lam r 0) z) * sqNorm v := by
    rw [cov_pairing hg.1]
    refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (SourceTangent.fieldCov_bounds hε hε1 hg hr k x y).2 (hv x)) (hv y)) ?_
    simp_rw [cov_zero hg hr]
    exact row_form_le _ (SourceTangent.twoPoint_nonneg hε hε1 hg hr) v
  exact (integral_mono hI (integrable_const _) hle).trans_eq (by simp)

/-! The covariance mass inside a ball of radius proportional to the block length. -/

private theorem sum_mass_le {c C R α : ℝ} (hc : 0 < c) (hR : 0 < R)
    (G : TorusField N) (hG : ∀ x, 0 ≤ G x)
    (hrow : ∑ x, Real.exp (c * torusNorm x / R) * G x ≤ C * R ^ α) :
    ∑ x, G x ≤ C * R ^ α := by
  refine (sum_le_sum fun x _ => ?_).trans hrow
  exact le_mul_of_one_le_left (hG x) (Real.one_le_exp (div_nonneg (mul_nonneg hc.le (FiniteSet.torusNorm_nonneg x)) hR.le))

private theorem variance_lower {c C b R α L : ℝ} (hc : 0 < c) (hC : 0 < C) (hb : 0 < b)
    (hR : 0 < R) (hL : 2 * C / c ≤ c * L)
    (G : TorusField N) (hG : ∀ x, 0 ≤ G x)
    (hmass : c * R ^ α ≤ ∑ x, G x)
    (hrow : ∑ x, Real.exp (c * torusNorm x / R) * G x ≤ C * R ^ α)
    (hheat : ∀ x : TorusSite N, torusNorm x ≤ L * R →
      b * R ^ (-3 : ℝ) ≤ torusHeatKernel N (R ^ 2 + R ^ 2) x) :
    (b * c / 2) * R ^ (α - 3) ≤ ∑ x, G x * torusHeatKernel N (R ^ 2 + R ^ 2) x := by
  let B := b * R ^ (-3 : ℝ)
  let q := c / (2 * C)
  have hB : 0 < B := by dsimp [B]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hpoint (x : TorusSite N) :
      B ≤ torusHeatKernel N (R ^ 2 + R ^ 2) x + B * q * Real.exp (c * torusNorm x / R) := by
    by_cases hx : torusNorm x ≤ L * R
    · exact (hheat x hx).trans (le_add_of_nonneg_right (by positivity))
    · have h1 : c * L ≤ c * torusNorm x / R := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (le_of_not_ge hx)) hc.le
      have h2 : 2 * C / c ≤ Real.exp (c * torusNorm x / R) :=
        (hL.trans h1).trans (by linarith [Real.add_one_le_exp (c * torusNorm x / R)])
      have h3 : 1 ≤ q * Real.exp (c * torusNorm x / R) := by
        calc 1 = q * (2 * C / c) := by dsimp [q]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hq.le
      have h4 : B ≤ B * q * Real.exp (c * torusNorm x / R) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right hB.le h3
      exact h4.trans (le_add_of_nonneg_left (Kernels.torusHeatKernel_nonneg _ (by positivity) _))
  have hs : B * (∑ x, G x) ≤
      (∑ x, G x * torusHeatKernel N (R ^ 2 + R ^ 2) x) +
        B * q * (∑ x, Real.exp (c * torusNorm x / R) * G x) := by
    calc
      _ = ∑ x, B * G x := mul_sum _ _ _
      _ ≤ ∑ x, (torusHeatKernel N (R ^ 2 + R ^ 2) x + B * q * Real.exp (c * torusNorm x / R)) * G x :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hpoint x) (hG x)
      _ = _ := by
        simp_rw [add_mul, sum_add_distrib, mul_assoc, mul_comm (torusHeatKernel N _ _), ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hmass hB.le
  have h2 := mul_le_mul_of_nonneg_left hrow (mul_nonneg hB.le hq.le)
  have he : B * q * (C * R ^ α) = B * (c * R ^ α) / 2 := by
    dsimp [q]
    field_simp
  rw [he] at h2
  have h3 : B * (c * R ^ α) / 2 ≤ ∑ x, G x * torusHeatKernel N (R ^ 2 + R ^ 2) x := by
    linarith only [hs, h1, h2]
  convert h3 using 1
  dsimp [B]
  rw [sub_eq_add_neg, Real.rpow_add hR]
  ring

end BlockSizeProof

open BlockSizeProof

/-- The uniform sizes (paper lines 7618 and 7623). -/
public theorem blockSizes : Phi44Eps.BlockSizes.Stmt := fun K => by
  obtain ⟨Cw, h⟩ := goodTorusBounds.exists
  obtain ⟨c, C, hc, hC, h⟩ := h K
  obtain ⟨δ, h⟩ := Eventually.exists h
  obtain ⟨gw, h⟩ := h.exists
  obtain ⟨A, hA, hheat⟩ := ObsMasses.exists_torusHeat_decay
  let L : ℝ := 1 + 2 * C / c ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hLc : 2 * C / c ≤ c * L := by
    have e : c * L = c + 2 * C / c := by dsimp [L]; field_simp
    rw [e]
    linarith
  obtain ⟨b, hb, hlow⟩ := heat_lower L hL
  let d := b * c / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let D := 1 + A + b⁻¹ + A * C + d⁻¹ + C * A / d
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by
    dsimp [D]
    linarith [inv_pos.mpr hb, inv_pos.mpr hd, mul_pos hA hC, div_pos (mul_pos hC hA) hd]
  have hDA : A ≤ D := by dsimp [D]; linarith [inv_pos.mpr hb, inv_pos.mpr hd, mul_pos hA hC, div_pos (mul_pos hC hA) hd]
  have hDb : b⁻¹ ≤ D := by dsimp [D]; linarith [inv_pos.mpr hd, mul_pos hA hC, div_pos (mul_pos hC hA) hd]
  have hDd : d⁻¹ ≤ D := by dsimp [D]; linarith [inv_pos.mpr hb, mul_pos hA hC, div_pos (mul_pos hC hA) hd]
  have hDAC : A * C ≤ D := by dsimp [D]; linarith [inv_pos.mpr hb, inv_pos.mpr hd, div_pos (mul_pos hC hA) hd]
  have hDratio : C * A / d ≤ D := by dsimp [D]; linarith [inv_pos.mpr hb, inv_pos.mpr hd, mul_pos hA hC]
  have hDb' : D⁻¹ ≤ b := by
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr hb)).2 hDb
  have hDd' : D⁻¹ ≤ d := by
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr hd)).2 hDd
  refine Eventually.of_forall fun _ => ⟨D, hD, 1, one_pos, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with Rs ⟨ε₀, hε₀, H⟩ hRs
  refine ⟨min (ε₀ / 2) (1 / 5), lt_min (half_pos hε₀) (by norm_num), fun M gb Rmax _ hM r R hr hle hRmax => ?_⟩
  have hs : 2 ≤ M.s₀ := hRs.trans hM.Rstar_le
  have hrr : 2 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hR2 : 2 ≤ R := hrr.trans hle
  have hR0 : 0 < R := by linarith
  have hR : R ≤ Rmax := (le_mul_of_one_le_left hR0.le hD1).trans hRmax
  have hRN : R ≤ M.N := hR.trans hM.good.le_side
  have hA' := hM.isAdmissible (min_le_right _ _) (by linarith)
  have hε : M.ε < ε₀ := (hM.ε_le.trans (min_le_left _ _)).trans_lt (half_lt_self hε₀)
  have Hbd := (H M.ε hM.ε_pos hε M.g hA'.param.1 M.lam M.N Rmax hM.good).1
  obtain ⟨-, -, hrow, -, -, hmass, -⟩ := Hbd R ⟨by linarith [hM.Rstar_le], hR⟩
  obtain ⟨-, -, hrowr, -, -, -, -⟩ := Hbd r ⟨by linarith [hM.Rstar_le], hle.trans hR⟩
  let G (s : ℝ) : TorusField M.N := twoPoint (torusCutLaw M.N M.ε M.g M.lam s 0)
  have hG (s : ℝ) (hs : 0 < s) : ∀ x, 0 ≤ G s x :=
    SourceTangent.twoPoint_nonneg hA'.ε_nonneg hA'.ε_le hA'.param hs
  have hupper : torusHeatKernel M.N (R ^ 2) 0 ≤ A * R ^ (-3 : ℝ) := by
    simpa [FiniteSet.torusNorm_zero] using hheat M.N R (R ^ 2) hR2 hRN (by linarith only [sq_nonneg R]) le_rfl 0
  have hlower : b * R ^ (-3 : ℝ) ≤ torusHeatKernel M.N (R ^ 2 + R ^ 2) 0 :=
    hlow M.N R (by linarith) 0 (by rw [FiniteSet.torusNorm_zero]; positivity)
  have hnorm : sqNorm (farWave M.N R) ≤ sqNorm (halfSmoothKernel M.N R) := by
    rw [wave_norm, half_norm]
    exact heat_le_origin (by linarith [sq_nonneg R]) _
  have hv : ∀ x, 0 ≤ farWave M.N R x := Kernels.torusHeatKernel_nonneg _ (sq_nonneg R)
  have hmassu := sum_mass_le hc hR0 (G R) (hG R hR0) hrow
  have hmassru := sum_mass_le hc hr0 (G r) (hG r hr0) hrowr
  let V := Var[fun φ => farWave M.N R ⬝ᵥ φ; torusCutLaw M.N M.ε M.g M.lam R 0]
  have eV : V = ∑ x, G R x * torusHeatKernel M.N (R ^ 2 + R ^ 2) x :=
    variance_heat hA'.param hR0
  have hVl : d * R ^ (M.α - 3) ≤ V := by
    rw [eV]
    exact variance_lower hc hC hb hR0 hLc (G R) (hG R hR0) hmass hrow (hlow M.N R (by linarith))
  have hVu : V ≤ A * C * R ^ (M.α - 3) := by
    rw [eV]
    calc
      _ ≤ ∑ x, G R x * (A * R ^ (-3 : ℝ)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((heat_le_origin (by linarith [sq_nonneg R]) x).trans hupper) (hG R hR0 x)
      _ ≤ (C * R ^ M.α) * (A * R ^ (-3 : ℝ)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hmassu (by positivity)
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hR0]; ring
  obtain ⟨hcond0, hcond⟩ := conditional_bound hA'.ε_nonneg hA'.ε_le hA'.param hr0 hle (farWave M.N R) hv
  have hcond' := hcond.trans (mul_le_mul hmassru (hnorm.trans (le_of_eq (half_norm R) |>.trans hupper))
    (sum_nonneg fun x _ => sq_nonneg _) (by positivity : 0 ≤ C * r ^ M.α))
  have hscale : C * r ^ M.α * (A * R ^ (-3 : ℝ)) =
      (C * A / d) * (r / R) ^ M.α * (d * R ^ (M.α - 3)) := by
    rw [Real.div_rpow hr0.le hR0.le, sub_eq_add_neg, Real.rpow_add hR0]
    field_simp [ne_of_gt hd, ne_of_gt (Real.rpow_pos_of_pos hR0 M.α)]
  refine ⟨wave_identity M R, ?_, hnorm, ?_, ?_, ?_, hcond0, ?_⟩
  · rw [wave_norm]
    exact (mul_le_mul_of_nonneg_right hDb' (by positivity)).trans hlower
  · rw [half_norm]
    exact hupper.trans (mul_le_mul_of_nonneg_right hDA (by positivity))
  · exact (mul_le_mul_of_nonneg_right hDd' (by positivity)).trans hVl
  · exact hVu.trans (mul_le_mul_of_nonneg_right hDAC (by positivity))
  · refine hcond'.trans ?_
    change C * r ^ M.α * (A * R ^ (-3 : ℝ)) ≤ D * (r / R) ^ M.α * V
    rw [hscale]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hDratio (by positivity)) hVl (by positivity) (by positivity)

end Phi44Eps.Proofs
