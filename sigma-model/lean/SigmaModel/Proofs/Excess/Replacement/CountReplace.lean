module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.CountHS
public import SigmaModel.Proofs.Excess.HilbertSchmidt.CountStripLaw
public import SigmaModel.Proofs.Excess.Replacement.EndpointIntegral
public import SigmaModel.Proofs.Bg.Laws.Variation.DensityL1Real
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationDensity
public import SigmaModel.Proofs.Reflection.Neighbour.Local
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! `CountReplace`, L7297–L7305. The open strip has mass one, and endpoint integration
followed by Cauchy–Schwarz bounds the error from replacing the closing kernel. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

open Bg ExcessHilbertSchmidt ExcessReplacement

noncomputable section

private theorem groundState_eq {n w : ℕ} {β : ℝ} (hn : 3 ≤ n) (hw : 3 ≤ w)
    (hβ : 0 < β) (D : CountSpectrum n β w)
    {ψ φ : C(Row n w, ℝ)} (hψ : D.IsGroundState ψ) (hφ : D.IsGroundState φ) :
    ψ = φ := by
  let ν := productUnif (Fin w) n
  let : NeZero w := ⟨by omega⟩
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure ν := isProbabilityMeasure_rows (by omega) w
  let : (sphUnif n).IsOpenPosMeasure := ReflectionNeighbour.sphUnif_openPos (by omega)
  let : ν.IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  obtain ⟨hp, hc, _⟩ := (RowTrace.proof n hn β hβ w hw).2 D.operator D.represents
  have hrep : RepresentsKernel ν ν (fun p => (↑(rowTransferKernel β p).re : ℂ)) D.operator := by
    simpa only [ofReal_rowKernel] using D.represents
  obtain ⟨_, _, v, _, _, hvn, _, hspan⟩ :=
    Jentzsch.proof (Row n w) ν (IsProbabilityMeasure.ne_zero ν) _
      (continuous_rowKernelReal β) (rowKernelReal_pos β) D.operator hc hp hrep
  have ground_norm (χ : C(Row n w, ℝ)) (hχ : D.IsGroundState χ) :
      (fun x => χ x) =ᵐ[ν] fun x => ‖v x‖ := by
    obtain ⟨hpos, u, hu, hun, hAu⟩ := hχ
    obtain ⟨c, hcu⟩ := hspan u hAu
    have hcn : ‖c‖ = 1 := by simpa only [hcu, norm_smul, hvn, mul_one] using hun
    filter_upwards [hu, Lp.coeFn_smul c v] with x hx hs
    have hx' : (χ x : ℂ) = c * v x := by
      rw [← hx, hcu]
      exact hs
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hpos x).le, norm_mul, hcn, one_mul]
      using congrArg norm hx'
  ext x
  exact congrFun (Measure.eq_of_ae_eq ((ground_norm ψ hψ).trans (ground_norm φ hφ).symm)
    ψ.continuous φ.continuous) x

private theorem groundState_integrals {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    [IsProbabilityMeasure (productUnif (Fin w) n)] {ψ : C(Row n w, ℝ)}
    (hψ : D.IsGroundState ψ) {j : ℕ} (hj : 1 ≤ j) :
    let ν := productUnif (Fin w) n
    (∫ x, ψ x ^ 2 ∂ν) = 1 ∧
    (∀ᵐ x ∂ν, (∫ y, D.kernel j x y * ψ y ∂ν) = ψ x) := by
  let ν := productUnif (Fin w) n
  obtain ⟨hpos, v, hv, hvn, hAv⟩ := hψ
  have hnorm : ((∫ x, ψ x ^ 2 ∂ν : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
    rw [← integral_complex_ofReal, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp [hx, pow_two, abs_of_nonneg (hpos x).le]
  have hpow (m : ℕ) : (D.operator ^ m) v = ((‖D.operator‖ ^ m : ℝ) : ℂ) • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, hAv, map_smul, ih, smul_smul,
        ← Complex.ofReal_mul, pow_succ']
  refine ⟨Complex.ofReal_inj.mp (hnorm.trans ?_), ?_⟩
  · simp [inner_self_eq_norm_sq_to_K, hvn]
  · let k := Bg.kernelPow ν (rowTransferKernel β) j
    have hrep : RepresentsKernel ν ν k (D.operator ^ j) :=
      (TraceIteratedKernel.proof (Row n w) ν _ (continuous_rowKernel β)
        D.operator D.represents j hj).2.2
    have hs := Lp.coeFn_smul ((‖D.operator‖ ^ j : ℝ) : ℂ) v
    rw [← hpow] at hs
    filter_upwards [hrep v, hs, hv] with x hx hs hψx
    change (∫ y, (k (x, y)).re / ‖D.operator‖ ^ j * ψ y ∂ν) = ψ x
    simp only [div_mul_eq_mul_div, integral_div]
    apply (div_eq_iff (pow_ne_zero _ D.norm_pos.ne')).mpr
    apply Complex.ofReal_inj.mp
    rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    calc
      _ = ∫ y, k (x, y) * v y ∂ν := by
        apply integral_congr_ae
        filter_upwards [hv] with y hy
        rw [Complex.ofReal_mul, ofReal_iteratedRowKernel, hy]
      _ = (D.operator ^ j) v x := hx.2.symm
      _ = _ := by
        change (D.operator ^ j) v x = _ at hs
        rw [hs, Pi.smul_apply, smul_eq_mul, hψx, Complex.ofReal_pow, mul_comm]

private theorem openStrip_mass {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    [IsProbabilityMeasure (productUnif (Fin w) n)] {ψ : C(Row n w, ℝ)}
    (hψ : D.IsGroundState ψ) {a : ℕ} (ha : 1 ≤ a) :
    (D.openStrip a ψ) Set.univ = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = j + 1 := ⟨a - 1, by omega⟩
  let ν := productUnif (Fin w) n
  let k (p : Row n w × Row n w) := D.kernel (j + 1) p.1 p.2
  let P (p : Row n w × Row n w) := ψ p.1 * ψ p.2
  have hP : Continuous P :=
    (ψ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)
  let f (q : Fin (j + 1 + 1) → Row n w) := D.stripWeight (fun x y => ψ x * ψ y) q
  have hf : Continuous f := continuous_closedPath (continuous_kernel D le_rfl) hP
  have hf₀ (q) : 0 ≤ f q := closedPath_nonneg (kernel_nonneg D 0)
    (fun p => mul_nonneg (hψ.1 p.1).le (hψ.1 p.2).le) q
  rw [CountSpectrum.openStrip, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ q, ENNReal.ofReal (f q) ∂Measure.pi (fun _ => ν)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ hf₀)]
  have hint : (∫ q, f q ∂Measure.pi (fun _ => ν)) =
      ∫ p, k p * P (p.2, p.1) ∂ν.prod ν := by
    exact integral_stripWeight D j P hP
  rw [hint]
  have hk : Continuous k := continuous_kernel D (by omega)
  have hc : Continuous (fun p : Row n w × Row n w => k p * P (p.2, p.1)) :=
    hk.mul (hP.comp continuous_swap)
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  obtain ⟨hn, he⟩ := groundState_integrals D hψ (j := j + 1) (by omega)
  have hpair :
      (∫ x, ∫ y, k (x, y) * P (y, x) ∂ν ∂ν) = ∫ x, ψ x ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [k, P, ← mul_assoc, integral_mul_const, pow_two]
    change (∫ y, D.kernel (j + 1) x y * ψ y ∂productUnif (Fin w) n) * ψ x = _
    rw [hx]
  rw [hpair, hn, ENNReal.ofReal_one]

private theorem integral_kernel_abs_mul_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {k l : X × X → ℝ} (hk : Continuous k) (hl : Continuous l) (hk₀ : ∀ p, 0 ≤ k p) :
    (∫ p, k p * |l (p.2, p.1)| ∂ν.prod ν) ≤
      Real.sqrt ((∫ p, l p ^ 2 ∂ν.prod ν) * (∫ p, k p ^ 2 ∂ν.prod ν)) := by
  let μ := ν.prod ν
  have hl' : Continuous (fun p : X × X => |l (p.2, p.1)|) :=
    (hl.comp continuous_swap).abs
  have hk₂ : MemLp k (ENNReal.ofReal 2) μ :=
    hk.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl₂ : MemLp (fun p : X × X => |l (p.2, p.1)|) (ENNReal.ofReal 2) μ :=
    hl'.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hk₀) (ae_of_all _ fun _ => abs_nonneg _) hk₂ hl₂
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  have hswap : (∫ p : X × X, l (p.2, p.1) ^ 2 ∂μ) = ∫ p, l p ^ 2 ∂μ :=
    integral_prod_swap (fun p => l p ^ 2)
  rw [hswap, mul_comm, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at h
  exact h

private theorem kernel_power_nonneg {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    {j : ℕ} (hj : 1 ≤ j) (p : Row n w × Row n w) : 0 ≤ D.kernel j p.1 p.2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
  exact kernel_nonneg D m p

private theorem stripWeight_abs_sub {n w a : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (k l : Row n w × Row n w → ℝ) (q : Fin (a + 1) → Row n w) :
    |D.stripWeight (fun x y => k (x, y)) q - D.stripWeight (fun x y => l (x, y)) q| =
      D.stripWeight (fun x y => |k (x, y) - l (x, y)|) q := by
  simp only [CountSpectrum.stripWeight, ← mul_sub, abs_mul]
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ =>
    kernel_nonneg D 0 (q i.castSucc, q i.succ))]

private theorem integral_strip_error {n w a b : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    [IsProbabilityMeasure (productUnif (Fin w) n)] (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ψ : C(Row n w, ℝ)) :
    let ν := productUnif (Fin w) n
    (∫ p, D.kernel a p.1 p.2 ^ 2 ∂ν.prod ν) = 1 + D.excited (2 * (a : ℝ)) →
    (∫ p, (D.kernel b p.1 p.2 - ψ p.1 * ψ p.2) ^ 2 ∂ν.prod ν) =
      D.excited (2 * (b : ℝ)) →
    (∫ q, |D.stripWeight (a := a) (D.kernel b) q -
        D.stripWeight (fun x y => ψ x * ψ y) q| ∂Measure.pi (fun _ => ν)) ≤
      Real.sqrt (D.excited (2 * (b : ℝ)) * (1 + D.excited (2 * (a : ℝ)))) := by
  dsimp only
  intro hsa hsb
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = j + 1 := ⟨a - 1, by omega⟩
  let ν := productUnif (Fin w) n
  let k (p : Row n w × Row n w) := D.kernel b p.1 p.2
  let P (p : Row n w × Row n w) := ψ p.1 * ψ p.2
  let l (p : Row n w × Row n w) := k p - P p
  have hl : Continuous l := (continuous_kernel D hb).sub
    ((ψ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd))
  have herr := integral_kernel_abs_mul_le (ν := ν)
    (continuous_kernel D ha) hl (kernel_power_nonneg D ha)
  change (∫ p, D.kernel (j + 1) p.1 p.2 * |l (p.2, p.1)| ∂ν.prod ν) ≤ _ at herr
  have hsa' : (∫ p, D.kernel (j + 1) p.1 p.2 ^ 2 ∂ν.prod ν) =
      1 + D.excited (2 * ((j + 1 : ℕ) : ℝ)) := hsa
  have hsb' : (∫ p, l p ^ 2 ∂ν.prod ν) = D.excited (2 * (b : ℝ)) := hsb
  rw [hsa', hsb'] at herr
  calc
    _ = ∫ q, D.stripWeight (a := j + 1) (fun x y => |l (x, y)|) q
          ∂Measure.pi (fun _ => ν) :=
        integral_congr_ae (ae_of_all _ (stripWeight_abs_sub D k P))
    _ = ∫ p, D.kernel (j + 1) p.1 p.2 * |l (p.2, p.1)| ∂ν.prod ν :=
        integral_stripWeight D j (fun p => |l p|) hl.abs
    _ ≤ _ := herr

private theorem normalize_strip_error {m : ℝ≥0∞} {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (hm : m = ENNReal.ofReal (1 + e)) {L : ℝ≥0∞} (hL : L ≤ ENNReal.ofReal d) :
    (L + ((m - 1) + (1 - m))) / 2 ≤ ENNReal.ofReal ((d + e) / 2) := by
  have hm_one : 1 ≤ m := by
    rw [hm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdiff : (m - 1) + (1 - m) = ENNReal.ofReal e := by
    rw [tsub_eq_zero_of_le hm_one, add_zero, hm, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub (1 + e) zero_le_one, add_sub_cancel_left]
  rw [hdiff, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_add hd he]
  exact ENNReal.div_le_div_right (add_le_add hL le_rfl) _

theorem CountReplace.proof : CountReplace.Stmt := by
  intro n hn β hβ a b w _ _ ht hw ha hb D ψ hψ
  let : IsProbabilityMeasure (productUnif (Fin w) n) := isProbabilityMeasure_rows (by omega) w
  obtain ⟨φ, hφ, hHS⟩ := CountHS.proof n hn β hβ w hw D
  have hEq := groundState_eq hn hw hβ D hψ hφ
  subst φ
  let X := Fin (a + 1) → Row n w
  let ν : Measure X := Measure.pi fun _ => productUnif (Fin w) n
  let f (q : X) := D.stripWeight (D.kernel b) q
  let g (q : X) := D.stripWeight (fun x y => ψ x * ψ y) q
  let e := D.excited (a + b : ℕ)
  let d := Real.sqrt (D.excited (2 * (b : ℝ)) * (1 + D.excited (2 * (a : ℝ))))
  have he : 0 ≤ e := tsum_nonneg fun i =>
    Real.rpow_nonneg (div_nonneg (D.isEigenbasis i.val).1.1 D.norm_pos.le) _
  have hf : Continuous f := continuous_closedPath (continuous_kernel D le_rfl)
    (continuous_kernel D hb)
  have hg : Continuous g := continuous_closedPath (continuous_kernel D le_rfl)
    ((ψ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd))
  have hf₀ (q : X) : 0 ≤ f q :=
    closedPath_nonneg (kernel_nonneg D 0) (kernel_power_nonneg D hb) q
  have hg₀ (q : X) : 0 ≤ g q := closedPath_nonneg (kernel_nonneg D 0)
    (fun p => mul_nonneg (hψ.1 p.1).le (hψ.1 p.2).le) q
  have hg_mass := openStrip_mass D hψ ha
  refine ⟨⟨hg_mass⟩, ?_⟩
  have hg_integral : (∫⁻ q, ENNReal.ofReal (g q) ∂ν) = 1 := by
    rwa [CountSpectrum.openStrip, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      at hg_mass
  obtain ⟨hf_mass, hstrip⟩ := CountStripLaw.proof n hn β hβ a b w ht hw hb D
  let m := ENNReal.ofReal (1 + e)
  have hm₀ : m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hL : densityL1 ν (fun q => ENNReal.ofReal (f q)) (fun q => ENNReal.ofReal (g q)) ≤
      ENNReal.ofReal d := by
    rw [DensityL1Real.proof X ν f g
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hf₀ hg₀]
    exact ENNReal.ofReal_le_ofReal
      (integral_strip_error D ha hb ψ (hHS a ha).2.2.2 (hHS b hb).2.1)
  have htv := (TotalVariationDensity.proof X ν _ _ hf.measurable.ennreal_ofReal
    hg.measurable.ennreal_ofReal m hf_mass hm₀ ENNReal.ofReal_ne_top hg_integral).2.1
  rw [hstrip]
  exact htv.trans (normalize_strip_error he (Real.sqrt_nonneg _) rfl hL)

end

end SigmaModel
