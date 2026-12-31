module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The periodic cell phase and its Fourier series in the normalized torus measure
(paper lines 3389 and 3401). -/

public noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.W2

local instance instPeriodic1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instPeriodic2 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local notation "Torus" => UnitAddTorus (Fin 4)

private def representative (t : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIco 1 0 t).1

private theorem measurable_representative : Measurable representative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

private theorem representative_coe (x : ℝ) : representative (x : UnitAddCircle) = Int.fract x := by
  change (AddCircle.equivIco 1 0 (x : UnitAddCircle) : ℝ) = _
  rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one]

def periodicPhase (p : Fin 4 → ℝ) (t : Torus) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, p i * representative (t i) : ℝ) : ℂ))

theorem measurable_periodicPhase (p : Fin 4 → ℝ) : Measurable (periodicPhase p) := by
  have hm : Measurable (fun t : Torus => ∑ i, p i * representative (t i)) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_representative.comp (measurable_pi_apply i)).const_mul _
  exact Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hm).const_mul _)

theorem norm_periodicPhase (p : Fin 4 → ℝ) (t : Torus) : ‖periodicPhase p t‖ = 1 := by
  unfold periodicPhase
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem torus_coefficients (V : Torus → ℂ) (hV : MemLp V 2 (volume : Measure Torus)) :
    ∃ γ : (Fin 4 → ℤ) → ℂ, HasSum (fun k => ‖γ k‖ ^ 2) (∫ t, ‖V t‖ ^ 2) ∧
      ∀ {w : Torus → ℂ} (_hw : MemLp w 2 (volume : Measure Torus)),
        HasSum (fun k => γ k * ∫ t : Torus, w t * mFourier k t)
          (∫ t : Torus, w t * V t) := by
  let f := hV.toLp V
  have hf : ⇑f =ᵐ[volume] V := hV.coeFn_toLp
  refine ⟨mFourierCoeff f, ?_, fun {w} hw => ?_⟩
  · have h := hasSum_sq_mFourierCoeff f
    have he : (∫ t, ‖f t‖ ^ 2) = ∫ t, ‖V t‖ ^ 2 :=
      integral_congr_ae (hf.mono fun t ht => congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)
    rwa [he] at h
  · have hc : MemLp (fun t => conj (w t)) 2 (volume : Measure Torus) := by
      exact hw.congr_norm (Complex.conjCLE.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ => (Complex.norm_conj _).symm)
    let W := hc.toLp _
    let L := innerSL ℂ W
    have hW : ⇑W =ᵐ[volume] fun t => conj (w t) := hc.coeFn_toLp
    have he (u : Lp ℂ 2 (volume : Measure Torus)) (v : Torus → ℂ) (hv : ⇑u =ᵐ[volume] v) :
        L u = ∫ t, w t * v t := by
      change inner ℂ W u = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hW, hv] with t ht ht'
      rw [RCLike.inner_apply', ht, ht', Complex.conj_conj]
    have h := (hasSum_mFourier_series_L2 f).mapL L
    rw [he f _ hf] at h
    refine h.congr_fun fun k => ?_
    rw [map_smul, he _ _ (coeFn_mFourierLp 2 k), smul_eq_mul]

/-- Pulling the torus phase back along the quotient map gives the fractional
part phase in the paper. -/
theorem periodicPhase_coe (p x : Fin 4 → ℝ) :
    periodicPhase p (fun i => (x i : UnitAddCircle)) =
      Complex.exp (Complex.I * ((∑ i, p i * Int.fract (x i) : ℝ) : ℂ)) := by
  simp only [periodicPhase, representative_coe]

local notation "X" => Fin 4 → ℝ
local notation "Index" => Fin 4 → ℤ

private def cell (k : Index) : Set X := {x | ∀ i, x i ∈ Set.Ioc (k i : ℝ) (k i + 1)}
private def cellNumber (x : X) : Index := fun i => ⌈x i⌉ - 1

private theorem cell_eq (k : Index) : cell k = cellNumber ⁻¹' {k} := by
  ext x
  change (∀ i, x i ∈ Set.Ioc (k i : ℝ) (k i + 1)) ↔ cellNumber x = k
  constructor
  · intro h
    funext i
    have hu : ⌈x i⌉ ≤ k i + 1 := Int.ceil_le.mpr (by exact_mod_cast (h i).2)
    have hl := Int.lt_ceil.mpr (h i).1
    change ⌈x i⌉ - 1 = k i
    omega
  · intro h i
    have he : ⌈x i⌉ = k i + 1 := by
      have hi := congrFun h i
      change ⌈x i⌉ - 1 = k i at hi
      omega
    exact ⟨Int.lt_ceil.mp (by omega), Int.ceil_le.mp (by omega : ⌈x i⌉ ≤ k i + 1) |>.trans_eq (by push_cast; ring)⟩

private theorem measurable_cell (k : Index) : MeasurableSet (cell k) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

private theorem finite_cellNumbers {f : X → ℂ} (hc : HasCompactSupport f) :
    ∃ S : Finset Index, ∀ x, f x ≠ 0 → cellNumber x ∈ S := by
  obtain ⟨M, _, hM⟩ := hc.isBounded.exists_pos_norm_lt
  let D : Set Index := {k | ∀ i, k i ∈ Set.Icc (⌈-M⌉ - 1) (⌈M⌉ - 1)}
  have hD : D.Finite := Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine ⟨hD.toFinset, fun x hx => hD.mem_toFinset.mpr fun i => ?_⟩
  have hn := (norm_le_pi_norm x i).trans (hM x (subset_tsupport _ hx)).le
  exact ⟨sub_le_sub_right (Int.ceil_mono (abs_le.mp hn).1) _,
    sub_le_sub_right (Int.ceil_mono (abs_le.mp hn).2) _⟩

private def torusQuotient (x : X) : Torus := fun i => x i
private def chart (k : Index) := measurableEquivPiIoc (fun i => (k i : ℝ))

private theorem periodize_integral {f : X → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (hc : HasCompactSupport f) :
    ∃ w : Torus → ℂ, MemLp w 2 (volume : Measure Torus) ∧
      ∀ {V : Torus → ℂ} {B : ℝ}, Measurable V → (∀ t, ‖V t‖ ≤ B) →
        (∫ t, w t * V t) = ∫ x, f x * V (torusQuotient x) := by
  classical
  obtain ⟨S, hS⟩ := finite_cellNumbers hc
  let w (k : Index) (t : Torus) := f (chart k t).1
  have hm (k : Index) : Measurable (w k) :=
    hf.comp (measurable_subtype_coe.comp (chart k).measurable)
  have hw (k : Index) (t : Torus) : ‖w k t‖ ≤ M := hM _
  refine ⟨fun t => ∑ k ∈ S, w k t, ?_, ?_⟩
  · refine MemLp.of_bound (Finset.measurable_sum _ fun k _ => hm k).aestronglyMeasurable
      (∑ _ ∈ S, M) (Filter.Eventually.of_forall fun t => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hw k t)
  intro V B hV hVb
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have htq : Measurable torusQuotient :=
    Measurable.of_eval fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have hi (k : Index) : Integrable (fun t => w k t * V t) :=
    memLp_one_iff_integrable.mp <| MemLp.of_bound ((hm k).mul hV).aestronglyMeasurable (M * B)
      (Filter.Eventually.of_forall fun t => by
        rw [norm_mul]
        exact mul_le_mul (hw k t) (hVb t) (norm_nonneg _) hM₀)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  let F (x : X) := f x * V (torusQuotient x)
  have hFi : Integrable F := by
    have hb (x : X) : ‖F x‖ ≤ M * B := by
      rw [show F x = f x * V (torusQuotient x) from rfl, norm_mul]
      exact mul_le_mul (hM x) (hVb _) (norm_nonneg _) hM₀
    have hFc : HasCompactSupport F := hc.mono (f' := F) (fun x hx hz => hx (by simp [F, hz]))
    exact memLp_one_iff_integrable.mp <| hFc.memLp_of_bound
      (hf.mul (hV.comp htq)).aestronglyMeasurable (M * B) (Filter.Eventually.of_forall hb)
  have he : F = fun x => ∑ k ∈ S, (cell k).indicator F x := by
    funext x
    by_cases hx : f x = 0
    · simp [F, hx, Set.indicator_apply]
    have hmem : cellNumber x ∈ S := hS x hx
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · rw [Set.indicator_of_mem (by rw [cell_eq]; rfl : x ∈ cell (cellNumber x))]
    · intro k _ hk
      rw [Set.indicator_of_notMem]
      rw [cell_eq]
      exact fun h => hk (Eq.symm h)
  change _ = ∫ x, F x
  calc
    _ = ∑ k ∈ S, ∫ x in cell k, F x := by
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_preimage _ (fun i => (k i : ℝ))]
      apply setIntegral_congr_fun (measurable_cell k)
      intro x hx
      have hh : chart k (torusQuotient x) = ⟨x, hx⟩ :=
        (chart k).apply_symm_apply ⟨x, hx⟩
      change f (chart k (torusQuotient x)).1 * V (torusQuotient x) = _
      rw [hh]
    _ = ∑ k ∈ S, ∫ x, (cell k).indicator F x := by
      exact Finset.sum_congr rfl fun k _ => (integral_indicator (measurable_cell k)).symm
    _ = _ := by
      rw [← integral_finsetSum _ (fun k _ => hFi.indicator (measurable_cell k))]
      exact congrArg (fun G : X → ℂ => ∫ x, G x) he.symm

private theorem monomial_coe (k : Index) (x : X) :
    mFourier k (torusQuotient x) =
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i, (k i : ℝ) * x i : ℝ) : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusQuotient, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun i _ => by push_cast; ring)

private theorem torus_integralSeries (V : Torus → ℂ) (hV : Measurable V)
    {B : ℝ} (hB : ∀ t, ‖V t‖ ≤ B) :
    ∃ γ : Index → ℂ, HasSum (fun k => ‖γ k‖ ^ 2) (∫ t, ‖V t‖ ^ 2) ∧
      ∀ {f : X → ℂ}, Measurable f → HasCompactSupport f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
        HasSum (fun k => γ k * ∫ x, f x *
          Complex.exp (Complex.I * ((2 * Real.pi * ∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))
          (∫ x, f x * V (torusQuotient x)) := by
  obtain ⟨γ, hγ, hsum⟩ := torus_coefficients V (MemLp.of_bound hV.aestronglyMeasurable B
    (Filter.Eventually.of_forall hB))
  refine ⟨γ, hγ, fun {f} hf hc ⟨M, hM⟩ => ?_⟩
  obtain ⟨w, hw, hper⟩ := periodize_integral hf hM hc
  have h := hsum hw
  rw [hper hV hB] at h
  refine h.congr_fun fun k => ?_
  have hnorm (t : Torus) : ‖mFourier k t‖ ≤ 1 := by
    exact ((mFourier k).norm_coe_le_norm t).trans_eq mFourier_norm
  rw [hper (mFourier k).continuous.measurable hnorm]
  simp_rw [monomial_coe]

/-- The rescaled series has angular frequencies `2πRk`, with the same
coefficients as the unit-cell series (paper lines 3389 and 3401). -/
theorem exists_rescaledTorus_integralSeries (V : Torus → ℂ) (hV : Measurable V)
    {B : ℝ} (hB : ∀ t, ‖V t‖ ≤ B) :
    ∃ γ : Index → ℂ, HasSum (fun k => ‖γ k‖ ^ 2) (∫ t, ‖V t‖ ^ 2) ∧
      ∀ {R : ℝ}, 0 < R → ∀ {f : X → ℂ}, Measurable f → HasCompactSupport f →
        (∃ M, ∀ x, ‖f x‖ ≤ M) →
        HasSum (fun k => γ k * ∫ x, f x *
          Complex.exp (Complex.I * ((2 * Real.pi * R * ∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))
          (∫ x, f x * V (fun i => (R * x i : UnitAddCircle))) := by
  obtain ⟨γ, hγ, hsum⟩ := torus_integralSeries V hV hB
  refine ⟨γ, hγ, fun {R} hR {f} hf hc ⟨M, hM⟩ => ?_⟩
  let G (x : X) := f (R⁻¹ • x)
  have hG : Measurable G := hf.comp ((continuous_id.const_smul R⁻¹ : Continuous fun x : X => R⁻¹ • x).measurable)
  have hcG : HasCompactSupport G := hc.comp_smul (inv_ne_zero hR.ne')
  have scale (V : X → ℂ) : (∫ x, G x * V x) =
      (R ^ 4 : ℝ) • ∫ x, f x * V (R • x) := by
    have he (x : X) : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure X)
      (fun x => f x * V (R • x)) hR.le
    have hd : Module.finrank ℝ X = 4 := by simp
    rw [hd] at h
    simpa only [he, G] using h
  have h := hsum hG hcG ⟨M, fun x => hM _⟩
  simp_rw [scale] at h
  have hh := h.mul_left ((R ^ 4 : ℝ)⁻¹ : ℂ)
  have hR4 : ((R ^ 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hR.ne')
  have hcancel (z w : ℂ) : ((R ^ 4 : ℝ) : ℂ)⁻¹ * (z * (((R ^ 4 : ℝ) : ℂ) * w)) = z * w := by
    rw [mul_left_comm _ z, ← mul_assoc _ _ w, inv_mul_cancel₀ hR4, one_mul]
  simp only [Complex.real_smul, hcancel, inv_mul_cancel_left₀ hR4] at hh
  refine hh.congr_fun fun k => ?_
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 4
  exact Finset.sum_congr rfl fun i _ => by ring

end Phi44.Proofs.W2
