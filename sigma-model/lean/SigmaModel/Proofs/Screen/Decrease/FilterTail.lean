module
public import SigmaModel.Proofs.Screen.Decrease.WaveLayer
public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.Bg.Oper.WaveCalculus.Calculus
public import SigmaModel.Proofs.Bg.Oper.Uniqueness.Average
public import SigmaModel.Statements.Cluster.Profile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The wave filter of L6051 and the distant-label estimate of L6070–L6072.
The integration of the layer recurrence adapts sigma-model,
`Statements/Screen/WaveAssembly.lean`. -/

public section
open MeasureTheory
open scoped ENat Interval NNReal InnerProductSpace

namespace SigmaModel.ScreenDecrease

open FormCalc Bg Spectrum ScreenWaveProof

private theorem wave_mul_unique {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} {Φ : (Fin 1 → ι) → ℝ} {W V V' : FormSp ℂ ν 1}
    (h : IsLabelMul Φ W V) (h' : IsLabelMul Φ W V') : V = V' := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h, h'] with q hq hq'
  apply PiLp.ext
  intro I
  exact (hq I).trans (hq' I).symm

private theorem wave_integral_nonneg_time (t C : ℝ) (ht : 0 ≤ t) (m : ℕ)
    (f : ℝ → ℝ) (hc : Continuous f) (hf : ∀ u, 0 ≤ f u)
    (hb : ∀ u ∈ Set.Icc 0 t, f u ≤ C * |u| ^ m) :
    |∫ u in (0 : ℝ)..t, |t - u| * f u| ≤ C * (t ^ (m + 2) / ((m + 1) * (m + 2))) := by
  have hcont : Continuous (fun u : ℝ => |t - u| * f u) := by fun_prop
  have hpol : Continuous (fun u : ℝ => C * (t * u ^ m - u ^ (m + 1))) := by fun_prop
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) ht
    (f := fun u => |t - u| * f u) fun u _ => mul_nonneg (abs_nonneg _) (hf u)
  rw [abs_of_nonneg hnonneg]
  calc
    _ ≤ ∫ u in (0 : ℝ)..t, C * (t * u ^ m - u ^ (m + 1)) := by
      apply intervalIntegral.integral_mono_on ht
        (hcont.intervalIntegrable _ _) (hpol.intervalIntegrable _ _)
      intro u hu
      have hh := hb u hu
      rw [abs_of_nonneg hu.1] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
      calc
        _ ≤ (t - u) * (C * u ^ m) := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu.2)
        _ = _ := by rw [pow_succ]; ring
    _ = _ := by
      have ha : IntervalIntegrable (fun x : ℝ => t * x ^ m) volume 0 t :=
        (by fun_prop : Continuous (fun x : ℝ => t * x ^ m)).intervalIntegrable _ _
      have hb' : IntervalIntegrable (fun x : ℝ => x ^ (m + 1)) volume 0 t :=
        (by fun_prop : Continuous (fun x : ℝ => x ^ (m + 1))).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ha hb',
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), Nat.cast_add, Nat.cast_one, sub_zero]
      rw [show m + 1 + 1 = m + 2 by omega, pow_succ t (m + 1)]
      field_simp
      ring
/-- Factorial propagation for a bounded free wave, at a constant-shifted pair potential. -/
theorem shifted_wave_tail {ι : Type} [Fintype ι] {n : ℕ}
    (β r k : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hn : 3 ≤ n) (hβ : 0 < β) (hr : 1 ≤ r)
    (hc : ∀ x y, c x y = c y x ∧ 0 ≤ c x y) (hd : ∀ x, ∑ y, c x y ≤ 4)
    (ρ : ι → ℕ∞) (hρ : ∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1) :
    let ν := expLaw (fun u => pairPotential β c g u + k)
    ∀ (F : FormSp ℂ ν 1) (Z : ℝ → FormSp ℂ ν 1),
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) F F →
      IsWave (hodgeGraph ℂ ν (fun _ => r / √β) 0) F 0 0 Z →
      (∀ t, ‖Z t‖ ≤ ‖F‖) →
      ∀ j : ℕ, ∀ t ≥ 0, ∀ V : FormSp ℂ ν 1,
        IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0) (Z t) V →
        ‖V‖ ≤ (4 * r ^ 2) ^ j * t ^ (2*j) / (Nat.factorial (2*j) : ℝ) * ‖F‖ := by
  classical
  intro ν F Z hF hZ hnorm
  have hzero : IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0)
      (0 : FormSp ℂ ν 1) 0 := by
    filter_upwards [Lp.coeFn_zero (Arr ℂ ι n 1) 2 ν] with q hq I
    change (0 : Lp (Arr ℂ ι n 1) 2 ν) q I = _
    rw [show (0 : FormSp ℂ ν 1).val = 0 from rfl, hq]
    simp
  have hLayer := shifted_wave_layer LocalisationPair.proof β r k c g hn hβ hr hc hd
    ρ hρ F 0 0 Z hF hzero hzero hZ
  intro j
  induction j with
  | zero =>
    intro t ht V hV
    obtain ⟨Z₀, _, hproj, hcontract, _⟩ := hLayer 0
    rw [wave_mul_unique hV (hproj t)]
    simpa using (hcontract t).trans (hnorm t)
  | succ j ih =>
    intro t ht V hV
    obtain ⟨Zₘ, hcont, hproj, _, hstep⟩ := hLayer j
    have hb (z : ℝ) (hz : z ∈ Set.Icc 0 t) :
        ‖Zₘ z‖ ≤ ((4 * r ^ 2) ^ j / (Nat.factorial (2*j) : ℝ) * ‖F‖) * |z| ^ (2*j) := by
      rw [abs_of_nonneg hz.1]
      convert ih z hz.1 (Zₘ z) (hproj z) using 1
      ring
    refine (hstep t V hV).trans ((mul_le_mul_of_nonneg_left
      (wave_integral_nonneg_time t _ ht (2*j) (fun z => ‖Zₘ z‖) hcont.norm
        (fun _ => norm_nonneg _) hb) (by positivity)).trans_eq ?_)
    rw [show 2 * (j + 1) = 2*j + 2 by omega, Nat.factorial_succ (2*j+1),
      Nat.factorial_succ (2*j), pow_succ]
    push_cast
    field_simp
    ring

@[expose] noncomputable def filterSymbol (z : ℝ≥0) : ℝ := screenWaveFilter 1 1 z

theorem filter_eq (z : ℝ≥0) :
    filterSymbol z = ∫ t in (0 : ℝ)..1, Real.cos (t * Real.sqrt z) := by
  simp [filterSymbol, screenWaveFilter]

/-- Averaging the bounded cosine multipliers preserves a bound on their pairings. -/
theorem filter_average_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (hP : IsCalculus P)
    (F V : E) (D : ℝ)
    (hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖⟪P (fun z => (Real.cos (t * Real.sqrt z) : ℂ)) F, V⟫_ℂ‖ ≤ D) :
    ‖⟪P (fun z => (filterSymbol z : ℂ)) F, V⟫_ℂ‖ ≤ D := by
  let m (t : ℝ) (z : ℝ≥0) : ℂ := (Real.cos (t * Real.sqrt z) : ℂ)
  let Z (t : ℝ) := P (m t) F
  let mvol := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ : IsFiniteMeasure mvol := by dsimp [mvol]; infer_instance
  have hm : Measurable (Function.uncurry m) := by dsimp [m, Function.uncurry]; fun_prop
  have hm1 (t : ℝ) (z : ℝ≥0) : ‖m t z‖ ≤ (1 : ℝ) := by
    rw [show m t z = (Real.cos (t * Real.sqrt z) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  obtain ⟨_, hAvg⟩ := SpectrumAverage.proof E P hP ℝ mvol m (fun _ => 1)
    hm (integrable_const 1) hm1
  obtain ⟨hZi, hQ⟩ := hAvg F
  have heq : (fun z => (∫ t, m t z ∂mvol)) = fun z => (filterSymbol z : ℂ) := by
    funext z
    rw [filter_eq, intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal]
  rw [← heq, hQ]
  change ‖⟪∫ t, Z t ∂mvol, V⟫_ℂ‖ ≤ _
  rw [norm_inner_symm, ← integral_inner hZi V]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbound : ∀ᵐ t ∂mvol, ‖⟪V,Z t⟫_ℂ‖ ≤
      D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_inner_symm]
    exact hpt t ⟨ht.1.le, ht.2⟩
  have h := integral_mono_of_nonneg (μ := mvol)
    (f := fun t => ‖⟪V,Z t⟫_ℂ‖) (g := fun _ => D)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _) hbound
  simpa [mvol] using h

/-- In the calculus of the graph at speed r/√β the filter has unit time.
The pairing of its output with labels at distance j has a factorial tail. -/
theorem filter_tail {ι : Type} [Fintype ι] {n : ℕ}
    (β r k : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hn : 3 ≤ n) (hβ : 0 < β) (hr : 1 ≤ r)
    (hc : ∀ x y, c x y = c y x ∧ 0 ≤ c x y) (hd : ∀ x, ∑ y, c x y ≤ 4)
    (ρ : ι → ℕ∞) (hρ : ∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1) :
    let ν := expLaw (fun u => pairPotential β c g u + k)
    ∀ P, IsFormCalculus (hodgeGraph ℂ ν (fun _ => r / √β) 0) P →
    ∀ (F V : FormSp ℂ ν 1) (j : ℕ),
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) F F →
      IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0) V V →
      ‖⟪P (fun z => (filterSymbol z : ℂ)) F, V⟫_ℂ‖ ≤
        (4*r^2)^j / (Nat.factorial (2*j) : ℝ) * (‖F‖ * ‖V‖) := by
  classical
  intro ν P hP F V j hF hV
  let G := hodgeGraph ℂ ν (fun _ => r / √β) 0
  let m (t : ℝ) (z : ℝ≥0) : ℂ := (Real.cos (t * Real.sqrt z) : ℂ)
  let Z (t : ℝ) := P (m t) F
  have hcal := WaveCalculus.proof _ _ G P hP
  have hZ : IsWave G F 0 0 Z := by
    simpa [Z, m] using hcal.2 F 0
  have hnorm (t : ℝ) : ‖Z t‖ ≤ ‖F‖ := by
    have h : ‖P (m t)‖ ≤ 1 := (hcal.1 t).2.2.1
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      convert mul_le_mul_of_nonneg_right h (norm_nonneg F) using 1; rw [one_mul])
  let S := retained (ν := ν) {x | (j : ℕ∞) ≤ ρ x}
  have hVs : V ∈ S := by
    have h := label_mul_projection_unique {x | (j : ℕ∞) ≤ ρ x} V V
      (by
        filter_upwards [hV] with q hq I
        by_cases hi : (j : ℕ∞) ≤ ρ (I 0).1 <;>
          simpa only [labels, hi, ite_true, ite_false] using hq I)
    rw [h]
    exact S.starProjection_apply_mem _
  have hpt (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      ‖⟪Z t, V⟫_ℂ‖ ≤ (4*r^2)^j / (Nat.factorial (2*j) : ℝ) * (‖F‖ * ‖V‖) := by
    have he := S.starProjection_inner_eq_zero (Z t) V hVs
    rw [inner_sub_left, sub_eq_zero] at he
    rw [he]
    have hmul : IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0)
        (Z t) (S.starProjection (Z t)) := by
      filter_upwards [retained_projection_apply {x | (j : ℕ∞) ≤ ρ x} (Z t)] with q hq I
      by_cases hi : (j : ℕ∞) ≤ ρ (I 0).1 <;> simp [S, labels, hq I, hi]
    have hw := shifted_wave_tail β r k c g hn hβ hr hc hd ρ hρ F Z hF hZ hnorm j
      t ht.1 (S.starProjection (Z t)) hmul
    refine (norm_inner_le_norm _ _).trans ?_
    have ht' : t^(2*j) ≤ 1 := pow_le_one₀ ht.1 ht.2
    calc
      _ ≤ ((4*r^2)^j * t^(2*j) / (Nat.factorial (2*j) : ℝ) * ‖F‖) * ‖V‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ _ := by
        calc
          _ ≤ ((4*r^2)^j * 1 / (Nat.factorial (2*j) : ℝ) * ‖F‖) * ‖V‖ := by gcongr
          _ = _ := by ring
  exact filter_average_pair P hP.calculus F V _ hpt

end SigmaModel.ScreenDecrease
