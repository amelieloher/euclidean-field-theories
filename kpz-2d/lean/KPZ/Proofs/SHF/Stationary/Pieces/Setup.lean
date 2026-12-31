module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.UniformBounds
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Common.GaussianKernels
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Lemma 4.5 of the SHF paper: the setting of the stationary sequence

Source: `paper-shf/sections/04-stationary.tex:8-27` ((e.seq), (O1)-(O4)) and the uses of
(e.unif.M) in the proof of Lemma 4.5 (`04:118-132`).

For a stationary sequence in units of `R_*` (`θ = θ_*`, so `R_* = 1` and `ε_k = e^{-2π/v_k}`)
with `v_k ≤ 1`, `L_k ≥ 8`:
* `measure_eq`: `ν^{(k)}_t = e^{H_t - F_1(H_0, 0)} dx`, and `heatMass_eq`: almost surely
  `∫ p_b(y - x) ν^{(k)}_t(dx) = e^{F_b(ν^{(k)}_t, y)}`;
* `heatMass_upper`, `heatMass_lower`: the heat masses are tight in `(0, ∞)` uniformly in `k`,
  from (e.unif.M) with `p = 1` and Markov's inequality;
* `tail_le`: `p_b(y - x) 1_{|x| ≥ N} ≤ 2 e^{-(N - |y|)²/(4b)} p_{2b}(y - x)`, so the tails of the
  heat masses are controlled by the heat masses at the time `2b`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.PiecesProof

variable {η : Mollifier}

/-- `R_*(θ_*) = 1`. -/
public theorem unitLength_thetaStar (η : Mollifier) : unitLength η (thetaStar η) = 1 := by
  simp [unitLength]

/-- The data of Lemma 4.5: a stationary sequence in units of `R_*` with (e.seq). -/
public structure IsSeq (S : StationarySequence η (unitLength η (thetaStar η))) : Prop where
  v_le : ∀ k, S.v k ≤ 1
  side_ge : ∀ k, 8 ≤ S.side k

variable {S : StationarySequence η (unitLength η (thetaStar η))}

/-- `ε_k = e^{-2π/v_k}`: the equation is in units of `R_*`. -/
public theorem eps_eq (k : ℕ) : S.eps k = refCutoff (S.v k) := by
  have h : lengthOf (S.eps k) (S.v k) = 1 := (S.length_eq k).trans (unitLength_thetaStar η)
  rw [lengthOf] at h
  rw [refCutoff, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h

/-- The stationary solution with `ε_k = e^{-2π/v_k}`. -/
public theorem stationary' (k : ℕ) :
    IsStationarySolution η (refCutoff (S.v k)) (S.v k) (S.ξ k) (S.P k) (S.H k) := by
  rw [← eps_eq]
  exact S.stationary k

/-- `ν^{(k)}_t = e^{H_t - F_1(H_0, 0)} dx`. -/
public theorem measure_eq (k : ℕ) (t : ℝ) : S.measure k t = heightMeasure (S.H k) 1 t := by
  exact congrArg (fun R => heightMeasure (S.H k) R t) (unitLength_thetaStar η)

/-- The measures `ν^{(k)}_t(ω)` are locally finite. -/
public theorem locallyFinite_measure (k : ℕ) (t : ℝ) (ω : S.Ω k) :
    IsLocallyFiniteMeasure (S.measure k t ω) := by
  unfold StationarySequence.measure heightMeasure
  exact IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)

/-- The side of the `k`-th torus is positive and finite. -/
public theorem side_pos (hS : IsSeq S) (k : ℕ) :
    0 < ENNReal.ofReal (S.side k) ∧ ENNReal.ofReal (S.side k) < ⊤ :=
  ⟨ENNReal.ofReal_pos.2 (lt_of_lt_of_le (by norm_num) (hS.side_ge k)), ENNReal.ofReal_lt_top⟩

/-- Almost surely `∫ p_b(y - x) ν^{(k)}_t(dx) = e^{F_b(ν^{(k)}_t, y)}`. -/
public theorem heatMass_eq (hS : IsSeq S) (k : ℕ) (t : ℝ) {b : ℝ} (hb : 0 < b) (y : Plane) :
    ∀ᵐ ω ∂S.P k, heatMass b (S.measure k t ω) y =
      ENNReal.ofReal (Real.exp (measureHeight b (S.measure k t ω) y)) := by
  filter_upwards [UniformBoundsProof.bounded_ae (side_pos hS k).1 (side_pos hS k).2
    (stationary' (S := S) k) t] with ω ⟨K, hK⟩
  rw [measure_eq]
  unfold heightMeasure
  have hC : ∀ x, S.H k t ω x ≤ K := fun x => (le_abs_self _).trans (hK x)
  rw [measureHeight, UniformBoundsProof.heatMass_withDensity hb (S.H k t ω).continuous.measurable
    hC, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_log (Real.exp_pos _)]

/-- A bound `B ≥ 1` with `b ∈ [B⁻¹, B]`, `t ≤ B`, `|y| ≤ B`. -/
public theorem exists_bound {b : ℝ} (hb : 0 < b) (t : ℝ) (y : Plane) :
    ∃ B : ℝ, 1 ≤ B ∧ B⁻¹ ≤ b ∧ b ≤ B ∧ t ≤ B ∧ ‖y‖ ≤ B := by
  set B := max (max (max b b⁻¹) t) (max ‖y‖ 1)
  have h1 : 1 ≤ B := le_max_of_le_right (le_max_right _ _)
  have hbi : b⁻¹ ≤ B := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  refine ⟨B, h1, ?_, le_max_of_le_left (le_max_of_le_left (le_max_left _ _)),
    le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _)⟩
  exact (inv_le_comm₀ (by linarith : (0 : ℝ) < B) hb).2 hbi

/-- Markov's inequality for `F_b(ν^{(k)}_t, y)`, uniformly in `k`, from (e.unif.M) with `p = 1`. -/
public theorem height_tail (hS : IsSeq S) {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t)
    (y : Plane) : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ a : ℝ, 0 < a →
      S.P k {ω | a ≤ |measureHeight b (S.measure k t ω) y|} ≤ ENNReal.ofReal (C / a) := by
  obtain ⟨B, hB, hbB, hbB', htB, hyB⟩ := exists_bound hb t y
  obtain ⟨C, hC, h⟩ := uniformBounds η B 1 hB le_rfl
  refine ⟨C, hC, fun k a ha => ?_⟩
  have hk := (h (S.v k) (S.side k) (S.v_pos k) (hS.v_le k) (hS.side_ge k) (S.Ω k) (S.P k)
    (S.ξ k) (S.H k) (S.white k) (stationary' k)).1 b t y hbB hbB' ht htB hyB
  rw [ENNReal.ofReal_one] at hk
  have hM := mul_meas_ge_le_pow_eLpNorm' (S.P k) one_ne_zero ENNReal.one_ne_top
    (f := fun ω => measureHeight b (heightMeasure (S.H k) 1 t ω) y) (ENNReal.ofReal a)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hM
  have hset : {ω | a ≤ |measureHeight b (S.measure k t ω) y|} ⊆
      {ω | ENNReal.ofReal a ≤ ‖measureHeight b (heightMeasure (S.H k) 1 t ω) y‖ₑ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, measure_eq] at hω ⊢
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hω
  calc S.P k {ω | a ≤ |measureHeight b (S.measure k t ω) y|}
      ≤ S.P k {ω | ENNReal.ofReal a ≤ ‖measureHeight b (heightMeasure (S.H k) 1 t ω) y‖ₑ} :=
        measure_mono hset
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal a := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ha)) (Or.inl ENNReal.ofReal_ne_top),
          mul_comm]
        exact hM.trans hk
    _ = ENNReal.ofReal (C / a) := (ENNReal.ofReal_div_of_pos ha).symm

/-- The heat masses `∫ p_b(y - x) ν^{(k)}_t(dx)` are bounded in probability, uniformly in `k`. -/
public theorem heatMass_upper (hS : IsSeq S) {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t)
    (y : Plane) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ ∀ k,
      S.P k {ω | ENNReal.ofReal M < heatMass b (S.measure k t ω) y} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, h⟩ := height_tail hS hb ht y
  refine ⟨Real.exp (C / ε), Real.exp_pos _, fun k => ?_⟩
  refine le_trans (measure_mono_ae ?_) ((h k (C / ε) (by positivity)).trans_eq (by
    rw [div_div_cancel₀ hC.ne']))
  filter_upwards [heatMass_eq hS k t hb y] with ω hω hlt
  simp only [hω] at hlt ⊢
  have := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 hlt
  rw [Real.exp_lt_exp] at this
  exact this.le.trans (le_abs_self _)

/-- The heat masses `∫ p_b(y - x) ν^{(k)}_t(dx)` are bounded away from zero in probability,
uniformly in `k`. -/
public theorem heatMass_lower (hS : IsSeq S) {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t)
    (y : Plane) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ k,
      S.P k {ω | heatMass b (S.measure k t ω) y < ENNReal.ofReal δ} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, h⟩ := height_tail hS hb ht y
  refine ⟨Real.exp (-(C / ε)), Real.exp_pos _, fun k => ?_⟩
  refine le_trans (measure_mono_ae ?_) ((h k (C / ε) (by positivity)).trans_eq (by
    rw [div_div_cancel₀ hC.ne']))
  filter_upwards [heatMass_eq hS k t hb y] with ω hω hlt
  simp only [hω] at hlt ⊢
  have := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 hlt
  rw [Real.exp_lt_exp] at this
  rw [abs_of_neg (by linarith [show 0 < C / ε by positivity])]
  linarith

/-- `p_b(y - x) 1_{|x| ≥ N} ≤ 2 e^{-(N - |y|)²/(4b)} p_{2b}(y - x)` for `|y| ≤ N`. -/
public theorem kernel_tail_le {b : ℝ} (hb : 0 < b) {y : Plane} {N : ℝ} (hyN : ‖y‖ ≤ N)
    {x : Plane} (hx : N ≤ ‖x‖) :
    heatKernel b (y - x) ≤ 2 * Real.exp (-(N - ‖y‖) ^ 2 / (4 * b)) * heatKernel (2 * b) (y - x) := by
  rw [heatKernel_double_time hb]
  have hp : 0 ≤ heatKernel (2 * b) (y - x) := by unfold heatKernel; positivity
  have hd : N - ‖y‖ ≤ ‖y - x‖ := by
    have := norm_sub_norm_le x y
    rw [norm_sub_rev] at this
    linarith
  have he : Real.exp (-‖y - x‖ ^ 2 / (4 * b)) ≤ Real.exp (-(N - ‖y‖) ^ 2 / (4 * b)) := by
    rw [Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity), neg_le_neg_iff]
    exact pow_le_pow_left₀ (by linarith) hd 2
  calc 2 * heatKernel (2 * b) (y - x) * Real.exp (-‖y - x‖ ^ 2 / (4 * b))
      ≤ 2 * heatKernel (2 * b) (y - x) * Real.exp (-(N - ‖y‖) ^ 2 / (4 * b)) := by gcongr
    _ = _ := by ring

/-- The tail of a heat mass is bounded by the heat mass at the double time. -/
public theorem setLIntegral_tail_le {b : ℝ} (hb : 0 < b) {y : Plane} {N : ℝ} (hyN : ‖y‖ ≤ N)
    (μ : Measure Plane) :
    ∫⁻ x in {x | N ≤ ‖x‖}, ENNReal.ofReal (heatKernel b (y - x)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (-(N - ‖y‖) ^ 2 / (4 * b))) * heatMass (2 * b) μ y := by
  rw [heatMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_le_lintegral _ _).trans' (setLIntegral_mono' ?_ fun x hx => ?_)
  · exact measurableSet_le measurable_const measurable_norm
  · rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (kernel_tail_le hb hyN hx)

/-- The tails of the heat masses tend to zero in probability, uniformly in `k`. -/
public theorem tail_prob (hS : IsSeq S) {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) (y : Plane)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ k,
      S.P k {ω | ENNReal.ofReal lam <
        ∫⁻ x in {x | N ≤ ‖x‖}, ENNReal.ofReal (heatKernel b (y - x)) ∂(S.measure k t ω)} ≤
        ENNReal.ofReal ε := by
  obtain ⟨M, hM, hMk⟩ := heatMass_upper hS (by positivity : 0 < 2 * b) ht y hε
  -- `2 e^{-r²/(4b)} M ≤ lam` for `r ≥ r₀`
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ 2 * Real.exp (-r₀ ^ 2 / (4 * b)) * M ≤ lam := by
    have hlim : Tendsto (fun r : ℝ => 2 * Real.exp (-r ^ 2 / (4 * b)) * M) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => -r ^ 2 / (4 * b)) atTop atBot := by
        have h2 : Tendsto (fun r : ℝ => -r ^ 2) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
        exact Tendsto.atBot_div_const (by positivity) h2
      simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul 2).mul_const M
    obtain ⟨r, hr⟩ := (hlim.eventually (ge_mem_nhds hlam) |>.and (eventually_ge_atTop 0)).exists
    exact ⟨r, hr.2, hr.1⟩
  refine ⟨r₀ + ‖y‖, fun N hN k => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans (hMk k)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hyN : ‖y‖ ≤ N := by linarith [hr₀.1]
  have hle := setLIntegral_tail_le hb hyN (S.measure k t ω)
  have hexp : 2 * Real.exp (-(N - ‖y‖) ^ 2 / (4 * b)) ≤ 2 * Real.exp (-r₀ ^ 2 / (4 * b)) := by
    have hsq : r₀ ^ 2 ≤ (N - ‖y‖) ^ 2 := pow_le_pow_left₀ hr₀.1 (by linarith) 2
    have hle' : -(N - ‖y‖) ^ 2 / (4 * b) ≤ -r₀ ^ 2 / (4 * b) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle') (by norm_num)
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : ENNReal.ofReal (2 * Real.exp (-(N - ‖y‖) ^ 2 / (4 * b))) *
      heatMass (2 * b) (S.measure k t ω) y ≤ ENNReal.ofReal lam := by
    calc _ ≤ ENNReal.ofReal (2 * Real.exp (-r₀ ^ 2 / (4 * b))) * ENNReal.ofReal M :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) hcon
      _ = ENNReal.ofReal (2 * Real.exp (-r₀ ^ 2 / (4 * b)) * M) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hr₀.2
  exact (lt_irrefl _ (hω.trans_le (hle.trans h1)))

end KPZ.SHF.PiecesProof
