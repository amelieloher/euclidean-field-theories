module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
import Phi44Eps.Proofs.Foundations.LaplaceTransforms.Calculus
import Phi44Eps.Proofs.Foundations.LaplaceTransforms.Limits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The resolvent of a subordinator

For a measure `m` on `(0,∞)` with `∫ u m(du) < ∞` and `d > 0`, the function `1/(d + ∫ (1 - e^{-ut}) m(du))` of `t ≥ 0` is the Laplace transform of a finite measure
(`exists_resolvent`). This is the positivity in "`𝒢_r` is the resolvent, at `d_r`, of a symmetric Lévy process" (`paper/phi44eps.tex`, line 4310): the process is a Brownian motion at the
times of the subordinator. For a finite `m` the measure is a geometric series of convolutions; the general case is a limit.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FreeField

private theorem ae_nonneg {σ : Measure ℝ} (h : σ (Iio 0) = 0) : ∀ᵐ u ∂σ, 0 ≤ u := by
  refine (measure_eq_zero_iff_ae_notMem.1 h).mono fun u hu => ?_
  simpa using hu

theorem exp_neg_mul_le_one {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) : Real.exp (-u * t) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hu ht])

theorem integrable_exp_neg_mul {σ : Measure ℝ} [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun u => Real.exp (-u * t)) σ := by
  refine Integrable.of_bound (by fun_prop) 1 (hσ.mono fun u hu => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_mul_le_one hu ht

private theorem transform_zero {σ : Measure ℝ} {L : ℝ → ℝ} (h : IsLaplaceTransform σ L) : L 0 = σ.real univ := by
  rw [h.eq 0 le_rfl]
  simp

private theorem transform_nonneg {σ : Measure ℝ} {L : ℝ → ℝ} (h : IsLaplaceTransform σ L) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ L t := by
  rw [h.eq t ht]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

/-- The first moment is the supremum of the difference quotients at `0`. -/
private theorem moment_le {σ : Measure ℝ} {L : ℝ → ℝ} (h : IsLaplaceTransform σ L) {M : ℝ} (hM : 0 ≤ M) (hL : ∀ t, 0 < t → L 0 - L t ≤ M * t) :
    Integrable (fun u : ℝ => u) σ ∧ ∫ u, u ∂σ ≤ M := by
  have h0 := ae_nonneg h.nonneg
  have h1 : ∫⁻ u, ENNReal.ofReal u ∂σ ≤ ENNReal.ofReal M := by
    refine le_of_tendsto (laplaceTransformCalculus σ L h).2.2.2.2.2.2 (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ ht).2 (hL t ht))
  have hi : Integrable (fun u : ℝ => u) σ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) h0).1 (h1.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 (by fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal hM h1

/-- Limits of Laplace transforms with bounded masses and bounded difference quotients at `0`. -/
private theorem exists_limit {Ls : ℕ → ℝ → ℝ} {L : ℝ → ℝ} {M : ℝ} (h : ∀ i, ∃ σ, IsLaplaceTransform σ (Ls i)) (h0 : ∀ i, Ls i 0 ≤ M)
    (h1 : ∀ i t, 0 < t → Ls i 0 - Ls i t ≤ M * t) (hL : ∀ t, 0 ≤ t → Tendsto (fun i => Ls i t) atTop (𝓝 (L t))) :
    ∃ σ, IsLaplaceTransform σ L := by
  choose σ hσ using h
  obtain ⟨σ', h', -⟩ := laplaceTransformLimit ℕ atTop σ Ls L M (.of_forall fun i => by
    have hM : 0 ≤ M := (transform_nonneg (hσ i) le_rfl).trans (h0 i)
    exact ⟨hσ i, (transform_zero (hσ i)).symm.trans_le (h0 i), moment_le (hσ i) hM (h1 i)⟩) hL
  exact ⟨σ', h'⟩

/-- `a (1 + N S)` for two Laplace transforms `N` and `S`. -/
private theorem exists_step {N S : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hN : ∃ σ, IsLaplaceTransform σ N) (hS : ∃ σ, IsLaplaceTransform σ S) :
    ∃ σ, IsLaplaceTransform σ fun t => a * (1 + N t * S t) := by
  obtain ⟨σ, hσ⟩ := hN
  obtain ⟨ρ, hρ⟩ := hS
  have := hσ.isFiniteMeasure
  have := hρ.isFiniteMeasure
  have hm : Measurable fun z : ℝ × ℝ => z.1 + z.2 := by fun_prop
  have hpos : ∀ᵐ z ∂σ.prod ρ, 0 ≤ z.1 + z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_nonneg hσ.nonneg), Measure.quasiMeasurePreserving_snd.ae (ae_nonneg hρ.nonneg)] with z h1 h2
    exact add_nonneg h1 h2
  have hpos' : ∀ᵐ u ∂(σ.prod ρ).map fun z => z.1 + z.2, 0 ≤ u := (ae_map_iff hm.aemeasurable measurableSet_Ici).2 hpos
  refine ⟨ENNReal.ofReal a • (Measure.dirac 0 + (σ.prod ρ).map fun z => z.1 + z.2), ⟨by
    have : IsFiniteMeasure ((σ.prod ρ).map fun z => z.1 + z.2) := inferInstance
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top, ?_, fun t ht => ?_⟩⟩
  · have h2 : (σ.prod ρ).map (fun z => z.1 + z.2) (Iio 0) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      exact hpos'.mono fun u hu => by simpa using hu
    simp [h2]
  · rw [integral_smul_measure, integral_add_measure (integrable_exp_neg_mul (by simp) ht) (integrable_exp_neg_mul hpos' ht), integral_dirac,
      integral_map hm.aemeasurable (by fun_prop), hσ.eq t ht, hρ.eq t ht, ENNReal.toReal_ofReal ha, ← integral_prod_mul]
    simp only [neg_zero, zero_mul, Real.exp_zero, smul_eq_mul]
    congr 3
    funext z
    rw [← Real.exp_add]
    congr 1
    ring

/-- The partial sums of the geometric series `∑ N^k/a^{k+1}`. -/
private noncomputable def partialSum (a : ℝ) (N : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => a⁻¹ * (1 + N t * partialSum a N n t)

private theorem partialSum_eq {a : ℝ} (ha : 0 < a) (N : ℝ → ℝ) {t : ℝ} (h : N t < a) (n : ℕ) :
    partialSum a N n t = (a - N t)⁻¹ * (1 - (N t / a) ^ n) := by
  have h1 : a - N t ≠ 0 := (sub_pos.2 h).ne'
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, ih, pow_succ]
    field_simp
    ring

/-- The resolvent of a compound Poisson process, at `a - N(0)`. -/
private theorem exists_geometric {N : ℝ → ℝ} {a m : ℝ} (hN : ∃ σ, IsLaplaceTransform σ N) (ha : N 0 < a) (hle : ∀ t, 0 ≤ t → N t ≤ N 0) (hm : 0 ≤ m)
    (hq : ∀ t, 0 < t → N 0 - N t ≤ m * t) : ∃ σ, IsLaplaceTransform σ fun t => (a - N t)⁻¹ := by
  obtain ⟨σ, hσ⟩ := hN
  have hN0 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ N t := transform_nonneg hσ ht
  have ha0 : 0 < a := (hN0 le_rfl).trans_lt ha
  have hx : 0 < a - N 0 := sub_pos.2 ha
  have hlt {t : ℝ} (ht : 0 ≤ t) : N t < a := (hle t ht).trans_lt ha
  have hS {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : partialSum a N n t ≤ (a - N t)⁻¹ := by
    rw [partialSum_eq ha0 N (hlt ht)]
    have h1 : 0 ≤ (N t / a) ^ n := pow_nonneg (div_nonneg (hN0 ht) ha0.le) n
    exact mul_le_of_le_one_right (inv_pos.2 (sub_pos.2 (hlt ht))).le (by linarith)
  have hD {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : partialSum a N n 0 - partialSum a N n t ≤ (a - N 0)⁻¹ - (a - N t)⁻¹ := by
    have hy : 0 < a - N t := sub_pos.2 (hlt ht)
    induction n with
    | zero =>
      simp only [partialSum, sub_self, sub_nonneg]
      exact inv_anti₀ hx (by linarith [hle t ht])
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left ih (hN0 le_rfl)
      have h2 := mul_le_mul_of_nonneg_left (hS ht n) (sub_nonneg.2 (hle t ht))
      calc partialSum a N (n + 1) 0 - partialSum a N (n + 1) t
          = a⁻¹ * (N 0 * (partialSum a N n 0 - partialSum a N n t) + (N 0 - N t) * partialSum a N n t) := by simp only [partialSum]; ring
        _ ≤ a⁻¹ * (N 0 * ((a - N 0)⁻¹ - (a - N t)⁻¹) + (N 0 - N t) * (a - N t)⁻¹) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_pos.2 ha0).le
        _ = _ := by field_simp; ring
  refine exists_limit (Ls := partialSum a N) (M := (a - N 0)⁻¹ + m * ((a - N 0)⁻¹ * (a - N 0)⁻¹)) (fun n => ?_)
    (fun n => (hS le_rfl n).trans (le_add_of_nonneg_right (by positivity))) (fun n t ht => ?_) fun t ht => ?_
  · induction n with
    | zero => exact ⟨0, inferInstance, by simp, fun t _ => by simp [partialSum]⟩
    | succ n ih => exact exists_step (inv_pos.2 ha0).le ⟨σ, hσ⟩ ih
  · have hy : 0 < a - N t := sub_pos.2 (hlt ht.le)
    have h1 : (a - N 0)⁻¹ - (a - N t)⁻¹ = (N 0 - N t) * ((a - N 0)⁻¹ * (a - N t)⁻¹) := by field_simp; ring
    have h2 : (a - N t)⁻¹ ≤ (a - N 0)⁻¹ := inv_anti₀ hx (by linarith [hle t ht.le])
    calc _ ≤ _ := hD ht.le n
      _ = _ := h1
      _ ≤ m * t * ((a - N 0)⁻¹ * (a - N 0)⁻¹) := by
          gcongr
          exact hq t ht
      _ ≤ _ := by nlinarith [mul_pos ht (inv_pos.2 hx)]
  · have h1 : Tendsto (fun n : ℕ => (N t / a) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hN0 ht) ha0.le) ((div_lt_one ha0).2 (hlt ht))
    have h2 := (h1.const_sub 1).const_mul (a - N t)⁻¹
    rw [sub_zero, mul_one] at h2
    exact h2.congr fun n => (partialSum_eq ha0 N (hlt ht) n).symm

theorem one_sub_exp_bounds {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-u * t) ∧ 1 - Real.exp (-u * t) ≤ t * u :=
  ⟨by linarith [exp_neg_mul_le_one hu ht], by linarith [Real.add_one_le_exp (-u * t)]⟩

/-- **The resolvent of a subordinator** with the Lévy measure `m`, at `d > 0`. -/
theorem exists_resolvent {m : Measure ℝ} (hm : ∀ᵐ u ∂m, 0 < u) (hi : Integrable (fun u : ℝ => u) m) {d : ℝ} (hd : 0 < d) :
    ∃ σ, IsLaplaceTransform σ fun t => (d + ∫ u, (1 - Real.exp (-u * t)) ∂m)⁻¹ := by
  let s : ℕ → Set ℝ := fun n => Ioi (1 / ((n : ℝ) + 1))
  have hs0 (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hfin (n : ℕ) : IsFiniteMeasure (m.restrict (s n)) := isFiniteMeasure_restrict.2 (hi.measure_gt_lt_top (hs0 n)).ne
  have hpos (n : ℕ) : ∀ᵐ u ∂m.restrict (s n), 0 ≤ u := ae_restrict_of_ae (hm.mono fun u hu => hu.le)
  have hM : 0 ≤ ∫ u, u ∂m := integral_nonneg_of_ae (hm.mono fun u hu => hu.le)
  have hexp {t : ℝ} (ht : 0 ≤ t) : Integrable (fun u => 1 - Real.exp (-u * t)) m := by
    refine (hi.const_mul t).mono' (by fun_prop) (hm.mono fun u hu => ?_)
    obtain ⟨h1, h2⟩ := one_sub_exp_bounds hu.le ht
    rwa [Real.norm_of_nonneg h1]
  have hnn {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ ∫ u in s n, (1 - Real.exp (-u * t)) ∂m :=
    integral_nonneg_of_ae ((hpos n).mono fun u hu => (one_sub_exp_bounds hu ht).1)
  have hle {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : ∫ u in s n, (1 - Real.exp (-u * t)) ∂m ≤ (∫ u, u ∂m) * t := by
    refine (setIntegral_le_integral (hexp ht) (hm.mono fun u hu => (one_sub_exp_bounds hu.le ht).1)).trans ?_
    rw [mul_comm, ← integral_const_mul]
    exact integral_mono_ae (hexp ht) (hi.const_mul t) (hm.mono fun u hu => (one_sub_exp_bounds hu.le ht).2)
  have hsub {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
      ∫ u in s n, (1 - Real.exp (-u * t)) ∂m = (m.restrict (s n)).real univ - ∫ u in s n, Real.exp (-u * t) ∂m := by
    rw [integral_sub (integrable_const _) (integrable_exp_neg_mul (hpos n) ht)]
    simp
  have hzero (n : ℕ) : ∫ u in s n, Real.exp (-u * 0) ∂m = (m.restrict (s n)).real univ := by simp
  refine exists_limit (Ls := fun n t => (d + ∫ u in s n, (1 - Real.exp (-u * t)) ∂m)⁻¹) (M := d⁻¹ + (∫ u, u ∂m) * (d⁻¹ * d⁻¹)) (fun n => ?_)
    (fun n => ?_) (fun n t ht => ?_) fun t ht => ?_
  · have hg := exists_geometric (N := fun t => ∫ u in s n, Real.exp (-u * t) ∂m) (a := d + (m.restrict (s n)).real univ) (m := ∫ u, u ∂m)
      ⟨m.restrict (s n), hfin n, by
        rw [measure_eq_zero_iff_ae_notMem]
        exact (hpos n).mono fun u hu => by simpa using hu, fun t _ => rfl⟩
      (by simp only [hzero]; linarith) (fun t ht => by simp only [hzero]; linarith [hnn ht n, hsub ht n]) hM
      (fun t ht => by simp only [hzero]; linarith [hle ht.le n, hsub ht.le n])
    obtain ⟨σ, h1, h2, h3⟩ := hg
    refine ⟨σ, h1, h2, fun t ht => ?_⟩
    rw [← h3 t ht, hsub ht n]
    simp only [add_sub_assoc]
  · simp only [mul_zero, Real.exp_zero, sub_self, integral_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [mul_zero, Real.exp_zero, sub_self, integral_zero, add_zero]
    have h1 := hnn ht.le n
    have h2 := hle ht.le n
    generalize ∫ u in s n, (1 - Real.exp (-u * t)) ∂m = b at h1 h2 ⊢
    have h3 : (d + b)⁻¹ ≤ d⁻¹ := inv_anti₀ hd (by linarith)
    calc d⁻¹ - (d + b)⁻¹ = b * (d⁻¹ * (d + b)⁻¹) := by field_simp; ring
      _ ≤ (∫ u, u ∂m) * t * (d⁻¹ * d⁻¹) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos ht (inv_pos.2 hd)]
  · have hU : ⋃ n, s n = Ioi 0 := by
      ext u
      simp only [s, mem_iUnion, mem_Ioi]
      exact ⟨fun ⟨n, hn⟩ => (hs0 n).trans hn, fun hu => exists_nat_one_div_lt hu⟩
    have hmono : Monotone s := fun i j hij => Ioi_subset_Ioi (by gcongr)
    have h1 := tendsto_setIntegral_of_monotone (μ := m) (f := fun u => 1 - Real.exp (-u * t)) (fun n => measurableSet_Ioi) hmono (hexp ht).integrableOn
    rw [hU, Measure.restrict_eq_self_of_ae_mem (s := Ioi (0 : ℝ)) hm] at h1
    have h2 : 0 ≤ ∫ u, (1 - Real.exp (-u * t)) ∂m := integral_nonneg_of_ae (hm.mono fun u hu => (one_sub_exp_bounds hu.le ht).1)
    exact (h1.const_add d).inv₀ (by linarith)

end Phi44Eps.Proofs.FreeField
