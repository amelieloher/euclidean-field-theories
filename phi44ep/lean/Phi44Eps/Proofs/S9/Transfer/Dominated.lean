module

public import Phi44Eps.Proofs.S9.Transfer.Control

/-!
# Sequences of functions of the path that are dominated by powers of the amplitude

`Dominated A D F F₀`: `F_j(r,ω)` is measurable in `ω`, converges to `F₀(r,ω)` as `j → ∞`, and is bounded by `B A_r(ω)^e` with constants `B`, `e`. If the moments of `A_r` are bounded for `r ∈ [a,b]`, then the means and their integrals over `dr/r` converge.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed MeanIto

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {A : ℝ → Ω → ℝ} {D : Set ℝ} {F G : ℕ → ℝ → Ω → ℝ} {F₀ G₀ : ℝ → Ω → ℝ}

structure Dominated (A : ℝ → Ω → ℝ) (D : Set ℝ) (F : ℕ → ℝ → Ω → ℝ) (F₀ : ℝ → Ω → ℝ) : Prop where
  meas : ∀ j, ∀ r ∈ D, Measurable (F j r)
  tendsto : ∀ r ∈ D, ∀ ω, Tendsto (fun j => F j r ω) atTop (𝓝 (F₀ r ω))
  bound : ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ j, ∀ r ∈ D, ∀ ω, |F j r ω| ≤ B * A r ω ^ e

theorem Dominated.add (hA : ∀ r ω, 1 ≤ A r ω) (hF : Dominated A D F F₀) (hG : Dominated A D G G₀) : Dominated A D (fun j r ω => F j r ω + G j r ω) fun r ω => F₀ r ω + G₀ r ω := by
  obtain ⟨B, e, hB, h1⟩ := hF.bound
  obtain ⟨B', e', hB', h2⟩ := hG.bound
  refine ⟨fun j r hr => (hF.meas j r hr).add (hG.meas j r hr), fun r hr ω => (hF.tendsto r hr ω).add (hG.tendsto r hr ω), B + B', e + e', add_nonneg hB hB', fun j r hr ω => ?_⟩
  have h3 := hA r ω
  refine (abs_add_le _ _).trans ((add_le_add ((h1 j r hr ω).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (Nat.le_add_right e e')) hB)) ((h2 j r hr ω).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (Nat.le_add_left e' e)) hB'))).trans_eq ?_)
  ring

theorem Dominated.const_mul (hF : Dominated A D F F₀) (c : ℝ) : Dominated A D (fun j r ω => c * F j r ω) fun r ω => c * F₀ r ω := by
  obtain ⟨B, e, hB, h1⟩ := hF.bound
  refine ⟨fun j r hr => (hF.meas j r hr).const_mul c, fun r hr ω => (hF.tendsto r hr ω).const_mul c, |c| * B, e, mul_nonneg (abs_nonneg _) hB, fun j r hr ω => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 j r hr ω) (abs_nonneg c)

theorem Dominated.zero : Dominated A D (fun _ _ _ => 0) fun _ _ => 0 := ⟨fun _ _ _ => measurable_const, fun _ _ _ => tendsto_const_nhds, 0, 0, le_rfl, fun _ _ _ _ => by simp⟩

theorem Dominated.sum (hA : ∀ r ω, 1 ≤ A r ω) {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ → Ω → ℝ} {F₀ : ι → ℝ → Ω → ℝ} (h : ∀ i, Dominated A D (F i) (F₀ i)) : Dominated A D (fun j r ω => ∑ i ∈ s, F i j r ω) fun r ω => ∑ i ∈ s, F₀ i r ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dominated.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add hA ih

/-- The limit of the means. -/
theorem Dominated.mean [IsProbabilityMeasure P] (hF : Dominated A D F F₀) (hA : ∀ r ω, 1 ≤ A r ω) (hAb : BddMoments P D A) :
    ∃ K : ℝ, (∀ r ∈ D, Integrable (F₀ r) P) ∧ (∀ r ∈ D, Tendsto (fun j => ∫ ω, F j r ω ∂P) atTop (𝓝 (∫ ω, F₀ r ω ∂P))) ∧ ∀ r ∈ D, (∀ j, |∫ ω, F j r ω ∂P| ≤ K) ∧ |∫ ω, F₀ r ω ∂P| ≤ K := by
  obtain ⟨B, e, hB, h1⟩ := hF.bound
  obtain ⟨K, hK⟩ := hAb e
  have e1 (r : ℝ) (ω : Ω) : ‖A r ω‖ ^ e = A r ω ^ e := by rw [Real.norm_of_nonneg (zero_le_one.trans (hA r ω))]
  simp only [e1] at hK
  have h2 (r : ℝ) (hr : r ∈ D) (ω : Ω) : |F₀ r ω| ≤ B * A r ω ^ e := le_of_tendsto (hF.tendsto r hr ω).abs (.of_forall fun j => h1 j r hr ω)
  have hI (r : ℝ) (hr : r ∈ D) : Integrable (fun ω => B * A r ω ^ e) P := (hK r hr).1.const_mul B
  have hle (r : ℝ) (hr : r ∈ D) : ∫ ω, B * A r ω ^ e ∂P ≤ B * K := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hK r hr).2 hB
  have hm (r : ℝ) (hr : r ∈ D) : Measurable (F₀ r) := measurable_of_tendsto_metrizable (fun j => hF.meas j r hr) (tendsto_pi_nhds.2 (hF.tendsto r hr))
  refine ⟨B * K, fun r hr => (hI r hr).mono' (hm r hr).aestronglyMeasurable (.of_forall (h2 r hr)), fun r hr => ?_, fun r hr => ⟨fun j => ?_, ?_⟩⟩
  · exact tendsto_integral_of_dominated_convergence _ (fun j => (hF.meas j r hr).aestronglyMeasurable) (hI r hr) (fun j => .of_forall (h1 j r hr)) (.of_forall (hF.tendsto r hr))
  · exact (norm_integral_le_of_norm_le (f := F j r) (hI r hr) (.of_forall (h1 j r hr))).trans (hle r hr)
  · exact (norm_integral_le_of_norm_le (f := F₀ r) (hI r hr) (.of_forall (h2 r hr))).trans (hle r hr)

/-- The limit of the integrals over the lengths. -/
theorem Dominated.integral [IsProbabilityMeasure P] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hF : Dominated A (Set.Icc a b) F F₀) (hA : ∀ r ω, 1 ≤ A r ω) (hAb : BddMoments P (Set.Icc a b) A)
    (hi : ∀ j, IntervalIntegrable (fun r => (∫ ω, F j r ω ∂P) / r) volume a b) :
    IntervalIntegrable (fun r => (∫ ω, F₀ r ω ∂P) / r) volume a b ∧ Tendsto (fun j => ∫ r in a..b, (∫ ω, F j r ω ∂P) / r) atTop (𝓝 (∫ r in a..b, (∫ ω, F₀ r ω ∂P) / r)) := by
  obtain ⟨K, -, h1, h2⟩ := hF.mean hA hAb
  have hmem {r : ℝ} (hr : r ∈ Set.uIoc a b) : r ∈ Set.Icc a b := by rw [Set.uIoc_of_le hab] at hr; exact Set.Ioc_subset_Icc_self hr
  have hK : 0 ≤ K := (abs_nonneg _).trans (h2 a ⟨le_rfl, hab⟩).2
  have hb {r y : ℝ} (hr : r ∈ Set.uIoc a b) (hy : |y| ≤ K) : ‖y / r‖ ≤ K * a⁻¹ := by
    have h3 := (hmem hr).1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (ha.trans_le h3), div_eq_mul_inv]
    exact mul_le_mul hy (inv_anti₀ ha h3) (inv_nonneg.2 (ha.le.trans h3)) hK
  have hl (r : ℝ) (hr : r ∈ Set.uIoc a b) : Tendsto (fun j => (∫ ω, F j r ω ∂P) / r) atTop (𝓝 ((∫ ω, F₀ r ω ∂P) / r)) := (h1 r (hmem hr)).div_const r
  constructor
  · have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc a b)) := ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le hab]; exact measure_Ioc_lt_top⟩
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound (C := K * a⁻¹) (aestronglyMeasurable_of_tendsto_ae atTop (fun j => (intervalIntegrable_iff.1 (hi j)).1) ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall hl))) ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun r hr => hb hr (h2 r (hmem hr)).2)
  · exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K * a⁻¹) (.of_forall fun j => (intervalIntegrable_iff.1 (hi j)).1) (.of_forall fun j => .of_forall fun r hr => hb hr ((h2 r (hmem hr)).1 j)) intervalIntegrable_const (.of_forall hl)

/-- The series at the truncated data are dominated, for one controlled family and directions that are bounded by powers of the amplitude. -/
theorem dominated_series {ψ : ℕ → Site → ℝ} (hψ : IsCutSeq ψ) {S : ℝ → SourceJet} {n N p g M e : ℕ} (hS : Control ψ D S n N p) (he : Exponents n N p g M) (hA : ∀ r ω, 1 ≤ A r ω) {k : ℝ → Ω → Field} {v : Fin n → ℝ → Ω → Field}
    (mk : ∀ r ∈ D, ∀ x, Measurable fun ω => k r ω x) (mv : ∀ i, ∀ r ∈ D, ∀ x, Measurable fun ω => v i r ω x) (hk : ∀ r ∈ D, ∀ ω, GrowsBy (A r ω) (k r ω)) {c : ℝ} {a : ℝ → Ω → Fin n → ℝ} {i₀ : Fin n}
    (hv : ∀ r ∈ D, ∀ ω, Slots (fun i => v i r ω) (a r ω) g M i₀) (hc : 0 ≤ c) (ha : ∀ r ∈ D, ∀ ω, ∏ i, a r ω i ≤ c * A r ω ^ e) :
    Dominated A D (fun j r ω => jetSeries (S r) (cutField (ψ j) (k r ω)) fun i => cutField (ψ j) (v i r ω)) fun r ω => jetSeries (S r) (k r ω) fun i => v i r ω := by
  obtain ⟨C, hC⟩ := hS.bound
  refine ⟨fun j r hr => ?_, fun r hr ω => hS.tendsto_series hψ hr he (hA r ω) (hk r hr ω) (hv r hr ω), c * |C| * dominSum n, e + p, mul_nonneg (mul_nonneg hc (abs_nonneg _)) (dominSum_nonneg n), fun j r hr ω => ?_⟩
  · refine measurable_jetSeries (v := fun i ω => cutField (ψ j) (v i r ω)) (hS.meas r hr) (fun x => (mk r hr x).const_mul _) (fun ω => isSource_cutField (hψ.mem j) (isSource_of_growsBy (hk r hr ω))) (fun i x => (mv i r hr x).const_mul _) fun ω => ?_
    exact summable_jetTerm (hC r hr) he (hA r ω) ((hk r hr ω).cut (hψ.mem j)) ((hv r hr ω).cut (hψ.mem j))
  · have h0 := zero_le_one.trans (hA r ω)
    have hC0 := (hC r hr).nonneg
    refine (abs_jetSeries_le (hC r hr) he (hA r ω) ((hk r hr ω).cut (hψ.mem j)) ((hv r hr ω).cut (hψ.mem j))).trans ?_
    calc _ ≤ c * A r ω ^ e * (C * A r ω ^ p) * dominSum n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha r hr ω) (mul_nonneg hC0 (pow_nonneg h0 _))) (dominSum_nonneg n)
      _ = _ := by rw [abs_of_nonneg hC0, pow_add]; ring

end Phi44Eps.Proofs.Transfer
