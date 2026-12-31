module

public import SigmaModel.Proofs.Bg.Lp.Moments.DividedDifference
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed derivatives in finite moments

`DifferenceDerivative.proof` formalizes the ordered difference estimate in L4086–L4104.


-/

public section

open MeasureTheory BigOperators
open scoped ENNReal

namespace SigmaModel.Bg

private theorem vertexNormBound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ)
    (ρ : Ω → ℝ) (T : Ω → Ω)
    (hp0 : 0 < p) (hρ : Measurable ρ) (hρp : MemLp ρ (ENNReal.ofReal p) μ) (hT : Measurable T)
    (hle : Measure.map T μ ≤ (2 : ℝ≥0∞) • μ) :
    MemLp (fun ω => ρ (T ω)) (ENNReal.ofReal p) μ ∧
      lpNorm (fun ω => ρ (T ω)) (ENNReal.ofReal p) μ ≤
        (2 : ℝ) ^ p⁻¹ * lpNorm ρ (ENNReal.ofReal p) μ := by
  have h2 : MemLp ρ (ENNReal.ofReal p) ((2 : ℝ≥0∞) • μ) := hρp.smul_measure (by simp)
  have h3 : eLpNorm (fun ω => ρ (T ω)) (ENNReal.ofReal p) μ ≤
      eLpNorm ρ (ENNReal.ofReal p) ((2 : ℝ≥0∞) • μ) := by
    have h4 := eLpNorm_map_measure (p := ENNReal.ofReal p) (μ := μ) (f := T)
      hρ.aestronglyMeasurable hT.aemeasurable
    exact h4.symm.trans_le (eLpNorm_mono_measure ρ hle)
  refine ⟨h3.trans_lt h2, ?_⟩
  refine (ENNReal.toReal_mono h2.ne h3).trans_eq ?_
  have h5 := lpNorm_smul_measure_of_ne_zero (p := ENNReal.ofReal p) (μ := μ) (f := ρ)
    (c := 2) (by simp)
  rw [ENNReal.toReal_ofReal hp0.le] at h5
  have h6 : ((2 : NNReal) • μ) = (2 : ℝ≥0∞) • μ := by
    ext s _
    simp [ENNReal.smul_def]
  rw [h6] at h5
  rw [toReal_eLpNorm, h5]
  simp [NNReal.smul_def]

private theorem derivativeLimitMeasurable {Ω : Type} [MeasurableSpace Ω] (r : ℕ)
    (D0 : Ω → ℝ) (S : ℝ → Ω → ℝ)
    (t C : ℝ) (ht : 0 < t) (hSm : ∀ u, Measurable (S u))
    (hbd : ∀ u, 0 < u → u ≤ t → ∀ ω, ‖(u ^ r)⁻¹ * S u ω - D0 ω‖ ≤ C * u) : Measurable D0 := by
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun ω =>
    ((t / (n + 1)) ^ r)⁻¹ * S (t / (n + 1)) ω) (fun n => Measurable.const_mul (hSm _) _) ?_
  rw [tendsto_pi_nhds]
  intro ω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Filter.Tendsto (fun n : ℕ => C * (t / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * t)
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hbd _ (by positivity) ?_ ω) h0
  exact div_le_self ht.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

private theorem normBoundOfFiniteSum {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p a c K : ℝ) (D0 : Ω → ℝ) (h : ι → Ω → ℝ) (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hDm : Measurable D0)
    (hL : ∀ i, MemLp (h i) (ENNReal.ofReal p) μ ∧ lpNorm (h i) (ENNReal.ofReal p) μ ≤ K)
    (hpt : ∀ ω, ‖D0 ω‖ ≤ a + c * ∑ i, ‖h i ω‖) :
    MemLp D0 (ENNReal.ofReal p) μ ∧
      lpNorm D0 (ENNReal.ofReal p) μ ≤ a + c * (Fintype.card ι * K) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
  have hsumL : MemLp (∑ i, fun ω => ‖h i ω‖) (ENNReal.ofReal p) μ :=
    memLp_finsetSum' _ fun i _ => (hL i).1.norm
  have hcL : MemLp (fun _ : Ω => a) (ENNReal.ofReal p) μ := memLp_const _
  have hGL : MemLp ((fun _ : Ω => a) + c • ∑ i, fun ω => ‖h i ω‖) (ENNReal.ofReal p) μ :=
    MemLp.add hcL (hsumL.const_smul c)
  have hpt' : ∀ ω, ‖D0 ω‖ ≤ ((fun _ : Ω => a) + c • ∑ i, fun ω => ‖h i ω‖) ω := fun ω => by
    simpa using hpt ω
  refine ⟨hGL.mono hDm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω =>
    (hpt' ω).trans (le_abs_self _)), ?_⟩
  refine (lpNorm_mono_real hGL hpt').trans ((lpNorm_add_le hcL hp1).trans ?_)
  have h1 : lpNorm (fun _ : Ω => a) (ENNReal.ofReal p) μ = a := by
    rw [lpNorm_const' (by simpa using (by linarith : 0 < p)) ENNReal.ofReal_ne_top]
    simp [abs_of_nonneg ha]
  have h2 : lpNorm (∑ i, fun ω => ‖h i ω‖) (ENNReal.ofReal p) μ ≤ Fintype.card ι * K := by
    refine (lpNorm_sum_le (fun i _ => (hL i).1.norm) hp1).trans ?_
    refine (Finset.sum_le_sum fun i _ =>
      ((lpNorm_norm (hL i).1.aestronglyMeasurable _).trans_le (hL i).2)).trans_eq ?_
    simp
  rw [h1, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hc)

private theorem normalizedDividedDifference (r : ℕ) (t B : ℝ) (f : (Fin r → ℝ) → ℝ) (hB : 0 ≤ B)
    (hf : ContDiff ℝ (r + 1 : ℕ) f)
    (h : ∀ a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t), ∀ j, ‖fderiv ℝ (fun a =>
      iteratedFDeriv ℝ r f a fun j => Pi.single j 1) a (Pi.single j 1)‖ ≤ B) (u : ℝ) (hu : 0 < u)
    (hut : u ≤ t) :
    ‖(u ^ r)⁻¹ * (∑ σ : Fin r → Bool, (∏ j, if σ j then (1 : ℝ) else -1) *
      f (fun j => if σ j then u else 0)) - iteratedFDeriv ℝ r f 0 fun j => Pi.single j 1‖
        ≤ r * B * u := by
  have h1 := DividedDifference.proof ℝ r u B f hu hB hf
    fun a ha j => h a ⟨ha.1, fun i => (ha.2 i).trans hut⟩ j
  have hur : 0 < u ^ r := pow_pos hu r
  simp only [smul_eq_mul] at h1
  generalize iteratedFDeriv ℝ r f 0 (fun j => Pi.single j 1) = D0 at h1 ⊢
  generalize (∑ σ : Fin r → Bool, (∏ j, if σ j then (1 : ℝ) else -1) *
      f (fun j => if σ j then u else 0)) = S at h1 ⊢
  have h2 : (u ^ r)⁻¹ * S - D0 = (u ^ r)⁻¹ * (S - u ^ r * D0) := by field_simp
  rw [h2, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hur.le), inv_mul_le_iff₀ hur]
  exact h1.trans_eq (mul_comm _ _)

theorem DifferenceDerivative.proof : DifferenceDerivative.Stmt := by
  intro Ω _ μ _ r p t B ρ shift hp ht hB hρ hρp hsh hmap F e hF D hD
  have hp0 : 0 < p := by linarith
  have key := fun u hu hut ω =>
    normalizedDividedDifference r t B (F ω) hB (hF ω) (hD ω) u hu hut
  have hDm : Measurable (D 0) := by
    refine derivativeLimitMeasurable r (D 0) (fun u ω => ∑ σ : Fin r → Bool,
      (∏ j, if σ j then (1 : ℝ) else -1) * F ω (fun j => if σ j then u else 0)) t (r * B) ht
      (fun u => ?_) key
    exact Finset.measurable_fun_sum _ fun σ _ => Measurable.const_mul (hρ.comp (hsh _)) _
  have hv : ∀ σ : Fin r → Bool, _ := fun σ =>
    vertexNormBound μ p ρ (shift fun j => if σ j then t else 0) hp0 hρ hρp (hsh _)
      (hmap _ fun j => by
        by_cases h : σ j <;> simp [h])
  have hfin := normBoundOfFiniteSum μ p (r * B * t) (t ^ r)⁻¹ _ (D 0)
    (fun (σ : Fin r → Bool) ω => ρ (shift (fun j => if σ j then t else 0) ω)) hp (by positivity)
    (by positivity) hDm hv (fun ω => by
      have h1 := key t ht le_rfl ω
      have h2 : ‖∑ σ : Fin r → Bool, (∏ j, if σ j then (1 : ℝ) else -1) *
          F ω (fun j => if σ j then t else 0)‖ ≤
          ∑ σ : Fin r → Bool, ‖ρ (shift (fun j => if σ j then t else 0) ω)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        rw [norm_mul, norm_prod]
        have : ∏ j, ‖if σ j then (1 : ℝ) else -1‖ = 1 :=
          Finset.prod_eq_one fun j _ => by split_ifs <;> simp
        rw [this, one_mul]
      have h3 := norm_sub_norm_le (D 0 ω) ((t ^ r)⁻¹ * ∑ σ : Fin r → Bool,
        (∏ j, if σ j then (1 : ℝ) else -1) * F ω (fun j => if σ j then t else 0))
      rw [norm_sub_rev, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (t ^ r)⁻¹)] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (t ^ r)⁻¹)
      linarith [h3.trans h1])
  refine ⟨hfin.1, hfin.2.trans_eq ?_⟩
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  field_simp

end SigmaModel.Bg
