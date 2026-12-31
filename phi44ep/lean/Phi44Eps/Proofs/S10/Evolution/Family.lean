module

public import Phi44Eps.Proofs.S10.Evolution.Weak
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Evolution.Scaling
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Measurability in the length, and the jump of one point

For a weakly continuous family of measures the supremum `s_{μ_r}(a)` is lower semicontinuous in `(r,a)`, so Tonelli's theorem may be used in the bounds of the norms (paper, line 3614). The jump of a point
is bounded by the average of `s_μ` over the displaced centres.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

/-- A weakly continuous family of probability measures is measurable. -/
public theorem measurable_of_weak {Q : ℝ → Measure Space} (hQ : ∀ r, IsProbabilityMeasure (Q r))
    (h : ∀ F : Space → ℝ, Continuous F → (∃ A : ℝ, ∀ v, |F v| ≤ A) → Continuous fun r => ∫ v, F v ∂Q r) : Measurable Q := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s | IsClosed s}) ?_ isPiSystem_isClosed fun C hC => ?_
  · rw [← borel_eq_generateFrom_isClosed]
    exact BorelSpace.measurable_eq
  · refine measurable_of_tendsto_metrizable (f := fun n r => ∫⁻ v, hC.apprSeq n v ∂Q r) (fun n => ?_) (tendsto_pi_nhds.2 fun r => HasOuterApproxClosed.tendsto_lintegral_apprSeq hC (Q r))
    have hc : Continuous fun v => ((hC.apprSeq n v : ℝ≥0) : ℝ) := NNReal.continuous_coe.comp (hC.apprSeq n).continuous
    have hb (v : Space) : |((hC.apprSeq n v : ℝ≥0) : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n v
    have e (r : ℝ) : ∫⁻ v, hC.apprSeq n v ∂Q r = ENNReal.ofReal (∫ v, ((hC.apprSeq n v : ℝ≥0) : ℝ) ∂Q r) := by
      rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall hb)) (Eventually.of_forall fun v => NNReal.coe_nonneg _)]
      simp only [ENNReal.ofReal_coe_nnreal]
    simp only [e]
    exact (h _ hc ⟨1, hb⟩).measurable.ennreal_ofReal

private theorem unitTest_translate {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) (v : Space) : IsUnitTest (a + v) fun z => q (z - v) where
  contDiff := hq.contDiff.comp (contDiff_id.sub contDiff_const)
  eq_zero z hz := hq.eq_zero _ (by simpa only [sub_sub, add_comm v a] using hz)
  bound k hk i z := by simpa only [coordDeriv, iteratedFDeriv_comp_sub] using hq.bound k hk i (z - v)

private theorem tupleInt_translate (q : Fin m → Space → ℝ) (v z : Fin m → Space) : tupleInt (fun i y => q i (y - v i)) z = tupleInt q (z - v) := by
  simp only [tupleInt, Pi.sub_apply, add_sub_assoc]

/-- The supremum over the unit tests is measurable in the length and the centres. -/
private theorem measurable_testSup_of_continuous {ν : ℝ → SignedMeasure (Fin m → Space)}
    (h : ∀ (a : Fin m → Space) (q : Fin m → Space → ℝ), (∀ i, IsUnitTest (a i) (q i)) → Continuous fun p : ℝ × (Fin m → Space) => configForm (ν p.1) fun i z => q i (z - p.2 i)) :
    Measurable fun p : ℝ × (Fin m → Space) => testSup (ν p.1) p.2 := by
  refine LowerSemicontinuous.measurable fun p t ht => ?_
  dsimp only at ht
  unfold testSup formSup at ht
  simp only [lt_iSup_iff] at ht
  obtain ⟨x, f, _, q, hq, ht⟩ := ht
  have h0 : t < ‖configForm (ν p.1) q‖ₑ := by
    refine ht.trans_le ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal (div_le_self (abs_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right ?_)))
    exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity
  have hc : Continuous fun p' : ℝ × (Fin m → Space) => ‖configForm (ν p'.1) fun i z => q i (z - (p'.2 - p.2) i)‖ₑ :=
    ((h _ q hq).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).enorm
  have h1 : t < ‖configForm (ν p.1) fun i z => q i (z - (p.2 - p.2) i)‖ₑ := by simpa using h0
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h1)] with p' hp'
  refine hp'.trans_le ?_
  have h2 := le_testSup (ν p'.1) (a := fun i => x + p.2 i + (p'.2 - p.2) i) fun i => unitTest_translate (hq i) ((p'.2 - p.2) i)
  refine h2.trans_eq ?_
  rw [← testSup_add (ν p'.1) p'.2 x]
  congr 1
  funext i
  simp only [Pi.sub_apply]
  abel

/-- The form of a dilated measure. -/
public theorem configForm_map_dilate (hm : 1 ≤ m) (μ : SignedMeasure (Fin m → Space)) (u : ℝ) {a : Fin m → Space} {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) :
    configForm (μ.map fun z i => u • z i) q = ∫ᵛ z, tupleInt q (u • z) ∂•μ := by
  have := isFiniteMeasure_variation μ
  have ht := isTuple_unitTest hq ⟨0, hm⟩
  have hc : Continuous fun z : Fin m → Space => tupleInt q fun i => u • z i := ht.continuous_tupleInt.comp (by fun_prop)
  rw [configForm_eq, VectorMeasure.integral_map (measurable_dilate u) ht.continuous_tupleInt.aestronglyMeasurable
    (Integrable.of_bound hc.aestronglyMeasurable _ (Eventually.of_forall fun z => ht.abs_tupleInt_le _))]
  rfl

/-- The supremum over the unit tests is measurable for the dilated measures of a weakly continuous family. -/
public theorem measurable_testSup_dilate (hm : 1 ≤ m) {μ : ℝ → SignedMeasure (Fin m → Space)} {A : ℝ} (hμ : IsWeakFamily μ A) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Measurable fun p : ℝ × (Fin m → Space) => testSup ((μ p.1).map fun z i => σ p.1 • z i) p.2 := by
  refine measurable_testSup_of_continuous (ν := fun r => (μ r).map fun z i => σ r • z i) fun a q hq => ?_
  obtain ⟨B, L, hF⟩ := exists_regular_tupleInt hm hq
  have e (p : ℝ × (Fin m → Space)) : configForm ((μ p.1).map fun z i => σ p.1 • z i) (fun i z => q i (z - p.2 i)) = ∫ᵛ z, tupleInt q (σ p.1 • z - p.2) ∂•(μ p.1) := by
    rw [configForm_map_dilate hm _ _ fun i => unitTest_translate (hq i) (p.2 i)]
    simp only [tupleInt_translate]
  simp only [e]
  exact hμ.continuous_dilate hm hF hσ

/-- The form after a jump of the point `i` with the law `Q`. -/
public theorem enorm_jump_le (hm : 1 ≤ m) (μ : SignedMeasure (Fin m → Space)) (Q : Measure Space) [IsProbabilityMeasure Q] (u : ℝ) (i : Fin m) {a : Fin m → Space}
    {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) :
    ‖∫ᵛ z, (∫ v, tupleInt q (u • (z + Pi.single i v)) ∂Q) ∂•μ‖ₑ ≤ ∫⁻ v, testSup (μ.map fun z i => u • z i) (a + Pi.single i (-(u • v))) ∂Q := by
  have := isFiniteMeasure_variation μ
  have ht := isTuple_unitTest hq ⟨0, hm⟩
  have hc : Continuous fun p : (Fin m → Space) × Space => tupleInt q (u • (p.1 + Pi.single i p.2)) := by
    refine ht.continuous_tupleInt.comp ((continuous_fst.add ?_).const_smul u)
    exact (continuous_single i).comp continuous_snd
  have hi : Integrable (fun p : (Fin m → Space) × Space => tupleInt q (u • (p.1 + Pi.single i p.2))) (μ.variation.prod Q) :=
    Integrable.of_bound hc.aestronglyMeasurable _ (Eventually.of_forall fun p => ht.abs_tupleInt_le _)
  refine (enorm_integral_param_le μ Q hi).trans (lintegral_mono fun v => ?_)
  have hq' (k : Fin m) : IsUnitTest ((a + (Pi.single i (-(u • v)) : Fin m → Space)) k) fun y => q k (y - (Pi.single i (-(u • v)) : Fin m → Space) k) := unitTest_translate (hq k) _
  have e (z : Fin m → Space) : tupleInt q (u • (z + Pi.single i v)) = tupleInt (fun k y => q k (y - (Pi.single i (-(u • v)) : Fin m → Space) k)) (u • z) := by
    rw [tupleInt_translate, Pi.single_neg, sub_neg_eq_add, smul_add, ← Pi.single_smul]
  simp only [e]
  rw [← configForm_map_dilate hm μ u hq']
  exact le_testSup _ hq'

end Phi44Eps.Proofs.KernelEvolution
