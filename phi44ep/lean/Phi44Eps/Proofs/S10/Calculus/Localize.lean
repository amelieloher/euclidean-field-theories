module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Proofs.S10.Calculus.Tests
public import Phi44Eps.Proofs.S10.Calculus.Transport
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The localisation of a form (paper, e.fix.localize, line 3591)

`testSup μ a` is the supremum `s_μ(a)` of `|μ[q₁,…,q_m]|` over unit tests at the points `a_i` (line 3585); it is the integrand of the norm `‖μ‖`. If the functions `q_i` are localised with the weights `w_i`
(`IsLoc`), then `|μ[q₁,…,q_m]| ≤ ∫ s_μ(b) ∏ w_i(b_i) db` (`localize`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelNorm

variable {m : ℕ}

/-! ### The inner integral of the form -/

/-- `∫ ∏ q_i(a + z_i) da`, the inner integral of e.fix.form. -/
@[expose] public def tupleInt (q : Fin m → Space → ℝ) (z : Fin m → Space) : ℝ := ∫ a : Space, ∏ i, q i (a + z i)

public theorem configForm_eq (μ : SignedMeasure (Fin m → Space)) (q : Fin m → Space → ℝ) : configForm μ q = ∫ᵛ z, tupleInt q z ∂•μ := rfl

/-- Continuous functions bounded by `M`, one of which is integrable. -/
public structure IsTuple (q : Fin m → Space → ℝ) (j : Fin m) (M : ℝ) : Prop where
  continuous : ∀ i, Continuous (q i)
  one_le : 1 ≤ M
  bound : ∀ i z, |q i z| ≤ M
  integrable : Integrable (q j)

section Tuple

variable {q : Fin m → Space → ℝ} {j : Fin m} {M : ℝ}

public theorem IsTuple.abs_prod_le (hq : IsTuple q j M) (x : Fin m → Space) : |∏ i, q i (x i)| ≤ M ^ m * |q j (x j)| := by
  classical
  have hM : 0 ≤ M := zero_le_one.trans hq.one_le
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hq.bound i (x i)).trans ?_
  rw [Finset.prod_const]
  refine pow_le_pow_right₀ hq.one_le ?_
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

public theorem IsTuple.continuous_joint (hq : IsTuple q j M) : Continuous fun p : (Fin m → Space) × Space => ∏ i, q i (p.2 + p.1 i) :=
  continuous_finsetProd _ fun i _ => (hq.continuous i).comp (by fun_prop)

public theorem IsTuple.integrable_point (hq : IsTuple q j M) (z : Fin m → Space) : Integrable fun a : Space => ∏ i, q i (a + z i) := by
  refine (((hq.integrable.comp_add_right (z j)).abs).const_mul (M ^ m)).mono' ?_ (Filter.Eventually.of_forall fun a => ?_)
  · exact (hq.continuous_joint.comp (Continuous.prodMk_right z)).aestronglyMeasurable
  · exact hq.abs_prod_le fun i => a + z i

public theorem IsTuple.integral_abs_le (hq : IsTuple q j M) (z : Fin m → Space) : ∫ a : Space, |∏ i, q i (a + z i)| ≤ M ^ m * ∫ a, |q j a| := by
  rw [← integral_add_right_eq_self (fun a => |q j a|) (z j), ← integral_const_mul]
  exact integral_mono (hq.integrable_point z).abs ((hq.integrable.comp_add_right (z j)).abs.const_mul _) fun a => hq.abs_prod_le fun i => a + z i

public theorem IsTuple.abs_tupleInt_le (hq : IsTuple q j M) (z : Fin m → Space) : |tupleInt q z| ≤ M ^ m * ∫ a, |q j a| :=
  (abs_integral_le_integral_abs).trans (hq.integral_abs_le z)

public theorem IsTuple.continuous_tupleInt (hq : IsTuple q j M) : Continuous (tupleInt q) := by
  have h (z : Fin m → Space) : tupleInt q z = ∫ a : Space, ∏ i, q i (a + (z i - z j)) := by
    rw [tupleInt, ← integral_add_right_eq_self _ (-z j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    abel
  rw [show tupleInt q = _ from funext h]
  refine continuous_of_dominated (bound := fun a => M ^ m * |q j a|) (fun z => ?_) (fun z => Filter.Eventually.of_forall fun a => ?_)
    (hq.integrable.abs.const_mul _) (Filter.Eventually.of_forall fun a => ?_)
  · exact (continuous_finsetProd _ fun i _ => (hq.continuous i).comp (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    simpa only [sub_self, add_zero] using hq.abs_prod_le fun i => a + (z i - z j)
  · exact continuous_finsetProd _ fun i _ => (hq.continuous i).comp (by fun_prop)

public theorem IsTuple.integrable_tupleInt (hq : IsTuple q j M) (ν : Measure (Fin m → Space)) [IsFiniteMeasure ν] : Integrable (tupleInt q) ν :=
  Integrable.of_bound hq.continuous_tupleInt.aestronglyMeasurable _ (Filter.Eventually.of_forall hq.abs_tupleInt_le)

end Tuple

public theorem isTuple_unitTest {a : Fin m → Space} {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) (j : Fin m) : IsTuple q j 1 where
  continuous i := (hq i).contDiff.continuous
  one_le := le_rfl
  bound i z := unitTest_abs_le (hq i) z
  integrable := (hq j).contDiff.continuous.integrable_of_hasCompactSupport (unitTest_compact (hq j))

/-! ### The supremum over unit tests -/

/-- `s_μ(a)`, the supremum of `|μ[q₁,…,q_m]|` over unit tests at `a_i` (line 3585). -/
@[expose] public def testSup (μ : SignedMeasure (Fin m → Space)) (a : Fin m → Space) : ℝ≥0∞ := formSup (fun _ q => configForm μ q) a

public theorem configNorm_eq (μ : SignedMeasure (Fin m → Space)) : configNorm μ = ∫⁻ a, weight a * testSup μ a ∂pinnedVolume m := by
  simp only [weight_eq]
  rfl

private theorem c2Amplitude_zero (a : Space) : c2Amplitude (fun _ => 0) a = 0 := by
  have h (p : (k : Fin 3) × (Fin k → Fin 3)) (z : Space) : coordDeriv p.2 (fun _ => 0) z = 0 := by simp [coordDeriv]
  simp [c2Amplitude, h]

public theorem le_testSup (μ : SignedMeasure (Fin m → Space)) {a : Fin m → Space} {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) :
    ‖configForm μ q‖ₑ ≤ testSup μ a := by
  have h0 : IsC2Source fun _ => 0 := ⟨contDiff_const, 0, fun k _ i z => by simp [coordDeriv]⟩
  unfold testSup formSup
  refine le_iSup_of_le 0 (le_iSup_of_le _ (le_iSup_of_le h0 (le_iSup_of_le q (le_iSup_of_le (by simpa using hq) ?_))))
  simp [c2Amplitude_zero, ← ofReal_norm]

public theorem testSup_le {μ : SignedMeasure (Fin m → Space)} {K : (Fin m → Space) → ℝ≥0∞} (hK : ∀ a (x : Space), K (fun i => a i + x) = K a)
    (h : ∀ a q, (∀ i, IsUnitTest (a i) (q i)) → ‖configForm μ q‖ₑ ≤ K a) (a : Fin m → Space) : testSup μ a ≤ K a := by
  unfold testSup formSup
  refine iSup_le fun x => iSup_le fun f => iSup_le fun _ => iSup_le fun q => iSup_le fun hq => ?_
  have h1 := h (fun i => a i + x) q fun i => by simpa only [add_comm x] using hq i
  rw [hK] at h1
  refine le_trans ?_ h1
  rw [← ofReal_norm, Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal (div_le_self (abs_nonneg _) (one_le_pow₀ ?_))
  have : 0 ≤ ⨆ i, c2Amplitude f (x + a i) := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity
  linarith only [this]

public theorem testSup_add (μ : SignedMeasure (Fin m → Space)) (a : Fin m → Space) (c : Space) : testSup μ (fun i => a i + c) = testSup μ a := by
  unfold testSup formSup
  refine Eq.trans ?_ (Equiv.iSup_comp (Equiv.addRight c))
  refine iSup_congr fun x => ?_
  have h (i : Fin m) : x + (a i + c) = Equiv.addRight c x + a i := by simp only [Equiv.coe_addRight]; abel
  simp only [h]

public theorem measurable_testSup (hm : 1 ≤ m) (μ : SignedMeasure (Fin m → Space)) : Measurable (testSup μ) := by
  have := isFiniteMeasure_variation μ
  refine LowerSemicontinuous.measurable (formSupMeasurable m _ fun h _ q hq => ?_)
  let j : Fin m := ⟨0, hm⟩
  have hb (i : Fin m) : ∃ C, ∀ z, ‖q i z‖ ≤ C := (hq i).2.exists_bound_of_continuous (hq i).1.continuous
  choose C hC using hb
  have hC0 (i : Fin m) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0)
  have ht : IsTuple q j (1 + ∑ i, C i) := ⟨fun i => (hq i).1.continuous, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC0 i),
    fun i z => (hC i z).trans ((Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)),
    (hq j).1.continuous.integrable_of_hasCompactSupport (hq j).2⟩
  have he (v : Fin m → Space) : configForm μ (fun i z => q i (z - v i)) = ∫ᵛ z, tupleInt q (z - v) ∂•μ := by
    simp only [configForm, tupleInt, Pi.sub_apply, add_sub_assoc]
  simp only [he]
  refine VectorMeasure.continuous_of_dominated (bound := fun _ => (1 + ∑ i, C i) ^ m * ∫ a, |q j a|) (fun v => ?_)
    (fun v => Filter.Eventually.of_forall fun z => ht.abs_tupleInt_le _) (integrable_const _) (Filter.Eventually.of_forall fun z => ?_)
  · exact (ht.continuous_tupleInt.comp (by fun_prop)).aestronglyMeasurable
  · exact ht.continuous_tupleInt.comp (by fun_prop)

/-! ### The localisation -/

section Localize

variable {ψ : Space → ℝ} {P : ℝ} {q : Fin m → Space → ℝ} {j : Fin m} {M : ℝ}

private theorem integrable_factor (hψ : IsLocProfile ψ P) (x : Fin m → Space) : Integrable fun b : Fin m → Space => ∏ i, q i (x i) * ψ (x i - b i) :=
  Integrable.fintype_prod (f := fun i b => q i (x i) * ψ (x i - b)) fun i => (hψ.integrable.comp_sub_left (x i)).const_mul _

private theorem integral_factor (hψ : IsLocProfile ψ P) (x : Fin m → Space) : ∫ b : Fin m → Space, ∏ i, q i (x i) * ψ (x i - b i) = ∏ i, q i (x i) := by
  rw [integral_fintype_prod_volume_eq_prod (fun i b => q i (x i) * ψ (x i - b))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_sub_left_eq_self ψ volume (x i), hψ.integral, mul_one]

private theorem integral_norm_factor (hψ : IsLocProfile ψ P) (x : Fin m → Space) :
    ∫ b : Fin m → Space, ‖∏ i, q i (x i) * ψ (x i - b i)‖ = |∏ i, q i (x i)| := by
  rw [Finset.abs_prod, ← integral_factor (q := fun i z => |q i z|) hψ x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  dsimp only
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hψ.nonneg _)]

private theorem continuous_factor (hψ : IsLocProfile ψ P) (hq : IsTuple q j M) :
    Continuous fun p : (Fin m → Space) × ((Fin m → Space) × Space) => ∏ i, q i (p.2.2 + p.1 i) * ψ (p.2.2 + p.1 i - p.2.1 i) :=
  continuous_finsetProd _ fun i _ => ((hq.continuous i).comp (by fun_prop)).mul (hψ.contDiff.continuous.comp (by fun_prop))

private theorem integrable_factor_point (hψ : IsLocProfile ψ P) (hq : IsTuple q j M) (z : Fin m → Space) :
    Integrable (fun p : (Fin m → Space) × Space => ∏ i, q i (p.2 + z i) * ψ (p.2 + z i - p.1 i)) (volume.prod volume) := by
  have hc : Continuous fun p : (Fin m → Space) × Space => ∏ i, q i (p.2 + z i) * ψ (p.2 + z i - p.1 i) :=
    (continuous_factor hψ hq).comp (Continuous.prodMk_right z)
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun a => integrable_factor hψ fun i => a + z i, ?_⟩
  simp only [integral_norm_factor hψ fun i => _ + z i]
  exact (hq.integrable_point z).abs

private theorem integrable_factor_joint (hψ : IsLocProfile ψ P) (hq : IsTuple q j M) (ν : Measure (Fin m → Space)) [IsFiniteMeasure ν] :
    Integrable (fun p : (Fin m → Space) × ((Fin m → Space) × Space) => ∏ i, q i (p.2.2 + p.1 i) * ψ (p.2.2 + p.1 i - p.2.1 i)) (ν.prod (volume.prod volume)) := by
  have hc := (continuous_factor hψ hq).aestronglyMeasurable (μ := ν.prod (volume.prod volume))
  rw [integrable_prod_iff hc]
  refine ⟨Filter.Eventually.of_forall fun z => integrable_factor_point hψ hq z, ?_⟩
  refine Integrable.of_bound hc.norm.integral_prod_right' (M ^ m * ∫ a, |q j a|) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), integral_prod_symm _ (integrable_factor_point hψ hq z).norm]
  simp only [integral_norm_factor hψ fun i => _ + z i]
  exact hq.integral_abs_le z

/-- **Localisation** (e.fix.localize, line 3591). -/
public theorem localize (μ : SignedMeasure (Fin m → Space)) (hψ : IsLocProfile ψ P) (hq : IsTuple q j M) {w : Fin m → Space → ℝ}
    (hw : ∀ i, IsLoc ψ (w i) (q i)) : ‖configForm μ q‖ₑ ≤ ∫⁻ b : Fin m → Space, (∏ i, ENNReal.ofReal (w i (b i))) * testSup μ b := by
  have := isFiniteMeasure_variation μ
  have h1 (z : Fin m → Space) : tupleInt q z = ∫ b : Fin m → Space, tupleInt (fun i y => q i y * ψ (y - b i)) z := by
    unfold tupleInt
    rw [integral_integral_swap (integrable_factor_point hψ hq z)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => (integral_factor hψ fun i => a + z i).symm)
  have h2 : Integrable (fun p : (Fin m → Space) × (Fin m → Space) => tupleInt (fun i y => q i y * ψ (y - p.2 i)) p.1) (μ.variation.prod volume) :=
    ((measurePreserving_prodAssoc μ.variation volume volume).integrable_comp_of_integrable (integrable_factor_joint hψ hq μ.variation)).integral_prod_left
  simp only [configForm_eq, h1]
  refine (enorm_integral_param_le μ volume h2).trans (lintegral_mono fun b => ?_)
  choose hw0 u hu hqu using fun i => hw i (b i)
  have h3 (z : Fin m → Space) : tupleInt (fun i y => q i y * ψ (y - b i)) z = (∏ i, w i (b i)) • tupleInt u z := by
    simp only [tupleInt, hqu, Finset.prod_mul_distrib, integral_const_mul, smul_eq_mul]
  simp only [h3]
  rw [VectorMeasure.integral_fun_smul, enorm_smul, Real.enorm_of_nonneg (Finset.prod_nonneg fun i _ => hw0 i), ENNReal.ofReal_prod_of_nonneg fun i _ => hw0 i]
  exact mul_le_mul_right (le_testSup μ hu) _

end Localize

end Phi44Eps.Proofs.KernelNorm
