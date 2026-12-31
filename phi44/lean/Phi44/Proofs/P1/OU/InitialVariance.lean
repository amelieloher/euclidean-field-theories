module

public import Phi44.Proofs.P1.OU.RescaledBridge
public import Phi44.Statements.S9.CriticalPoint
import Phi44.Proofs.P1.OU.SpectralVariance
import Phi44.Proofs.P1.OU.CellGreenBound

/-!
# Uniform second moments at the initial time

The finite-sum Green comparison and the uniform bound on the cell weights pass
to the tested field by Fatou's lemma. The resulting bound is the initial
moment hypothesis for path-space tightness in Theorem D, Step 1
(paper lines 4938–4944).
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Phi44.Proofs

/-- The second moment at time zero is uniformly bounded in the scaling parameter. -/
public theorem ou_rescaledTested_initial_second (hCrit : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ (f : SchwartzTestFn), ∃ C : ℝ≥0, ∀ g ∈ Set.Ioo 0 g₀,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ → Ω → Field},
      HasLaw (φ 0) (criticalLaw g) P → ∀ {R : ℝ}, 0 < R →
      (∀ᵐ ω ∂P, Integrable (fun y : Space => f y * (R * φ 0 ω (floorSite R y)))) →
      ∫⁻ ω, ‖rescaledTested φ R f 0 ω‖ₑ ^ 2 ∂P ≤ C := by
  obtain ⟨g₀, hg₀, hVar⟩ := ou_critical_variance_le_green hCrit
  refine ⟨g₀, hg₀, fun f => ?_⟩
  obtain ⟨C, hC, hGreen⟩ := ou_cellCoef_green_bound f
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  refine ⟨Cnn, ?_⟩
  intro g hg Ω _ P φ hφ R hR hint
  obtain ⟨F, hF⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  let a := ouCellCoef f R
  let S := fun k (ω : Ω) => ∑ x ∈ F k, a x * φ 0 ω x
  have hSm : ∀ k, AEMeasurable (S k) P := fun k =>
    Finset.aemeasurable_fun_sum _ fun x _ =>
      aemeasurable_const.mul ((measurable_pi_apply x).comp_aemeasurable hφ.aemeasurable)
  have hbound (k : ℕ) : ∫⁻ ω, ‖S k ω‖ₑ ^ 2 ∂P ≤ (Cnn : ℝ≥0∞) := by
    let T := fun s : Field => ∑ x ∈ F k, a x * s x
    have hm : Measurable T := Finset.measurable_fun_sum _ fun x _ =>
      measurable_const.mul (measurable_pi_apply x)
    have hL : (∫⁻ ω, ‖S k ω‖ₑ ^ 2 ∂P) = ∫⁻ s, ‖T s‖ₑ ^ 2 ∂criticalLaw g :=
      hφ.lintegral_comp (hm.enorm.pow_const 2).aemeasurable
    obtain ⟨hi, hle⟩ := hVar g hg (F k) a
    have he (s : Field) : ‖T s‖ₑ ^ 2 = ENNReal.ofReal (T s ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [hL]
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => sq_nonneg (T s))]
    have hCeq : ENNReal.ofReal C = Cnn := ENNReal.ofReal_eq_coe_nnreal hC
    rw [← hCeq]
    exact ENNReal.ofReal_le_ofReal (hle.trans (hGreen R hR (F k)))
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun k => S k ω) atTop (𝓝 (rescaledTested φ R f 0 ω)) := by
    filter_upwards [hint] with ω hω
    have hsum := ou_hasSum_cells hω
    simpa only [Function.comp_def, rescaledTested, mul_zero] using hsum.comp hF
  have hfat := lintegral_liminf_le' (μ := P) (u := atTop)
    (f := fun k ω => ‖S k ω‖ₑ ^ 2) fun k => (hSm k).enorm.pow_const 2
  have hlim : ∀ᵐ ω ∂P, liminf (fun k => ‖S k ω‖ₑ ^ 2) atTop =
      ‖rescaledTested φ R f 0 ω‖ₑ ^ 2 := by
    filter_upwards [hconv] with ω hω
    exact (((ENNReal.continuous_pow 2).comp continuous_enorm).tendsto _ |>.comp hω).liminf_eq
  calc
    _ = ∫⁻ ω, liminf (fun k => ‖S k ω‖ₑ ^ 2) atTop ∂P := (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun k => ∫⁻ ω, ‖S k ω‖ₑ ^ 2 ∂P) atTop := hfat
    _ ≤ _ := (liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hbound))

private theorem ou_pi_enorm_sq_le {n : ℕ} (v : Fin n → ℝ) :
    ‖v‖ₑ ^ 2 ≤ ∑ j, ‖v j‖ₑ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : v = 0 := Subsingleton.elim _ _
    simp [this]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Fin n)) Finset.univ_nonempty (fun j => ‖v j‖₊)
    have hv : ‖v‖ₑ = ‖v j‖ₑ := by
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, Pi.nnnorm_def, hj]
    rw [hv]
    exact Finset.single_le_sum (f := fun j => ‖v j‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ j)

/-- The initial-moment estimate for joint tested paths in the compact-open path space. -/
public theorem ou_rescaledPath_h2 (hCrit : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ {n : ℕ} (f : Fin n → SchwartzTestFn), ∃ C : ℝ≥0,
      ∀ g ∈ Set.Ioo 0 g₀, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {φ : ℝ → Ω → Field}, HasLaw (φ 0) (criticalLaw g) P → ∀ {R : ℝ}, 0 < R →
      (∀ j, ∀ᵐ ω ∂P, Integrable (fun y : Space => f j y * (R * φ 0 ω (floorSite R y))) ∧
        Continuous fun t : ℝ≥0 => rescaledTested φ R (f j) t ω) →
      AEMeasurable (rescaledPath φ R f) P →
      ∫⁻ ω, ‖(show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f ω) 0‖ₑ ^ 2 ∂P ≤ C := by
  obtain ⟨g₀, hg₀, h0⟩ := ou_rescaledTested_initial_second hCrit
  refine ⟨g₀, hg₀, fun {n} f => ?_⟩
  choose D hD using fun j : Fin n => h0 (f j)
  refine ⟨∑ j, D j, fun g hg Ω _ P φ hφ R hR hreg hm => ?_⟩
  let X := fun ω => (show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f ω) 0
  change AEMeasurable (β := C(ℝ≥0, Fin n → ℝ)) (rescaledPath φ R f) P at hm
  have hXm : AEMeasurable X P :=
    (ContinuousMap.measurable_eval (0 : ℝ≥0)).comp_aemeasurable hm
  have hcomp (j : Fin n) : ∫⁻ ω, ‖X ω j‖ₑ ^ 2 ∂P ≤ D j := by
    have he : ∀ᵐ ω ∂P, X ω j = rescaledTested φ R (f j) 0 ω := by
      filter_upwards [ae_all_iff.mpr hreg] with ω hω
      exact ou_rescaledPath_apply (continuous_pi fun i => (hω i).2) 0 j
    rw [lintegral_congr_ae (he.mono fun ω hω => congrArg (fun z : ℝ => ‖z‖ₑ ^ 2) hω)]
    exact hD j g hg hφ hR ((hreg j).mono fun _ h => h.1)
  calc
    _ ≤ ∫⁻ ω, ∑ j, ‖X ω j‖ₑ ^ 2 ∂P := lintegral_mono fun ω => ou_pi_enorm_sq_le (X ω)
    _ = ∑ j, ∫⁻ ω, ‖X ω j‖ₑ ^ 2 ∂P :=
      lintegral_finsetSum' _ fun j _ =>
        ((measurable_pi_apply j).comp_aemeasurable hXm).enorm.pow_const 2
    _ ≤ _ := by
      rw [ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_le_sum fun j _ => hcomp j

end Phi44.Proofs
