module

public import Phi44.Proofs.P1.OU.GeneralCellGreen
public import Phi44.Statements.S9.CriticalPoint
import Phi44.Proofs.P1.OU.SpectralVariance
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform variance bound for bounded integrable cell tests

Fatou's lemma passes the finite Green bound to the tested field after
absolute convergence of the cell integral is established.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Phi44.Proofs

private theorem ou_general_measurable_floor (R : ℝ) : Measurable (floorSite R) := by
  apply Measurable.of_eval
  intro i
  exact Int.measurable_floor.comp
    (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable

private theorem ou_general_cells_disjoint (R : ℝ) :
    Pairwise (Function.onFun Disjoint fun x : Site => floorSite R ⁻¹' {x}) := by
  intro x x' hne
  exact Set.disjoint_left.2 fun y h1 h2 => hne (by
    have := h1.symm.trans h2
    exact this)

private theorem ou_general_cells_iUnion (R : ℝ) : (⋃ x : Site, floorSite R ⁻¹' {x}) = univ := by
  ext y; simp

/-- The space integral of a tested field is the sum over cells. -/
public theorem ou_hasSum_general_cells {f : Space → ℝ} {R : ℝ} {ψ : Site → ℝ}
    (hint : Integrable (fun y : Space => f y * (R * ψ (floorSite R y)))) :
    HasSum (fun x => ouCellFunctionCoef f R x * ψ x) (∫ y : Space, f y * (R * ψ (floorSite R y))) := by
  have h := hasSum_integral_iUnion (fun x : Site => ou_general_measurable_floor R (measurableSet_singleton x))
    (ou_general_cells_disjoint R) (μ := volume) (f := fun y : Space => f y * (R * ψ (floorSite R y)))
    (by rw [ou_general_cells_iUnion]; exact hint.integrableOn)
  rw [ou_general_cells_iUnion, Measure.restrict_univ] at h
  convert h using 2 with x
  have hcong : ∫ y in floorSite R ⁻¹' {x}, f y * (R * ψ (floorSite R y)) =
      ∫ y in floorSite R ⁻¹' {x}, f y * (R * ψ x) :=
    setIntegral_congr_fun (ou_general_measurable_floor R (measurableSet_singleton x)) fun y hy => by
      simp only [mem_preimage, mem_singleton_iff] at hy
      simp only [hy]
  rw [hcong, integral_mul_const]
  unfold ouCellFunctionCoef
  ring

/-- The uniform variance bound for a bounded integrable function
with an absolutely convergent tested integral. -/
public theorem ou_general_cell_second_moment (hCrit : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∃ B > (0 : ℝ), ∀ g ∈ Ioo 0 g₀,
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Φ : Ω → Field},
      HasLaw Φ (criticalLaw g) P → ∀ {R : ℝ}, 0 < R →
      ∀ (f : Space → ℝ), Integrable f →
        ∀ A ≥ (0 : ℝ), (∀ᵐ v ∂volume, |f v| ≤ A) →
          ∀ d > (0 : ℝ),
      (∀ᵐ ω ∂P, Integrable (fun y : Space => f y * (R * Φ ω (floorSite R y)))) →
      ∫⁻ ω, ‖(∫ y : Space, f y * (R * Φ ω (floorSite R y)))‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal ((B * (A * (d ^ 2 * ouTestGreenUnit) + (d ^ 2)⁻¹ * ∫ v, |f v|)) * ∫ u, |f u|) := by
  obtain ⟨g₀, hg₀, hVar⟩ := ou_critical_variance_le_green hCrit
  obtain ⟨B, hB, hGreen⟩ := ou_cell_function_green_bound
  refine ⟨g₀, hg₀, B, hB, ?_⟩
  intro g hg Ω _ P Φ hΦ R hR f hf A hA hSup d hd hint
  let C := (B * (A * (d ^ 2 * ouTestGreenUnit) + (d ^ 2)⁻¹ * ∫ v, |f v|)) * ∫ u, |f u|
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB.le
    (add_nonneg (mul_nonneg hA (mul_nonneg (sq_nonneg _) ou_testGreenUnit_nonneg))
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg fun _ => abs_nonneg _))))
      (integral_nonneg fun _ => abs_nonneg _)
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hC]
  obtain ⟨F, hF⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  let a := ouCellFunctionCoef f R
  let S := fun k (ω : Ω) => ∑ x ∈ F k, a x * Φ ω x
  have hSm : ∀ k, AEMeasurable (S k) P := fun k =>
    Finset.aemeasurable_fun_sum _ fun x _ =>
      aemeasurable_const.mul ((measurable_pi_apply x).comp_aemeasurable hΦ.aemeasurable)
  have hbound (k : ℕ) : ∫⁻ ω, ‖S k ω‖ₑ ^ 2 ∂P ≤ (Cnn : ℝ≥0∞) := by
    let T := fun s : Field => ∑ x ∈ F k, a x * s x
    have hm : Measurable T := Finset.measurable_fun_sum _ fun x _ =>
      measurable_const.mul (measurable_pi_apply x)
    have hL : (∫⁻ ω, ‖S k ω‖ₑ ^ 2 ∂P) = ∫⁻ s, ‖T s‖ₑ ^ 2 ∂criticalLaw g :=
      hΦ.lintegral_comp (hm.enorm.pow_const 2).aemeasurable
    obtain ⟨hi, hle⟩ := hVar g hg (F k) a
    have he (s : Field) : ‖T s‖ₑ ^ 2 = ENNReal.ofReal (T s ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [hL]
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => sq_nonneg (T s))]
    have hCeq : ENNReal.ofReal C = Cnn := ENNReal.ofReal_eq_coe_nnreal hC
    rw [← hCeq]
    exact ENNReal.ofReal_le_ofReal (hle.trans (hGreen f hf A hA hSup d hd R hR (F k)))
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun k => S k ω) atTop (𝓝 ((∫ y : Space, f y * (R * Φ ω (floorSite R y))))) := by
    filter_upwards [hint] with ω hω
    have hsum := ou_hasSum_general_cells hω
    simpa only [Function.comp_def] using hsum.comp hF
  have hfat := lintegral_liminf_le' (μ := P) (u := atTop)
    (f := fun k ω => ‖S k ω‖ₑ ^ 2) fun k => (hSm k).enorm.pow_const 2
  have hlim : ∀ᵐ ω ∂P, liminf (fun k => ‖S k ω‖ₑ ^ 2) atTop =
      ‖(∫ y : Space, f y * (R * Φ ω (floorSite R y)))‖ₑ ^ 2 := by
    filter_upwards [hconv] with ω hω
    exact (((ENNReal.continuous_pow 2).comp continuous_enorm).tendsto _ |>.comp hω).liminf_eq
  calc
    _ = ∫⁻ ω, liminf (fun k => ‖S k ω‖ₑ ^ 2) atTop ∂P := (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun k => ∫⁻ ω, ‖S k ω‖ₑ ^ 2 ∂P) atTop := hfat
    _ ≤ _ := (liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hbound))

end Phi44.Proofs
