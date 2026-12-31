module

public import Phi44Eps.Statements.S10.FixedPoint
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Powers of convergent probability measures

Paper `paper/phi44eps.tex`, lines 4235 and 4540: the bounds (e.flow.weakshape) contain the laws of points that hang on one or two centres by independent vectors with the law `P_R`. If probability measures `P_k` converge to `P`
against continuous functions of polynomial growth, then so do their powers. Weak convergence of powers is Mathlib's; a function of linear growth is cut off, and the second moments bound the error.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.CutoffData

variable {P : ℕ → Measure Space} {Q : Measure Space}

private theorem weight_le (m : ℕ) (z : Fin m → Space) : ‖z‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ‖z i‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have h : ‖z‖ ≤ √(∑ i, ‖z i‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => by positivity) (mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg z) h 2).trans_eq (Real.sq_sqrt h0)

/-- The second moment of a power. -/
private theorem moment_pi {ρ : Measure Space} [IsProbabilityMeasure ρ] (h : Integrable (fun x => ‖x‖ ^ 2) ρ) (m : ℕ) :
    Integrable (fun z : Fin m → Space => ‖z‖ ^ 2) (Measure.pi fun _ => ρ) ∧ ∫ z, ‖z‖ ^ 2 ∂(Measure.pi fun _ : Fin m => ρ) ≤ m * ∫ x, ‖x‖ ^ 2 ∂ρ := by
  have h1 (i : Fin m) : Integrable (fun z : Fin m → Space => ‖z i‖ ^ 2) (Measure.pi fun _ => ρ) :=
    (measurePreserving_eval (fun _ : Fin m => ρ) i).integrable_comp_of_integrable h
  have h2 (i : Fin m) : ∫ z : Fin m → Space, ‖z i‖ ^ 2 ∂(Measure.pi fun _ => ρ) = ∫ x, ‖x‖ ^ 2 ∂ρ := by
    have hc : Continuous fun x : Space => ‖x‖ ^ 2 := by fun_prop
    have h3 := integral_map (μ := Measure.pi fun _ : Fin m => ρ) (φ := fun z => z i) (measurable_pi_apply i).aemeasurable (f := fun x => ‖x‖ ^ 2) hc.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin m => ρ) i).map_eq] at h3
    exact h3.symm
  have h3 := integrable_finsetSum univ fun i _ => h1 i
  have h4 : Integrable (fun z : Fin m → Space => ‖z‖ ^ 2) (Measure.pi fun _ => ρ) := h3.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact weight_le m z)
  refine ⟨h4, (integral_mono h4 h3 fun z => weight_le m z).trans_eq ?_⟩
  rw [integral_finsetSum _ fun i _ => h1 i]
  simp [h2]

/-- Bounded continuous functions converge under powers. -/
private theorem tendsto_pi_bounded [hQ : IsProbabilityMeasure Q] (hP : ∀ᶠ k in atTop, IsProbabilityMeasure (P k)) (h : ConvergesPolynomially P Q) (m : ℕ) :
    ∃ (p : ℕ → ProbabilityMeasure Space) (q : ProbabilityMeasure Space), (∀ᶠ k in atTop, (p k : Measure Space) = P k) ∧ (q : Measure Space) = Q ∧ Tendsto p atTop (𝓝 q) ∧
      Tendsto (fun k => ProbabilityMeasure.pi fun _ : Fin m => p k) atTop (𝓝 (ProbabilityMeasure.pi fun _ : Fin m => q)) := by
  classical
  let q : ProbabilityMeasure Space := ⟨Q, hQ⟩
  let p : ℕ → ProbabilityMeasure Space := fun k => if h : IsProbabilityMeasure (P k) then ⟨P k, h⟩ else q
  have hp : ∀ᶠ k in atTop, (p k : Measure Space) = P k := hP.mono fun k hk => by simp only [p, hk, ↓reduceDIte]; rfl
  have hl : Tendsto p atTop (𝓝 q) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    refine (h F F.continuous ⟨‖F‖, 0, fun z => by simpa using F.norm_coe_le_norm z⟩).2.2.congr' (hp.mono fun k hk => ?_)
    simp only [hk]
  exact ⟨p, q, hp, rfl, hl, (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun _ => hl)⟩

/-- Convergence against bounded continuous functions for the power with one more factor (two centres). -/
theorem tendsto_integral_prod [IsProbabilityMeasure Q] (hP : ∀ᶠ k in atTop, IsProbabilityMeasure (P k)) (h : ConvergesPolynomially P Q) (m : ℕ) {G : (Fin m → Space) × Space → ℝ}
    (hG : Continuous G) {B : ℝ} (hB : ∀ z, |G z| ≤ B) :
    Tendsto (fun k => ∫ z, G z ∂(Measure.pi fun _ : Fin m => P k).prod (P k)) atTop (𝓝 (∫ z, G z ∂(Measure.pi fun _ : Fin m => Q).prod Q)) := by
  obtain ⟨p, q, hp, rfl, hl, hpi⟩ := tendsto_pi_bounded hP h m
  have h1 := (ProbabilityMeasure.continuous_prod.tendsto (_, _)).comp (hpi.prodMk_nhds hl)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h1
  refine (h1 (BoundedContinuousFunction.ofNormedAddCommGroup G hG B hB)).congr' (hp.mono fun k hk => ?_)
  simp only [← hk]
  rfl

private theorem cut_error {ρ : Measure Space} [IsProbabilityMeasure ρ] (h : Integrable (fun x => ‖x‖ ^ 2) ρ) {m : ℕ} {F : (Fin m → Space) → ℝ} (hF : Continuous F) {A : ℝ}
    (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖)) {M : ℝ} (hM : ∫ x, ‖x‖ ^ 2 ∂ρ ≤ M) {L : ℝ} (hL : 0 < L) :
    Integrable F (Measure.pi fun _ => ρ) ∧
      |∫ z, F z ∂(Measure.pi fun _ : Fin m => ρ) - ∫ z, max (-L) (min (F z) L) ∂(Measure.pi fun _ : Fin m => ρ)| ≤ 2 * A ^ 2 * (1 + m * M) / L := by
  obtain ⟨h1, h2⟩ := moment_pi h m
  have h3 : Integrable (fun z : Fin m → Space => 2 * A ^ 2 / L * (1 + ‖z‖ ^ 2)) (Measure.pi fun _ => ρ) := ((integrable_const 1).add h1).const_mul _
  have h4 : Integrable (fun z : Fin m → Space => max (-L) (min (F z) L)) (Measure.pi fun _ => ρ) :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) L (.of_forall fun z => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)
  have h5 (z : Fin m → Space) : F z ^ 2 ≤ 2 * A ^ 2 * (1 + ‖z‖ ^ 2) := by
    have h6 := pow_le_pow_left₀ (abs_nonneg _) (hA z) 2
    rw [sq_abs] at h6
    nlinarith [sq_nonneg (A * (1 - ‖z‖))]
  have h6 : Integrable F (Measure.pi fun _ : Fin m => ρ) := by
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add (((integrable_const 1).add h1).const_mul (2 * A ^ 2)))) hF.aestronglyMeasurable (.of_forall fun z => ?_)
    have h7 := h5 z
    rw [Real.norm_eq_abs]
    change _ ≤ 1 + 2 * A ^ 2 * (1 + ‖z‖ ^ 2)
    nlinarith [sq_abs (F z), sq_nonneg (|F z| - 1)]
  refine ⟨h6, ?_⟩
  rw [← integral_sub h6 h4, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h3 (.of_forall fun z => ?_)).trans ?_
  · have h7 : |F z - max (-L) (min (F z) L)| ≤ F z ^ 2 / L := by
      rw [le_div_iff₀ hL]
      rcases le_total (F z) L with h | h
      · rw [min_eq_left h]
        rcases le_total (-L) (F z) with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero, zero_mul]; positivity
        · rw [max_eq_left h', abs_of_nonpos (by linarith)]; nlinarith
      · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    refine h7.trans ((div_le_div_of_nonneg_right (h5 z) hL.le).trans_eq ?_)
    ring
  · rw [integral_const_mul, integral_add (integrable_const 1) h1, integral_const, probReal_univ, one_smul, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hL.le
    have h7 : (m : ℝ) * ∫ x, ‖x‖ ^ 2 ∂ρ ≤ m * M := mul_le_mul_of_nonneg_left hM (by positivity)
    linarith

/-- Convergence of powers against continuous functions of linear growth. -/
theorem tendsto_integral_pi [IsProbabilityMeasure Q] (hP : ∀ᶠ k in atTop, IsProbabilityMeasure (P k)) (h : ConvergesPolynomially P Q) (m : ℕ) {F : (Fin m → Space) → ℝ} (hF : Continuous F)
    {A : ℝ} (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖)) :
    Integrable F (Measure.pi fun _ => Q) ∧ (∀ᶠ k in atTop, Integrable F (Measure.pi fun _ => P k)) ∧
      Tendsto (fun k => ∫ z, F z ∂(Measure.pi fun _ : Fin m => P k)) atTop (𝓝 (∫ z, F z ∂(Measure.pi fun _ : Fin m => Q))) := by
  obtain ⟨m1, m2, m3⟩ := h (fun x => ‖x‖ ^ 2) (by fun_prop) ⟨1, 2, fun x => by rw [abs_of_nonneg (by positivity), one_mul]; exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2⟩
  set M := (∫ x, ‖x‖ ^ 2 ∂Q) + 1 with hM
  have hM0 : 0 ≤ M := add_nonneg (integral_nonneg fun x => by positivity) zero_le_one
  have m4 := m3.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(cut_error m1 hF hA le_rfl one_pos).1, ?_, ?_⟩
  · filter_upwards [hP, m2] with k h1 h2
    exact (cut_error h2 hF hA le_rfl one_pos).1
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set L := (2 * A ^ 2 * (1 + m * M) + 1) * (4 / δ) with hL
  have hL0 : 0 < L := by positivity
  have hs : 2 * A ^ 2 * (1 + m * M) / L ≤ δ / 4 := by
    rw [div_le_iff₀ hL0, hL]
    field_simp
    linarith
  obtain ⟨p, q, hp, rfl, -, hpi⟩ := tendsto_pi_bounded hP h m
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hpi
  have hc : Continuous fun z => max (-L) (min (F z) L) := by fun_prop
  have h1 := Metric.tendsto_nhds.1 (hpi (BoundedContinuousFunction.ofNormedAddCommGroup _ hc L fun z => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)) (δ / 4) (by positivity)
  have h2 := (cut_error m1 hF hA (le_add_of_nonneg_right zero_le_one) hL0).2.trans hs
  filter_upwards [h1, hP, m2, m4, hp] with k h1 h3 h4 h5 h6
  have h7 := (cut_error h4 hF hA h5.le hL0).2.trans hs
  rw [← h6] at h7 ⊢
  rw [Real.dist_eq] at h1 ⊢
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, ProbabilityMeasure.toMeasure_pi] at h1
  rw [abs_le] at h2 h7
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h7.1, h7.2]

end Phi44Eps.Proofs.CutoffData
