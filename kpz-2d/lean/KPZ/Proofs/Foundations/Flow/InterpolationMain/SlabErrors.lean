module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.StepBounds
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.FreshTests
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TestIntegrals
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeIntegral

/-!
# Linearizing the fresh Gaussian interaction

The zeroth and quadratic terms use `exp S - 1`. The linear term uses the
difference between that exponential for the enlarged tuple and the old one.
Each error is quadratic in the length of the step.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ} {T : ℝ}

public theorem weighted_test_error (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {Z : TimeStep T → Ω → ℝ}
    (hZ : MomentBound P Z (fun _ => 1))
    {G H : TimeStep T → (Fin n → Path) → ℝ}
    (hG : ∀ q, Measurable (G q)) (hH : ∀ q, Measurable (H q))
    (hB : ∀ q, ∃ B : ℝ, ∀ X, ‖G q X‖ ≤ B ∧ ‖H q X‖ ≤ B)
    {C : ℝ} (hC : 0 ≤ C) (hGH : ∀ q X, ‖G q X - H q X‖ ≤ C * q.length ^ 2) :
    (fun q => (∫ ω, Z q ω * testAt η d v ξ q.start Λ (G q) ω ∂P) -
      ∫ ω, Z q ω * testAt η d v ξ q.start Λ (H q) ω ∂P) =O[⊤] TimeStep.errorRate := by
  have ht (q : TimeStep T) := q.ordered.trans q.finish_le
  have h := (test_moment_family (η := η) hξ hd hv hdl Λ hT
    (s := TimeStep.start) (t := TimeStep.start) TimeStep.start_nonneg (fun _ => le_rfl) ht
    (fun q => (hG q).sub (hH q)) (fun q => mul_nonneg hC (sq_nonneg q.length)) hGH).1
  have hh : MomentBound P (fun q ω => Z q ω *
      testAt η d v ξ q.start Λ (fun X => G q X - H q X) ω)
      (fun q => ENNReal.ofReal (q.length ^ 2)) := by
    have h' := hZ.mul h
    simp only [one_mul] at h'
    exact h'.scale_rate (D := C.toNNReal) fun q => by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofNNReal_toNNReal]
  refine ((hh.integral_isBigO (fun q => sq_nonneg q.length)).trans
    TimeStep.isBigO_square).congr_left fun q => ?_
  obtain ⟨B, hBq⟩ := hB q
  have hZ₂ : MemLp (Z q) 2 P := by
    simpa using hZ.memLp_at (i := q) ENNReal.one_ne_top (show (1 : ℝ) ≤ 2 by norm_num)
  let : ENNReal.HolderConjugate 2 2 := NNReal.HolderConjugate.two_two.coe_ennreal
  have mem (J : (Fin n → Path) → ℝ) (hJ : Measurable J) (hb : ∀ X, ‖J X‖ ≤ B) :
      MemLp (testAt η d v ξ q.start Λ J) 2 P := by
    simpa using test_memLp hξ hd hv hdl Λ q.start_nonneg
      (show (1 : ℝ) ≤ 2 by norm_num) hJ (le_max_right B 0)
      (fun X => (hb X).trans (le_max_left _ _))
  have hiG : Integrable (fun ω => Z q ω * testAt η d v ξ q.start Λ (G q) ω) P :=
    hZ₂.integrable_mul (mem (G q) (hG q) fun X => (hBq X).1)
  have hiH : Integrable (fun ω => Z q ω * testAt η d v ξ q.start Λ (H q) ω) P :=
    hZ₂.integrable_mul (mem (H q) (hH q) fun X => (hBq X).2)
  change (∫ ω, Z q ω * testAt η d v ξ q.start Λ (fun X => G q X - H q X) ω ∂P) = _
  rw [← integral_sub hiG hiH]
  apply integral_congr_ae
  filter_upwards [(integrable_tupleWeight_prod hξ hd hv hdl Λ q.start_nonneg).prod_left_ae]
    with ω hω
  rw [test_sub hω (hG q) (hH q) (fun X => (hBq X).1) (fun X => (hBq X).2), mul_sub]

public theorem norm_expm1_error {x L d : ℝ} (hx : 0 ≤ x) (hb : x ≤ L * d)
    (hL : 0 ≤ L) (_hd : 0 ≤ d) (hdT : d ≤ T) :
    ‖Real.exp x - 1 - x‖ ≤ Real.exp (L * T) * L ^ 2 * d ^ 2 := by
  have h := exp_taylor_error x
  rw [Real.norm_of_nonneg hx] at h
  refine h.trans ?_
  calc
    _ ≤ Real.exp (L * T) * (L * d) ^ 2 := by
      gcongr
      exact hb.trans (mul_le_mul_of_nonneg_left hdT hL)
    _ = _ := by rw [mul_pow]; ring

public theorem norm_exp_difference_error {x y L d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxb : x ≤ L * d) (hyb : y ≤ L * d) (hL : 0 ≤ L) (hd : 0 ≤ d) (hdT : d ≤ T) :
    ‖Real.exp x - Real.exp y - (x - y)‖ ≤ 2 * Real.exp (L * T) * L ^ 2 * d ^ 2 := by
  rw [show Real.exp x - Real.exp y - (x - y) =
    (Real.exp x - 1 - x) - (Real.exp y - 1 - y) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_expm1_error hx hxb hL hd hdT)
    (norm_expm1_error hy hyb hL hd hdT)).trans_eq (by ring))

public theorem slabCovariance_two (c : Plane → ℝ) (s t : ℝ) (X : Fin 2 → Path) :
    slabCovariance c s t X = ∫ r in s..t, c (X 0 r - X 1 r) := by
  have h₀ : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h₁ : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [slabCovariance, tupleCovariance, Fin.sum_univ_two, h₀, h₁,
    Finset.sum_singleton, Finset.sum_empty, add_zero]

end KPZ.Foundations.InterpolationMain
