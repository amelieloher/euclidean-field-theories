module

public import KPZ.Statements.Foundations.Value
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial tests for the covariance drift

Powers of a linear functional give the first and second moment tests
in the proof of Lemma 6.9.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.FirstOrder

private theorem linear_power_growth {k : ℕ} (L : (Fin k → ℝ) →L[ℝ] ℝ) (p : ℕ) :
    ∃ C N : ℝ, ∀ j ≤ 3, ∀ z, ‖iteratedFDeriv ℝ j ((· ^ p) ∘ L) z‖ ≤ C * Real.exp (N * ‖z‖) := by
  let g : ℝ → ℝ := (· ^ p)
  refine ⟨(p.factorial : ℝ) * max 1 ‖L‖ ^ 3, ‖L‖, ?_⟩
  intro j hj z
  have hg : ContDiff ℝ 3 g := contDiff_id.pow _
  change ‖iteratedFDeriv ℝ j (g ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg z (by exact_mod_cast hj)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, show iteratedDeriv j g (L z) =
      p.descFactorial j * L z ^ (p - j) from iteratedDeriv_pow _ _,
    norm_mul, Real.norm_eq_abs, Nat.abs_cast, norm_pow, Real.norm_eq_abs]
  have hp : |L z| ^ (p - j) ≤ ((p - j).factorial : ℝ) * Real.exp (‖L‖ * ‖z‖) := by
    have hh := Real.pow_div_factorial_le_exp |L z| (abs_nonneg _) (p - j)
    calc
      _ ≤ Real.exp |L z| * (p - j).factorial := (div_le_iff₀ (by positivity)).mp hh
      _ = ((p - j).factorial : ℝ) * Real.exp |L z| := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (L.le_opNorm z)) (by positivity)
  have hfac : (p.descFactorial j : ℝ) * (p - j).factorial ≤ p.factorial := by
    rw [← Nat.cast_mul]
    by_cases h : j ≤ p
    · rw [Nat.mul_comm, Nat.factorial_mul_descFactorial h]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h), zero_mul]
      exact_mod_cast Nat.zero_le p.factorial
  have hL : ‖L‖ ^ j ≤ max 1 ‖L‖ ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)
  calc
    _ ≤ (p.descFactorial j * (((p - j).factorial : ℝ) * Real.exp (‖L‖ * ‖z‖))) *
        max 1 ‖L‖ ^ 3 := by gcongr
    _ = ((p.descFactorial j : ℝ) * (p - j).factorial) *
        max 1 ‖L‖ ^ 3 * Real.exp (‖L‖ * ‖z‖) := by ring
    _ ≤ _ := by gcongr

private theorem linear_power_first {k : ℕ} (L : (Fin k → ℝ) →L[ℝ] ℝ)
    (p : ℕ) (z u : Fin k → ℝ) :
    fderiv ℝ ((· ^ p) ∘ L) z u = p * (L z) ^ (p - 1) * L u := by
  let g : ℝ → ℝ := (· ^ p)
  have hg : ContDiff ℝ 3 g := contDiff_id.pow _
  change fderiv ℝ (g ∘ L) z u = _
  rw [← iteratedFDeriv_one_apply (fun _ => u),
    L.iteratedFDeriv_comp_right hg z (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, show iteratedDeriv 1 g (L z) =
      p.descFactorial 1 * L z ^ (p - 1) from iteratedDeriv_pow _ _]
  simp only [Nat.descFactorial_one, Fin.prod_univ_one, smul_eq_mul]
  ring

private theorem linear_power_second {k : ℕ} (L : (Fin k → ℝ) →L[ℝ] ℝ)
    (p : ℕ) (z : Fin k → ℝ) (u : Fin 2 → (Fin k → ℝ)) :
    iteratedFDeriv ℝ 2 ((· ^ p) ∘ L) z u =
      p.descFactorial 2 * (L z) ^ (p - 2) * (L (u 0) * L (u 1)) := by
  let g : ℝ → ℝ := (· ^ p)
  have hg : ContDiff ℝ 3 g := contDiff_id.pow _
  change iteratedFDeriv ℝ 2 (g ∘ L) z u = _
  rw [L.iteratedFDeriv_comp_right hg z (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, show iteratedDeriv 2 g (L z) =
      p.descFactorial 2 * L z ^ (p - 2) from iteratedDeriv_pow _ _,
    Fin.prod_univ_two, smul_eq_mul]
  ring

public theorem value_power_drift {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hV : Foundations.ValueDriftCentres.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    {k : ℕ} (x : Fin k → Plane) {S T : ℝ} (hT : 0 ≤ T) (hTS : T < S)
    (L : (Fin k → ℝ) →L[ℝ] ℝ) (p : ℕ) (hp : 0 < p) :
    let Y := fun t ω => L (fun a => valueAlong η d v ξ S t h (x a) ω)
    let m := fun t ω a => maximiser (S - t) (flow η d v ξ 0 t h ω) (x a)
    let c := fun a => L (Pi.single a 1)
    let D := fun t ω =>
      ((∑ a, ∑ b, (p.descFactorial 2 * Y t ω ^ (p - 2) * (c a * c b)) *
        pairing η d v l (m t ω a) (m t ω b)) -
        ∑ a, (p * Y t ω ^ (p - 1) * c a) * pairing η d v l (m t ω a) (m t ω a)) / 2
    Integrable (fun ω => Y T ω ^ p) P ∧
    Integrable (fun q : ℝ × Ω => D q.1 q.2) ((volume.restrict (Icc 0 T)).prod P) ∧
    (∫ ω, Y T ω ^ p ∂P) = ∫ t in (0 : ℝ)..T, ∫ ω, D t ω ∂P := by
  let G : (Fin k → ℝ) → ℝ := (· ^ p) ∘ L
  have hG : ContDiff ℝ 3 G := (contDiff_id.pow p).comp L.contDiff
  have hr := hV η d v l hd hv hdl hlt Ω P ξ hξ h hh k x S T hT hTS G hG
    (linear_power_growth L p)
  dsimp only at hr ⊢
  simp only [G, linear_power_first, linear_power_second, Matrix.cons_val_zero,
    Matrix.cons_val_one, Function.comp_apply, map_zero, zero_pow hp.ne', zero_add] at hr
  exact hr

end KPZ.FirstOrder
