module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S9.TunedTori
public import Phi44.Proofs.P1.OU.BracketBoxLimit
import Phi44.Proofs.P1.OU.BracketWeighted
import Phi44.Proofs.P1.DynExist.Bridge
import Phi44.Proofs.P1.DynExist.Moments
import Phi44.Proofs.S1314.Analytic.TorusForm

/-!
# Concentration of the box-truncated corrector bracket

First fix the corrector radius and the accuracy of its local approximation.
At each observation scale, take the torus limit of the truncated sum.
Mixing of the critical law then gives concentration as the scale grows.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

private noncomputable def ou_boxWeight (h : SchwartzTestFn) (R : ℝ) (x : Site) : ℝ :=
  (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2

private theorem ou_boxWeight_sum_le (h : SchwartzTestFn) (a R : ℝ) (ha : 0 ≤ a) (hR : 1 ≤ R) :
    ∑ x ∈ box ⌊a * R⌋₊, ou_boxWeight h R x ≤
      (2 * a + 1) ^ 4 * (SchwartzMap.seminorm ℝ 0 0 h) ^ 2 := by
  let P := SchwartzMap.seminorm ℝ 0 0 h
  have hp : 0 ≤ P := apply_nonneg _ _
  have hpt (x : Site) : ou_boxWeight h R x ≤ (R⁻¹) ^ 4 * P ^ 2 := by
    refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (by positivity)
    rw [abs_of_nonneg hp]
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ h
      (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))
  have he (m : ℕ) : (box m).card = (2 * m + 1) ^ 4 := by
    rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have he' : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [he']
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hcard : ((box ⌊a * R⌋₊).card : ℝ) ≤ ((2 * a + 1) * R) ^ 4 := by
    have hfloor := Nat.floor_le (mul_nonneg ha hpos.le)
    simp only [he, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    apply pow_le_pow_left₀ (by positivity) _ 4
    linarith only [hfloor, hR]
  calc
    _ ≤ ∑ _x ∈ box ⌊a * R⌋₊, (R⁻¹) ^ 4 * P ^ 2 := Finset.sum_le_sum fun x _ => hpt x
    _ = ((box ⌊a * R⌋₊).card : ℝ) * ((R⁻¹) ^ 4 * P ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * a + 1) * R) ^ 4 * ((R⁻¹) ^ 4 * P ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [mul_pow, ← mul_assoc, mul_assoc ((2 * a + 1) ^ 4), ← mul_pow,
        mul_inv_cancel₀ hpos.ne', one_pow, mul_one]

private theorem ou_periodized_local_integral {L : ℕ} [NeZero L]
    (μ : Measure (TorusField L)) {F : Field → ℝ} (hF : Measurable F) :
    ∫ φ, F φ ∂torusLaw L μ = ∫ φ, F (periodize L φ) ∂μ := by
  have hm : Measurable (periodize L) := by unfold periodize; fun_prop
  exact integral_map hm.aemeasurable hF.aestronglyMeasurable

/-- At fixed radius, the box-truncated version of the corrector average
in line 4973 concentrates in the volume-then-scale limit. -/
public theorem ou_corrector_box_centered_two_limits {D : TunedSetup} {g : ℝ} (hg : 0 < g)
    (T : TunedFlow D g) (hLocal : ConvergesLocallyWithMoments
      (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g))
    [IsProbabilityMeasure (criticalLaw g)]
    (hShift : IsTranslationInvariant (criticalLaw g)) (hMix : IsMixing (criticalLaw g))
    (v : ∀ M, TorusField (D.side M) → ℂ)
    (hv : ∀ M, MemLp (v M) 2 (T.gibbs M))
    (hV : ∀ᶠ M in atTop, lpNorm (v M) 2 (T.gibbs M) ≤ 1)
    (hApprox : ∀ δ > (0 : ℝ), ∃ (ρ : ℕ) (f : (box ρ → ℝ) → ℝ), Continuous f ∧
      (∃ B : ℝ, ∀ z, |f z| ≤ B) ∧ ∀ᶠ M in atTop,
        lpNorm (fun ψ => v M ψ - (f (fun x => ψ (toTorusSite (D.side M) x.1)) : ℂ)) 2 (T.gibbs M) ≤ δ)
    (h : SchwartzTestFn) {a : ℝ} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    let Θ := fun (R : ℝ) M φ => ∑ x ∈ box ⌊a * R⌋₊,
      (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2 * ‖torusShift (D.side M) (toTorusSite (D.side M) x) (v M) φ‖ ^ 2
    ∀ᶠ R in atTop, ∀ᶠ M in atTop,
      (∫ φ, |Θ R M φ - ∫ ψ, Θ R M ψ ∂T.gibbs M| ∂T.gibbs M) < ε := by
  intro Θ
  let A := (2 * a + 1) ^ 4 * (SchwartzMap.seminorm ℝ 0 0 h) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let δ := min 1 (ε / (12 * (A + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδA : δ * (12 * (A + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨ρ, f, hf, ⟨B, hB⟩, hNear⟩ := hApprox δ hδ
  let μ (M : ℕ) := T.gibbs M
  let hμ (M : ℕ) : IsProbabilityMeasure (μ M) :=
    DynExist.isProbabilityMeasure_torusGibbs (D.side M) (T.lam M) g hg
  let hμ' (M : ℕ) : IsProbabilityMeasure (torusLaw (D.side M) (μ M)) :=
    inferInstanceAs (IsProbabilityMeasure ((μ M).map (periodize (D.side M))))
  have hLocalSq (z : box ρ → ℝ) : |f z ^ 2| ≤ B ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    apply sq_le_sq.mpr
    exact (hB z).trans (le_abs_self B)
  have hSmall := ou_local_box_bracket_two_limits hLocal hShift hMix (box ρ)
    (fun z => f z ^ 2) (hf.pow 2) hLocalSq h ha (half_pos hε)
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℝ)] with R hRsmall hR
  filter_upwards [hRsmall, hV, hNear] with M hMsmall hMnorm hMnear
  let J := box ⌊a * R⌋₊
  let w := ou_boxWeight h R
  let S := fun x (ψ : TorusField (D.side M)) y => ψ (y + toTorusSite (D.side M) x)
  let F := fun ψ : TorusField (D.side M) => (f (fun x => ψ (toTorusSite (D.side M) x.1)) : ℂ)
  have hF : MemLp F 2 (μ M) := by
    refine MemLp.of_bound ?_ B (Eventually.of_forall fun ψ => ?_)
    · exact (Complex.continuous_ofReal.measurable.comp
        (hf.measurable.comp (measurable_pi_iff.mpr fun x =>
          measurable_pi_apply (toTorusSite (D.side M) x.1)))).aestronglyMeasurable
    · simpa only [F, Complex.norm_real, Real.norm_eq_abs] using hB (fun x => ψ (toTorusSite (D.side M) x.1))
  have hS (x : Site) : MeasurePreserving (S x) (μ M) (μ M) :=
    measurePreserving_torusGibbs_shift (T.lam M) g (toTorusSite (D.side M) x)
  have hNormShift (K : TorusField (D.side M) → ℂ)
      (hK : MemLp K 2 (μ M)) (x : Site) : lpNorm (K ∘ S x) 2 (μ M) = lpNorm K 2 (μ M) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_measurePreserving hK.aestronglyMeasurable (hS x)]
  let Y := fun φ : Field => ∑ x ∈ J, w x * f (restrictTo (box ρ) (shiftField x φ)) ^ 2
  have hY : Measurable Y := by
    unfold Y
    apply Finset.measurable_sum
    intro x _
    exact ((hf.measurable.comp (measurable_pi_iff.mpr fun y => measurable_pi_apply (y.1 + x))).pow_const 2).const_mul _
  have hYeq (φ : TorusField (D.side M)) :
      Y (periodize (D.side M) φ) = ∑ x ∈ J, w x * ‖F (S x φ)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    have hEq : restrictTo (box ρ) (shiftField x (periodize (D.side M) φ)) =
        fun y => φ (toTorusSite (D.side M) y.1 + toTorusSite (D.side M) x) := by
      funext y
      exact congrArg φ (DynExist.toTorusSite_add (D.side M) y.1 x)
    rw [hEq, show ‖F (S x φ)‖ = |f (fun y => φ (toTorusSite (D.side M) y.1 +
      toTorusSite (D.side M) x))| by exact Complex.norm_real _, sq_abs]
  change (∫ φ, |Y φ - ∫ ψ, Y ψ ∂torusLaw (D.side M) (μ M)| ∂torusLaw (D.side M) (μ M)) < ε / 2 at hMsmall
  have hAbs : Measurable (fun φ => |Y φ - ∫ ψ, Y ψ ∂torusLaw (D.side M) (μ M)|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (hY.sub (measurable_const (a := ∫ ψ, Y ψ ∂torusLaw (D.side M) (μ M)))).norm
  rw [ou_periodized_local_integral _ hAbs, ou_periodized_local_integral _ hY] at hMsmall
  simp_rw [hYeq] at hMsmall
  have hReplace := ou_weighted_bracket_centered_le (μ := μ M) J w
    (fun x _ => by unfold w ou_boxWeight; positivity) (fun x => v M ∘ S x) (fun x => F ∘ S x)
    (fun x _ => (hv M).comp_measurePreserving (hS x)) (fun x _ => hF.comp_measurePreserving (hS x)) hδ.le
    (fun x _ => (hNormShift (v M) (hv M) x).trans_le hMnorm)
    (fun x _ => (hNormShift (v M - F) ((hv M).sub hF) x).trans_le hMnear)
  have hError : (2 * δ * (2 + δ)) * ∑ x ∈ J, w x ≤ ε / 2 := by
    have hW := ou_boxWeight_sum_le h a R ha hR
    have h₁ : 2 * δ * (2 + δ) ≤ 6 * δ := by nlinarith only [hδ.le, mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
    calc
      _ ≤ (2 * δ * (2 + δ)) * A := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ (6 * δ) * A := mul_le_mul_of_nonneg_right h₁ hA
      _ ≤ ε / 2 := by linarith only [hδA, hδ.le]
  change (∫ φ, |Θ R M φ - ∫ ψ, Θ R M ψ ∂μ M| ∂μ M) < ε
  exact hReplace.trans_lt ((add_lt_add_of_lt_of_le hMsmall hError).trans_eq (add_halves ε))

end Phi44.Proofs
