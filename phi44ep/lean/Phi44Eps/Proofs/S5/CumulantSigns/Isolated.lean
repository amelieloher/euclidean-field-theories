module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.SpinEnergy.Calculus
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Phi44Eps.Proofs.S7.FiniteFlow.Proof
import Phi44Eps.Proofs.S7.OneSpin.Law

/-!
# The fourth cumulant of an isolated spin

For finite coupling, the two moment recurrences in paper line 861 eliminate the
quadratic coefficient. Strictness follows by integrating the square of a
nonzero polynomial against the positive Gibbs density.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

private noncomputable def moment (μ : Measure (Unit → ℝ)) (k : ℕ) : ℝ :=
  ∫ φ, φ () ^ k ∂μ

private theorem signed_eq {g : ℝ≥0∞} (hg : 0 < g) (b a : ℝ) :
    let μ : Measure (Unit → ℝ) := ferroLaw g b (fun _ _ => a) 0
    signedCumulant μ (fun _ : Fin 4 => ()) = 3 * moment μ 2 ^ 2 - moment μ 4 := by
  dsimp only
  have hm := FiniteFlow.integral_prod_eq_zero_of_odd hg b
    (fun _ _ : Unit => a) (fun _ : Unit => ()) {()} (by simp)
  have hz : ∫ φ : Unit → ℝ, φ () ∂ferroLaw g b (fun _ _ => a) 0 = 0 := by
    simpa only [prod_singleton] using hm
  rw [TwoCurrents.signedCumulant_four _ _ (fun _ => hz)]
  simp only [moment, ← sq, prod_const, card_univ, Fintype.card_fin]
  ring

private theorem ising_eq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    signedCumulant (ferroLaw ⊤ b (fun _ _ : Unit => a) 0) (fun _ : Fin 4 => ()) = 2 * b ^ 2 := by
  let μ : Measure (Unit → ℝ) := ferroLaw ⊤ b (fun _ _ => a) 0
  have instIsolatedIsingProbability : IsProbabilityMeasure μ :=
    isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top b _ _
  have hs : ∀ᵐ s ∂singleSpin ⊤ b, s ^ 2 = b := by
    rw [singleSpin, ite_eq_left rfl, ae_add_measure_iff]
    constructor <;> rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))] <;> simp [Real.sq_sqrt hb.le]
  have hφ : ∀ᵐ φ ∂ferroRef ⊤ b Unit, φ () ^ 2 = b :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Unit => singleSpin ⊤ b) (i := ())).eventually hs
  have hμ : ∀ᵐ φ ∂μ, φ () ^ 2 = b := by
    have hac : μ ≪ ferroRef ⊤ b Unit := by
      change ((ferroPartition ⊤ b _ _)⁻¹ • ferroMeasure ⊤ b (fun _ _ : Unit => a) 0) ≪ _
      rw [ferroMeasure_eq ⊤ b (fun _ _ : Unit => a) 0]
      exact (withDensity_absolutelyContinuous _ _).smul_left _
    exact hac.ae_eq hφ
  have h2 : moment μ 2 = b := by
    rw [moment, integral_congr_ae (show (fun φ => φ () ^ 2) =ᵐ[μ] fun _ => b from hμ)]
    simp
  have h4 : moment μ 4 = b ^ 2 := by
    rw [moment, integral_congr_ae (show (fun φ => φ () ^ 4) =ᵐ[μ] fun _ => b ^ 2 from
      hμ.mono fun φ hφ => by
        change φ () ^ 4 = b ^ 2
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hφ])]
    simp
  change signedCumulant μ _ = _
  rw [signed_eq ENNReal.zero_lt_top, h2, h4]
  ring

private theorem finite_law_eq {g : ℝ≥0∞} (ht : g < ⊤) (b a : ℝ) :
    ferroLaw g b (fun _ _ : Unit => a) 0 = OneSpin.law (-a) g.toReal := by
  rw [OneSpin.law, ENNReal.ofReal_toReal ht.ne, neg_neg]
  have hs : singleSpin g b = singleSpin g 0 := by simp only [singleSpin, ite_eq_right ht.ne]
  simp only [ferroLaw, ferroPartition, ferroMeasure, hs]

private theorem openPos {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b a : ℝ) :
    (ferroLaw g b (fun _ _ : Unit => a) 0).IsOpenPosMeasure := by
  rw [ferroLaw_eq_gibbsMeasure hg ht b (fun _ _ : Unit => a) 0, gibbsMeasure]
  apply Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := (volume : Measure (Unit → ℝ)))
  rw [← Measure.ae_le_iff_absolutelyContinuous]
  intro p hp
  have h : Measurable (fun φ : Unit → ℝ =>
      ENNReal.ofReal (Real.exp (-Phi44Eps.spinEnergy g b (fun _ _ => a) 0 φ))) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((contDiff_spinEnergy (n := 0) g b (fun _ _ : Unit => a) 0).continuous.neg))).measurable
  filter_upwards [(ae_withDensity_iff h).1 hp] with φ hφ
  exact hφ (by positivity)

private theorem determinant_pos {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b a : ℝ) :
    let μ : Measure (Unit → ℝ) := ferroLaw g b (fun _ _ => a) 0
    0 < moment μ 2 * moment μ 6 - moment μ 4 ^ 2 := by
  let μ : Measure (Unit → ℝ) := ferroLaw g b (fun _ _ => a) 0
  change 0 < moment μ 2 * moment μ 6 - moment μ 4 ^ 2
  have instIsolatedOpenPos : μ.IsOpenPosMeasure := openPos hg ht b a
  have hpow (k : ℕ) : Integrable (fun φ : Unit → ℝ => φ () ^ k) μ := by
    dsimp only [μ]
    rw [finite_law_eq ht]
    exact OneSpin.pow_integrable (ENNReal.toReal_pos hg.ne' ht.ne) k
  have h2 : 0 < moment μ 2 := integral_pos_of_integrable_nonneg_nonzero
    (x := fun _ => 1) (by fun_prop) (hpow 2) (fun _ => sq_nonneg _) (by norm_num)
  let c := moment μ 4 / moment μ 2
  let f := fun φ : Unit → ℝ => (φ () ^ 3 - c * φ ()) ^ 2
  have he (φ : Unit → ℝ) : f φ = φ () ^ 6 - (2 * c) * φ () ^ 4 + c ^ 2 * φ () ^ 2 := by
    dsimp only [f]
    ring
  have hfi : Integrable f μ :=
    (((hpow 6).sub ((hpow 4).const_mul (2 * c))).add ((hpow 2).const_mul (c ^ 2))).congr
      (.of_forall fun φ => (he φ).symm)
  have hp : 0 < ∫ φ, f φ ∂μ := by
    by_cases hc : c = 1
    · exact integral_pos_of_integrable_nonneg_nonzero (x := fun _ => 2)
        (by unfold f; fun_prop) hfi (fun _ => sq_nonneg _) (by norm_num [f, hc])
    · exact integral_pos_of_integrable_nonneg_nonzero (x := fun _ => 1)
        (by unfold f; fun_prop) hfi (fun _ => sq_nonneg _) (by simpa [f, sub_eq_zero] using (Ne.symm hc))
  simp only [he] at hp
  have hsub : Integrable (fun φ : Unit → ℝ => φ () ^ 6 - 2 * c * φ () ^ 4) μ :=
    (hpow 6).sub ((hpow 4).const_mul _)
  have hlast : Integrable (fun φ : Unit → ℝ => c ^ 2 * φ () ^ 2) μ := (hpow 2).const_mul _
  rw [integral_add hsub hlast,
    integral_sub (hpow 6) (show Integrable (fun φ : Unit → ℝ => 2 * c * φ () ^ 4) μ from (hpow 4).const_mul _), integral_const_mul, integral_const_mul] at hp
  change 0 < moment μ 6 - 2 * c * moment μ 4 + c ^ 2 * moment μ 2 at hp
  have hc : c * moment μ 2 = moment μ 4 := div_mul_cancel₀ _ h2.ne'
  calc
    0 < (moment μ 6 - 2 * c * moment μ 4 + c ^ 2 * moment μ 2) * moment μ 2 := mul_pos hp h2
    _ = _ := by linear_combination (c * moment μ 2 - moment μ 4) * hc

private theorem finite_eq {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b a : ℝ) :
    let μ : Measure (Unit → ℝ) := ferroLaw g b (fun _ _ => a) 0
    signedCumulant μ (fun _ : Fin 4 => ()) = g.toReal * (moment μ 2 * moment μ 6 - moment μ 4 ^ 2) := by
  dsimp only
  rw [signed_eq hg, finite_law_eq ht]
  have h0 := OneSpin.moment_recursion (m := -a) (ENNReal.toReal_pos hg.ne' ht.ne) 0
  have h1 := OneSpin.moment_recursion (m := -a) (ENNReal.toReal_pos hg.ne' ht.ne) 1
  have instIsolatedFiniteProbability : IsProbabilityMeasure (OneSpin.law (-a) g.toReal) :=
    (OneSpin.hasExpMoments (ENNReal.toReal_pos hg.ne' ht.ne)).1
  norm_num [OneSpin.spin] at h0 h1
  change _ + g.toReal * moment (OneSpin.law (-a) g.toReal) 4 = 1 at h0
  change _ + g.toReal * moment (OneSpin.law (-a) g.toReal) 6 = 3 * moment (OneSpin.law (-a) g.toReal) 2 at h1
  change -(a * moment (OneSpin.law (-a) g.toReal) 2) + _ = _ at h0
  change -(a * moment (OneSpin.law (-a) g.toReal) 4) + _ = _ at h1
  linear_combination -moment (OneSpin.law (-a) g.toReal) 2 * h1 +
    moment (OneSpin.law (-a) g.toReal) 4 * h0

/-- The formula and strict sign of the isolated-spin fourth cumulant (paper, line 861). -/
public theorem isolatedSpinFourthCumulant : IsolatedSpinFourthCumulant.Stmt := by
  intro g b a hg
  refine ⟨hasExpMoments_ferroLaw hg.1 b _ _, ?_, (fun ht => finite_eq hg.1 ht b a), ?_⟩
  · rintro rfl
    exact ising_eq (hg.2 rfl) a
  · rcases eq_or_lt_of_le (le_top : g ≤ ⊤) with rfl | ht
    · rw [ising_eq (hg.2 rfl) a]
      exact mul_pos two_pos (sq_pos_of_pos (hg.2 rfl))
    · rw [finite_eq hg.1 ht]
      exact mul_pos (ENNReal.toReal_pos hg.1.ne' ht.ne) (determinant_pos hg.1 ht b a)

end Phi44Eps.Proofs
