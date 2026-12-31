module

public import Phi44Eps.Statements.Foundations.P1a.FreeStates
public import Phi44Eps.Proofs.S1314.SpecificHeat.Energy
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.Foundations.PressureSecond.Average
import Phi44Eps.Proofs.Foundations.PressureSecond.Calculus
import Phi44Eps.Proofs.Foundations.PressureSecond.Limit
import Phi44Eps.Proofs.Foundations.PressureSecond.Susceptibility
import Phi44Eps.Proofs.S1314.SpecificHeat.SecondDerivative
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Limits.Rows

/-!
# The specific heat as a limit of variances

Paper `paper/phi44eps.tex`, lines 324–328 and 5316–5330: above the critical mass the pressure has a continuous second derivative, and this is the limit of `n⁻³ var(B)` on tori. The first two lemmas repeat private
lemmas of `Foundations/PressureSecond/Main.lean`.

* `tendsto_variance_specificHeat`.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs.SpecificHeat

open PressureSecond

variable {ε : ℝ} {g : ℝ≥0∞}

/-- The second derivative of the pressure, as a number. -/
private noncomputable def energyValue (ε : ℝ) (g : ℝ≥0∞) (l : ℝ) : ℝ := slopeCoef g l / 4 * siteSum (slopeKernel ε g) (cutLawTop ε g l ⊤ 0)

/-- An interval of masses around `λ`, above a mass with finite susceptibility, on which the coefficient is bounded. -/
private theorem exists_massInterval (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hc : criticalMass ε g < lam) :
    ∃ a c C : ℝ, lam ∈ Set.Ioo a c ∧ IsFerroParam g (-a) ∧ chiTop ε g a ⊤ < ⊤ ∧ ∀ l ∈ Set.Ioo a c, IsFerroParam g (-l) ∧ |slopeCoef g l| ≤ C ∧ ContinuousAt (slopeCoef g) l := by
  obtain ⟨a₀, -, ha₀⟩ := exists_susceptibility_lt_top hε hlam.1
  obtain ⟨a, ha, hal⟩ := exists_lt_of_csInf_lt ⟨a₀, ha₀⟩ hc
  have hχ : chiTop ε g a ⊤ < ⊤ := by rw [chiTop_top]; exact ha
  have hga : IsFerroParam g (-a) := ⟨hlam.1, fun ht => (hlam.2 ht).trans (neg_lt_neg hal)⟩
  by_cases hg : g = ⊤
  · have h0 : lam < 0 := neg_pos.1 (hlam.2 hg)
    refine ⟨a, lam / 2, ((lam / 2) ^ 2)⁻¹, ⟨hal, by linarith⟩, hga, hχ, fun l hl => ?_⟩
    have hl0 : l < 0 := hl.2.trans (by linarith)
    have e : slopeCoef g = fun l => (l ^ 2)⁻¹ := by
      funext l
      simp only [slopeCoef, hg, ite_true]
    refine ⟨⟨hlam.1, fun _ => neg_pos.2 hl0⟩, ?_, ?_⟩
    · rw [e]
      simp only
      rw [abs_of_nonneg (by positivity)]
      refine inv_anti₀ (by nlinarith) ?_
      nlinarith [hl.2]
    · rw [e]
      exact (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hl0.ne)
  · have e : slopeCoef g = fun _ => 1 := by
      funext l
      simp only [slopeCoef, hg, ite_false]
    refine ⟨a, lam + 1, 1, ⟨hal, by linarith⟩, hga, hχ, fun l _ => ⟨⟨hlam.1, fun h => absurd h hg⟩, by simp [e], ?_⟩⟩
    rw [e]
    exact continuousAt_const

/-- The pressure has the second derivative `energyValue`. -/
private theorem contDiffAt_pressure_energy (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hc : criticalMass ε g < lam) :
    (∀ᶠ l in 𝓝 lam, Tendsto (boxPressure ε g l 0 0) atTop (𝓝 (pressure ε g l 0 0))) ∧
    ContDiffAt ℝ 2 (fun l => pressure ε g l 0 0) lam ∧ specificHeat ε g lam = energyValue ε g lam := by
  obtain ⟨a, c, C, hl, ha, hχ, hI⟩ := exists_massInterval hε hlam hc
  have hp {l : ℝ} (hl : l ∈ Set.Ioo a c) : Tendsto (boxPressure ε g l 0 0) atTop (𝓝 (pressure ε g l 0 0)) :=
    pressureExists ε g l 0 0 hε.1 hε.2 hlam.1 (fun h => neg_pos.1 ((hI l hl).1.2 h)) le_rfl (Or.inl rfl)
  choose F' hF' using fun n : ℕ => exists_hasDerivAt_logPartition hε (g := g) (box n)
  set S := ∑' t, siteMajorant (slopeKernel ε g) (twoPoint (cutLawTop ε g a ⊤ 0)) t with hS
  have hbd {l : ℝ} (hl : l ∈ Set.Ioo a c) (Λ : Finset Site) : |siteSum (slopeKernel ε g) (cutBoxLaw ε g l ⊤ Λ)| ≤ S :=
    abs_siteSum_box_le hε ha hχ (hI l hl).1 hl.1.le Λ
  have hC : 0 ≤ C := (abs_nonneg _).trans (hI lam hl).2.1
  refine ⟨eventually_of_mem (isOpen_Ioo.mem_nhds hl) fun l hl => hp hl, ?_⟩
  refine contDiffAt_two_of_tendsto (a := a) (b := c) (B := C / 4 * S) (f := fun n l => boxPressure ε g l 0 0 n) (f' := fun n l => (#(box n) : ℝ)⁻¹ * F' n l)
    (u := fun n l => slopeCoef g l / 4 * ((#(box n) : ℝ)⁻¹ * ∑ x ∈ box n, siteSum (slopeKernel ε g) (cutBoxLaw ε g l ⊤ (shifted (box n) x))))
    (U := energyValue ε g) (fun n l hl => ((hF' n l (hI l hl).1).1).const_mul _) (fun n l hl => ?_) (fun n l hl => ?_) (fun l hl => hp hl) (fun l hl => ?_)
    (fun l hl => ?_) hl
  · refine (((hF' n l (hI l hl).1).2).const_mul (#(box n) : ℝ)⁻¹).congr_deriv ?_
    simp only [cutBoxLaw]
    rw [sum_pairCov_eq (slopeKernel_neg hε)]
    ring
  · have hN : (0 : ℝ) < #(box n) := by exact_mod_cast card_pos.2 ⟨0, by simp [box]⟩
    have h1 : |∑ x ∈ box n, siteSum (slopeKernel ε g) (cutBoxLaw ε g l ⊤ (shifted (box n) x))| ≤ #(box n) * S := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ S fun x _ => hbd hl _).trans (le_of_eq (nsmul_eq_mul _ _)))
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (inv_pos.2 hN), abs_of_pos (four_pos (α := ℝ))]
    refine mul_le_mul (by have := (hI l hl).2.1; gcongr) ?_ (by positivity) (by positivity)
    rw [inv_mul_le_iff₀ hN]
    exact h1
  · exact (tendsto_box_average (hbd hl) (tendsto_siteSum_box hε ha hχ (hI l hl).1 hl.1.le)).const_mul _
  · exact (((hI l hl).2.2.div_const 4).mul (continuousAt_siteSum hε ha hχ (hI l hl).1 hl.1)).continuousWithinAt

/-- **The specific heat is the limit of the variances of the energy on tori.** -/
theorem tendsto_variance_specificHeat (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hc : criticalMass ε g < lam) :
    (∀ᶠ l in 𝓝 lam, Tendsto (boxPressure ε g l 0 0) atTop (𝓝 (pressure ε g l 0 0))) ∧ ContDiffAt ℝ 2 (fun l => pressure ε g l 0 0) lam ∧ chiTop ε g lam ⊤ < ⊤ ∧
      Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ * Var[energy (n + 1) ε g lam; torusCutLawTop (n + 1) ε g lam ⊤ 0]) atTop (𝓝 (specificHeat ε g lam)) := by
  obtain ⟨h1, h2, h3⟩ := contDiffAt_pressure_energy hε hlam hc
  have hχ : chiTop ε g lam ⊤ < ⊤ := by
    rw [chiTop_top]
    exact susceptibility_lt_top_of_criticalMass_lt hε hlam hc
  refine ⟨h1, h2, hχ, ?_⟩
  rw [h3]
  exact tendsto_variance_energy hε hlam hχ

end Phi44Eps.Proofs.SpecificHeat
