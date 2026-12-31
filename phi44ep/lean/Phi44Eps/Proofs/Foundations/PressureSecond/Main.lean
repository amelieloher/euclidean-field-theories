module

public import Phi44Eps.Statements.Foundations.P1a.FreeStates
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.Foundations.PressureSecond.Average
import Phi44Eps.Proofs.Foundations.PressureSecond.Calculus
import Phi44Eps.Proofs.Foundations.PressureSecond.Limit
import Phi44Eps.Proofs.Foundations.PressureSecond.Susceptibility
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Limits.Rows

/-!
# The second derivative of the pressure above the critical mass

Paper `paper/phi44eps.tex`, lines 324–328. In a box `Q` the second derivative of `|Q|⁻¹ log Z` is the mean over `x ∈ Q` of `¼ c ∑_{y,u,w} K(y) K(w) cov(φ(0)φ(y), φ(u)φ(u+w))` for the free law in `Q - x`
(`Finite`, `Limit`). For masses above some `a` with `χ(a) < ∞` it is bounded, and it converges to the same sum for the free state (`Average`, `Limit`), which is continuous in the mass. Since the pressures in the
boxes converge, the limit is twice continuously differentiable with this second derivative (`Calculus`). For `g < ∞` the kernel `K` is the unit, and the sum is `∑_u cov(φ²(0), φ²(u))`.

* `pressureSecondDerivative`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs

namespace PressureSecond

variable {ε : ℝ} {g : ℝ≥0∞}

/-- The second derivative of the pressure, as a number. -/
private noncomputable def secondValue (ε : ℝ) (g : ℝ≥0∞) (l : ℝ) : ℝ := slopeCoef g l / 4 * siteSum (slopeKernel ε g) (cutLawTop ε g l ⊤ 0)

/-- An interval of masses around `λ`, above a mass with finite susceptibility, on which the coefficient is bounded. -/
private theorem exists_interval (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hc : criticalMass ε g < lam) :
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

/-- The pressure has the second derivative `secondValue`. -/
private theorem contDiffAt_pressure (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hc : criticalMass ε g < lam) :
    (∀ᶠ l in 𝓝 lam, Tendsto (boxPressure ε g l 0 0) atTop (𝓝 (pressure ε g l 0 0))) ∧
    ContDiffAt ℝ 2 (fun l => pressure ε g l 0 0) lam ∧ specificHeat ε g lam = secondValue ε g lam := by
  obtain ⟨a, c, C, hl, ha, hχ, hI⟩ := exists_interval hε hlam hc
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
    (U := secondValue ε g) (fun n l hl => ((hF' n l (hI l hl).1).1).const_mul _) (fun n l hl => ?_) (fun n l hl => ?_) (fun l hl => hp hl) (fun l hl => ?_)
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

/-- For `g < ∞` the sum over the sites is `∑_u cov(φ²(0), φ²(u))`. -/
private theorem hasSum_covariance (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hc : criticalMass ε g < lam) (hg : g ≠ ⊤) :
    HasSum (fun x : Site => ProbabilityTheory.covariance (fun φ : Field => φ 0 ^ 2) (fun φ => φ x ^ 2) (cutLawTop ε g lam ⊤ 0))
      (siteSum (slopeKernel ε g) (cutLawTop ε g lam ⊤ 0)) := by
  obtain ⟨a, c, C, hl, ha, hχ, hI⟩ := exists_interval hε hlam hc
  have hexp : HasExpMoments (cutLawTop ε g lam ⊤ 0) :=
    (freeStateLimit g (-lam) _ hlam (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top)).2.1
  have hs := (Summable.of_norm_bounded (f := fun t : Site × Site × Site => slopeKernel ε g t.1 * slopeKernel ε g t.2.2 *
    pairCov (cutLawTop ε g lam ⊤ 0) 0 t.1 t.2.1 (t.2.1 + t.2.2)) (summable_majorant hε ha hχ) fun t => by
      rw [Real.norm_eq_abs]
      exact abs_term_le hε ha hlam hl.1.le t).hasSum
  have hinj : Function.Injective fun u : Site => ((0 : Site), u, (0 : Site)) := fun u v h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have hK (x : Site) : slopeKernel ε g x = if x = 0 then 1 else 0 := by simp only [slopeKernel, hg, ite_false]
  refine ((hinj.hasSum_iff fun t ht => ?_).2 hs).congr_fun fun x => ?_
  · rcases t with ⟨y, u, w⟩
    by_cases hy : y = 0
    · have hw : w ≠ 0 := fun hw => ht ⟨u, by rw [hy, hw]⟩
      simp [hK, hw]
    · simp [hK, hy]
  · simp only [Function.comp_apply, hK, ite_true, mul_one, one_mul, add_zero, pow_two]
    exact covariance_mul_mul hexp 0 0 x x

end PressureSecond

open PressureSecond

/-- **The second derivative of the pressure** (line 327): above the critical mass the pressure is twice continuously differentiable, and for `g < ∞` its second derivative is
`¼ ∑ₓ cov(φ²(0), φ²(x))`, an absolutely convergent sum. -/
theorem pressureSecondDerivative : Phi44Eps.PressureSecondDerivative.Stmt := by
  intro ε g lam hε0 hε1 hg hlam hc
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, hε1⟩
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => neg_pos.2 (hlam h)⟩
  obtain ⟨h1, h2, h3⟩ := contDiffAt_pressure hε hgb hc
  refine ⟨?_, h1, h2, fun hgt => ?_⟩
  · have h := (freeStateLimit g (-lam) _ hgb (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top)).1
    simpa only [LatticeLawExists, cutInteraction, cutKernelTop, ite_true] using h
  · have h := hasSum_covariance hε hgb hc hgt.ne
    rw [cutLawTop_top] at h
    have e : 4 * specificHeat ε g lam = siteSum (slopeKernel ε g) (latticeLaw ε g lam 0 0) := by
      rw [h3, secondValue, cutLawTop_top]
      simp only [slopeCoef, hgt.ne, ite_false]
      ring
    rwa [e]

end Phi44Eps.Proofs
