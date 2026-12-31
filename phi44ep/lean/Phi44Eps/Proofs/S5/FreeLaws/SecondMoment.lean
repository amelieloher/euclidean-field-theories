module

public import Phi44Eps.Statements.S5.FreeStateStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.UniformMoment.Main
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeLaws.Torus
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Monotone

/-!
# The second moments are bounded

Paper `paper/phi44eps.tex`, lines 976–981 (e.ferro.second). On a torus integration by parts gives `λE[φ²] + gE[φ⁴] ≤ 1` (`torusUniformFieldMoment` with the field zero), and `E[φ²]² ≤ E[φ⁴]`. A finite set
embeds into a torus and has a weaker interaction, and the free state is the limit. For `g = ∞` one has `φ² = b`; on `ℤ³` this follows from the limits of the second and the fourth moment.

* `secondMomentBound`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FreeLaws

/-! ### The Ising model -/

private theorem ising_sq {X : Type*} [Fintype X] {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) (h : X → ℝ) :
    ∀ᵐ φ ∂ferroLaw ⊤ b J h, ∀ x, φ x ^ 2 = b := by
  refine ae_all_iff.2 fun x => ?_
  have h1 : ∀ᵐ s ∂singleSpin ⊤ b, s ^ 2 = b := by
    rw [singleSpin_top, ae_add_measure_iff]
    constructor <;> rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))] <;> simp [Real.sq_sqrt hb.le]
  have h2 : ∀ᵐ φ ∂ferroRef ⊤ b X, φ x ^ 2 = b := (Measure.tendsto_eval_ae_ae (μ := fun _ : X => singleSpin ⊤ b) (i := x)).eventually h1
  rw [ferroLaw, ferroMeasure_eq]
  exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_le h2

private theorem spinMoment_ising {X : Type*} [Fintype X] {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) (x : X) (k : ℕ) :
    spinMoment (ferroLaw ⊤ b J 0) univ (fun _ : Fin (2 * k) => x) = b ^ k := by
  have := isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top b J 0
  have h : (fun φ : X → ℝ => ∏ _i : Fin (2 * k), φ x) =ᵐ[ferroLaw ⊤ b J 0] fun _ => b ^ k := by
    filter_upwards [ising_sq hb J 0] with φ hφ
    rw [prod_const, card_univ, Fintype.card_fin, pow_mul, hφ x]
  rw [spinMoment, integral_congr_ae h]
  simp

private theorem ising_sq_freeState {b : ℝ} (hb : 0 < b) {J : Site → ℝ} (hJ : IsInteractionKernel J) : ∀ᵐ φ ∂freeState ⊤ b J 0, ∀ x, φ x ^ 2 = b := by
  have hgb : IsFerroParam ⊤ b := ⟨ENNReal.zero_lt_top, fun _ => hb⟩
  have hE := (freeStateLimit ⊤ b J hgb hJ).2.1
  have := hE.1
  refine ae_all_iff.2 fun x => ?_
  have hm (k : ℕ) : ∫ φ, φ x ^ (2 * k) ∂freeState ⊤ b J 0 = b ^ k := by
    have h1 := FreeInequalities.tendsto_spinMoment hgb hJ univ fun _ : Fin (2 * k) => x
    have h2 : ∀ᶠ Λ : Finset Site in atTop, spinMoment (boxLaw ⊤ b J Λ 0) univ (fun _ : Fin (2 * k) => x) = b ^ k := by
      filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
      have hx : x ∈ Λ := hΛ (mem_singleton_self x)
      exact (spinMoment_boxLaw_coe ⊤ b J univ fun _ : Fin (2 * k) => (⟨x, hx⟩ : Λ)).trans (spinMoment_ising hb _ _ k)
    have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
    simpa only [spinMoment, prod_const, card_univ, Fintype.card_fin] using h3
  have hi (k : ℕ) : Integrable (fun φ : Field => φ x ^ k) (freeState ⊤ b J 0) := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using FreeInequalities.integrable_prod hE univ fun _ : Fin k => x
  have e (φ : Field) : (φ x ^ 2 - b) ^ 2 = φ x ^ (2 * 2) - 2 * b * φ x ^ (2 * 1) + b ^ 2 := by ring
  have i2 := (hi (2 * 1)).const_mul (2 * b)
  have i1 : Integrable (fun φ : Field => φ x ^ (2 * 2) - 2 * b * φ x ^ (2 * 1)) (freeState ⊤ b J 0) := (hi (2 * 2)).sub i2
  have i0 : Integrable (fun φ : Field => (φ x ^ 2 - b) ^ 2) (freeState ⊤ b J 0) := by
    simp only [e]
    exact i1.add (integrable_const _)
  have h0 : ∫ φ, (φ x ^ 2 - b) ^ 2 ∂freeState ⊤ b J 0 = 0 := by
    simp only [e]
    rw [integral_add i1 (integrable_const _), integral_sub (hi (2 * 2)) i2, integral_const_mul, hm, hm]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun φ => sq_nonneg _) i0).1 h0] with φ hφ
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hφ)

/-! ### Finite coupling -/

/-- `λm + Gm² ≤ 1` implies `m ≤ λ₋/G + 1/√G`. -/
private theorem le_of_quadratic {G lam m : ℝ} (hG : 0 < G) (h : lam * m + G * m ^ 2 ≤ 1) : m ≤ max (-lam) 0 / G + 1 / √G := by
  set L := max (-lam) 0
  have hL : -lam ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := le_max_right _ _
  have hs : 0 < 1 / √G := by positivity
  have hs2 : G * (1 / √G) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt hG.le]
    field_simp
  have ht : 0 ≤ L / G := by positivity
  have hLG : G * (L / G) = L := by field_simp
  by_contra! hlt
  set s := 1 / √G
  set t := L / G
  have hm : 0 < m := (add_pos_of_nonneg_of_pos ht hs).trans hlt
  have h1 : s < m - t := by linarith
  have h2 : s * s < m * (m - t) := mul_lt_mul'' (by linarith) h1 hs.le hs.le
  have h3 := mul_lt_mul_of_pos_left h2 hG
  have h4 := mul_le_mul_of_nonneg_right hL hm.le
  have h5 : G * (m * (m - t)) = G * m ^ 2 - L * m := by linear_combination (-m) * hLG
  have h6 : G * (s * s) = 1 := by linear_combination hs2
  linarith

private theorem sq_integral_sq_le {X : Type*} {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (x : X) : (∫ φ, φ x ^ 2 ∂μ) ^ 2 ≤ ∫ φ, φ x ^ 4 ∂μ := by
  have := hμ.1
  have hi (k : ℕ) : Integrable (fun φ : X → ℝ => φ x ^ k) μ := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using FreeInequalities.integrable_prod hμ univ fun _ : Fin k => x
  set a := ∫ φ, φ x ^ 2 ∂μ with ha
  have h0 : 0 ≤ ∫ φ, (φ x ^ 4 - 2 * a * φ x ^ 2 + a ^ 2) ∂μ := integral_nonneg fun φ => by
    have := sq_nonneg (φ x ^ 2 - a)
    simp only [Pi.zero_apply]
    linarith
  have h2 := (hi 2).const_mul (2 * a)
  have h1 : Integrable (fun φ : X → ℝ => φ x ^ 4 - 2 * a * φ x ^ 2) μ := (hi 4).sub h2
  rw [integral_add h1 (integrable_const _), integral_sub (hi 4) h2, integral_const_mul, ← ha] at h0
  simp only [integral_const, probReal_univ, one_smul] at h0
  linarith

private theorem pairMoment_self {X : Type*} (μ : Measure (X → ℝ)) (x : X) : pairMoment μ x x = ∫ φ, φ x ^ 2 ∂μ := by
  simp only [pairMoment, pow_two]

end FreeLaws

open FreeLaws

/-- **The second moments are bounded** (e.ferro.second, lines 976–981). -/
theorem secondMomentBound : Phi44Eps.SecondMomentBound.Stmt := by
  intro ε hε g lam R hgb hR
  obtain ⟨hJ, -, -⟩ := (interactionIncreases ε hε lam).1 R hR
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · subst hg
    exact ⟨fun N _ h => ising_sq (hgb.2 rfl) _ h, ising_sq_freeState (hgb.2 rfl) hJ⟩
  intro M
  have hG : 0 < g.toReal := ENNReal.toReal_pos hgb.1.ne' hg.ne
  have htorus (N : ℕ) [NeZero N] (x : TorusSite N) : HasExpMoments (torusCutLawTop N ε g lam R 0) ∧
      lam * pairMoment (torusCutLawTop N ε g lam R 0) x x + g.toReal * ∫ φ, φ x ^ 4 ∂torusCutLawTop N ε g lam R 0 ≤ 1 ∧
      pairMoment (torusCutLawTop N ε g lam R 0) x x ≤ M := by
    have hK := ((interactionIncreases ε hε lam).2.2 N).1 R hR
    have hE : HasExpMoments (torusCutLawTop N ε g lam R 0) := ((correlationInequalitiesGriffiths (TorusSite N) g).1 (-lam) _ hgb hK).1
    have hD : torusCutKernelTop N ε R = 0 ∨ ∃ r : ℝ, 0 < r ∧ torusCutKernelTop N ε R = torusCutKernel N ε r := by
      by_cases h : R = ⊤
      · exact .inl (by simp [torusCutKernelTop, h])
      · exact .inr ⟨R.toReal, ENNReal.toReal_pos hR.ne' h, by simp [torusCutKernelTop, h]⟩
    have h1 : lam * ∫ φ, φ x ^ 2 ∂torusCutLawTop N ε g lam R 0 + g.toReal * ∫ φ, φ x ^ 4 ∂torusCutLawTop N ε g lam R 0 ≤
        1 + 0 * ∫ φ, φ x ∂torusCutLawTop N ε g lam R 0 := (torusUniformFieldMoment ε hε g lam 0 hgb.1 hg le_rfl N _ hD x).2
    rw [zero_mul, add_zero] at h1
    rw [pairMoment_self]
    exact ⟨hE, h1, le_of_quadratic hG ((add_le_add_right (mul_le_mul_of_nonneg_left (sq_integral_sq_le hE x) hG.le) _).trans h1)⟩
  have hbox (Λ : Finset Site) (x : Site) : pairMoment (cutBoxLaw ε g lam R Λ) x x ≤ M := by
    obtain ⟨N, hN0, hN⟩ := exists_embedsInTorus Λ
    have instNeZeroTorusSide : NeZero N := ⟨hN0⟩
    have h := (freeLawBelowTorus ε hε g lam R hgb hR Λ N hN).1 2 fun _ => x
    rw [spinMoment_pair, spinMoment_pair] at h
    exact h.trans (htorus N (torusProj N x)).2.2
  exact ⟨htorus, hbox, fun x => le_of_tendsto' (FreeInequalities.tendsto_pairMoment hgb hJ x x) fun Λ => hbox Λ x⟩

end Phi44Eps.Proofs
