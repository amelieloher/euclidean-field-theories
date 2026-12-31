module

public import Phi44Eps.Proofs.S19.Gauss.Quartic
import Phi44Eps.Proofs.Foundations.MatrixResolvent.Diagonal
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.Variation
import Phi44Eps.Proofs.S19.Gauss.Matrices
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The integral over the time in `Ψ`

Paper `paper/phi44eps.tex`, e.upper.Psi (line 8359). The conditional mean `E[Y(t) | k̃(0) = q]` is continuous in `(t,q)` and at most `K(1+|q|)²`, and the entries of `e^{-t𝒮}` decay like `e^{-ρt/2}`. So the integral over `t` in
the definition of `Ψ` converges for every `q`.
-/

public section

open Finset MeasureTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.GaussReduction

/-! ### A quadratic polynomial minus its mean, with a parameter -/

section Abstract

variable {X : Type*} [Fintype X]

private theorem norm_affine_le {E : Matrix X X ℝ} {L : ℝ} (hL : 0 ≤ L) (hE : ∀ x y, |E x y| ≤ L) (a q : X → ℝ) : ‖a + E *ᵥ q‖ ≤ (‖a‖ + Fintype.card X * L) * (1 + ‖q‖) := by
  have h1 : ‖E *ᵥ q‖ ≤ Fintype.card X * L * ‖q‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    have h2 : ∑ y, ‖E x y * q y‖ ≤ ∑ _y : X, L * ‖q‖ := sum_le_sum fun y _ => by
      rw [norm_mul]
      exact mul_le_mul (hE x y) (norm_le_pi_norm q y) (norm_nonneg _) hL
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at h2
    exact (norm_sum_le _ _).trans h2
  have h3 : 0 ≤ ‖a‖ * ‖q‖ := by positivity
  have h4 : 0 ≤ (Fintype.card X : ℝ) * L := by positivity
  calc ‖a + E *ᵥ q‖ ≤ ‖a‖ + Fintype.card X * L * ‖q‖ := (norm_add_le _ _).trans (add_le_add_right h1 _)
    _ ≤ _ := by linarith [(by ring : (‖a‖ + Fintype.card X * L) * (1 + ‖q‖) = ‖a‖ + Fintype.card X * L * ‖q‖ + ‖a‖ * ‖q‖ + Fintype.card X * L)]

/-- A function of a parameter and of a random variable minus its mean. -/
private theorem centred_bound {V : Type*} [TopologicalSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] {γ : Measure V} {G : V → ℝ} (hγ : Integrable G γ) (hG : ∀ q, 1 ≤ G q) {g : ℝ → V → ℝ}
    (hc : Continuous fun p : ℝ × V => g p.1 p.2) {K : ℝ} (hK : 0 ≤ K) (hg : ∀ t q, |g t q| ≤ K * G q) :
    (Continuous fun p : ℝ × V => g p.1 p.2 - ∫ q, g p.1 q ∂γ) ∧ ∃ K' : ℝ, 0 ≤ K' ∧ ∀ t q, |g t q - ∫ q, g t q ∂γ| ≤ K' * G q := by
  have hφ : Continuous fun t => ∫ q, g t q ∂γ :=
    continuous_of_dominated (fun t => (hc.comp (Continuous.prodMk_right t)).aestronglyMeasurable) (fun t => ae_of_all _ (hg t)) (hγ.const_mul K) (ae_of_all _ fun q => hc.comp (Continuous.prodMk_left q))
  have hI : 0 ≤ ∫ q, G q ∂γ := integral_nonneg fun q => zero_le_one.trans (hG q)
  refine ⟨hc.sub (hφ.comp continuous_fst), K * (1 + ∫ q, G q ∂γ), mul_nonneg hK (add_nonneg zero_le_one hI), fun t q => ?_⟩
  have h1 : |∫ q, g t q ∂γ| ≤ K * ∫ q, G q ∂γ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun q => g t q) (hγ.const_mul K) (ae_of_all _ (hg t))
  calc _ ≤ K * G q + K * ∫ q, G q ∂γ := (abs_sub _ _).trans (add_le_add (hg t q) h1)
    _ ≤ K * G q + (K * ∫ q, G q ∂γ) * G q := add_le_add_right (le_mul_of_one_le_right (mul_nonneg hK hI) (hG q)) _
    _ = _ := by ring

private theorem abs_quad_affine_le {E : Matrix X X ℝ} {L : ℝ} (hL : 0 ≤ L) (hE : ∀ x y, |E x y| ≤ L) (c : X → X → ℝ) (a q : X → ℝ) :
    |quad c (a + E *ᵥ q)| ≤ (∑ z, ∑ z', |c z z'|) * (‖a‖ + Fintype.card X * L) ^ 2 * (1 + ‖q‖) ^ 2 := by
  refine (abs_quad_le _ _).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_affine_le hL hE a q) 2) (by positivity)

private theorem integrable_sq_gaussian (γ : Measure (X → ℝ)) [ProbabilityTheory.IsGaussian γ] : Integrable (fun q : X → ℝ => (1 + ‖q‖) ^ 2) γ := by
  have h1 : MemLp (fun q : X → ℝ => q) 2 γ := ProbabilityTheory.IsGaussian.memLp_id γ 2 (by simp)
  have h2 : MemLp (fun _ : X → ℝ => (1 : ℝ)) 2 γ := memLp_const 1
  have h3 : MemLp (fun q : X → ℝ => 1 + ‖q‖) 2 γ := h2.add h1.norm
  exact h3.integrable_sq

end Abstract

/-! ### The block -/

variable {B : UpperBlock} {C c : ℝ}

/-- The entries of `e^{-t𝒮}`. -/
theorem exists_exp_entry_le (H : BlockBds C c B) : ∃ L : ℝ, 0 ≤ L ∧ ∀ t, 0 ≤ t → ∀ x y, |NormedSpace.exp (-t • B.S) x y| ≤ L * Real.exp (-(B.ρ / 2) * t) := by
  obtain ⟨V, s, hV, hs⟩ := MatrixResolvent.exists_isDiagonalisation (S_sub_posSemidef H.contractive H.mass_le) (one_sub_S_posSemidef H.contractive)
  refine ⟨∑ x, ∑ y, ∑ j, |V x j| * |V y j|, by positivity, fun t ht x y => ?_⟩
  rw [hV.exp_apply]
  calc |∑ j, V x j * Real.exp (-s j * t) * V y j| ≤ ∑ j, |V x j| * |V y j| * Real.exp (-(B.ρ / 2) * t) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul, Real.abs_exp, mul_right_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (hs j).1) ht)) (by positivity)
    _ ≤ _ := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 := single_le_sum (f := fun x => ∑ y, ∑ j, |V x j| * |V y j|) (fun x _ => by positivity) (mem_univ x)
        have h2 := single_le_sum (f := fun y => ∑ j, |V x j| * |V y j|) (fun y _ => by positivity) (mem_univ y)
        exact h2.trans h1

theorem continuous_exp_entry (B : UpperBlock) (x y : TorusSite B.N) : Continuous fun t : ℝ => NormedSpace.exp (-t • B.S) x y := by
  have h := (OrnsteinUhlenbeck.continuous_exp_entry B.S 0 x y).comp continuous_neg
  refine h.congr fun t => ?_
  rw [Function.comp_apply, zero_sub, neg_neg]

theorem integrableOn_exp_entry (H : BlockBds C c B) (x y : TorusSite B.N) : IntegrableOn (fun t : ℝ => NormedSpace.exp (-t • B.S) x y) (Set.Ioi 0) := by
  obtain ⟨L, -, h⟩ := exists_exp_entry_le H
  exact ((exp_neg_integrableOn_Ioi 0 (half_pos H.rho_pos)).const_mul L).mono' (continuous_exp_entry B x y).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t (le_of_lt ht) x y)

/-- `e^{-t𝒮}` for `t ≥ 0`, and `1` for `t < 0`. -/
private noncomputable def expPos (B : UpperBlock) (t : ℝ) : B.Mat := NormedSpace.exp (-(max t 0) • B.S)

private theorem continuous_expPos (B : UpperBlock) : Continuous fun p : ℝ × B.Fld => expPos B p.1 *ᵥ p.2 := by
  refine Continuous.matrix_mulVec (continuous_pi fun x => continuous_pi fun y => ?_) continuous_snd
  exact (continuous_exp_entry B x y).comp (continuous_fst.max continuous_const)

theorem isGaussian_gauss (B : UpperBlock) : ProbabilityTheory.IsGaussian B.gauss := ObsEnergy.isGaussian_centredGaussian _

/-- The conditional mean as a continuous function of the time and of `k̃(0)`. -/
theorem exists_Ymean (H : BlockBds C c B) (h v : B.Fld) : ∃ Φ : ℝ → B.Fld → B.Fld, (Continuous fun p : ℝ × B.Fld => Φ p.1 p.2) ∧ (∀ t, 0 ≤ t → ∀ q, Φ t q = B.Ymean h v t q) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t q x, |Φ t q x| ≤ K * (1 + ‖q‖) ^ 2 := by
  have hG := isGaussian_gauss B
  obtain ⟨L, hL, hexp⟩ := exists_exp_entry_le H
  have hb (t : ℝ) (x y : TorusSite B.N) : |expPos B t x y| ≤ L := by
    have h2 : Real.exp (-(B.ρ / 2) * max t 0) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (half_pos H.rho_pos).le) (le_max_right _ _))
    exact (hexp _ (le_max_right t 0) x y).trans (mul_le_of_le_one_right hL h2)
  have hi := integrable_sq_gaussian B.gauss
  have h1 (q : B.Fld) : (1 : ℝ) ≤ (1 + ‖q‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg q))
  have hq (x : TorusSite B.N) : Continuous fun p : ℝ × B.Fld => quad (qcoef B v x) (B.hbar h + expPos B p.1 *ᵥ p.2) := (continuous_quad _).comp (continuous_const.add (continuous_expPos B))
  have hall (x : TorusSite B.N) := centred_bound hi h1 (g := fun t q => quad (qcoef B v x) (B.hbar h + expPos B t *ᵥ q)) (hq x) (by positivity) fun t q => abs_quad_affine_le hL (hb t) (qcoef B v x) (B.hbar h) q
  choose hc K hK hbd using hall
  refine ⟨fun t q x => quad (qcoef B v x) (B.hbar h + expPos B t *ᵥ q) - ∫ q', quad (qcoef B v x) (B.hbar h + expPos B t *ᵥ q') ∂B.gauss, continuous_pi hc, fun t ht q => ?_, ∑ x, K x, sum_nonneg fun x _ => hK x,
    fun t q x => (hbd x t q).trans (mul_le_mul_of_nonneg_right (single_le_sum (fun x _ => hK x) (mem_univ x)) (by positivity))⟩
  funext x
  have e : expPos B t = NormedSpace.exp (-t • B.S) := by rw [expPos, max_eq_left ht]
  simp only [UpperBlock.Ymean, Q₂_mulVec, e]

/-- The integral in `Ψ` converges. -/
theorem integrableOn_Ymean (H : BlockBds C c B) (h v q : B.Fld) : IntegrableOn (fun t : ℝ => NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t q) (Set.Ioi 0) := by
  obtain ⟨Φ, hΦ, he, K, hK, hb⟩ := exists_Ymean H h v
  refine Integrable.of_eval fun x => ?_
  refine integrable_finsetSum _ fun y _ => ?_
  have h1 : IntegrableOn (fun t : ℝ => Φ t q y * NormedSpace.exp (-t • B.S) x y) (Set.Ioi 0) :=
    (integrableOn_exp_entry H x y).bdd_mul (((continuous_apply y).comp hΦ).comp (Continuous.prodMk_left q)).aestronglyMeasurable (ae_of_all _ fun t => hb t q y)
  refine h1.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  change Φ t q y * _ = _
  rw [he t (le_of_lt ht), mul_comm]

end Phi44Eps.Proofs.GaussReduction
