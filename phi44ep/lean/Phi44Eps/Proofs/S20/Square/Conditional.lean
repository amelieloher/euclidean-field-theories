module

public import Phi44Eps.Proofs.S20.Square.Inputs
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Square.FibreEstimate
import Phi44Eps.Proofs.S20.Square.TwoTime
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# The conditional mean of the product of two squares

Paper `paper/phi44eps.tex`, line 9010. For two levels and two sites there is one measurable function `m` of `h_0` that is the conditional mean of `σ_t u_t(x)² σ_s u_s(y)²`; it differs from the value for the free chain by the
error of line 9010, for every value of `h_0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock} {E : ℝ}

/-- `σ_t u_t(x)²` as a function of `h_t = k`. -/
@[expose] noncomputable def sq (B : LowerBlock) (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : ℝ := B.σ t * B.u t k x ^ 2

/-- The conditional mean of the product of two squares for the free chain, at the distance `z`. -/
@[expose] noncomputable def freeMean (B : LowerBlock) (t s : ℝ) (z : TorusSite B.N) : ℝ :=
  B.σ t * B.σ s * (B.op (B.symCovU t t) 0 * B.op (B.symCovU s s) 0 + 2 * B.op (B.symCovU t s) z ^ 2)

theorem continuous_sq (h : Bounds B E) (x : TorusSite B.N) : Continuous fun p : ℝ × B.Fld => sq B p.1 p.2 x :=
  ((LowerIdentity.continuous_sigma h.ε_pos h.r_pos).comp continuous_fst).mul ((LowerIdentity.continuous_u h.ε_pos h.ε_le h.r_pos x).pow 2)

theorem measurable_sq (h : Bounds B E) (t : ℝ) (x : TorusSite B.N) : Measurable fun k : B.Fld => sq B t k x :=
  (continuous_sq h x).measurable.comp measurable_prodMk_left

theorem sq_nonneg' (h : Bounds B E) {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) (k : B.Fld) (x : TorusSite B.N) : 0 ≤ sq B t k x := mul_nonneg (h.coef t ht).1 (sq_nonneg _)

private theorem integrable_sq_mul (h : Bounds B E) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) (t s : ℝ) (x y : TorusSite B.N) :
    Integrable (fun ω => sq B t (B.path H ω t) x * sq B s (B.path H ω s) y) P := by
  have h1 (r : ℝ) (z : TorusSite B.N) : MemLp (fun ω => sq B r (B.path H ω r) z) 2 P := by
    have hm := measurable_sq h r z
    have hH : Measurable (H (B.len r)) := hch.measurable_obs _ (mem_chainLengths_top.2 (B.len_pos h.r_pos r))
    refine (memLp_two_iff_integrable_sq (hm.comp hH).aestronglyMeasurable).2 ?_
    obtain ⟨K, hK, hu⟩ := LowerIdentity.exists_u_bound h.ε_pos h.ε_le h.r_pos r r z
    refine LowerIdentity.integrable_obs h.ε_pos h.ε_le h.param h.r_pos hch r (f := fun k => sq B r k z ^ 2) (hm.pow_const 2) (C := B.σ r ^ 2 * K ^ 4) (m := 4) fun k => ?_
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hu r ⟨le_rfl, le_rfl⟩ k) 4
    have h3 := pow_le_pow_left₀ (norm_nonneg k) (show ‖k‖ ≤ 1 + ‖k‖ by linarith) 4
    rw [abs_of_nonneg (sq_nonneg _), sq, mul_pow, ← pow_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← abs_pow, abs_of_nonneg (by positivity), mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  exact (h1 t x).integrable_mul (h1 s y)

private theorem exists_mean (h : Bounds B E) {t s : ℝ} (ht : t ∈ Set.Icc 0 B.last) (hs : s ∈ Set.Icc 0 B.last) (x y : TorusSite B.N) :
    ∃ m : B.Fld → ℝ, Measurable m ∧
      (∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld),
        B.IsChainFrom 0 k φ H P → ∫ ω, sq B t (B.path H ω t) x * sq B s (B.path H ω s) y ∂P = m k) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
        P[fun ω => sq B t (B.path H ω t) x * sq B s (B.path H ω s) y | obsSigma H (coarseLengths (B.len 0) ⊤)] =ᵐ[P] fun ω => m (B.path H ω 0) := by
  wlog hts : t ≤ s generalizing t s x y
  · obtain ⟨m, h1, h2, h3⟩ := this hs ht y x (le_of_not_ge hts)
    simp only [mul_comm (sq B s _ y)] at h2 h3
    exact ⟨m, h1, h2, h3⟩
  obtain ⟨m, h1, h2, h3⟩ := two_time_mean h.ε_pos h.ε_le h.param h.r_pos ht.1 hts (measurable_sq h t x) (measurable_sq h s y)
    (fun k => sq_nonneg' h ht k x) (fun k => sq_nonneg' h hs k y) fun k Ω _ P φ H hch =>
      (fibre_estimate h.ε_pos h.ε_le h.param h.r_pos hch ht hs x y h.one_le (zero_le_one.trans h.one_le) h.coef (h.free k Ω P φ H hch)).1
  exact ⟨m, h1, h2, fun Ω _ P φ H hch => h3 Ω P φ H hch (integrable_sq_mul h hch t s x y)⟩

/-- **The conditional mean at two levels** (line 9010). -/
theorem cond_level (h : Bounds B E) {t s : ℝ} (ht : t ∈ Set.Icc 0 B.last) (hs : s ∈ Set.Icc 0 B.last) (x y : TorusSite B.N) :
    ∃ m : B.Fld → ℝ, Measurable m ∧
      (∀ k, |m k - freeMean B t s (x - y)| ≤ 5950 * E ^ 6 * B.ε ^ 2 * (B.ε + Real.exp (-(B.α * t)) + Real.exp (-(B.α * s))) * B.ρ 0 k x ^ 18 * B.ρ 0 k y ^ 18) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P → ∀ g : B.Fld → ℝ, Measurable g →
        Integrable (fun ω => g (B.path H ω 0) * (sq B t (B.path H ω t) x * sq B s (B.path H ω s) y)) P →
        Integrable (fun ω => g (B.path H ω 0) * m (B.path H ω 0)) P ∧
          ∫ ω, g (B.path H ω 0) * (sq B t (B.path H ω t) x * sq B s (B.path H ω s) y) ∂P = ∫ ω, g (B.path H ω 0) * m (B.path H ω 0) ∂P := by
  obtain ⟨m, h1, h2, h3⟩ := exists_mean h ht hs x y
  refine ⟨m, h1, fun k => ?_, fun Ω mΩ P φ H hch g hg hi => ?_⟩
  · obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam (.ofReal (B.len 0)) k h.ε_pos.le h.ε_le h.param
      ⟨ENNReal.ofReal_pos.2 (B.len_pos h.r_pos 0), fun h => absurd h ENNReal.ofReal_ne_top⟩
    have h4 := (fibre_estimate h.ε_pos h.ε_le h.param h.r_pos hch ht hs x y h.one_le (zero_le_one.trans h.one_le) h.coef (h.free k Ω P φ H hch)).2
    have h5 := h2 k Ω P φ H hch
    simp only [sq] at h5
    rw [h5] at h4
    refine h4.trans_eq ?_
    ring
  · have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
    have hle : obsSigma H (coarseLengths (B.len 0) ⊤) ≤ mΩ := by
      refine Measurable.comap_le (measurable_pi_iff.2 fun r => hch.measurable_obs _ (mem_chainLengths_top.2 ?_))
      exact (B.len_pos h.r_pos 0).trans_le r.2.1
    have hg' : StronglyMeasurable[obsSigma H (coarseLengths (B.len 0) ⊤)] fun ω => g (B.path H ω 0) := by
      have h0 : B.len 0 ∈ coarseLengths (B.len 0) ⊤ := ⟨le_rfl, le_top⟩
      exact ((hg.comp (measurable_pi_apply (⟨B.len 0, h0⟩ : coarseLengths (B.len 0) ⊤))).comp (comap_measurable (obsPath H (coarseLengths (B.len 0) ⊤)))).stronglyMeasurable
    have h4 := condExp_mul_of_stronglyMeasurable_left hg' hi (integrable_sq_mul h hch t s x y)
    have h5 : P[fun ω => g (B.path H ω 0) * (sq B t (B.path H ω t) x * sq B s (B.path H ω s) y) | obsSigma H (coarseLengths (B.len 0) ⊤)] =ᵐ[P]
        fun ω => g (B.path H ω 0) * m (B.path H ω 0) := by
      filter_upwards [h4, h3 Ω P φ H hch] with ω h6 h7
      exact h6.trans (by rw [Pi.mul_apply, h7])
    exact ⟨integrable_condExp.congr h5, by rw [← integral_congr_ae h5, integral_condExp hle]⟩

end Phi44Eps.Proofs.LowerSquare
