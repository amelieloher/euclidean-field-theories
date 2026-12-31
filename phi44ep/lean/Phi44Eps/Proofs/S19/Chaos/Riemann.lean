module

public import Phi44Eps.Proofs.S19.Chaos.Integrand
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.RiemannSums.Cells
import Phi44Eps.Proofs.Foundations.RiemannSums.Pair
import Phi44Eps.Proofs.Foundations.RiemannSums.Zone
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S19.Kernels.Symbol

/-!
# The sum over two momenta is close to an integral

Paper `paper/phi44eps.tex`, line 8489: "the summand is a continuous function of `p` and `p'` that does not depend on the torus, and for large `n` the sum is close to an integral".
-/

public section

open MeasureTheory Filter Finset

namespace Phi44Eps.Proofs.Chaos

open BlockSymbol

variable {B : UpperBlock} {C₀ c₀ C : ℝ}

private theorem s_eq (hB : BlockFacts C₀ c₀ B) (p : Space) : B.s p = 1 - (cutMultiplier B.ε B.r (lapSymbol p) - cutMultiplier B.ε B.R (lapSymbol p)) / B.d := by
  rw [← mass_mul_one_sub hB, mul_div_cancel_left₀ _ (mass_pos hB).ne']
  ring

private theorem s_congr (hB : BlockFacts C₀ c₀ B) {p q : Space} (h : lapSymbol p = lapSymbol q) : B.s p = B.s q := by rw [s_eq hB, s_eq hB, h]

private theorem continuous_s (hB : BlockFacts C₀ c₀ B) : Continuous B.s := by
  have hr := hB.contractive.pos
  have h {t : ℝ} (ht : 0 < t) : Continuous fun p => cutMultiplier B.ε t (lapSymbol p) :=
    (Cutoff.continuousOn_cutMultiplier hB.contractive.nonneg hB.contractive.le ht).comp_continuous Fourier.continuous_lapSymbol fun p => Fourier.lapSymbol_nonneg p
  rw [funext (s_eq hB)]
  exact continuous_const.sub (((h hr).sub (h (hr.trans hB.contractive.lt))).div_const _)

private theorem continuous_starIntegrand (hB : BlockFacts C₀ c₀ B) : Continuous (starIntegrand B C₀) := by
  have hs := continuous_s hB
  have hσ : Continuous (sigmaStar B C₀) := continuous_const.mul hs
  have h1 : Continuous fun p : Space × Space => sigmaStar B C₀ p.1 := hσ.comp continuous_fst
  have h2 : Continuous fun p : Space × Space => sigmaStar B C₀ p.2 := hσ.comp continuous_snd
  have h3 : Continuous fun p : Space × Space => sigmaStar B C₀ (p.1 + p.2) := hσ.comp (continuous_fst.add continuous_snd)
  have p1 (p : Space × Space) := star_pos hB (C₀ := C₀) p.1
  have p2 (p : Space × Space) := star_pos hB (C₀ := C₀) p.2
  have p3 (p : Space × Space) := star_pos hB (C₀ := C₀) (p.1 + p.2)
  refine ((continuous_const.sub (hs.comp continuous_fst)).mul (continuous_const.sub (hs.comp continuous_snd))).mul ((continuous_const.div (h1.mul h2) fun p => (mul_pos (p1 p) (p2 p)).ne').mul ?_)
  exact (((continuous_const.add h1).add h2).div ((h1.add h2).add h3) fun p => (add_pos (add_pos (p1 p) (p2 p)) (p3 p)).ne').pow 2

private theorem siteToSpace_add (z z' : Site) : siteToSpace z + siteToSpace z' = siteToSpace (z + z') := by
  ext i
  simp [siteToSpace]

private theorem lapSymbol_add_grid {N : ℕ} [NeZero N] (k k' : TorusSite N) : lapSymbol (torusMomentum k + torusMomentum k') = lapSymbol (zoneMomentum (k + k')) := by
  obtain ⟨ℓ, hℓ, -⟩ := RiemannSums.exists_lapSymbol_lift
  rw [lapSymbol_zone, ← hℓ, ← hℓ, RiemannSums.momentumQuotient_add, RiemannSums.momentumQuotient_torusMomentum, RiemannSums.momentumQuotient_torusMomentum, RiemannSums.momentumQuotient_torusMomentum,
    RiemannSums.gridPoint_add]

/-- For large `N` the sum is at most the integral plus `η`. -/
theorem exists_side (hB : BlockFacts C₀ c₀ B) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (N : ℕ) [NeZero N], n₀ ≤ N →
    (N : ℝ)⁻¹ ^ 6 * ∑ k : TorusSite N, ∑ k' : TorusSite N, (1 - B.s (zoneMomentum k)) * (1 - B.s (zoneMomentum k')) *
        modeFactor (sigmaStar B C₀ (zoneMomentum k)) (sigmaStar B C₀ (zoneMomentum k')) (sigmaStar B C₀ (zoneMomentum (k + k'))) ≤
      (2 * Real.pi)⁻¹ ^ 6 * (∫ p in brillouinZone ×ˢ brillouinZone, starIntegrand B C₀ p) + η := by
  have hper (p : Space) (z : Site) : B.s (p + (2 * Real.pi) • siteToSpace z) = B.s p := s_congr hB (Fourier.lapSymbol_add_period p z)
  have h := pairRiemannSum (starIntegrand B C₀) (continuous_starIntegrand hB) (fun p z z' => by
    have e : p.1 + (2 * Real.pi) • siteToSpace z + (p.2 + (2 * Real.pi) • siteToSpace z') = p.1 + p.2 + (2 * Real.pi) • siteToSpace (z + z') := by
      rw [← siteToSpace_add, smul_add]
      abel
    simp only [starIntegrand, sigmaStar, e, hper]) (fun n => n + 1) (tendsto_add_atTop_nat 1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.eventually_lt_const (lt_add_of_pos_right _ hη))
  refine ⟨n₀ + 1, fun N _ hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine le_trans (le_of_eq ?_) (hn₀ n (by omega)).le
  refine congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_)
  simp only [starIntegrand, sigmaStar, s_congr hB (lapSymbol_zone k), s_congr hB (lapSymbol_zone k'), s_congr hB (lapSymbol_add_grid k k')]

end Phi44Eps.Proofs.Chaos
