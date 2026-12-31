module

public import Phi44.Proofs.S7.Capacity.GridKernel
public import Phi44.Proofs.S7.Capacity.KernelDecay
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S7.RefAlias
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S7.Capacity.ClearedBound
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Mathlib.Tactic.Ring

/-!
# Localized differences of the extension matrix

Paper lines 1058–1076. The bounds for the matrix, its offset differences,
and differences of those differences follow from the corresponding
inverse Fourier kernel.
-/

open Matrix Complex Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem capacity_symbol_sub {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N]
    (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (g h : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    capacityExtensionSymbol b s τ ν t F (fun p => g p - h p) q =
      capacityExtensionSymbol b s τ ν t F g q - capacityExtensionSymbol b s τ ν t F h q := by
  simp only [capacityExtensionSymbol, capacityAliasQuotient, sub_mul, sum_sub_distrib, sub_div]

private theorem capacity_sample_sub {N : ℕ} [NeZero N] (g h : (Fin 4 → ℂ) → ℂ) (x y : TorusSite N) :
    capacitySymbolKernel (fun p => g p - h p) x y =
      capacitySymbolKernel g x y - capacitySymbolKernel h x y := by
  simp only [capacitySymbolKernel, sub_mul, sum_sub_distrib, mul_sub]

private theorem capacity_fineWave_add (u v : Site) (p : Fin 4 → ℂ) :
    capacityFineWave (u + v) p = capacityFineWave u p * capacityFineWave v p := by
  simp only [capacityFineWave, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, exp_add]

private theorem capacity_fineDifference_sub (u v : Site) (p : Fin 4 → ℂ) :
    capacityFineDifference u v p = capacityFineWave (u + v) p - capacityFineWave u p := by
  rw [capacityFineDifference, capacity_fineWave_add, mul_sub, mul_one]

private theorem capacity_fineSecondDifference_sub (u v w : Site) (p : Fin 4 → ℂ) :
    capacityFineSecondDifference u v w p =
      capacityFineDifference (u + w) v p - capacityFineDifference u v p := by
  rw [capacityFineSecondDifference, capacityFineDifference, capacityFineDifference, capacity_fineWave_add]
  ring

/-- Uniform exponentially localized kernel bounds for the matrix and its
first and second offset differences. The prefactor includes the block side
in the symbol on paper line 1058. -/
public theorem capacity_extension_matrix_decay_of (hR : GaussianReference.Stmt)
    (hT : GaussianReference.planeWave.Stmt) (hTT : BlockAverage.adjointPlaneWave.Stmt) :
    ∃ a σ B : ℝ, 0 < a ∧ 0 < σ ∧ 0 < B ∧
      ∀ r > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N → 8 * (1 / 256 : ℝ) ≤ r * b →
      ∀ (m : ℕ), ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t > (0 : ℝ), (b : ℝ) ^ 2 * t ≤ 1 →
      ∀ (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ), IsConvolution S →
      IsUnit (S + (blockAvg b N)ᵀ * blockAvg b N).det →
      ∀ ε ≥ (0 : ℝ), (b : ℝ) ^ 2 * (K * ε) ≤ σ →
      (∀ z, |S 0 z - (refCov b m (b * N) ν t)⁻¹ 0 z| ≤ ε * env r 1 ![(0 : TorusSite (b * N)), z]) →
      ∀ (x y : TorusSite N) (u : Site), capacityOffsetSize u ≤ 8 * b →
      let J := fun v => (b : ℝ) * capacityExtensionMatrix S (capacityOffsetSite b x v) y
      |J u| ≤ B * Real.exp (-a * torusDist x y) ∧
      ∀ v, capacityOffsetSize v ≤ b →
        |J (u + v) - J u| ≤ B * (capacityOffsetSize v / b) * Real.exp (-a * torusDist x y) ∧
        ∀ w, capacityOffsetSize w ≤ b →
          |J (u + w + v) - J (u + w) - (J (u + v) - J u)| ≤
            B * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b) *
              Real.exp (-a * torusDist x y) := by
  obtain ⟨a, σ₁, B, ha, hσ₁, hB, hdec⟩ := capacity_extension_kernel_decay
  obtain ⟨σ₂, c, _, hσ₂, hc, _, hstrip⟩ := capacity_extension_denominator_strip
  obtain ⟨_, _, _, _, hRg⟩ := hR
  let σ := min σ₁ σ₂
  refine ⟨a, σ, B, ha, lt_min hσ₁ hσ₂, hB, ?_⟩
  intro r hr
  obtain ⟨K₁, hK₁, h₁⟩ := hdec r hr
  obtain ⟨K₂, hK₂, h₂⟩ := hstrip r hr
  let K := max K₁ K₂
  refine ⟨K, hK₁.trans_le (le_max_left _ _), ?_⟩
  intro b N _ _ hb₃ hb hN hbr m ν hν t ht hm S hS hInv ε hε hsmall hF x y u hu J
  let F := S - (refCov b m (b * N) ν t)⁻¹
  let H := capacityExtensionSymbol b (b ^ m) (tau b m) ν t F
  have hsmall' {K' σ' : ℝ} (hK' : K' ≤ K) (hσ' : σ ≤ σ') : (b : ℝ) ^ 2 * (K' * ε) ≤ σ' :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK' hε) (sq_nonneg _)).trans (hsmall.trans hσ')
  have ht' : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht, (le_mul_of_one_le_left ht.le (one_le_pow₀ (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)))).trans hm⟩
  have hτ := tau_mem_Icc hb₃ m
  have hRef := ((hRg b hb₃ hb).1 (b * N) (hN.mul_left _) m ν hν t ht').1
  have hAlias := gaussianReferenceAlias_of torusFourier torusPoissonSummation contourShiftPeriodic hT
  have hgrid := capacity_extension_grid_kernel_of hAlias hT hTT hb₃ hb hN m hν ht hRef S hS hInv
  have hsym (v : Site) : (J v : ℂ) = capacitySymbolKernel (H (capacityFineWave v)) x y := by
    rw [show (J v : ℂ) = (b : ℂ) * (capacityExtensionMatrix S (capacityOffsetSite b x v) y : ℂ) by
      simp only [J, ofReal_mul, ofReal_natCast]]
    apply hgrid _ x y v
    intro x' hx'
    have hdata := h₂ b (b ^ m) (b * N) hb hb.pow hbr (tau b m) hτ ν hν t ht hm F ε hε
      (hsmall' (le_max_right _ _) (min_le_right _ _)) hF x' hx' (fun j => (x' j : ℂ))
      (fun j => by simpa only [sub_self, norm_zero] using hσ₂.le)
    exact ⟨fun k hk => norm_pos_iff.mp (hc.trans_le ((le_mul_of_one_le_right hc.le
      (cap_centered_alias_noncentral_ge (ne_of_mem_erase hk))).trans (hdata.2.1 k hk))),
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 512).trans_le (hdata.2.2.trans (re_le_norm _)))⟩
  have hker := h₁ b (b ^ m) (b * N) hb hb.pow hbr (tau b m) hτ ν hν t ht hm F ε hε
    (hsmall' (le_max_left _ _) (min_le_left _ _)) hF N x y u hu
  have hdif (u v : Site) :
      capacitySymbolKernel (H (capacityFineDifference u v)) x y = (J (u + v) : ℂ) - (J u : ℂ) := by
    rw [hsym, hsym, show capacityFineDifference u v =
      (fun p => capacityFineWave (u + v) p - capacityFineWave u p) from funext (capacity_fineDifference_sub u v)]
    rw [show H (fun p => capacityFineWave (u + v) p - capacityFineWave u p) =
      (fun p => H (capacityFineWave (u + v)) p - H (capacityFineWave u) p) from
        funext (capacity_symbol_sub (b := b) (s := b ^ m) (tau b m) ν t F _ _)]
    exact capacity_sample_sub _ _ x y
  have hsec (u v w : Site) :
      capacitySymbolKernel (H (capacityFineSecondDifference u v w)) x y =
        ((J (u + w + v) : ℂ) - (J (u + w) : ℂ)) - ((J (u + v) : ℂ) - (J u : ℂ)) := by
    rw [show capacityFineSecondDifference u v w =
      (fun p => capacityFineDifference (u + w) v p - capacityFineDifference u v p) from
        funext (capacity_fineSecondDifference_sub u v w)]
    rw [show H (fun p => capacityFineDifference (u + w) v p - capacityFineDifference u v p) =
      (fun p => H (capacityFineDifference (u + w) v) p - H (capacityFineDifference u v) p) from
        funext (capacity_symbol_sub (b := b) (s := b ^ m) (tau b m) ν t F _ _),
      capacity_sample_sub]
    exact congrArg₂ (· - ·) (hdif (u + w) v) (hdif u v)
  refine ⟨?_, fun v hv => ⟨?_, fun w hw => ?_⟩⟩
  · have hh : ‖capacitySymbolKernel (H (capacityFineWave u)) x y‖ ≤ _ := hker.1
    rwa [← hsym, norm_real, Real.norm_eq_abs] at hh
  · have hh : ‖capacitySymbolKernel (H (capacityFineDifference u v)) x y‖ ≤ _ := (hker.2 v hv).1
    rwa [hdif, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hh
  · have hh : ‖capacitySymbolKernel (H (capacityFineSecondDifference u v w)) x y‖ ≤ _ := (hker.2 v hv).2 w hw
    rwa [hsec, ← ofReal_sub, ← ofReal_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hh

end Phi44.Proofs
