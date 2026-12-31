module

public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Defs.S1011.Domains
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Critical-state inputs to the slice argument

The free-state backgrounds certify the field used by the Fourier formula.
The tuned tori are chosen jointly for Theorems 8.15 and 9.4 before shrinking
the coupling threshold (paper, lines 3044 and 3153).
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Phi44.Proofs.Poisson

/-- Assemble the domain conditions for the critical field and retain its
translation invariance and a bounded spectral-density version. -/
public theorem critical_inputs (hc : CriticalPoint.Stmt) (hf : FreeStateLaw.Stmt)
    (hn : FreeStateCorrelationsNonnegative.ofLimit.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalFieldDefined g ∧ IsTranslationInvariant (criticalLaw g) ∧
        ∃ H : (Fin 4 → ℝ) → ℝ, IsCriticalSpectralDensity g H ∧
          ∀ᵐ p : Fin 4 → ℝ, 0 ≤ H p := by
  obtain ⟨g₀, hg₀, C, _, c, hc₀, h⟩ := hc
  refine ⟨g₀, hg₀, fun g hg hg' => ?_⟩
  obtain ⟨_, hfree, hinv, _, _, _, hχ, _, htrans, _, H, hH, hbound⟩ := h g hg hg'
  refine ⟨⟨fun lam => (hf g hg lam).1,
    fun lam => (hf g hg lam).2.1, hfree,
    fun lam => hn g hg lam (freeState g lam) (hf g hg lam).1 (hfree lam), hχ, hinv⟩,
    htrans, H, hH, ?_⟩
  filter_upwards [hbound] with p hp
  apply (div_nonneg hc₀.le ?_).trans hp.1
  unfold latticeSymbol
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one (p k)))

private theorem depthRatio_exists (b : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ Q : ℕ, IsDepthRatio b θ Q := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((b : ℝ) ^ 2 / θ)
  let Q := 2 * (k + 1)
  have hQ : k + 1 ≤ Q := by dsimp [Q]; omega
  have hQcast : (k : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  refine ⟨Q, hθ, by dsimp [Q]; omega, ⟨k + 1, by dsimp [Q]; omega⟩, ?_⟩
  nlinarith only [hk, hQcast, sq_nonneg ((Q : ℝ) - 1), Nat.cast_nonneg (α := ℝ) k]

/-- At one setup with even, growing torus sides, masses at the last stop give
local convergence with all moments to the critical law. -/
public theorem tuned_inputs (ht : TunedTori.Stmt) (hm : TunedMass.Stmt) :
    ∃ D : TunedSetup, 3 ≤ D.b ∧ IsDepthRatio D.b D.θ D.Q ∧
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∃ mass : ℕ → ℝ,
        ConvergesLocallyWithMoments
          (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (mass M) g)) (criticalLaw g) := by
  classical
  unfold TunedTori.Stmt TunedSetup.Eventually at ht
  unfold TunedMass.Stmt at hm
  obtain ⟨ϱ, hm⟩ := hm.exists
  obtain ⟨κ, ht, hm⟩ := (ht.and hm).exists
  obtain ⟨δ, hm⟩ := hm.exists
  obtain ⟨Λ, hm⟩ := hm.exists
  obtain ⟨ϱ', hm⟩ := hm.exists
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (3 : ℕ)).and (ht.and hm))
  let b := 2 * b₀ + 1
  have ho : Odd b := ⟨b₀, rfl⟩
  obtain ⟨hb, ht, hm⟩ := hb₀ b (by dsimp [b]; omega)
  have hbp : 0 < b := by omega
  let : NeZero b := ⟨hbp.ne'⟩
  have htpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, hθ, ht, hm⟩ := (htpos.and ((ht hbp ho).and (hm ho))).exists
  obtain ⟨Λ', hm⟩ := hm.exists
  obtain ⟨ς, hm⟩ := hm.exists
  obtain ⟨Q, hQ⟩ := depthRatio_exists b hθ
  let : NeZero Q := ⟨hQ.2.1.ne'⟩
  obtain ⟨K, c, _, C, _, hm⟩ := (hm Q hQ).exists
  obtain ⟨Cb, ht, hm⟩ := ((ht Q hQ.2.1 hQ).and hm).exists
  obtain ⟨K', ht, hm⟩ := (ht.and hm).exists
  let D : TunedSetup := ⟨κ, b, θ, Q, Cb, K', hbp, hQ.2.1⟩
  refine ⟨D, hb, hQ, ?_⟩
  filter_upwards [ht, hm] with g htg hmg
  have hlast (M : ℕ) (hM : 1 ≤ M) : ∃! mass, IsTunedMass b Q M θ g Cb K' mass :=
    (hmg M (Stop.last b θ M hM hb ho hθ)).1
  let mass : ℕ → ℝ := fun M => if hM : 1 ≤ M then (hlast M hM).exists.choose else 0
  have hmass (M : ℕ) (hM : 1 ≤ M) : IsTunedMass b Q M θ g Cb K' (mass M) := by
    simpa only [mass, dite_eq_left hM] using (hlast M hM).exists.choose_spec
  exact ⟨mass, (htg mass hmass).2⟩

end Phi44.Proofs.Poisson
