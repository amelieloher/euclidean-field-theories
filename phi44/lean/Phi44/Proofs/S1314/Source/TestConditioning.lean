module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Source.ChainVariance
import Phi44.Proofs.S1314.TwoGrad.SpinConditionalGradient
import Phi44.Proofs.S1314.TwoGrad.Tower
import Phi44.Proofs.S1314.Mobility.Eventually

/-! Integrated norm bounds for the conditional tests of (e.pairing),
paper lines 4594–4596. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Source

open MobilityAux TwoGrad

private theorem round_trip_norm {C inv x u : ℝ} (hC : 0 ≤ C) (hi : 0 ≤ inv)
    (h : u ≤ C * inv ^ 2 * x) :
    Real.sqrt u ≤ Real.sqrt C * inv * Real.sqrt x := by
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (mul_nonneg hC (sq_nonneg _)),
    Real.sqrt_mul hC, Real.sqrt_sq hi])

/-- The gradients and round-trip scalar errors of a spin test along
the tuned chain, with one constant independent of all levels. -/
public theorem tuned_test_conditioning (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hT : TransferOfGradients.Stmt) (hChain : ConditionalChainRule.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
      let ν (n : ℕ) : Measure (TorusField (Ch.side n)) := Ch.extLaw (n + 1)
      ∀ (u : TorusField (Ch.side 0) → ℂ) (v : TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ),
        IsWeakGrad μ u v →
        let w := Real.sqrt (sqNormField μ v).toReal
        let un (n : ℕ) (hn : n ≤ M) := Ch.spinsTo n hn u
        (∀ (n : ℕ) (hn : n ≤ M),
          IsWeakGrad (ν n) (un n hn) (classicalGrad (un n hn)) ∧
            Real.sqrt (sqNormField (ν n) (classicalGrad (un n hn))).toReal ≤ (C / 4) * D.ell n * w) ∧
        (∀ (i : ℕ) (hi : i ≤ M),
          let e := show 0 + (i + 1) ≤ Ch.M + 1 by change 0 + (i + 1) ≤ M + 1; omega
          let F₀ := Ch.condExpDown 0 (i + 1) e (Ch.condExpUp 0 (i + 1) e u)
          Real.sqrt (sqNorm μ (fun φ => u φ - F₀ φ)).toReal ≤ C * D.ell i * w) ∧
        (∀ (n : ℕ) (hn : n + 1 ≤ M),
          let e := show n + 1 + 1 ≤ Ch.M + 1 by change n + 1 + 1 ≤ M + 1; omega
          let F := Ch.condExpDown (n + 1) 1 e (un (n + 1) hn)
          Real.sqrt (sqNorm (ν n) (fun φ => un n (by omega) φ - F φ)).toReal ≤ C * D.ell n * w) := by
  refine tunedEventually_mono ?_ (tunedEventually_and
    (spin_conditioned_gradient hT hChain hCons) (backward_round_trip_of_transfer hD hCons hT))
  intro D hData
  obtain ⟨⟨A, hA, hGrad⟩, B, hB, hVar⟩ := hData
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  let C := 4 * A + Real.sqrt B + Real.sqrt B * (D.b : ℝ) * A
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : A ≤ C / 4 := by
    dsimp only [C]
    linarith only [Real.sqrt_nonneg B, show 0 ≤ Real.sqrt B * (D.b : ℝ) * A by positivity]
  have hC₂ : Real.sqrt B ≤ C := by
    dsimp only [C]
    linarith only [hA, show 0 ≤ Real.sqrt B * (D.b : ℝ) * A by positivity]
  have hC₃ : Real.sqrt B * (D.b : ℝ) * A ≤ C := by
    dsimp only [C]
    linarith only [hA, Real.sqrt_nonneg B]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hGrad, hVar] with g hGrad hVar
  intro hg T M hM Ch J hJ μ ν u v hu w un
  have hℓ (n : ℕ) : 0 ≤ D.ell n := pow_nonneg hb.le _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hR (n : ℕ) (hn : n ≤ M) := hGrad hg T M hM J hJ n hn u v hu
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨h, hBound⟩ := hR n hn
    exact ⟨h, hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁ (hℓ n)) hw)⟩
  · intro i hi e F₀
    have hh := hVar hg T M hM J hJ 0 i e u v hu
    have hs : (Ch.extEll 0 / Ch.extEll (0 + (i + 1)))⁻¹ = D.ell i := by
      rw [Nat.zero_add]
      change (1 / (D.b : ℝ) ^ i)⁻¹ = _
      rw [one_div, inv_inv]
      rfl
    change (sqNorm μ (fun φ => u φ - F₀ φ)).toReal ≤
      B * (Ch.extEll 0 / Ch.extEll (0 + (i + 1)))⁻¹ ^ 2 * (sqNormField μ v).toReal at hh
    rw [hs] at hh
    exact (round_trip_norm hB.le (hℓ i) hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂ (hℓ i)) hw)
  · intro n hn e F
    have hn₀ : n ≤ M := by omega
    obtain ⟨h, hBound⟩ := hR n hn₀
    let V := classicalGrad (un n hn₀)
    let L := Ch.condExpDown (n + 1) 1 e (Ch.condExpUp (n + 1) 1 e (un n hn₀))
    have hsplit : L = F := by
      have hh := spinsTo_split Ch n 0 hn u
      change un (n + 1) hn = Ch.condExpUp (n + 1) 1 e (un n hn₀) at hh
      exact congrArg (Ch.condExpDown (n + 1) 1 e) hh.symm
    have hh := hVar hg T M hM J hJ (n + 1) 0 e (un n hn₀) V h
    change (sqNorm (ν n) (fun φ => un n hn₀ φ - L φ)).toReal ≤
      B * (Ch.extEll (n + 1) / Ch.extEll (n + 1 + 1))⁻¹ ^ 2 *
        (sqNormField (ν n) V).toReal at hh
    have hr : (Ch.extEll (n + 1) / Ch.extEll (n + 1 + 1))⁻¹ = (D.b : ℝ) := by
      change (((D.b : ℝ) ^ n) / (D.b : ℝ) ^ (n + 1))⁻¹ = _
      rw [inv_div, pow_succ]
      field_simp [hb.ne']
    rw [hsplit, hr] at hh
    refine (round_trip_norm hB.le hb.le hh).trans ?_
    have hCoef : 0 ≤ Real.sqrt B * (D.b : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left hBound hCoef).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃ (hℓ n)) hw

end Phi44.Proofs.Source
