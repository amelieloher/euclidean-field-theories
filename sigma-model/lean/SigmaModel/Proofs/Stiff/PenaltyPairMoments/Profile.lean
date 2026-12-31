module

public import SigmaModel.Proofs.Stiff.Taylor.JetOrder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # PenaltyPairMoments: scalar composition with positive-order profile bounds, P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments

open ConditionalTaylor Set
open scoped Topology

noncomputable section

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive-order jets of a scalar composition only require positive-order outer jets. -/
theorem scalar_profile_dj {Q : JetData E α} {x : α} {s : E → ℝ} {C Γ : ℝ} {N : ℕ}
    (hs : Q.Bd x N s 0 C 0) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΓ : 0 ≤ Γ) (hb : ∀ k, 1 ≤ k → k ≤ N → |iteratedDeriv k Φ (s Q.p)| ≤ Γ) :
    Q.DJ x N (fun p => Φ (s p)) 0 (JetData.compConst N Γ C) 0 := by
  let Ψ := fun t => Φ t - Φ (s Q.p)
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ := hΦ.sub contDiff_const
  have hbound (k : ℕ) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k Ψ (s Q.p)‖ ≤ Γ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · simpa [Ψ] using hΓ
    have he : Ψ = fun t => (-Φ (s Q.p)) + Φ t := by
      funext t
      dsimp [Ψ]
      ring
    rw [he, iteratedDeriv_const_add hk₀]
    exact hb k hk₀ hk
  have h := JetData.DJ_comp (g := Ψ) isOpen_univ hΨ.contDiffOn hs.smooth
    (mem_univ _) hΓ hbound hs.toDJ hs.nonneg (le_refl 0)
  intro m hm hmN J
  have ht := h m hm hmN J
  change ‖Q.jet (fun p => Φ (s p) - Φ (s Q.p)) J‖ ≤ _ at ht
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Φ (s p)) Q.U := hΦ.comp_contDiffOn hs.smooth
  rwa [JetData.jet_sub_const hc _ (by omega)] at ht

end

end SigmaModel.PenaltyPairMoments
