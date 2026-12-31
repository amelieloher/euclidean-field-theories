module

public import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Derivatives.Source

/-!
# The bounds of the laws in the weak region

Proposition 9.3 in the form `LawBounds`, with `R_* ≥ 1` and `ε ≤ 1/5` (`exists_lawBounds`).
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

theorem LawBounds.subset {ε : ℝ} {g : ℝ≥0∞} {lam C : ℝ} {Cl cl : ℕ → ℝ} {I J : Set ℝ} (H : LawBounds ε g lam C Cl cl I) (h : J ⊆ I) : LawBounds ε g lam C Cl cl J :=
  ⟨H.param, H.pos, fun r hr => H.chi r (h hr), fun r hr => H.first r (h hr), fun r hr => H.higher r (h hr)⟩

theorem exists_lawBounds : ∀ᶠ Cw : ℝ in atTop, ∃ (C : ℝ) (Cl cl : ℕ → ℝ), ForStaticConstants Cw fun K => 1 ≤ K.Rstar ∧ ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ε ∈ Set.Icc (0 : ℝ) (1 / 5) ∧
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ I : Set ℝ, WeakOn K ε g lam I → (∀ r ∈ I, Set.Icc K.Rstar r ⊆ I) → (∀ r ∈ I, K.Rstar ≤ r) → LawBounds ε g lam C Cl cl I := by
  filter_upwards [derivativesAtSource] with Cw hCw
  obtain ⟨C, Cl, cl, hcl, hK⟩ := hCw
  refine ⟨C, Cl, cl, ((forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1).and hK).mono ?_⟩
  rintro K - ⟨⟨-, -, hR⟩, ε₀, hε₀, h⟩
  refine ⟨hR, min ε₀ (1 / 5), by positivity, fun ε hε0 hε => ⟨⟨hε0, (hε.trans_le (min_le_right _ _)).le⟩, fun g lam hgb I hw hI hI' => ?_⟩⟩
  have h1 (r : ℝ) (hr : r ∈ I) := h ε hε0 (hε.trans_le (min_le_left _ _)) g lam hgb r (hI' r hr) fun t ht => hw t (hI r hr ht)
  exact ⟨hgb, hcl, fun r hr => (hw r hr).chi_lt_top, fun r hr k hk => (h1 r hr k hk).2.1, fun r hr k hk => (h1 r hr k hk).2.2⟩

end Phi44Eps.Proofs.Transfer
