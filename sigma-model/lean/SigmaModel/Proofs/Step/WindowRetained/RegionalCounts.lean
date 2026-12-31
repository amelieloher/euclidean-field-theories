module

public import SigmaModel.Proofs.Step.WindowRetained.RegionCard
public import SigmaModel.Proofs.Exp.IntegralBase.SizeBounds

/-! A common polynomial bound for the finite regional carriers,
LowWindowRetainedBound, L2028–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice)

/-- Plaquettes are indexed by a subset of the regional sites. -/
theorem plaquettesIn_card_le {G : Type} [AddCommGroup G] (T : Periods G) (P : Finset G) :
    (T.plaquettesIn P).card ≤ P.card := by
  unfold Periods.plaquettesIn
  exact card_filter_le _ _

/-- All the regional read sets have size bounded by a polynomial in the radius. -/
structure RegionalCounts (B : Finset Lattice) (T : ℝ) : Prop where
  blocks : (B.card : ℝ) ≤ T
  sites : ((X.sites B).card : ℝ) ≤ T
  edges : ((X.edges B).card : ℝ) ≤ T
  coarse : ((X.T'.bondsIn B).card : ℝ) ≤ T
  free : ((X.free B ∅).card : ℝ) ≤ T
  rows : ((X.rows B ∅).card : ℝ) ≤ T
  plaquettes : ((X.T'.plaquettesIn B).card : ℝ) ≤ T

theorem regional_counts (hT : X.T' = Periods.plane) (hg : X.g.IsLawful)
    (hM : 1 ≤ X.M) (hMM' : X.M' ≤ X.M) (L : ℕ)
    (hs : X.g.side = L ∨ X.g.side = 5*L) (Y : Lattice) :
    RegionalCounts X (paddedRegion X Y) (5*((20*L+1:ℝ)^2)*(14*X.M+1)^2) := by
  let B := paddedRegion X Y
  let C := (20*(L:ℝ)+1)^2
  let D := (14*(X.M:ℝ)+1)^2
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : (B.card : ℝ) ≤ D := by
    dsimp [B,D]
    exact_mod_cast padded_region_card X hT hg hM hMM' Y
  have hblock : (X.g.block.card : ℝ) ≤ C := by
    dsimp [C]
    exact_mod_cast IntegralBase.block_card_bound X hg L hs
  have hsites : ((X.sites B).card : ℝ) ≤ C*D := by
    have h : ((X.sites B).card : ℝ) ≤ B.card * X.g.block.card := by
      exact_mod_cast IntegralBase.region_site_card X B
    exact h.trans (by rw [mul_comm C D]; gcongr)
  have hfree : ((X.free B ∅).card : ℝ) ≤ C*D := by
    have h : (X.free B ∅).card ≤ (X.sites B).card := card_filter_le _ _
    exact (by exact_mod_cast h : ((X.free B ∅).card : ℝ) ≤ (X.sites B).card).trans hsites
  have hE : ((X.edges B).card : ℝ) ≤ 2*(C*D) := by
    have h : ((X.edges B).card : ℝ) ≤ 2*(X.sites B).card := by
      exact_mod_cast bondsIn_card_le X.T (X.sites B)
    exact h.trans (by gcongr)
  have hE' : ((X.T'.bondsIn B).card : ℝ) ≤ 2*D := by
    have h : ((X.T'.bondsIn B).card : ℝ) ≤ 2*B.card := by
      exact_mod_cast bondsIn_card_le X.T' B
    exact h.trans (by gcongr)
  have hrows : ((X.rows B ∅).card : ℝ) ≤ 4*(C*D)+D := by
    have h : ((X.rows B ∅).card : ℝ) ≤ 4*(X.sites B).card+B.card := by
      exact_mod_cast rows_card_le X B
    exact h.trans (by gcongr)
  have hp : ((X.T'.plaquettesIn B).card : ℝ) ≤ D := by
    apply le_trans _ hB
    exact_mod_cast plaquettesIn_card_le X.T' B
  have hCD : D ≤ C*D := le_mul_of_one_le_left hD hC
  change RegionalCounts X B (5*C*D)
  exact ⟨hB.trans (by linarith),hsites.trans (by linarith),
    hE.trans (by linarith),hE'.trans (by linarith),hfree.trans (by linarith),
    hrows.trans (by linarith),hp.trans (by linarith)⟩

theorem RegionalCounts.mono {B : Finset Lattice} {T T' : ℝ}
    (h : RegionalCounts X B T) (hle : T ≤ T') : RegionalCounts X B T' :=
  ⟨h.blocks.trans hle,h.sites.trans hle,h.edges.trans hle,h.coarse.trans hle,
    h.free.trans hle,h.rows.trans hle,h.plaquettes.trans hle⟩

end SigmaModel.WindowRetained
