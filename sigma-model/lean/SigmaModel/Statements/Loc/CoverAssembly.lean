module

public import SigmaModel.Statements.Loc.Differences
public import Mathlib.Tactic.Ring

/-! u.s89.switching (L2932–L2967), e.loc.difference (L2932–L2988).
Regrouping and sparsity assemblies for p.loc.derivatives/i and p.loc.derivatives/ii. -/

@[expose] public section

open scoped BigOperators

namespace SigmaModel

open Classical in
/-- Regrouping of a pair of partitions by the component through `a` (L2939-L2945). The parts off
the component sum freely. -/
def LocSwitchGlue.Stmt : Prop :=
  ∀ {A : Type} [Fintype A] (C₀ C₁ : Finset A → ℝ) (S : Finset A) (a : A), a ∈ S →
    locPartitionSum C₁ S * locPartitionSum C₀ (S.erase a) =
      ∑ π ∈ locSwitchComponents S a,
        let R := S \ π.1.biUnion id
        locPartitionSum C₁ R * locPartitionSum C₀ R *
          ((∏ U ∈ π.1, C₁ U) * (∏ U ∈ π.2, C₀ U))

theorem locSwitchingAssembly (glue : LocSwitchGlue.Stmt) : LocSwitching.Stmt := by
  intro A _ C₀ C₁ S a ha
  dsimp only
  have h₁ := glue C₀ C₁ S a ha
  have h₀ := glue C₁ C₀ S a ha
  dsimp only at h₁ h₀
  rw [h₁, h₀, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  ring

/-! ### Footprint bounds for the cover differences -/

open Classical in
/-- One-site and mixed differences of the logarithm of the cover before sparsity is used
(L2932-L2974). Inputs: `LocCoverPartition.Stmt`, `LocCoverTree.Stmt`, `LocSwitching.Stmt`,
`LocCoverRatio.Stmt`, `LocRegionGeometry.Stmt`. The pointwise density identity gives a
positive complete sum, including at filled configurations. No integration is used. -/
def LocRegionDifference.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C E C_M ε : ℝ), 0 ≤ C → 1 ≤ E → 0 < C_M → 0 < ε → ε ≤ 1 →
    ∃ C' b₀ : ℝ, 0 < C' ∧ 1 < b₀ ∧
    ∀ (b u ω : ℝ) (t w M : ℕ) [NeZero t] [NeZero w], b₀ ≤ b → 0 < u →
    (Real.sqrt b)⁻¹ ≤ u → 1 ≤ M → (M : ℝ) ≤ C_M * Real.log b ^ 2 →
    ω ≤ Real.exp (-(Real.log b) ^ 100) →
    let T := Periods.square t w
    ∀ (K : WeightFamily ℝ n (Site t w)), K.IsRegular T M u 64 ω →
    ∀ (U X : Config (Site t w) n → ℝ), LocSiteOscillation C E b U X →
    (∃ c₀, ∀ q, T.coverSum K u q = Real.exp (c₀ - U q - X q)) →
    ∀ base : Config (Site t w) n, let I := locMarks T base ε u
    let A := locRegions T I ⌈b ^ 2⌉₊
    ∀ (fill : Finset (Site t w) → Config (Site t w) n → Config (Site t w) n),
    (∀ a ∈ A, ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a)) →
    (∀ q, LocRegionNear base q ε u → ∀ a ∈ A, T.IsShortFilling a u q (fill a q)) →
    let f := fun q => Real.log (T.coverSum K u q)
    ∀ (x : Site t w) (q : Config (Site t w) n) (v : Sph n), LocRegionNear base q ε u →
    LocRegionNear base (Function.update q x v) ε u →
    (∃ D, LocFootprint T I A M b E C' 4 {x} D ∧
      |f (Function.update q x v) - f q| ≤ ∑ a ∈ A, D a) ∧
    ∀ (y : Site t w) (z : Sph n), x ≠ y →
    LocRegionNear base (Function.update q y z) ε u →
    LocRegionNear base (Function.update (Function.update q x v) y z) ε u →
    ∃ D, LocFootprint T I A M b E C' 2 {x, y} D ∧
      |f (Function.update (Function.update q x v) y z) -
        f (Function.update q x v) - f (Function.update q y z) + f q| ≤ ∑ a ∈ A, D a

/-- Sparsity turns the footprint costs into the decay of e.loc.difference (L2976-L2988).
Inputs: `LocRegionGeometry.Stmt` and `Bg.TorusPaths.Stmt`. This is a finite sum. -/
def LocSparseFootprint.Stmt : Prop :=
  ∀ (C E C_M ε rate : ℝ), 0 < C → 1 ≤ E → 0 < C_M → 0 < ε → ε ≤ 1 → 0 < rate →
    ∀ P : ℝ, E + 10 < P →
    ∃ c C' b₀ : ℝ, 0 < c ∧ 0 < C' ∧ 1 < b₀ ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (b : ℝ) (M l : ℕ), b₀ ≤ b →
    1 ≤ M → (M : ℝ) ≤ C_M * Real.log b ^ 2 → b ^ (P + 3) ≤ (l : ℝ) →
    ∀ (I : Finset (EdgeOf G)), let A := locRegions T I ⌈b ^ 2⌉₊
    ∀ x, locSparseAt T I b P l x → ∀ (pts : Finset G) (D : Finset G → ℝ), x ∈ pts →
    LocFootprint T I A M b E C rate pts D →
    ((∀ e ∈ I, l ≤ min (T.graphDist x e.1) (T.graphDist x (T.tip e))) ∨
      ∃ y ∈ pts, l ≤ T.graphDist x y) →
    ∑ a ∈ A, D a ≤ C' * Real.exp (-c * l / (M : ℝ) ^ 2)

/-- The two halves give the difference estimate at the cover difference statement. -/
theorem locCoverDifferenceAssembly (region : LocRegionDifference.Stmt)
    (sparse : LocSparseFootprint.Stmt) : LocCoverDifference.Stmt := by
  classical
  intro n hn C E C_M ε hC hE hCM hε hε1 P hP
  obtain ⟨C₁, b₁, hC₁, hb₁, h₁⟩ := region n hn C E C_M ε hC hE hCM hε hε1
  obtain ⟨c, C₂, b₂, hc, hC₂, hb₂, h₂⟩ :=
    sparse C₁ E C_M ε 4 hC₁ hE hCM hε hε1 (by norm_num) P hP
  obtain ⟨c', C₃, b₃, hc', hC₃, hb₃, h₃⟩ :=
    sparse C₁ E C_M ε 2 hC₁ hE hCM hε hε1 (by norm_num) P hP
  refine ⟨min c c', max C₂ C₃, max b₁ (max b₂ b₃), lt_min hc hc', hC₂.trans_le (le_max_left _ _),
    hb₁.trans_le (le_max_left _ _), ?_⟩
  intro b u ω t w M l _ _ hb hu hub hM hMb hside hl hω T K hK U X hosc hdens base I A fill hloc
    hfill x hsp f err q v hq hqx
  have hb1 : b₁ ≤ b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hb3 : b₃ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨⟨D, hD, hDle⟩, hmix⟩ := h₁ b u ω t w M hb1 hu hub hM hMb hω K hK U X hosc hdens base fill
    hloc hfill x q v hq hqx
  have hexp : ∀ c₀ C₀ : ℝ, 0 ≤ C₀ → min c c' ≤ c₀ → C₀ ≤ max C₂ C₃ →
      C₀ * Real.exp (-c₀ * l / (M : ℝ) ^ 2) ≤ err := by
    intro c₀ C₀ hC₀ h1 h2
    refine mul_le_mul h2 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hC₀.trans h2)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (neg_le_neg h1) (Nat.cast_nonneg l)
  refine ⟨fun hfar => hDle.trans ((h₂ T b M l hb2 hM hMb hl I x hsp {x} D (by simp) hD
    (Or.inl hfar)).trans (hexp c C₂ hC₂.le (min_le_left _ _) (le_max_left _ _))), ?_⟩
  intro y z hxy hdist hqy hqxy
  obtain ⟨D', hD', hDle'⟩ := hmix y z hxy hqy hqxy
  exact hDle'.trans ((h₃ T b M l hb3 hM hMb hl I x hsp {x, y} D' (by simp) hD'
    (Or.inr ⟨y, by simp, hdist⟩)).trans
      (hexp c' C₃ hC₃.le (min_le_right _ _) (le_max_right _ _)))

end SigmaModel

