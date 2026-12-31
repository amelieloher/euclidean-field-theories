module

public import SigmaModel.Proofs.Mob.Normalizer.Normalizer

/-! Proof of `MobDirectionSmooth.Stmt` at L5271 and L5297–L5301. -/

public section

namespace SigmaModel.MobDirectionSmooth

private theorem next_lt (B : ℕ → ℝ) {j : ℕ} (hj : j ≠ 0) :
    costNextLevel B j < j := by
  unfold costNextLevel
  exact Nat.sub_lt (Nat.pos_of_ne_zero hj) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

private theorem normalize_rotate {n : ℕ} (ρ : ℝ → ℝ) (c b : ℝ)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (z : Amb n) :
    mobNormalize ρ c b (g z) = g (mobNormalize ρ c b z) := by
  rw [mobNormalize, mobNormalize, g.norm_map, g.map_smul]

private theorem child_smooth {n s d p : ℕ} [NeZero p]
    {y : (MobOffset s → Amb n) → Amb n}
    (hy : ContDiff ℝ (⊤ : ENat) y) :
    ContDiff ℝ (⊤ : ENat) (mobChildAverage (d := d) (sParent := p) y) := by
  unfold mobChildAverage
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro a _
  exact hy.comp (contDiff_pi.mpr fun x => contDiff_apply ℝ (Amb n) (mobChild a x))

/-- Equivariance holds on the full ambient cell space at every level. -/
theorem equivariant {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (j : ℕ) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : MobOffset (L ^ j) → Amb n) :
    mobDirection (L := L) ρ c B j (fun x => g (q x)) =
      g (mobDirection (L := L) ρ c B j q) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · subst j
      rw [mobDirection, mobDirection, dite_eq_left rfl, dite_eq_left rfl]
    · rw [mobDirection, mobDirection, dite_eq_right hj, dite_eq_right hj]
      dsimp only
      rw [← normalize_rotate]
      congr 1
      unfold mobChildAverage
      rw [g.map_smul, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      exact ih (costNextLevel B j) (next_lt B hj) (fun x => q (mobChild a x))

private theorem smooth {n L : ℕ} [NeZero L] {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c : ℝ} (hc : 0 < c) (B : ℕ → ℝ) (j : ℕ)
    (hB : ∀ k ≤ j, 1 < B k ∧ 3 * c * mobEpsilon (B k) < 1 / 2) :
    ContDiff ℝ (⊤ : ENat) (mobDirection (n := n) (L := L) ρ c B j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · subst j
      have he : mobDirection (n := n) (L := L) ρ c B 0 =
          fun q => q (Fin.ofNat (L ^ 0) 0, Fin.ofNat (L ^ 0) 0) := by
        funext q
        rw [mobDirection, dite_eq_left rfl]
      rw [he]
      exact contDiff_apply ℝ _ _
    · let k := costNextLevel B j
      have hk : k < j := next_lt B hj
      have hY := ih k hk fun l hl => hB l (hl.trans hk.le)
      have hN := (MobNormalizer.proof.2 n ρ hρ c (B j) hc
        (hB j le_rfl).1 (hB j le_rfl).2).1
      have he : mobDirection (n := n) (L := L) ρ c B j =
          mobNormalize ρ c (B j) ∘
            mobChildAverage (d := L ^ (j - k)) (sParent := L ^ j)
              (mobDirection (L := L) ρ c B k) := by
        funext q
        rw [mobDirection, dite_eq_right hj]
        rfl
      rw [he]
      exact hN.comp (child_smooth hY)


end SigmaModel.MobDirectionSmooth

namespace SigmaModel

theorem MobDirectionSmooth.proof : MobDirectionSmooth.Stmt := by
  intro n L _ _ ρ hρ c hc B j hB
  dsimp only
  refine ⟨MobDirectionSmooth.smooth hρ hc B j hB, ?_⟩
  intro q
  refine ⟨?_, ?_⟩
  · by_cases hj : j = 0
    · subst j
      rw [mobDirection, dite_eq_left rfl]
      simp [ambient]
    · rw [mobDirection, dite_eq_right hj]
      exact (MobNormalizer.proof.2 n ρ hρ c (B j) hc
        (hB j le_rfl).1 (hB j le_rfl).2).2 _ |>.1
  · intro g
    exact MobDirectionSmooth.equivariant ρ c B j g (ambient q)


end SigmaModel
