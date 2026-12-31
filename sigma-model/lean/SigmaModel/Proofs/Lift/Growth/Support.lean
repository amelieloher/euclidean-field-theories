module

public import SigmaModel.Proofs.Lift.Chords.Weights
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Defs.Lift.Rotations

/-! Counting the labels supported in a column of a lift, L3990 and L4104. -/

public section

namespace SigmaModel.LiftGrowth

open Classical Tools

noncomputable section

/-- The deterministic column support from the range estimate. -/
@[expose] def columnSupport {n : ℕ} (X : TorusChain) (g : StepGrid) (i : ℕ) (s : ℝ)
    (a : LiftLabel (X.Grp (i + 1)) n) : Finset (LiftLabel (X.Grp i) n) :=
  Finset.univ.filter fun x => X.liftParentDist g i x.1 a.1 ≤ s ^ 18

theorem columnSupport_card (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : TorusChain) (g : StepGrid) (i : ℕ),
      (X.per i).IsCoarse g (X.per (i + 1)) → ∀ b : ℝ, 1 ≤ b →
      ∀ a : LiftLabel (X.Grp (i + 1)) n,
        ((columnSupport X g i (Real.log b) a).card : ℝ) ≤ C * b ^ 36 := by
  obtain ⟨K, hK, hdist⟩ := TorusSiteDist.proof
  refine ⟨9 * K * (Fintype.card (Bg.RotPlane n) + 1), by positivity, ?_⟩
  intro X g i hc b hb a
  let S := columnSupport X g i (Real.log b) a
  let P := S.image Prod.fst
  have hp (x : X.Grp i) (hx : x ∈ P) :
      X.liftParentDist g i x a.1 ≤ Real.log b ^ 18 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  have hs : (S.card : ℝ) ≤ P.card * Fintype.card (Bg.RotPlane n) := by
    have hsub : S ⊆ P ×ˢ (Finset.univ : Finset (Bg.RotPlane n)) := by
      intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ] at h
    exact_mod_cast h
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  have hpow : Real.log b ^ 18 ≤ b ^ 18 :=
    pow_le_pow_left₀ hlog (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < b)]) _
  have hball : (P.card : ℝ) ≤ K * (1 + 2 * Real.log b ^ 18) ^ 2 := by
    by_cases hP : P.Nonempty
    · obtain ⟨y, hy⟩ := hP
      apply (hdist _ (X.per i)).growth y _ P (by positivity)
      intro x hx
      have h := placeDist_triangle (X.per i) ((X.per i).sitePlace x)
        (g.blockPlace ((X.per (i + 1)).lift a.1)) ((X.per i).sitePlace y)
      rw [site_place_dist, placeDist_symm (X.per i)
        (g.blockPlace ((X.per (i + 1)).lift a.1)), ← LiftChordProof.parentDist_eq_place X g i hc,
        ← LiftChordProof.parentDist_eq_place X g i hc] at h
      linarith [hp x hx, hp y hy]
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.card_empty, Nat.cast_zero]
      positivity
  have hscale : (1 + 2 * Real.log b ^ 18) ^ 2 ≤ 9 * b ^ 36 := by
    have h₁ : 1 ≤ b ^ 18 := one_le_pow₀ hb
    calc
      _ ≤ (3 * b ^ 18) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  calc
    (S.card : ℝ) ≤ P.card * Fintype.card (Bg.RotPlane n) := hs
    _ ≤ K * (1 + 2 * Real.log b ^ 18) ^ 2 * Fintype.card (Bg.RotPlane n) := by gcongr
    _ ≤ K * (9 * b ^ 36) * Fintype.card (Bg.RotPlane n) := by gcongr
    _ ≤ 9 * K * (Fintype.card (Bg.RotPlane n) + 1) * b ^ 36 := by
      nlinarith [mul_nonneg (show 0 ≤ K from hK.le) (show 0 ≤ b ^ 36 by positivity)]

end
end SigmaModel.LiftGrowth
