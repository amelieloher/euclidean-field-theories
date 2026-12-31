module

public import SigmaModel.Statements.Lift.Copy
public import SigmaModel.Proofs.Lift.Growth.Support
public import SigmaModel.Proofs.Loc.Near.Scales

/-! Uniform column coefficient estimates and logarithmic support, L4064–L4068.
The support counting argument adapts Lift/Growth/Support.lean in this repository. -/

public section

open scoped Matrix
namespace SigmaModel.LiftErrorApproxProof

open LiftGrowth
open Classical in
theorem coefficient_bound {n : ℕ} {X : TorusChain} {g : StepGrid} {i : ℕ}
    {U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n} {ρ H : ℝ}
    (h : LiftStepMajorized X g i U ρ H)
    (q V) (x : LiftLabel (X.Grp i) n) (α : LiftLabel (X.Grp (i + 1)) n) :
    |U q V x α| ≤ 1 + 2 * H := by
  obtain ⟨J,W,_,hW,_,hrow,_,_,hh⟩ := h
  let B : LiftLabel (X.Grp (i+1)) n → ℝ := Pi.single α 1
  have hB (y : X.Grp (i+1)) : ‖liftAtSite B y‖ ≤ 1 := by
    by_cases hy : y = α.1
    · subst y
      have he : liftAtSite B α.1 = EuclideanSpace.single α.2 1 := by
        ext τ
        have heq : (α.1, τ) = α ↔ τ = α.2 := by
          constructor
          · exact fun h => congrArg Prod.snd h
          · intro h
            exact Prod.ext rfl h
        simp [liftAtSite, B, Pi.single_apply, heq]
      simp [he]
    · have he : liftAtSite B y = 0 := by
        ext τ
        have hne : (y, τ) ≠ α := fun he => hy (congrArg Prod.fst he)
        simp [liftAtSite, B, Pi.single_apply, hne]
      simp [he]
  have hd (f : EdgeOf (X.Grp (i+1))) :
      ‖liftSpatialGrad (X.per (i+1)).step (fun y (_ : Unit) => liftAtSite B y) f ()‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hB (f.1 + (X.per (i+1)).step f.2), hB f.1])
  have hz := (hh q V B).2 x.1
  have hsum : (∑ f, W x.1 f *
      ‖liftSpatialGrad (X.per (i+1)).step (fun y (_ : Unit) => liftAtSite B y) f ()‖) ≤ 2 * H := by
    calc
      _ ≤ ∑ f, W x.1 f * 2 := Finset.sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (hd f) (hW _ _)
      _ ≤ _ := by rw [← Finset.sum_mul]; linarith [hrow x.1]
  have hv := norm_add_le (liftAtSite (U q V *ᵥ B) x.1 -
    liftAtSite B ((X.per i).blockOf g (X.per (i+1)) x.1))
      (liftAtSite B ((X.per i).blockOf g (X.per (i+1)) x.1))
  rw [sub_add_cancel] at hv
  have he : (liftAtSite (U q V *ᵥ B) x.1) x.2 = U q V x α := by
    change (U q V *ᵥ B) x = _
    simp [B, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  rw [← he]
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (liftAtSite (U q V *ᵥ B) x.1) x.2).trans ?_
  linarith [hz.trans hsum, hB ((X.per i).blockOf g (X.per (i+1)) x.1)]

open Classical Tools in
theorem columnSupport_log_card (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : TorusChain) (g : StepGrid) (i : ℕ),
      (X.per i).IsCoarse g (X.per (i+1)) → ∀ s : ℝ, 1 ≤ s →
      ∀ a : LiftLabel (X.Grp (i+1)) n,
        ((columnSupport X g i s a).card : ℝ) ≤ C * s ^ 36 := by
  obtain ⟨K, hK, hdist⟩ := TorusSiteDist.proof
  refine ⟨9 * K * (Fintype.card (Bg.RotPlane n) + 1), by positivity, ?_⟩
  intro X g i hc s hs a
  let S := columnSupport X g i s a
  let P := S.image Prod.fst
  have hp (x : X.Grp i) (hx : x ∈ P) : X.liftParentDist g i x a.1 ≤ s ^ 18 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  have hS : (S.card : ℝ) ≤ P.card * Fintype.card (Bg.RotPlane n) := by
    have hsub : S ⊆ P ×ˢ (Finset.univ : Finset (Bg.RotPlane n)) := by
      intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ] at h
    exact_mod_cast h
  have hball : (P.card : ℝ) ≤ K * (1 + 2 * s ^ 18) ^ 2 := by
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
  have hscale : (1 + 2 * s ^ 18) ^ 2 ≤ 9 * s ^ 36 := by
    calc
      _ ≤ (3 * s ^ 18) ^ 2 := pow_le_pow_left₀ (by positivity)
        (by linarith [one_le_pow₀ hs (n := 18)]) _
      _ = _ := by ring
  calc
    (S.card : ℝ) ≤ P.card * Fintype.card (Bg.RotPlane n) := hS
    _ ≤ K * (1 + 2 * s ^ 18) ^ 2 * Fintype.card (Bg.RotPlane n) := by gcongr
    _ ≤ K * (9 * s ^ 36) * Fintype.card (Bg.RotPlane n) := by gcongr
    _ ≤ 9 * K * (Fintype.card (Bg.RotPlane n) + 1) * s ^ 36 := by
      nlinarith [mul_nonneg hK.le (show 0 ≤ s ^ 36 by positivity)]

end SigmaModel.LiftErrorApproxProof
