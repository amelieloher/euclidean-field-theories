module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Rule
public import SigmaModel.Proofs.Moves.FineMatch.Means
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry
public import SigmaModel.Defs.Moves.Candidates

/-!
# The rules of `CompactObservedReplacement` under grid symmetries (P2:L1769, L1864)

A symmetry of a grid without remainder carries squares, blocks, means and marks, so the rule of a
square is carried to the rule of the image square.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.FineMatch

namespace SigmaModel.CompactObservedReplacement

noncomputable section

variable {g : Grid} {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} {y : g.X} {r D : ℕ}

/-- Squares of blocks are carried by the symmetries of the torus. -/
theorem ball_map_torus {R : ℕ} [NeZero R] {τ : Site R R ≃ Site R R} (h : TorusSymmetry τ)
    (x : Site R R) (k : ℕ) : ball (τ x) k = (ball x k).map τ.toEmbedding := by
  ext z
  obtain ⟨u, rfl⟩ := τ.surjective z
  change τ u ∈ ball (τ x) k ↔ τ.toEmbedding u ∈ (ball x k).map τ.toEmbedding
  rw [Finset.mem_map', CompactPass.mem_ball_iff, CompactPass.mem_ball_iff,
    MovesMixture.torusSymmetry_siteMaxDist h]

variable (hg : g.Legal) (hr : g.remainder = 0) (h : g.Symmetry σ f)

include hg hr h

theorem symmetry_mem_obsSet (Y : g.Y) : Y ∈ obsSet g y r ↔ σ Y ∈ obsSet g (f y) r := by
  constructor
  · intro hY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hY
    exact Finset.mem_image.mpr
      ⟨f x, (symmetry_mem_ball h x y r).mpr hx, symmetry_index hg hr h x⟩
  · intro hY
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hY
    obtain ⟨x, rfl⟩ := f.surjective z
    rw [symmetry_index hg hr h] at he
    exact Finset.mem_image.mpr ⟨x, (symmetry_mem_ball h x y r).mp hz, σ.injective he⟩

/-- The relabelling of the marks. -/
def symmetryMarks : Mark g y r ≃ₜ Mark g (f y) r :=
  (Homeomorph.piCongrLeft (Y := fun _ => G)
      (Equiv.subtypeEquiv (q := fun x => x ∈ ball (f y) r) f fun x =>
        (symmetry_mem_ball h x y r).symm)).prodCongr
    (Homeomorph.piCongrLeft (Y := fun _ => G)
      (Equiv.subtypeEquiv (q := fun Y => Y ∈ obsSet g (f y) r) σ fun Y =>
        symmetry_mem_obsSet hg hr h Y))

theorem symmetryMarks_fst (O : Mark g y r) (x : ball y r) :
    (symmetryMarks hg hr h O).1 ⟨f x.val, (symmetry_mem_ball h _ y r).mpr x.2⟩ = O.1 x :=
  Equiv.piCongrLeft_apply_apply (fun _ => G)
    (Equiv.subtypeEquiv (q := fun x => x ∈ ball (f y) r) f fun x =>
      (symmetry_mem_ball h x y r).symm) O.1 x

theorem symmetryMarks_snd (O : Mark g y r) (Y : obsSet g y r) :
    (symmetryMarks hg hr h O).2 ⟨σ Y.val, (symmetry_mem_obsSet hg hr h _).mp Y.2⟩ = O.2 Y :=
  Equiv.piCongrLeft_apply_apply (fun _ => G)
    (Equiv.subtypeEquiv (q := fun Y => Y ∈ obsSet g (f y) r) σ fun Y =>
      symmetry_mem_obsSet hg hr h Y) O.2 Y

theorem measurePreserving_symmetryMarks :
    MeasurePreserving (symmetryMarks (y := y) (r := r) hg hr h) (marks g y r)
      (marks g (f y) r) :=
  (measurePreserving_piCongrLeft (α := fun _ => G) (fun _ => haar)
      (Equiv.subtypeEquiv (q := fun x => x ∈ ball (f y) r) f fun x =>
        (symmetry_mem_ball h x y r).symm)).prod
    (measurePreserving_piCongrLeft (α := fun _ => G) (fun _ => haar)
      (Equiv.subtypeEquiv (q := fun Y => Y ∈ obsSet g (f y) r) σ fun Y =>
        symmetry_mem_obsSet hg hr h Y))

theorem extA_symmetry (O : Mark g y r) (x : g.X) :
    extA (symmetryMarks hg hr h O) (f x) = extA O x := by
  have hiff := symmetry_mem_ball h x y r
  by_cases hx : x ∈ ball y r
  · rw [extA_in O hx, extA_in _ (hiff.mpr hx)]
    exact symmetryMarks_fst hg hr h O ⟨x, hx⟩
  · rw [extA_out O hx, extA_out _ (mt hiff.mp hx)]

theorem extB_symmetry (O : Mark g y r) (Y : g.Y) :
    extB (symmetryMarks hg hr h O) (σ Y) = extB O Y := by
  have hiff := symmetry_mem_obsSet (y := y) (r := r) hg hr h Y
  by_cases hY : Y ∈ obsSet g y r
  · rw [extB_in O hY, extB_in _ (hiff.mp hY)]
    exact symmetryMarks_snd hg hr h O ⟨Y, hY⟩
  · rw [extB_out O hY, extB_out _ (mt hiff.mpr hY)]

theorem fineRot_symmetry (O : Mark g y r) (q : Config g.X 3) :
    fineRot (extA (symmetryMarks hg hr h O)) (q ∘ f.symm) = fineRot (extA O) q ∘ f.symm := by
  funext z
  obtain ⟨x, rfl⟩ := f.surjective z
  simp only [Function.comp_apply, fineRot_apply, Equiv.symm_apply_apply,
    extA_symmetry hg hr h]

/-- The rule of a square is carried to the rule of the image square. -/
theorem rule_carried {φ : ℝ → ℝ} (hφ : IsBump φ) {w w' : Config (g.X ⊕ g.X) 3 → ℝ}
    (hww : ∀ z, w' (z ∘ Sum.map f.symm f.symm) = w z) :
    RuleCarried σ f σ false (rule φ y r D w) (rule φ (f y) r D w') := by
  have htorus := symmetry_torus h
  refine ⟨?_, ?_, symmetryMarks hg hr h, measurePreserving_symmetryMarks hg hr h,
    fun _ => rfl, fun s => ⟨rfl, fun O : Mark g y r => ?_⟩⟩
  · change ball (g.index (f y)) D = (ball (g.index y) D).map σ.toEmbedding
    rw [symmetry_index hg hr h, ball_map_torus htorus]
  · change obsSet g (f y) r = (obsSet g y r).map σ.toEmbedding
    ext z
    obtain ⟨Y, rfl⟩ := σ.surjective z
    change σ Y ∈ obsSet g (f y) r ↔ σ.toEmbedding Y ∈ (obsSet g y r).map σ.toEmbedding
    rw [Finset.mem_map']
    exact (symmetry_mem_obsSet hg hr h Y).symm
  let O' := symmetryMarks hg hr h O
  have hfine : fineRot (extA O') (s.1 ∘ f.symm) = fineRot (extA O) s.1 ∘ f.symm :=
    fineRot_symmetry hg hr h O s.1
  have hmean : ∀ (q : Config g.X 3) (Y : g.Y),
      g.mean φ (q ∘ f.symm) (σ Y) = g.mean φ q Y := fun q Y => symmetry_mean hg hr h hφ q Y
  have hB : ∀ Y, extB O' (σ Y) = extB O Y := extB_symmetry hg hr h O
  refine ⟨?_, Prod.ext hfine (funext fun z => ?_), fun hf => absurd hf Bool.false_ne_true⟩
  · change w' (joinState (s.1 ∘ f.symm, fineRot (extA O') (s.1 ∘ f.symm))) *
        ∏ Z : obsSet g (f y) r, phi (g.mean φ (s.1 ∘ f.symm) Z.val)
          (g.mean φ (fineRot (extA O') (s.1 ∘ f.symm)) Z.val) (O'.2 Z) =
      w (joinState (s.1, fineRot (extA O) s.1)) *
        ∏ Y : obsSet g y r, phi (g.mean φ s.1 Y.val)
          (g.mean φ (fineRot (extA O) s.1) Y.val) (O.2 Y)
    rw [hfine]
    congr 1
    · rw [← hww]
      congr 1
      funext x
      rcases x with x | x <;> rfl
    refine (Fintype.prod_equiv (Equiv.subtypeEquiv (q := fun Y => Y ∈ obsSet g (f y) r) σ
      fun Y => symmetry_mem_obsSet hg hr h Y) _ _ fun Y => ?_).symm
    have hO : O'.2 ⟨σ Y.val, (symmetry_mem_obsSet hg hr h _).mp Y.2⟩ = O.2 Y :=
      symmetryMarks_snd hg hr h O Y
    change _ = phi (g.mean φ (s.1 ∘ f.symm) (σ Y.val))
      (g.mean φ (fineRot (extA O) s.1 ∘ f.symm) (σ Y.val))
      (O'.2 ⟨σ Y.val, (symmetry_mem_obsSet hg hr h _).mp Y.2⟩)
    rw [hO, hmean, hmean]
  · obtain ⟨Y, rfl⟩ := σ.surjective z
    change obsRot φ (extA O') (extB O') (s.1 ∘ f.symm) (s.2 ∘ σ.symm) (σ Y) =
      obsRot φ (extA O) (extB O) s.1 s.2 (σ.symm (σ Y))
    rw [obsRot_apply, hfine, hmean, hmean, hB, Function.comp_apply, Equiv.symm_apply_apply,
      obsRot_apply]

end

end SigmaModel.CompactObservedReplacement
