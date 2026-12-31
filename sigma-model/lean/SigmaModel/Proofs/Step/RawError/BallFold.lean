module

public import SigmaModel.Proofs.Step.FoldGather.Transport
public import SigmaModel.Proofs.Step.FoldTerm.Projection
public import SigmaModel.Proofs.Exp.LogSmooth.Grouping

/-! Tested transport of the gathered ball from plane to torus, L2108–L2114. -/

public section

namespace SigmaModel

open scoped Classical

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
  {T : Periods G} {u s A : ℝ} {F : TermFamily 𝕜 n Lattice}

/-- The radius-M ball of a lifted anchor and its bonds project to the torus ball and bonds
on a long period. -/
theorem Periods.ball_lift_images (hT : T.Long (4 * (M : ℝ) + 4)) (Y : G) :
    (Periods.plane.ball M (T.lift Y)).image T.proj = T.ball M Y ∧
    (Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y))).image T.projEdge =
      T.bondsIn (T.ball M Y) := by
  have hB : IsSmallSet (4 * (M : ℝ) + 4) (Periods.plane.ball M (T.lift Y)) := by
    refine ⟨T.lift Y, ?_⟩
    intro x hx
    rw [show Periods.plane.ball M (T.lift Y) = planeBall (T.lift Y) M by
      simp [Periods.ball, Periods.plane], planeBall, Finset.mem_filter] at hx
    linarith [hx.2]
  have hi : (Periods.plane.ball M (T.lift Y)).image T.proj = T.ball M Y := by
    simp [Periods.ball, Periods.plane]
  have hw : 2 < 4 * (M : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  exact ⟨hi, (FoldGather.image_bonds hw hT hB).trans (congrArg T.bondsIn hi)⟩

/-- At the gathered ball key folding a local family is the literal plane ball sum.
The finite reindexing is the ball case of FoldGather in this repository. -/
theorem TermFamily.fold_gather_ball (hF : F.IsRegular Periods.plane r M u s A)
    (hT : T.Long (4 * (M : ℝ) + 4)) (Y : G) (V : Config G n) :
    (T.foldTerms F).gather T M Y (T.ball M Y) (T.bondsIn (T.ball M Y)) V =
      F.gather Periods.plane M (T.lift Y) (Periods.plane.ball M (T.lift Y))
        (Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y)))
        (fun x => V (T.proj x)) := by
  let B := Periods.plane.ball M (T.lift Y)
  let D := Periods.plane.bondsIn B
  have hw : 2 < 4 * (M : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hB : IsSmallSet (4 * (M : ℝ) + 4) B := by
    refine ⟨T.lift Y, ?_⟩
    intro x hx
    rw [show B = planeBall (T.lift Y) M by simp [B, Periods.ball, Periods.plane],
      planeBall, Finset.mem_filter] at hx
    linarith [hx.2]
  have hc : T.lift Y ∈ B := by
    simp [B, Periods.ball, Periods.plane, planeBall, Finset.mem_Icc, euclNorm]
    constructor
    · intro i
      change T.lift Y i - (M : ℤ) ≤ T.lift Y i
      omega
    · intro i
      change T.lift Y i ≤ T.lift Y i + (M : ℤ)
      omega
  have him := T.ball_lift_images hT Y
  have hi := FoldGather.small_inj (by linarith : 0 < 4 * (M : ℝ) + 4) hT hB
  have hDi : Set.InjOn T.projEdge (D : Set (EdgeOf Lattice)) := by
    intro e he f hf h
    exact FoldGather.edge_inj hi (FoldGather.mem_bonds.mp he).1
      (FoldGather.mem_bonds.mp hf).1 h
  simp only [TermFamily.gather, Finset.Subset.refl, and_self, ite_true]
  rw [← him.2, ← him.1, Finset.powerset_image, Finset.powerset_image]
  rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hi)]
  apply Finset.sum_congr rfl
  intro P hP
  rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hDi)]
  apply Finset.sum_congr rfl
  intro E hE
  exact FoldGather.fold_eq_small hF hw hT hB hc
    (Finset.mem_powerset.mp hP) (Finset.mem_powerset.mp hE) V

/-- A plane jet estimate controls its periodic pullback. Tested pointwise equality is
enough to transfer the jet, since the test region is open along every finite rotation family. -/
theorem Periods.jetLe_of_lift_eq {o : Lattice} {E : Finset (EdgeOf Lattice)}
    {f : Config Lattice n → 𝕜} {g : Config G n → 𝕜}
    (hu : 0 < u) (hf : Periods.plane.JetLe r u o E f A)
    (he : ∀ q, (∀ e ∈ E.image T.projEdge, ‖T.diff q e‖ < 4 * u) →
      g q = f (fun x => q (T.proj x))) :
    T.JetLe r u (T.proj o) (E.image T.projEdge) g A := by
  obtain ⟨a, ha, hj⟩ := T.jetLe_pullback hu.le hf
  refine ⟨a, ha, ?_⟩
  intro m hm q hq Z hZ
  have heq : (fun z => g (rotateSpins Z z q)) =ᶠ[nhds 0]
      fun z => f (fun x => rotateSpins Z z q (T.proj x)) :=
    (LogSmooth.rotate_good hu q hq m Z).mono fun z hz => he _ hz
  rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hj m hm q hq Z hZ

end SigmaModel
