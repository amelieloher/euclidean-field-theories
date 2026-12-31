module

public import SigmaModel.Proofs.Step.RestoreExponent.Sums
public import SigmaModel.Proofs.Step.FoldTerm.Projection
public import SigmaModel.Proofs.Tools.Place.Place

/-! Exact sums of the folded counterterms and changes (RestoreExponent, L2114–L2137). -/

public section

namespace SigmaModel

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  (T : Periods G)

omit [Fintype G] in
/-- Projecting a finite graph commutes with its short test. -/
theorem Periods.short_pullback (u : ℝ) (E : Finset (EdgeOf Lattice)) (V : Config G n) :
    T.short (𝕜 := 𝕜) u (E.image T.projEdge) V =
      Periods.plane.short u E (fun x => V (T.proj x)) := by
  unfold Periods.short
  have h : T.Short u (E.image T.projEdge) V ↔
      Periods.plane.Short u E (fun x => V (T.proj x)) := by
    simp only [Periods.Short, Finset.forall_mem_image, T.diff_pullback]
  rw [h]

/-- The masked sum of a folded family equals the sum over its lifted keys.
No injectivity of the projected support or graph is required. -/
theorem Periods.foldTerms_masked_sum (u : ℝ) (F : TermFamily 𝕜 n Lattice)
    (Y : G) (V : Config G n)
    (hF : Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖F (T.lift Y) p.1 p.2 (fun x => V (T.proj x))‖) :
    (∑ P, ∑ E, T.short u E V * T.foldTerms F Y P E V) =
      ∑' p : Finset Lattice × Finset (EdgeOf Lattice),
        Periods.plane.short u p.2 (fun x => V (T.proj x)) *
          F (T.lift Y) p.1 p.2 (fun x => V (T.proj x)) := by
  let k (p : Finset Lattice × Finset (EdgeOf Lattice)) :=
    (p.1.image T.proj, p.2.image T.projEdge)
  let f := fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
    F (T.lift Y) p.1 p.2 (fun x => V (T.proj x))
  let m := fun p : Finset G × Finset (EdgeOf G) => T.short (𝕜 := 𝕜) u p.2 V
  have hm (p : Finset G × Finset (EdgeOf G)) : ‖m p‖ ≤ 1 := by
    unfold m Periods.short
    split <;> simp
  have hf (p : Finset G × Finset (EdgeOf G)) :
      T.foldTerms F Y p.1 p.2 V = ∑' q : {q // k q = p}, f q.1 := by
    let e : {q : Finset Lattice × Finset (EdgeOf Lattice) //
        q.1.image T.proj = p.1 ∧ q.2.image T.projEdge = p.2} ≃ {q // k q = p} :=
      Equiv.subtypeEquivRight (fun _ => by simp [k, Prod.ext_iff])
    exact e.tsum_eq (fun q => f q.1)
  calc
    _ = ∑ p : Finset G × Finset (EdgeOf G), m p * T.foldTerms F Y p.1 p.2 V :=
      (Fintype.sum_prod_type (fun p : Finset G × Finset (EdgeOf G) =>
        m p * T.foldTerms F Y p.1 p.2 V)).symm
    _ = ∑' p : Finset G × Finset (EdgeOf G), m p * T.foldTerms F Y p.1 p.2 V :=
      (tsum_fintype _).symm
    _ = _ := by
      simp only [hf]
      rw [tsum_grouped_mul k f m hF 1 hm]
      apply tsum_congr
      intro p
      rw [← T.short_pullback]

/-- The support sum of a folded change family is the lifted sum. -/
theorem Periods.foldChanges_sum (D : ChangeFamily 𝕜 n Lattice) (Y : G) (V : Config G n)
    (hD : Summable fun P => ‖D (T.lift Y) P (fun x => V (T.proj x))‖) :
    (∑ P, T.foldChanges D Y P V) =
      ∑' P, D (T.lift Y) P (fun x => V (T.proj x)) := by
  calc
    _ = ∑' P, T.foldChanges D Y P V := (tsum_fintype _).symm
    _ = _ := (hD.of_norm.hasSum.tsum_fiberwise (fun P : Finset Lattice =>
      P.image T.proj)).tsum_eq

omit [Fintype G] in
/-- An anchor belongs to the projected ball used for gathering. -/
theorem Periods.anchor_mem_ball (M : ℕ) (Y : G) : Y ∈ T.ball M Y := by
  unfold Periods.ball
  exact Finset.mem_image.mpr ⟨T.lift Y,
    (Tools.mem_plane_ball _ _ _).mpr (by simp [euclNorm]), T.proj_lift Y⟩

end SigmaModel

