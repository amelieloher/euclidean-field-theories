module

public import SigmaModel.Defs.Step.Restore

/-! Absolute differences survive folding of the counterterms and mask
changes (L7021–L7027, L7071). -/

public section

namespace SigmaModel

variable {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜] {n : ℕ}

/-- A folded counterterm difference is bounded by the absolute difference
of the entire anchor row on the plane. -/
theorem Periods.foldTerms_sub_le (T : Periods G) (F H : TermFamily 𝕜 n Lattice)
    (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n)
    (hF : Summable fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖F (T.lift Y) k.1 k.2 (fun x => V (T.proj x))‖)
    (hH : Summable fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖H (T.lift Y) k.1 k.2 (fun x => V (T.proj x))‖) :
    ‖T.foldTerms F Y P E V - T.foldTerms H Y P E V‖ ≤
      ∑' k : Finset Lattice × Finset (EdgeOf Lattice),
        ‖F (T.lift Y) k.1 k.2 (fun x => V (T.proj x)) -
          H (T.lift Y) k.1 k.2 (fun x => V (T.proj x))‖ := by
  classical
  let f := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
    F (T.lift Y) k.1 k.2 (fun x => V (T.proj x))
  let g := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
    H (T.lift Y) k.1 k.2 (fun x => V (T.proj x))
  let S := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
    k.1.image T.proj = P ∧ k.2.image T.projEdge = E
  have hd : Summable fun k => ‖f k - g k‖ :=
    (hF.add hH).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  unfold Periods.foldTerms
  change ‖(∑' k : {k // S k}, f k) - (∑' k : {k // S k}, g k)‖ ≤ _
  rw [← (hF.subtype S).of_norm.tsum_sub (hH.subtype S).of_norm]
  exact (norm_tsum_le_tsum_norm (hd.subtype S)).trans
    ((hd.subtype S).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hd)

/-- The same estimate for the mask-change list indexed by supports alone. -/
theorem Periods.foldChanges_sub_le (T : Periods G) (F H : ChangeFamily 𝕜 n Lattice)
    (Y : G) (P : Finset G) (V : Config G n)
    (hF : Summable fun Q => ‖F (T.lift Y) Q (fun x => V (T.proj x))‖)
    (hH : Summable fun Q => ‖H (T.lift Y) Q (fun x => V (T.proj x))‖) :
    ‖T.foldChanges F Y P V - T.foldChanges H Y P V‖ ≤
      ∑' Q, ‖F (T.lift Y) Q (fun x => V (T.proj x)) -
        H (T.lift Y) Q (fun x => V (T.proj x))‖ := by
  classical
  let f := fun Q => F (T.lift Y) Q (fun x => V (T.proj x))
  let g := fun Q => H (T.lift Y) Q (fun x => V (T.proj x))
  let S := fun Q : Finset Lattice => Q.image T.proj = P
  have hd : Summable fun Q => ‖f Q - g Q‖ :=
    (hF.add hH).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  unfold Periods.foldChanges
  change ‖(∑' Q : {Q // S Q}, f Q) - (∑' Q : {Q // S Q}, g Q)‖ ≤ _
  rw [← (hF.subtype S).of_norm.tsum_sub (hH.subtype S).of_norm]
  exact (norm_tsum_le_tsum_norm (hd.subtype S)).trans
    ((hd.subtype S).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hd)

end SigmaModel
