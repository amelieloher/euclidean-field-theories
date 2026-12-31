module

public import SigmaModel.Proofs.Moves.FineMatch.Squares

/-!
# Neighbourhoods under a lift of offsets (for `BlockFineMatch`, P2:L973–978)

The bijection argument adapts `Proofs/Stiff/GluedFineMatch/Proof.lean` in this repository.
-/

public section

namespace SigmaModel.BlockFineMatch

open Compact FineMatch

/-- If an injective map transports every offset about the changed sites through the given radius,
it identifies the two neighbourhoods and their changed sets. -/
theorem neighbourhood_equiv {R R' : ℕ} [NeZero R] [NeZero R'] {D : Site R R → Prop}
    (f : Subtype D ↪ Site R' R') (F : Finset (Site R R)) (r : ℕ) {σ : Fin 2 → ℤ}
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hdom : ∀ x : neighbourhood F r, D x.val)
    (hmove : ∀ (y x : Subtype D) (v : ℤ × ℤ), y.val ∈ F →
      v.1.natAbs + v.2.natAbs ≤ r → x.val = y.val + offs R v →
      f x = f y + offs R' (turn σ v)) :
    ∃ (F' : Finset (Site R' R')) (e : neighbourhood F r ≃ neighbourhood F' r),
      (∀ x, (e x).val = f ⟨x.val, hdom x⟩) ∧ ∀ x, x.val ∈ F ↔ (e x).val ∈ F' := by
  let hF (y : F) : D y.val := hdom ⟨y.val, mem_nbhd.mpr ⟨y.val, y.2, by simp [siteDist]⟩⟩
  let F' := F.attach.image (fun y => f ⟨y.val, hF y⟩)
  have hF' (w) : w ∈ F' ↔ ∃ y : F, f ⟨y.val, hF y⟩ = w := by simp [F']
  have hlen (v : ℤ × ℤ) :
      (turn σ v).1.natAbs + (turn σ v).2.natAbs = v.1.natAbs + v.2.natAbs := by
    rw [natAbs_turn_fst hσ, natAbs_turn_snd hσ]
  have himage (x : neighbourhood F r) : f ⟨x.val, hdom x⟩ ∈ neighbourhood F' r := by
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.2
    obtain ⟨v, hv, _, _, he⟩ := exists_offs x.val y
    rw [hmove ⟨y, hF ⟨y, hy⟩⟩ ⟨x.val, hdom x⟩ v hy (hv.le.trans hd) he]
    refine mem_nbhd.mpr ⟨_, (hF' _).2 ⟨⟨y, hy⟩, rfl⟩, (siteDist_add_offs_le _ _).trans ?_⟩
    rwa [hlen, hv]
  let lift (x : neighbourhood F r) : neighbourhood F' r := ⟨f ⟨x.val, hdom x⟩, himage x⟩
  have hinj : Function.Injective lift := fun _ _ h =>
    Subtype.ext (congrArg (fun y : Subtype D => y.val) (f.injective (congrArg Subtype.val h)))
  have hsurj : Function.Surjective lift := by
    intro z
    obtain ⟨w, hw, hd⟩ := mem_nbhd.mp z.2
    obtain ⟨y, rfl⟩ := (hF' w).mp hw
    obtain ⟨v, hv, _, _, he⟩ := exists_offs z.val (f ⟨y.val, hF y⟩)
    have hv' : (turn σ v).1.natAbs + (turn σ v).2.natAbs ≤ r := by rwa [hlen, hv]
    let x : neighbourhood F r :=
      ⟨y.val + offs R (turn σ v), mem_nbhd.mpr ⟨y.val, y.2, (siteDist_add_offs_le _ _).trans hv'⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    change f ⟨x.val, hdom x⟩ = z.val
    rw [hmove ⟨y.val, hF y⟩ ⟨x.val, hdom x⟩ (turn σ v) y.2 hv' rfl, turn_turn hσ, ← he]
  refine ⟨F', Equiv.ofBijective lift ⟨hinj, hsurj⟩, fun _ => rfl, fun x => ?_⟩
  change x.val ∈ F ↔ f ⟨x.val, hdom x⟩ ∈ F'
  rw [hF']
  constructor
  · exact fun hx => ⟨⟨x.val, hx⟩, rfl⟩
  · rintro ⟨y, hy⟩
    have he := congrArg Subtype.val (f.injective hy)
    exact he ▸ y.2

end SigmaModel.BlockFineMatch
