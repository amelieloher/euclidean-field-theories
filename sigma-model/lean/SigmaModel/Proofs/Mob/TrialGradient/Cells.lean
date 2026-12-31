module

public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Defs.Mob.Waves

/-! Embedded fine-cell partitions for l.mob.trials/ii, L5533–L5539. -/

public section

namespace SigmaModel.MobTrialGradientProof

open CostTuples

noncomputable section

@[expose] def cellCorner {R s d : ℕ} (a : Site R R) (o : MobOffset d) : Site R R :=
  childSquareCorner a s o

theorem cell_mem {R s d : ℕ} (a : Site R R) (hs : 0 < s) (hR : s * d ≤ R)
    (o : MobOffset d) (x : MobOffset s) :
    mobSite (cellCorner (s := s) a o) x ∈ square a (s * d) :=
  (child_squares hR hs a).1 o |>.1 (mem_square_coords.mpr
    ⟨_, x.1.isLt, _, x.2.isLt, rfl⟩)

@[expose] def cellEquiv {R s d : ℕ} (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s * d ≤ R) : MobOffset d × MobOffset s ≃ (square a (s * d) : Finset _) :=
  Equiv.ofBijective (fun p => ⟨mobSite (cellCorner (s := s) a p.1) p.2,
    cell_mem a hs hR p.1 p.2⟩) (by
    have hh := child_squares hR hs a
    constructor
    · intro x y h
      have he := congrArg Subtype.val h
      change mobSite (cellCorner (s := s) a x.1) x.2 =
        mobSite (cellCorner (s := s) a y.1) y.2 at he
      have hm (z : MobOffset d × MobOffset s) :
          mobSite (cellCorner (s := s) a z.1) z.2 ∈
            square (cellCorner (s := s) a z.1) s :=
        mem_square_coords.mpr ⟨_, z.2.1.isLt, _, z.2.2.isLt, rfl⟩
      have h₁ : x.1 = y.1 := by
        by_contra hn
        exact Finset.disjoint_left.mp (hh.2.1 x.1 y.1 hn) (hm x) (he.symm ▸ hm y)
      apply Prod.ext h₁
      have hR' : s ≤ R := (Nat.le_mul_of_pos_right s hd).trans hR
      exact squareCorner_embedding (cellCorner (s := s) a y.1) hR' (by
        rw [h₁] at he
        exact he)
    · intro x
      obtain ⟨o, ho⟩ := hh.2.2 x x.property
      obtain ⟨i, hi, j, hj, he⟩ := mem_square_coords.mp ho
      exact ⟨(o, ⟨i, hi⟩, ⟨j, hj⟩), Subtype.ext he.symm⟩)

theorem cellEquiv_apply {R s d : ℕ} (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s * d ≤ R) (o : MobOffset d) (x : MobOffset s) :
    (cellEquiv a hs hd hR (o,x) : Site R R) = mobSite (cellCorner (s := s) a o) x := rfl

end

end SigmaModel.MobTrialGradientProof
