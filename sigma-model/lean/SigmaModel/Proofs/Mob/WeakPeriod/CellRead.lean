module

public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-!
# Cell reads for MobCostWeakPeriod
L5385 and L5390–L5398. Read blocks via an equivalence of the finite label sets.
-/

public section

namespace SigmaModel.MobWeakPeriod

open FormCalc

noncomputable section

variable {I κ ι : Type} [Fintype I] [Fintype κ] [Fintype ι] {n : ℕ}

def cellRead (e : I × κ ≃ ι) (i : I) : (ι → Amb n) →L[ℝ] (κ → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (e (i, x))

@[expose] def cellConfig (e : I × κ ≃ ι) (i : I) (q : Config ι n) : Config κ n :=
  fun x => q (e (i, x))

omit [Fintype I] [Fintype κ] [Fintype ι] in
theorem cellRead_ambient (e : I × κ ≃ ι) (i : I) (q : Config ι n) :
    cellRead e i (ambient q) = ambient (cellConfig e i q) := by
  funext x
  rfl

omit [Fintype I] [Fintype κ] [Fintype ι] in
theorem cellRead_frame_same (e : I × κ ≃ ι) (i : I) (q : Config ι n)
    (a : κ × Fin n) :
    cellRead e i (frame q (e (i, a.1), a.2)) = frame (cellConfig e i q) a := by
  classical
  funext x
  change Pi.single (M := fun _ : ι => Amb n) (e (i, a.1))
    (tang (q (e (i, a.1))) (basisVec a.2)) (e (i, x)) =
    Pi.single (M := fun _ : κ => Amb n) a.1 (tang (q (e (i, a.1))) (basisVec a.2)) x
  by_cases h : x = a.1
  · subst x
    simp
  · have he : e (i, x) ≠ e (i, a.1) := fun h' => h (congrArg Prod.snd (e.injective h'))
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne he]

omit [Fintype I] [Fintype κ] [Fintype ι] in
theorem cellRead_frame_other (e : I × κ ≃ ι) {i j : I} (hij : i ≠ j) (q : Config ι n)
    (a : κ × Fin n) :
    cellRead e i (frame q (e (j, a.1), a.2)) = 0 := by
  classical
  funext x
  change Pi.single (M := fun _ : ι => Amb n) (e (j, a.1))
    (tang (q (e (j, a.1))) (basisVec a.2)) (e (i, x)) = 0
  have he : e (i, x) ≠ e (j, a.1) := fun h => hij (congrArg Prod.fst (e.injective h))
  simp [Pi.single_eq_of_ne he]

omit [Fintype I] in
theorem cellDerivative (e : I × κ ≃ ι) (i : I) (y : (κ → Amb n) → Amb n)
    (hy : Differentiable ℝ y) (q : Config ι n) (a : ι × Fin n) :
    fderiv ℝ (y ∘ cellRead e i) (ambient q) (frame q a) =
      fderiv ℝ y (ambient (cellConfig e i q)) (cellRead e i (frame q a)) := by
  rw [fderiv_comp _ (hy _) (cellRead e i).differentiableAt, (cellRead e i).fderiv]
  rfl

/-- Tiling of the torus by squares of side (s), encoded by lifted offsets. -/
def tileEquiv {R s m : ℕ} [NeZero R] (hs : 0 < s) (hm : s * m = R) :
    (MobOffset m × MobOffset s) ≃ Site R R :=
  Equiv.ofBijective (fun p => mobSite (CostTuples.childSquareCorner (0 : Site R R) s p.1) p.2) (by
    have ht := CostTuples.child_squares (R := R) (m := m) (v := s) hm.le hs 0
    have he (p : MobOffset m × MobOffset s) :
        mobSite (CostTuples.childSquareCorner (0 : Site R R) s p.1) p.2 ∈
          square (CostTuples.childSquareCorner (0 : Site R R) s p.1) s :=
      CostTuples.mem_square_coords.mpr
        ⟨_, p.2.1.isLt, _, p.2.2.isLt, rfl⟩
    constructor
    · intro p q hp
      dsimp only at hp
      have hi : p.1 = q.1 := by
        by_contra hne
        exact (Finset.disjoint_left.mp (ht.2.1 p.1 q.1 hne)) (he p) (by rw [hp]; exact he q)
      have hj : p.2 = q.2 := by
        apply CostTuples.squareCorner_embedding (CostTuples.childSquareCorner (0 : Site R R) s p.1)
        · rw [← hm]
          have : 0 < m := by
            have := NeZero.pos R
            by_contra! h
            have : m = 0 := by omega
            simp [this] at hm
            omega
          exact Nat.le_mul_of_pos_right _ this
        · simpa only [← hi, mobSite, CostTuples.squareCorner] using hp
      exact Prod.ext hi hj
    · intro x
      have hx : x ∈ square (0 : Site R R) (s * m) := by
        rw [hm]
        exact CostTuples.mem_square_coords.mpr
          ⟨x.1.val, ZMod.val_lt _, x.2.val, ZMod.val_lt _, by
            simp [CostTuples.squareCorner]⟩
      obtain ⟨i, hi⟩ := ht.2.2 x hx
      obtain ⟨u, hu, v, hv, he⟩ := CostTuples.mem_square_coords.mp hi
      exact ⟨(i, ⟨u, hu⟩, ⟨v, hv⟩), he.symm⟩)

theorem tileEquiv_apply {R s m : ℕ} [NeZero R] (hs : 0 < s) (hm : s * m = R)
    (i : MobOffset m) (x : MobOffset s) :
    tileEquiv hs hm (i, x) = mobSite (CostTuples.childSquareCorner (0 : Site R R) s i) x := by
  rfl

end

end SigmaModel.MobWeakPeriod

