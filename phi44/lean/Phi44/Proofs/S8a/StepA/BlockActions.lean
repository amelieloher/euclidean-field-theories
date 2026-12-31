module

public import Phi44.Defs.S7.Reference
import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Block geometry for lattice symmetries

Translations, coordinate permutations and one-coordinate reflections
act compatibly on the centered blocks (paper lines 280 and 839).
-/

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

-- The proof uses the same reduction modulo the fine side as
-- `Phi44.Proofs.S7.Ref.ProfileTranslation`.
omit [NeZero b] in
private theorem stepA_scale_add (u v : TorusSite N) :
    scaleSite b (u + v) = scaleSite b u + scaleSite b v := by
  funext k
  have hh : ((u k + v k).val : ZMod N) = (((u k).val + (v k).val : ℕ) : ZMod N) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((u k + v k).val : ℤ) (((u k).val + (v k).val : ℕ) : ℤ) N).mp
    (by simpa only [Int.cast_natCast] using hh)
  have he : (((u k).val + (v k).val : ℕ) : ℤ) = ((u k + v k).val : ℤ) + (N : ℤ) * l := by
    linarith only [hl]
  have hc := congrArg (fun z : ℤ => ((z * (b : ℤ) : ℤ) : ZMod (b * N))) he
  simp only [add_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hc
  have hz : (N : ZMod (b * N)) * (l : ZMod (b * N)) * (b : ZMod (b * N)) = 0 := by
    rw [show (N : ZMod (b * N)) * (l : ZMod (b * N)) * (b : ZMod (b * N)) =
      (((b * N : ℕ) : ZMod (b * N))) * (l : ZMod (b * N)) by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  rw [hz, add_zero] at hc
  simp only [scaleSite, Pi.add_apply, Nat.cast_mul]
  simpa only [Nat.cast_add, add_mul, Pi.add_apply] using hc.symm

omit [NeZero b] [NeZero N] in
private theorem stepA_scale_zero : scaleSite b (0 : TorusSite N) = 0 := by
  funext k
  simp only [scaleSite, Pi.zero_apply, ZMod.val_zero, zero_mul, Nat.cast_zero]

omit [NeZero b] in
private theorem stepA_scale_neg (y : TorusSite N) : scaleSite b (-y) = -scaleSite b y := by
  apply eq_neg_of_add_eq_zero_right
  rw [← stepA_scale_add, add_neg_cancel, stepA_scale_zero]

omit [NeZero b] in
/-- A coarse translation moves the block by the corresponding fine translation. -/
public theorem stepA_block_translate (a y : TorusSite N) (x : TorusSite (b * N)) :
    blockAvg b N (y + a) (x + scaleSite b a) = blockAvg b N y x := by
  have hd : torusDistInf (x + scaleSite b a) (scaleSite b (y + a)) =
      torusDistInf x (scaleSite b y) := by
    simp only [torusDistInf, stepA_scale_add, Pi.add_apply, cdist, add_sub_add_right_eq_sub]
  simp only [blockAvg, Matrix.of_apply, inBlock, hd]

omit [NeZero b] [NeZero N] in
/-- Coordinate permutations preserve block membership. -/
public theorem stepA_block_permute (σ : Equiv.Perm (Fin 4))
    (y : TorusSite N) (x : TorusSite (b * N)) :
    blockAvg b N (y ∘ σ) (x ∘ σ) = blockAvg b N y x := by
  have hs : scaleSite b (y ∘ σ) = scaleSite b y ∘ σ := rfl
  have hd : torusDistInf (x ∘ σ) (scaleSite b y ∘ σ) = torusDistInf x (scaleSite b y) := by
    unfold torusDistInf
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun k => cdist (x k) (scaleSite b y k))
        (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have h := Finset.le_sup (f := fun k => cdist ((x ∘ σ) k) ((scaleSite b y ∘ σ) k))
        (Finset.mem_univ (σ.symm i))
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  simp only [blockAvg, Matrix.of_apply, inBlock, hs, hd]

/-- The reflection of one coordinate as a permutation of the sites. -/
@[expose] public def stepA_reflect (k : Fin 4) (x : TorusSite N) : TorusSite N :=
  Function.update x k (-x k)

omit [NeZero N] in
public theorem stepA_reflect_involutive (k : Fin 4) :
    Function.Involutive (stepA_reflect (N := N) k) := by
  intro x
  funext j
  by_cases hj : j = k
  · subst j
    simp [stepA_reflect]
  · simp [stepA_reflect, Function.update_of_ne hj]

omit [NeZero b] in
private theorem stepA_scale_reflect (k : Fin 4) (y : TorusSite N) :
    scaleSite b (stepA_reflect k y) = stepA_reflect k (scaleSite b y) := by
  funext j
  by_cases hj : j = k
  · subst j
    have hh := congrFun (stepA_scale_neg (b := b) y) k
    simpa only [scaleSite, stepA_reflect, Function.update_self, Pi.neg_apply] using hh
  · simp only [scaleSite, stepA_reflect, Function.update_of_ne hj]

private theorem stepA_cdist_reflect {q : ℕ} [NeZero q] (a c : ZMod q) :
    cdist (-a) (-c) = cdist a c := by
  rw [convex_cdist_eq, convex_cdist_eq, neg_sub_neg, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- Reflecting the block center and the fine site in the same coordinate
preserves the block coefficient. -/
public theorem stepA_block_reflect (k : Fin 4) (y : TorusSite N) (x : TorusSite (b * N)) :
    blockAvg b N (stepA_reflect k y) (stepA_reflect k x) = blockAvg b N y x := by
  have hd : torusDistInf (stepA_reflect k x) (stepA_reflect k (scaleSite b y)) =
      torusDistInf x (scaleSite b y) := by
    unfold torusDistInf
    refine congrArg (Finset.univ.sup) (funext fun j => ?_)
    by_cases hj : j = k
    · subst j
      simp only [stepA_reflect, Function.update_self, stepA_cdist_reflect]
    · simp only [stepA_reflect, Function.update_of_ne hj]
  simp only [blockAvg, Matrix.of_apply, inBlock, stepA_scale_reflect, hd]

end Phi44.Proofs
