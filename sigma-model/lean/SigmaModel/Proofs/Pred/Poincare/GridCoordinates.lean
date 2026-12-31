module

public import SigmaModel.Statements.Pred.Forms
public import SigmaModel.Proofs.Compact.GridFacts.Intervals

/-! Coordinates of finite and lifted rectangular blocks, P2:L2398. -/

public section

namespace SigmaModel.Pred.Poincare

open Compact CompactGridFacts

noncomputable section

@[expose] def axisPoint (g : Grid) (y : ZMod g.coarse) (k : ℕ) : ℕ :=
  axisStart g.L g.remainder y.val + k

theorem axisPoint_lt (g : Grid) (hg : g.Legal) (y : ZMod g.coarse)
    {k : ℕ} (hk : k < g.width y.val) : axisPoint g y k < g.fine := by
  have h := (start_strict (L := g.L) (r := g.remainder) (by have := hg.2.1; omega)).monotone
    (show y.val + 1 ≤ g.coarse from y.val_lt)
  rw [axisStart_end hg, start_succ] at h
  unfold axisPoint
  omega

theorem axisPoint_index (g : Grid) (hg : g.Legal) (y : ZMod g.coarse)
    {k : ℕ} (hk : k < g.width y.val) : axisIndex g.L g.remainder (axisPoint g y k) = y.val := by
  apply axisIndex_eq (by have := hg.2.1; omega)
  · unfold axisPoint; omega
  · rw [start_succ]; unfold axisPoint; omega

@[expose] def torusPoint (g : Grid) (Y : g.Y) (i j : ℕ) : g.X :=
  (axisPoint g Y.1 i, axisPoint g Y.2 j)

theorem torusPoint_index (g : Grid) (hg : g.Legal) (Y : g.Y)
    {i j : ℕ} (hi : i < g.width Y.1.val) (hj : j < g.width Y.2.val) :
    g.index (torusPoint g Y i j) = Y := by
  simp only [Grid.index, torusPoint, ZMod.val_natCast_of_lt (axisPoint_lt g hg Y.1 hi),
    ZMod.val_natCast_of_lt (axisPoint_lt g hg Y.2 hj),
    axisPoint_index g hg Y.1 hi, axisPoint_index g hg Y.2 hj, ZMod.natCast_zmod_val]

theorem torusPoint_repr (g : Grid) (hg : g.Legal) (x : g.X) :
    ∃ i < g.width (g.index x).1.val, ∃ j < g.width (g.index x).2.val,
      torusPoint g (g.index x) i j = x := by
  have h₁ := partition_index g hg x 0
  have h₂ := partition_index g hg x 1
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false] at h₁ h₂
  rw [start_succ] at h₁ h₂
  refine ⟨x.1.val - axisStart g.L g.remainder (g.index x).1.val, by omega,
    x.2.val - axisStart g.L g.remainder (g.index x).2.val, by omega, ?_⟩
  unfold torusPoint axisPoint
  congr 1
  · rw [Nat.add_sub_of_le h₁.1, ZMod.natCast_zmod_val]
  · rw [Nat.add_sub_of_le h₂.1, ZMod.natCast_zmod_val]

@[expose] def torusEquiv (g : Grid) (hg : g.Legal) :
    (Σ Y : g.Y, Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) ≃ g.X :=
  Equiv.ofBijective (fun p => torusPoint g p.1 p.2.1.val p.2.2.val) (by
    constructor
    · rintro ⟨Y, i,j⟩ ⟨Z,k,l⟩ h
      change torusPoint g Y i j = torusPoint g Z k l at h
      have hYZ : Y = Z := by
        rw [← torusPoint_index g hg Y i.isLt j.isLt, h,
          torusPoint_index g hg Z k.isLt l.isLt]
      subst Z
      have h₁ := congrArg (fun x : g.X => x.1.val) h
      have h₂ := congrArg (fun x : g.X => x.2.val) h
      change (axisPoint g Y.1 i : ZMod g.fine).val =
        (axisPoint g Y.1 k : ZMod g.fine).val at h₁
      change (axisPoint g Y.2 j : ZMod g.fine).val =
        (axisPoint g Y.2 l : ZMod g.fine).val at h₂
      rw [ZMod.val_natCast_of_lt (axisPoint_lt g hg _ i.isLt),
        ZMod.val_natCast_of_lt (axisPoint_lt g hg _ k.isLt)] at h₁
      rw [ZMod.val_natCast_of_lt (axisPoint_lt g hg _ j.isLt),
        ZMod.val_natCast_of_lt (axisPoint_lt g hg _ l.isLt)] at h₂
      unfold axisPoint at h₁ h₂
      have hi : i = k := Fin.ext (by omega)
      have hj : j = l := Fin.ext (by omega)
      subst k; subst l; rfl
    · intro x
      obtain ⟨i, hi, j, hj, he⟩ := torusPoint_repr g hg x
      exact ⟨⟨g.index x, ⟨i,hi⟩, ⟨j,hj⟩⟩, he⟩)

theorem torusEquiv_apply (g : Grid) (hg : g.Legal) (Y : g.Y)
    (p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) :
    torusEquiv g hg ⟨Y,p⟩ = torusPoint g Y p.1.val p.2.val := rfl

theorem torusPoint_succ₀ (g : Grid) (Y : g.Y) (i j : ℕ) :
    torusPoint g Y (i+1) j = torusPoint g Y i j + step g.fine g.fine 0 := by
  simp [torusPoint, axisPoint, step, Nat.cast_add, add_assoc]

theorem torusPoint_succ₁ (g : Grid) (Y : g.Y) (i j : ℕ) :
    torusPoint g Y i (j+1) = torusPoint g Y i j + step g.fine g.fine 1 := by
  simp [torusPoint, axisPoint, step, Nat.cast_add, add_assoc]

@[expose] def axisPlanePoint (g : Grid) (Y : ℤ) (k : ℕ) : ℤ :=
  (g.fine : ℤ) * (Y / (g.coarse : ℤ)) + (axisPoint g (Y : ZMod g.coarse) k : ℤ)

@[expose] def planePoint (g : Grid) (Y : Lattice) (i j : ℕ) : Lattice :=
  ![axisPlanePoint g (Y 0) i, axisPlanePoint g (Y 1) j]

@[expose] def coarseResidue (g : Grid) (Y : Lattice) : g.Y :=
  ((Y 0 : ZMod g.coarse), (Y 1 : ZMod g.coarse))

theorem axisPlanePoint_cast (g : Grid) (Y : ℤ) (k : ℕ) :
    (axisPlanePoint g Y k : ZMod g.fine) = (axisPoint g (Y : ZMod g.coarse) k : ℕ) := by
  simp [axisPlanePoint]

private theorem axisPlanePoint_index (g : Grid) (hg : g.Legal) (Y : ℤ) {k : ℕ}
    (hk : k < g.width (Y : ZMod g.coarse).val) : g.liftAxis (axisPlanePoint g Y k) = Y := by
  have hf : (g.fine : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne g.fine
  have hp := axisPoint_lt g hg (Y : ZMod g.coarse) hk
  have hdiv : (axisPoint g (Y : ZMod g.coarse) k : ℤ) / (g.fine : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hp)
  have hmod : (axisPoint g (Y : ZMod g.coarse) k : ℤ) % (g.fine : ℤ) =
      (axisPoint g (Y : ZMod g.coarse) k : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hp)
  unfold axisPlanePoint Grid.liftAxis
  rw [Int.mul_add_ediv_left _ _ hf, Int.mul_add_emod_self_left, hdiv, hmod, Int.toNat_natCast,
    add_zero, axisPoint_index g hg _ hk, ZMod.val_intCast]
  linarith [Int.ediv_mul_add_emod Y (g.coarse : ℤ)]

theorem planePoint_index (g : Grid) (hg : g.Legal) (Y : Lattice) {i j : ℕ}
    (hi : i < g.width (coarseResidue g Y).1.val)
    (hj : j < g.width (coarseResidue g Y).2.val) :
    g.liftIndex (planePoint g Y i j) = Y := by
  funext μ
  fin_cases μ
  · exact axisPlanePoint_index g hg _ hi
  · exact axisPlanePoint_index g hg _ hj

private theorem axisPlanePoint_repr (g : Grid) (hg : g.Legal) (x : ℤ) :
    ∃ k < g.width (g.liftAxis x : ZMod g.coarse).val,
      axisPlanePoint g (g.liftAxis x) k = x := by
  let z := (x : ZMod g.fine)
  have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  have hmod : (x % (g.fine : ℤ)).toNat = z.val := by
    have hz : (z.val : ℤ) = x % (g.fine : ℤ) := ZMod.val_intCast x
    omega
  let y := axisIndex g.L g.remainder z.val
  have hy : y < g.coarse := axisIndex_lt hg z.val_lt
  have hcast : (g.liftAxis x : ZMod g.coarse) = (y : ZMod g.coarse) := by
    simp [Grid.liftAxis, hmod, y]
  have hval : (g.liftAxis x : ZMod g.coarse).val = y := by
    rw [hcast, ZMod.val_natCast_of_lt hy]
  have hdiv : g.liftAxis x / (g.coarse : ℤ) = x / (g.fine : ℤ) := by
    have hcoarse : (g.coarse : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne g.coarse
    have hzero : (y : ℤ) / (g.coarse : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hy)
    unfold Grid.liftAxis
    rw [hmod, ← show y = axisIndex g.L g.remainder z.val from rfl, mul_comm,
      Int.mul_add_ediv_left _ _ hcoarse, hzero, add_zero]
  have h := axisIndex_interval (L := g.L) (r := g.remainder) (x := z.val)
    (by have := hg.2.1; omega)
  change axisStart g.L g.remainder y ≤ z.val ∧
    z.val < axisStart g.L g.remainder (y+1) at h
  rw [start_succ] at h
  refine ⟨z.val - axisStart g.L g.remainder y, by rw [hval]; omega, ?_⟩
  unfold axisPlanePoint axisPoint
  rw [hdiv, hval, Nat.add_sub_of_le h.1]
  have hz : (z.val : ℤ) = x % (g.fine : ℤ) := ZMod.val_intCast x
  rw [hz]
  linarith [Int.ediv_mul_add_emod x (g.fine : ℤ)]

@[expose] def planeEquiv (g : Grid) (hg : g.Legal) :
    (Σ Y : Lattice, Fin (g.width (coarseResidue g Y).1.val) ×
      Fin (g.width (coarseResidue g Y).2.val)) ≃ Lattice :=
  Equiv.ofBijective (fun p => planePoint g p.1 p.2.1.val p.2.2.val) (by
    constructor
    · rintro ⟨Y,i,j⟩ ⟨Z,k,l⟩ h
      change planePoint g Y i j = planePoint g Z k l at h
      have hYZ : Y = Z := by
        rw [← planePoint_index g hg Y i.isLt j.isLt, h,
          planePoint_index g hg Z k.isLt l.isLt]
      subst Z
      have h₁ := congrFun h 0
      have h₂ := congrFun h 1
      simp only [planePoint, Matrix.cons_val_zero, Matrix.cons_val_one, axisPlanePoint,
        axisPoint, Nat.cast_add] at h₁ h₂
      have hi : i = k := Fin.ext (by exact_mod_cast (by linarith : (i.val : ℤ) = k.val))
      have hj : j = l := Fin.ext (by exact_mod_cast (by linarith : (j.val : ℤ) = l.val))
      subst k; subst l; rfl
    · intro x
      obtain ⟨i, hi, he₁⟩ := axisPlanePoint_repr g hg (x 0)
      obtain ⟨j, hj, he₂⟩ := axisPlanePoint_repr g hg (x 1)
      refine ⟨⟨g.liftIndex x, ⟨i,hi⟩, ⟨j,hj⟩⟩, ?_⟩
      funext μ
      fin_cases μ <;> assumption)

theorem planeEquiv_apply (g : Grid) (hg : g.Legal) (Y : Lattice)
    (p : Fin (g.width (coarseResidue g Y).1.val) ×
      Fin (g.width (coarseResidue g Y).2.val)) :
    planeEquiv g hg ⟨Y,p⟩ = planePoint g Y p.1.val p.2.val := rfl

theorem planePoint_succ₀ (g : Grid) (Y : Lattice) (i j : ℕ) :
    planePoint g Y (i+1) j = planePoint g Y i j + unitStep 0 := by
  funext μ
  fin_cases μ <;> simp [planePoint, axisPlanePoint, axisPoint, unitStep, Nat.cast_add, add_assoc]

theorem planePoint_succ₁ (g : Grid) (Y : Lattice) (i j : ℕ) :
    planePoint g Y i (j+1) = planePoint g Y i j + unitStep 1 := by
  funext μ
  fin_cases μ <;> simp [planePoint, axisPlanePoint, axisPoint, unitStep, Nat.cast_add, add_assoc]

end

end SigmaModel.Pred.Poincare






