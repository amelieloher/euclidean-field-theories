module

public import SigmaModel.Defs.Cost.Path
public import SigmaModel.Proofs.Cost.LabelTwo.Geometry
public import SigmaModel.Proofs.Cost.TraceLow.Geometry

/-!
# Microscopic descendants and spatial averages (L5041, L5074–L5079)

The successive projections are constant on the cells of their current level.
-/

public section

namespace SigmaModel.CostPathLength

open scoped Matrix
open Classical

variable {X : TorusChain} {g : ℕ → StepGrid}

/-- The ancestor map, with the level indexed by k rather than 0 + k. -/
@[expose] def ancestorAt (X : TorusChain) (g : ℕ → StepGrid) (k : ℕ) (x : X.Grp 0) : X.Grp k :=
  cast (congrArg X.Grp (Nat.zero_add k)) (X.liftAncestor g 0 k x)

theorem ancestorSpin_eq {n J : ℕ} (ω : X.LocHistory J n) {k : ℕ} (hk : k ≤ J)
    (x : X.Grp 0) :
    costAncestorSpin g ω k x = ω ⟨k, Nat.lt_succ_of_le hk⟩ (ancestorAt X g k x) := by
  unfold costAncestorSpin
  have key (r : ℕ) (hr : r ≤ J) (he : r = k) :
      ω ⟨r, Nat.lt_succ_of_le hr⟩ (ancestorAt X g r x) =
        ω ⟨k, Nat.lt_succ_of_le hk⟩ (ancestorAt X g k x) := by
    subst r
    rfl
  exact key _ (min_le_right ..) (min_eq_left hk)

theorem ancestorAt_zero (x : X.Grp 0) : ancestorAt X g 0 x = x := by
  simp [ancestorAt, TorusChain.liftAncestor, ancestor, Periods.proj_lift]

section Ordinary

variable {φ : ℝ → ℝ} {L J : ℕ}
local notation "G" => fun _ : ℕ => ordinaryGrid φ L

theorem ancestorAt_project (hL : 0 < L) (hX : X.IsCompatible G J)
    {k : ℕ} (hk : k ≤ J) (z : Lattice) :
    ancestorAt X G k ((X.per 0).proj z) = (X.per k).proj (ancestor G 0 z k) := by
  unfold ancestorAt
  rw [LiftBandFine.ancestor_project hL hX 0 k (by simpa using hk)]
  have hc (i j : ℕ) (h : i = j) (v : Lattice) :
      cast (congrArg X.Grp h) ((X.per i).proj v) = (X.per j).proj v := by
    subst j
    rfl
  exact hc _ _ (Nat.zero_add k) _

theorem ancestorAt_add (hL : 0 < L) (hX : X.IsCompatible G J)
    (l h : ℕ) (hk : l + h ≤ J) (x : X.Grp 0) :
    ancestorAt X G (l + h) x = X.liftAncestor G l h (ancestorAt X G l x) := by
  conv_lhs => rw [← (X.per 0).proj_lift x]
  conv_rhs => rw [← (X.per 0).proj_lift x]
  rw [ancestorAt_project hL hX hk, ancestorAt_project hL hX (by omega : l ≤ J),
    LiftBandFine.ancestor_project hL hX l h hk, LiftBandFine.ancestor_add]
  rw [Nat.zero_add]

theorem sum_ancestorAt (hL : 0 < L) (hX : X.IsCompatible G J) {k : ℕ} (hk : k ≤ J)
    (f : X.Grp k → ℝ) :
    ∑ x : X.Grp 0, f (ancestorAt X G k x) = (L : ℝ) ^ (2 * k) * ∑ y, f y := by
  have h := LiftBandFine.sum_ancestor hL hX 0 k (by simpa using hk)
    (fun y => f (cast (congrArg X.Grp (Nat.zero_add k)) y))
  change _ = _ at h
  rw [show (∑ y : X.Grp (0 + k), f (cast (congrArg X.Grp (Nat.zero_add k)) y)) =
    ∑ y : X.Grp k, f y by
      exact Fintype.sum_equiv (Equiv.cast (congrArg X.Grp (Nat.zero_add k))) _ _
        (fun _ => rfl)] at h
  exact h

theorem fibre_card (hL : 0 < L) (hX : X.IsCompatible G J) (l h : ℕ)
    (hk : l + h ≤ J) (y : X.Grp (l + h)) :
    (((Finset.univ.filter (fun x : X.Grp l => X.liftAncestor G l h x = y)).card : ℕ) : ℝ) =
      (L : ℝ) ^ (2 * h) := by
  classical
  have h := LiftBandFine.sum_ancestor hL hX l h hk (fun z => if z = y then (1 : ℝ) else 0)
  simpa [Finset.sum_filter] using h

theorem fibre_nonempty (hL : 0 < L) (hX : X.IsCompatible G J) (l h : ℕ)
    (hk : l + h ≤ J) (y : X.Grp (l + h)) :
    (Finset.univ.filter (fun x : X.Grp l => X.liftAncestor G l h x = y)).Nonempty := by
  classical
  apply Finset.card_pos.mp
  have hc := fibre_card hL hX l h hk y
  have hpos : 0 < (L : ℝ) ^ (2 * h) := by positivity
  exact_mod_cast hpos.trans_eq hc.symm

end Ordinary

section Square

variable {φ : ℝ → ℝ} {L J : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "G" => fun _ : ℕ => ordinaryGrid φ L

/-- A supported cell union is saturated by every finer ancestor map. -/
theorem saturation (hL : 0 < L) (hX : (X).IsCompatible G J)
    {k m : ℕ} (hk : k ≤ m) (hm : m ≤ J) (S : Finset ((X).Grp 0))
    (hS : ∀ x ∈ S, costCellOf 0 (L ^ m) x ⊆ S)
    {x y : (X).Grp 0} (he : ancestorAt X G k x = ancestorAt X G k y) (hx : x ∈ S) :
    y ∈ S := by
  have he' : (X).liftAncestor G 0 k x = (X).liftAncestor G 0 k y :=
    (Equiv.cast (congrArg (X).Grp (Nat.zero_add k))).injective he
  have hm' := CostLabelTwo.owner_nested hL hX hk hm he'
  apply hS x hx
  have hd : L ^ m ∣ t 0 := ⟨t m, CostLabelTwo.side_eq hX hm⟩
  rw [← CostTraceLow.costCell_eq_costCellOf hd,
    ← CostLabelTwo.blockSquare_eq_costCell hL hX hm x,
    CostLabelTwo.mem_blockSquare hL hX hm]
  exact hm'.symm

end Square

section Finite

variable {I K : Type*} [Fintype I] [Fintype K]

/-- Replace the sum over children by the sum of their parent averages. -/
theorem sum_parent_average (a : I → K) (m : ℝ) (hm : 0 < m)
    (F : I → ℝ) (A : K → ℝ) :
    (∑ x, F x * A (a x)) =
      m * ∑ y, (m⁻¹ * ∑ x ∈ Finset.univ.filter (fun x => a x = y), F x) * A y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ a]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have he : ∀ x ∈ Finset.univ.filter (fun x => a x = y), F x * A (a x) = F x * A y := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
  field_simp

end Finite

section Average

variable {φ : ℝ → ℝ} {L J : ℕ}
local notation "G" => fun _ : ℕ => ordinaryGrid φ L

/-- A sum over a union of coarse cells is unchanged by taking parent averages
of a function read at a finer level. -/
theorem microscopic_parent_average (hL : 0 < L) (hX : X.IsCompatible G J)
    (l h : ℕ) (hk : l + h ≤ J) (S : Finset (X.Grp 0))
    (hS : ∀ x y, ancestorAt X G (l + h) x = ancestorAt X G (l + h) y →
      x ∈ S → y ∈ S)
    (F : X.Grp l → ℝ) :
    (∑ x ∈ S, F (ancestorAt X G l x)) =
      ∑ x ∈ S, ((L : ℝ) ^ (2 * h))⁻¹ *
        ∑ y ∈ Finset.univ.filter (fun y : X.Grp l =>
          X.liftAncestor G l h y = ancestorAt X G (l + h) x), F y := by
  let T := S.image (ancestorAt X G (l + h))
  let A : X.Grp (l + h) → ℝ := fun z => if z ∈ T then 1 else 0
  have hχ (x : X.Grp 0) : ancestorAt X G (l + h) x ∈ T ↔ x ∈ S := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      exact hS y x he hy
    · exact Finset.mem_image_of_mem _
  have hs (f : X.Grp 0 → ℝ) :
      (∑ x ∈ S, f x) = ∑ x, f x * A (ancestorAt X G (l + h) x) := by
    simp only [A, hχ, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [hs, hs]
  conv_lhs => simp only [ancestorAt_add hL hX l h hk]
  rw [sum_ancestorAt hL hX (by omega : l ≤ J)
    (fun y => F y * A (X.liftAncestor G l h y))]
  rw [sum_ancestorAt hL hX hk (fun z =>
    (((L : ℝ) ^ (2 * h))⁻¹ * ∑ y ∈ Finset.univ.filter (fun y =>
      X.liftAncestor G l h y = z), F y) * A z)]
  rw [sum_parent_average (X.liftAncestor G l h) ((L : ℝ) ^ (2 * h))
    (by positivity) F A]
  rw [← mul_assoc, ← pow_add, show 2 * l + 2 * h = 2 * (l + h) by omega]

end Average

end SigmaModel.CostPathLength
