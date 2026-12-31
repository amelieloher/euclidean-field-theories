module

public import SigmaModel.Proofs.Drift.MapMatching.VertexFamily
import all SigmaModel.Proofs.Drift.MapMatching.LocalVertex

/-!
# Moments of scalar vertex rows, L2304–L2308

A label pattern contributes at the displacement between the two numbered
slots. Absolute summation transfers row sums and affine tests to these
label moments.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

variable {R J : Type} [Fintype J]

private theorem localVertex_row {d : ℕ} (η : J → Lattice)
    (D : DriftTensor d J 2) (w : Fin 2 → Amb d) (x : Lattice) :
    localVertexTensor η D ![0,x] w =
      ∑ U : Fin 2 → J, if x = η (U 1) - η (U 0) then D U w else 0 := by
  classical
  unfold localVertexTensor
  apply Finset.sum_congr rfl
  intro U _
  congr 1
  apply propext
  constructor
  · intro h
    simpa using h 1
  · intro h i
    fin_cases i
    · simp
    · simpa using h

private theorem point_mass_sum {Z : Type} [DecidableEq Z] (x : Z) (b : ℝ) :
    Summable (fun z => if z = x then b else 0) ∧
      (∑' z, if z = x then b else 0) = b := by
  refine ⟨summable_of_ne_finset_zero (s := {x}) (fun z hz => ite_eq_right (by simpa using hz)), ?_⟩
  simp

private theorem localVertex_moment {d : ℕ} (η : J → Lattice)
    (D : DriftTensor d J 2) (w : Fin 2 → Amb d) (H : Lattice → ℝ) :
    Summable (fun x => |H x * localVertexTensor η D ![0,x] w|) ∧
      (∑' x, |H x * localVertexTensor η D ![0,x] w|) ≤
        ∑ U : Fin 2 → J, |H (η (U 1)-η (U 0)) * D U w| ∧
      (∑' x, H x * localVertexTensor η D ![0,x] w) =
        ∑ U : Fin 2 → J, H (η (U 1)-η (U 0)) * D U w := by
  classical
  let b (U : Fin 2 → J) (x : Lattice) :=
    if x = η (U 1)-η (U 0) then H x * D U w else 0
  have hb (U : Fin 2 → J) : Summable (b U) := by
    have he : b U = fun x => if x = η (U 1)-η (U 0)
        then H (η (U 1)-η (U 0)) * D U w else 0 := by
      funext x
      by_cases hx : x = η (U 1)-η (U 0) <;> simp [b,hx]
    rw [he]
    exact (point_mass_sum _ _).1
  have hb₁ (U : Fin 2 → J) :
      (∑' x, b U x) = H (η (U 1)-η (U 0)) * D U w := by
    rw [tsum_eq_single (η (U 1)-η (U 0))]
    · simp [b]
    · intro x hx
      simp [b,hx]
  have hb₂ (U : Fin 2 → J) :
      (∑' x, |b U x|) = |H (η (U 1)-η (U 0)) * D U w| := by
    rw [tsum_eq_single (η (U 1)-η (U 0))]
    · simp [b]
    · intro x hx
      simp [b,hx]
  have he (x : Lattice) : H x * localVertexTensor η D ![0,x] w = ∑ U, b U x := by
    rw [localVertex_row, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    simp only [b, mul_ite, mul_zero]
  have hs : Summable (fun x => ∑ U, |b U x|) := summable_sum fun U _ => (hb U).abs
  have hle (x : Lattice) : |H x * localVertexTensor η D ![0,x] w| ≤ ∑ U, |b U x| := by
    rw [he]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine ⟨hsum,(hsum.tsum_le_tsum hle hs).trans_eq ?_,?_⟩
  · rw [Summable.tsum_finsetSum (fun U _ => (hb U).abs)]
    simp only [hb₂]
  · simp_rw [he]
    rw [Summable.tsum_finsetSum (fun U _ => hb U)]
    simp only [hb₁]

/-- Read a weighted moment of an absolute family of scalar rows. -/
theorem vertex_family_moment {d : ℕ} (a : R → ℝ) (η : R → J → Lattice)
    (D : DriftTensor d J 2) (w : Fin 2 → Amb d) (H : Lattice → ℝ)
    (ha : Summable fun r => |a r| * ∑ U : Fin 2 → J,
      |H (η r (U 1)-η r (U 0)) * D U w|) :
    (∑' x, H x * vertexFamilyTensor a η D ![0,x] w) =
      ∑' r, a r * ∑ U : Fin 2 → J, H (η r (U 1)-η r (U 0)) * D U w := by
  let f (r : R) (x : Lattice) := a r * (H x * localVertexTensor (η r) D ![0,x] w)
  have hsum : Summable (fun p : R × Lattice => |f p.1 p.2|) := by
    apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    have hm (r : R) := localVertex_moment (η r) D w H
    refine ⟨fun r => by simpa only [f, abs_mul] using (hm r).1.mul_left |a r|, ?_⟩
    refine ha.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun r => ?_
    simp only [f, abs_mul, tsum_mul_left]
    simpa only [abs_mul] using mul_le_mul_of_nonneg_left (hm r).2.1 (abs_nonneg (a r))
  have he (x : Lattice) : H x * vertexFamilyTensor a η D ![0,x] w =
      ∑' r, f r x := by
    unfold vertexFamilyTensor
    rw [← tsum_mul_left]
    exact tsum_congr fun r => by dsimp [f]; ring
  simp_rw [he]
  rw [hsum.of_abs.tsum_comm]
  exact tsum_congr fun r => by
    change (∑' x, a r * (H x * localVertexTensor (η r) D ![0,x] w)) = _
    rw [tsum_mul_left, (localVertex_moment (η r) D w H).2.2]

end
end SigmaModel.DriftMapMatching
