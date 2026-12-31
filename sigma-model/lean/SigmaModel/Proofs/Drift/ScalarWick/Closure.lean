module

public import SigmaModel.Proofs.Drift.MapFolding.RootedDiagram
import SigmaModel.Proofs.Drift.MapFolding.UniformDiagramFamily
import Mathlib.Tactic.Abel

/-!
# Scalar Wick diagrams, L2238–2241
The absolute anchor is free when there are no external slots.
-/

public section

open Finset
namespace SigmaModel.DriftScalarWick
open DriftMapFold

noncomputable section

variable {J : Type} [Fintype J]

def joiningShift (D : DiagramOffsets J (Fin 0) Lattice) (join : Option J)
    (z : J → Lattice) : Lattice := join.elim 0 (fun j => z j - D.noise j)

def closure (D : DiagramOffsets J (Fin 0) Lattice) (join : Option J)
    (z : (J → Lattice) × (Fin 0 → Lattice)) (j : J) : Lattice :=
  z.1 j - (D.noise j + if D.crosses j then joiningShift D join z.1 else 0)

open Classical in
theorem scalar_torus_sum {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (D : DiagramOffsets J (Fin 0) Lattice) (join : Option J)
    (hj : ∀ j, join = some j → D.crosses j = true)
    (f : (J → Lattice) × (Fin 0 → Lattice) → ℝ) (hf : Summable fun z => |f z|) :
    D.torusDiagramSum P join 0 f =
      (Fintype.card X : ℝ) * ∑' z, if ∀ j, P.proj (closure D join z j) = 0 then f z else 0 := by
  classical
  unfold DiagramOffsets.torusDiagramSum
  let B := (J → Lattice) × (Fin 0 → Lattice)
  let pred (v : X × (X × (Fin 0 → X))) (z : B) :=
    (v.2.2 = 0 ∧ (join = none → v.2.1 = 0)) ∧
        DiagramOffsets.projectEdges P.proj z = (D.map P.proj).displacements v.1 v.2.1 v.2.2
  trans (∑ v, ∑' z, if pred v z then f z else 0)
  · refine sum_congr rfl fun v _ => tsum_congr fun z => ?_
    by_cases h : pred v z
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  have hs (v : X × (X × (Fin 0 → X))) :
      Summable (fun z => if pred v z then f z else 0) := by
    apply hf.of_norm_bounded
    intro z
    by_cases h : pred v z <;> simp [h, Real.norm_eq_abs]
  rw [← Summable.tsum_finsetSum (fun v _ => hs v), ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  let t := P.proj (joiningShift D join z.1)
  have hpred (v : X × (X × (Fin 0 → X))) :
      pred v z ↔ v.2.1 = t ∧ ∀ j, P.proj (closure D join z j) = 0 := by
    have he (i : J) : P.proj (if D.crosses i then joiningShift D join z.1 else 0) =
        (if D.crosses i then t else 0) := by
      cases D.crosses i <;> simp [t]
    have hdis : pred v z ↔ (join = none → v.2.1 = 0) ∧
        ∀ j, P.proj (z.1 j) = P.proj (D.noise j) + if D.crosses j then v.2.1 else 0 := by
      simp [pred, Prod.ext_iff, DiagramOffsets.projectEdges,
        DiagramOffsets.map, DiagramOffsets.displacements, funext_iff]
      intro _
      constructor <;> intro h j <;>
        by_cases hj' : D.crosses j = true <;> simpa [hj'] using h j
    have hc : (∀ j, P.proj (closure D join z j) = 0) ↔
        ∀ j, P.proj (z.1 j) = P.proj (D.noise j) + if D.crosses j then t else 0 := by
      simp only [closure, map_sub, sub_eq_zero, map_add, he]
    rw [hdis, hc]
    constructor
    · rintro ⟨hn, h⟩
      have ht : v.2.1 = t := by
        cases hjoin : join with
        | none => simpa [t, joiningShift, hjoin] using hn hjoin
        | some j =>
          have hh := h j
          simp only [hj j hjoin, ite_true] at hh
          simp only [t, hjoin, joiningShift, Option.elim_some, map_sub]
          rw [hh]
          abel
      exact ⟨ht, fun j => ht ▸ h j⟩
    · rintro ⟨ht, h⟩
      refine ⟨fun hn => ?_, fun j => ht.symm ▸ h j⟩
      simp [ht, t, joiningShift, hn]
  simp_rw [hpred]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  by_cases h : ∀ j, P.proj (closure D join z j) = 0
  · simp [h, Finset.sum_const, nsmul_eq_mul]
  · simp [h]

theorem length_eq (D : DiagramOffsets J (Fin 0) Lattice)
    (z : (J → Lattice) × (Fin 0 → Lattice)) :
    D.length z = (∑ k, euclNorm (z.1 k)) + ∑ k, euclNorm (D.noise k) := by
  simp only [DiagramOffsets.length, Fintype.sum_empty, add_zero]

private theorem norm_sub_le (x y : Lattice) :
    euclNorm (x - y) ≤ euclNorm x + euclNorm y := by
  simpa only [sub_eq_add_neg, ObsTorus.euclNorm_neg] using ObsTorus.euclNorm_add_le x (-y)

theorem length_nonneg (D : DiagramOffsets J (Fin 0) Lattice)
    (z : (J → Lattice) × (Fin 0 → Lattice)) : 0 ≤ D.length z := by
  rw [length_eq]
  exact add_nonneg (sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
    (sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)

theorem joiningShift_length (D : DiagramOffsets J (Fin 0) Lattice) (join : Option J)
    (z : (J → Lattice) × (Fin 0 → Lattice)) : euclNorm (joiningShift D join z.1) ≤ D.length z := by
  cases join with
  | none =>
    change euclNorm (0 : Lattice) ≤ D.length z
    rw [show euclNorm (0 : Lattice) = 0 by simp [euclNorm]]
    exact length_nonneg D z
  | some k =>
    change euclNorm (z.1 k - D.noise k) ≤ D.length z
    rw [length_eq]
    apply (norm_sub_le _ _).trans
    exact add_le_add
      (Finset.single_le_sum (fun _ _ => ObsTorus.euclNorm_nonneg _) (mem_univ k))
      (Finset.single_le_sum (fun _ _ => ObsTorus.euclNorm_nonneg _) (mem_univ k))

private theorem norm_three_le (x y z : Lattice) :
    euclNorm (x - (y + z)) ≤ euclNorm x + (euclNorm y + euclNorm z) :=
  (norm_sub_le x (y + z)).trans (add_le_add le_rfl (ObsTorus.euclNorm_add_le y z))

private theorem shift_if_length (D : DiagramOffsets J (Fin 0) Lattice) (join : Option J)
    (z : (J → Lattice) × (Fin 0 → Lattice)) (j : J) :
    euclNorm (if D.crosses j then joiningShift D join z.1 else 0) ≤ D.length z := by
  by_cases h : D.crosses j = true
  · rw [ite_eq_left h]
    exact joiningShift_length D join z
  · rw [ite_eq_right h, show euclNorm (0 : Lattice) = 0 by simp [euclNorm]]
    exact length_nonneg D z

theorem closure_length (D : DiagramOffsets J (Fin 0) Lattice) (join : Option J)
    (z : (J → Lattice) × (Fin 0 → Lattice)) (j : J) :
    euclNorm (closure D join z j) ≤ 2 * D.length z := by
  let r := if D.crosses j then joiningShift D join z.1 else 0
  have hc : euclNorm r ≤ D.length z := shift_if_length D join z j
  have hz : euclNorm (z.1 j) ≤ ∑ k, euclNorm (z.1 k) :=
    Finset.single_le_sum (fun _ _ => ObsTorus.euclNorm_nonneg _) (mem_univ j)
  have hd : euclNorm (D.noise j) ≤ ∑ k, euclNorm (D.noise k) :=
    Finset.single_le_sum (fun _ _ => ObsTorus.euclNorm_nonneg _) (mem_univ j)
  change euclNorm (z.1 j - (D.noise j + r)) ≤ _
  refine (norm_three_le (z.1 j) (D.noise j) r).trans ?_
  calc
    _ ≤ (∑ k, euclNorm (z.1 k)) + ((∑ k, euclNorm (D.noise k)) + D.length z) :=
      add_le_add hz (add_le_add hd hc)
    _ = 2 * D.length z := by
      rw [← add_assoc, ← length_eq D z, two_mul]

open Classical in
def closedSum {X : Type} [AddCommGroup X] (P : Lattice →+ X)
    (D : DiagramOffsets J (Fin 0) Lattice) (join : Option J)
    (f : (J → Lattice) × (Fin 0 → Lattice) → ℝ) : ℝ :=
  ∑' z, @ite ℝ (∀ j, P (closure D join z j) = 0) (Classical.propDecidable _) (f z) 0

omit [Fintype J] in
theorem abs_closedSum_le {X : Type} [AddCommGroup X] (P : Lattice →+ X)
    (D : DiagramOffsets J (Fin 0) Lattice) (join : Option J)
    (f : (J → Lattice) × (Fin 0 → Lattice) → ℝ) (hf : Summable fun z => |f z|) :
    |closedSum P D join f| ≤ ∑' z, |f z| := by
  classical
  unfold closedSum
  let g z := @ite ℝ (∀ j, P (closure D join z j) = 0) (Classical.propDecidable _) (f z) 0
  have h (z) : ‖g z‖ ≤ |f z| := by
    simp only [g, Real.norm_eq_abs]
    split <;> simp
  have hs := hf.of_nonneg_of_le (fun z => norm_nonneg (g z)) h
  change |∑' z, g z| ≤ _
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hf)

open Classical in
theorem scalar_family_winding {A : Type} (D : A → DiagramOffsets J (Fin 0) Lattice)
    (join : Option J) (hj : ∀ a j, join = some j → (D a).crosses j = true)
    (f : A → (J → Lattice) × (Fin 0 → Lattice) → ℝ)
    (W : A → ℝ) (G : (J → Lattice) × (Fin 0 → Lattice) → ℝ)
    (hW : Summable W) (hW₀ : ∀ a, 0 ≤ W a) (hG : Summable G) (hG₀ : ∀ z, 0 ≤ G z)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ a z, |f a z| ≤ W a * G z * Real.exp (-(2 * c) * (4 * (D a).length z))) :
    ∃ b : ℝ, ∀ (s : ℕ) [NeZero s],
      |(∑' a, (D a).torusDiagramSum (Periods.square s s) join 0 (f a)) - (s : ℝ)^2 * b|
        ≤ (s : ℝ)^2 * ((∑' a, W a) * ∑' z, G z) * Real.exp (-c * s) := by
  classical
  obtain ⟨hf, hF, _⟩ := diagram_sum_majorant D f W G hW hW₀ hG hG₀ hc hb
  let b := ∑' a, closedSum (AddMonoidHom.id Lattice) (D a) join (f a)
  refine ⟨b, fun s _ => ?_⟩
  let P := Periods.square s s
  let U a := closedSum P.proj (D a) join (f a)
  let V a := closedSum (AddMonoidHom.id Lattice) (D a) join (f a)
  have hU : Summable U := hF.of_norm_bounded fun a => by
    rw [Real.norm_eq_abs]
    exact abs_closedSum_le _ _ _ _ (hf a)
  have hV : Summable V := hF.of_norm_bounded fun a => by
    rw [Real.norm_eq_abs]
    exact abs_closedSum_le _ _ _ _ (hf a)
  have hδ (a : A) : |U a - V a| ≤ Real.exp (-c * s) * (W a * ∑' z, G z) := by
    have h := cycle_closure_sum_bound s (closure (D a) join) (D := 0) hc
      (hG.mul_left (W a)) (fun z => mul_nonneg (hW₀ a) (hG₀ z))
      (fun z => mul_nonneg (by norm_num) (length_nonneg (D a) z))
      (fun z => mul_nonneg (by norm_num) (length_nonneg (D a) z))
      (fun z j => (closure_length (D a) join z j).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (length_nonneg (D a) z)))
      (hb a)
    simpa only [closedSum, U, V, AddMonoidHom.id_apply, mul_zero, Real.exp_zero, one_mul,
      tsum_mul_left] using h
  have hbound : |(∑' a, U a) - ∑' a, V a| ≤
      Real.exp (-c * s) * ((∑' a, W a) * ∑' z, G z) := by
    rw [← hU.tsum_sub hV, ← tsum_mul_right, ← tsum_mul_left, ← Real.norm_eq_abs]
    have hsum := ((hW.mul_right (∑' z, G z)).mul_left (Real.exp (-c * s)))
    have h := hsum.of_nonneg_of_le (fun a => norm_nonneg (U a - V a)) fun a => by
      rw [Real.norm_eq_abs]
      exact hδ a
    exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum
      (fun a => by simpa only [Real.norm_eq_abs] using hδ a) hsum)
  have htorus (a : A) : (D a).torusDiagramSum P join 0 (f a) = (s : ℝ)^2 * U a := by
    rw [scalar_torus_sum P _ _ (hj a) _ (hf a)]
    have hcard : (Fintype.card (Site s s) : ℝ) = (s : ℝ)^2 := by
      simp [Site, Fintype.card_prod, ZMod.card, pow_two]
    rw [hcard]
    congr 1
    unfold U closedSum
    refine tsum_congr fun z => ?_
    by_cases hz : ∀ j, P.proj (closure (D a) join z j) = 0
    · exact (ite_eq_left hz).trans (ite_eq_left hz).symm
    · exact (ite_eq_right hz).trans (ite_eq_right hz).symm
  change |(∑' a, (D a).torusDiagramSum P join 0 (f a)) - _| ≤ _
  simp_rw [htorus, tsum_mul_left]
  change |(s : ℝ)^2 * (∑' a, U a) - (s : ℝ)^2 * (∑' a, V a)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (s : ℝ)^2 * (Real.exp (-c * s) * ((∑' a, W a) * ∑' z, G z)) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = _ := by ring

end
end SigmaModel.DriftScalarWick
