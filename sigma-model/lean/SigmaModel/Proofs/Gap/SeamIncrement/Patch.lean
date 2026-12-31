module

public import SigmaModel.Proofs.Gap.SeamIncrement.Incident
public import SigmaModel.Defs.Stiff.Export

/-! # Sampled spin fields agree on the translated seam patch, P2:L5821–5823. -/

public section

namespace SigmaModel.GapSeamIncrement

open Cal Compact CompactInitialGrid Stiff

variable {K R R' n : ℕ} (P : MeshPatch K R R')

/-- Vertex agreement in the coordinates of the source patch. -/
@[expose] def MeshPatch.agrees (z : Vertices R K n) (z' : Vertices R' K n) : Prop :=
  ∀ a c : ℕ, P.a-P.depth ≤ a → a ≤ P.a+P.depth → P.c-P.depth ≤ c → c ≤ P.c+P.depth →
    z (gridPoint _ a c) = z' (gridPoint _ (a+P.offset.1) (c+P.offset.2))

theorem MeshPatch.center_map :
    vertexMap K R R' P.offset P.center = P.target := by
  have ha := P.right
  have hc := P.top
  exact vertexMap_coord _ (by omega) (by omega)

theorem MeshPatch.update_agrees [NeZero (R/K)] {z : Vertices R K n} {z' : Vertices R' K n}
    (h : P.agrees z z') (u : Vertex n) :
    P.agrees (Function.update z P.center u) (Function.update z' P.target u) := by
  intro a c h₁ h₂ h₃ h₄
  have ha := P.right
  have hc := P.top
  have hm := vertexMap_coord (K := K) (R := R) (R' := R') P.offset
    (a := a) (c := c) (by omega) (by omega)
  have he : gridPoint (R/K) a c = P.center ↔
      gridPoint (R'/K) (a+P.offset.1) (c+P.offset.2) = P.target := by
    rw [← hm, ← P.center_map]
    exact (vertexMap_injective P.width P.offset).eq_iff.symm
  by_cases he' : gridPoint (R/K) a c = P.center
  · rw [he', he.mp he', Function.update_self, Function.update_self]
  · rw [Function.update_of_ne he', Function.update_of_ne (he.not.mp he')]
    exact h a c h₁ h₂ h₃ h₄

theorem MeshPatch.cell_of_agrees {z : Vertices R K n} {z' : Vertices R' K n}
    (h : P.agrees z z') {a c : ℕ} (ha : P.a-P.depth+1 ≤ a) (ha' : a+1 ≤ P.a+P.depth)
    (hc : P.c-P.depth+1 ≤ c) (hc' : c+1 ≤ P.c+P.depth) :
    CellAgreement z z' (gridPoint _ a c) (gridPoint _ (a+P.offset.1) (c+P.offset.2)) := by
  have hp := P.right
  have hq := P.top
  exact cell_at_gridPoint P.full (by omega) (by omega) (by omega) (by omega)
    (fun i j h₁ h₂ h₃ h₄ => h i j (by omega) (by omega) (by omega) (by omega))

theorem MeshPatch.roots_image :
    (roots P.center).image (vertexMap K R R' P.offset) = roots P.target := by
  have hd := P.deep
  have ha := P.left
  have ha' := P.right
  have hc := P.bottom
  have hc' := P.top
  have ea : P.a + P.offset.1 - 1 = P.a - 1 + P.offset.1 := by omega
  have ec : P.c + P.offset.2 - 1 = P.c - 1 + P.offset.2 := by omega
  simp only [roots, MeshPatch.center, MeshPatch.target,
    gridPoint_pred_zero _ _ _ (show 0 < P.a by omega),
    gridPoint_pred_one _ _ _ (show 0 < P.c by omega),
    gridPoint_pred_zero _ _ _ (show 0 < P.a + P.offset.1 by omega),
    gridPoint_pred_one _ _ _ (show 0 < P.c + P.offset.2 by omega),
    ea, ec, Finset.image_insert, Finset.image_singleton]
  rw [vertexMap_coord _ (by omega) (by omega), vertexMap_coord _ (by omega) (by omega),
    vertexMap_coord _ (by omega) (by omega), vertexMap_coord _ (by omega) (by omega)]

theorem MeshPatch.root_agreement {z : Vertices R K n} {z' : Vertices R' K n}
    (h : P.agrees z z') {y : Site (R/K) (R/K)} (hy : y ∈ roots P.center) :
    CellAgreement z z' y (vertexMap K R R' P.offset y) := by
  have hd := P.deep
  have ha := P.left
  have ha' := P.right
  have hc := P.bottom
  have hc' := P.top
  have hcA {a c : ℕ} (h₁ : P.a-1 ≤ a) (h₂ : a ≤ P.a) (h₃ : P.c-1 ≤ c) (h₄ : c ≤ P.c) :
      CellAgreement z z' (gridPoint _ a c) (vertexMap K R R' P.offset (gridPoint _ a c)) := by
    rw [vertexMap_coord _ (by omega) (by omega)]
    exact P.cell_of_agrees h (by omega) (by omega) (by omega) (by omega)
  simp only [roots, MeshPatch.center, Finset.mem_insert, Finset.mem_singleton,
    gridPoint_pred_zero _ _ _ (show 0 < P.a by omega),
    gridPoint_pred_one _ _ _ (show 0 < P.c by omega)] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> exact hcA (by omega) (by omega) (by omega) (by omega)

private theorem cell_between (hK : 0 < K) {x j k : ℕ}
    (hj : 0 < j) (hx : K*j+R%K ≤ x) (hx' : x < K*k+R%K) :
    j ≤ axisCell K R x ∧ axisCell K R x + 1 ≤ k := by
  have hm := Nat.mul_le_mul_left K (show 1 ≤ j by omega)
  rw [Nat.mul_one] at hm
  rw [axisCell, ite_eq_right (show ¬x < K+R%K by omega)]
  refine ⟨(Nat.le_div_iff_mul_le hK).mpr ?_, (Nat.div_lt_iff_lt_mul hK).mpr ?_⟩
  · rw [mul_comm]; omega
  · rw [mul_comm]; omega

theorem MeshPatch.output_agrees [NeZero R] [NeZero (R'/K)]
    (S : Samplers n) {z : Vertices R K n} {z' : Vertices R' K n} (h : P.agrees z z')
    {x : Site R R} (hx : x ∈ neighbourhood P.changed P.radius) :
    Cal.output S z x = Cal.output S z' (spinMap K R R' P.offset x) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.near_coords hx
  have hk := Nat.zero_lt_of_lt P.mesh
  have hl {a : ℕ} : K ≤ K*(a-P.depth+1) := by
    simpa using Nat.mul_le_mul_left K (show 1 ≤ a-P.depth+1 by omega)
  obtain ⟨g₁,g₂,g₃,ex⟩ := regular_coords hk x.1.val_lt (show K+R%K ≤ x.1.val by
    have := hl (a := P.a); omega)
  obtain ⟨g₄,g₅,g₆,ey⟩ := regular_coords hk x.2.val_lt (show K+R%K ≤ x.2.val by
    have := hl (a := P.c); omega)
  have hx₀ := cell_between hk (by omega) h₁ h₂
  have hy₀ := cell_between hk (by omega) h₃ h₄
  have hx' : K*axisCell K R x.1.val + R%K + (x.1.val-R%K)%K < R := ex ▸ x.1.val_lt
  have hy' : K*axisCell K R x.2.val + R%K + (x.2.val-R%K)%K < R := ey ▸ x.2.val_lt
  have hrep : gridPoint R (K*axisCell K R x.1.val + R%K + (x.1.val-R%K)%K)
      (K*axisCell K R x.2.val + R%K + (x.2.val-R%K)%K) = x := by
    simp [← ex, ← ey, gridPoint]
  have hout := output_gridPoint hk P.full S (b := P.offset) g₁ g₄ g₂ g₅ g₃ g₆ hx' hy'
    (P.cell_of_agrees h hx₀.1 hx₀.2 hy₀.1 hy₀.2)
  rw [← spinMap_gridPoint P.offset hx' hy', hrep] at hout
  exact hout

theorem MeshPatch.exists_match [NeZero R] [NeZero R'] [NeZero (R'/K)] :
    ∃ m : Match P.changed P.changed' P.radius, m.sameGrid = false ∧ Chain.terminalAligned K m ∧
      ∀ x : neighbourhood P.changed P.radius, (m.equiv x).val = spinMap K R R' P.offset x.val := by
  have hA (x) (hx : x ∈ P.changed) := P.changed_margin hx
  obtain ⟨m, hm, he⟩ := exists_translated_match P.larger P.changed P.radius hA
    (meshShift K R R' P.offset)
  revert m
  change (∀ m : Match P.changed (P.changed.image (spinMap K R R' P.offset)) P.radius,
    m.sameGrid = false → (∀ x, (m.equiv x).val = spinMap K R R' P.offset x.val) → _)
  rw [P.changed_image]
  intro m hm he
  refine ⟨m, hm, ?_, he⟩
  intro x
  rw [he]
  obtain ⟨h₁, _, h₂, _⟩ := P.near_coords x.property
  have hk := Nat.zero_lt_of_lt P.mesh
  have hl {a : ℕ} : K ≤ K*(a-P.depth+1) := by
    simpa using Nat.mul_le_mul_left K (show 1 ≤ a-P.depth+1 by omega)
  exact ⟨axis_aligned hk P.full (by have := hl (a := P.a); omega),
    axis_aligned hk P.full (by have := hl (a := P.c); omega)⟩

end SigmaModel.GapSeamIncrement
