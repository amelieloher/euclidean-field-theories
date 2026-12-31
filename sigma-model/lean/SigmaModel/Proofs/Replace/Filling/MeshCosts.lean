module

public import SigmaModel.Proofs.Replace.Filling.CellCost
public import SigmaModel.Proofs.Replace.Filling.DyadicSum

/-! Counting cells and boundary arcs at each dyadic scale, P2:L1393–1398. -/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

private theorem sum_bonds_cover {α β : Type*} [DecidableEq β]
    (s : Finset α) (A : α → Finset β) (B : Finset β)
    (f : β → ℝ) (hf : ∀ e, 0 ≤ f e)
    (hcover : ∀ e ∈ B, ∃ c ∈ s, e ∈ A c) :
    ∑ e ∈ B, f e ≤ ∑ c ∈ s, ∑ e ∈ A c, f e := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (show B ⊆ s.biUnion A from fun e he => Finset.mem_biUnion.mpr (hcover e he))
    (fun e _ _ => hf e)).trans ?_
  clear hcover B
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := A a) (s₂ := s.biUnion A) (f := f)
    have hnon : 0 ≤ ∑ e ∈ A a ∩ s.biUnion A, f e := Finset.sum_nonneg (fun _ _ => hf _)
    linarith

private theorem arc_overlap {N : ℕ} (G : Mesh N) {C : ℝ} (hG : G.ValidProjection C)
    (h : ℕ) (q : Config (Site 0 0) 3) (j : ℝ) :
    ∑ c ∈ G.cells.filter (fun c => c.side = h), ∑ b ∈ G.arcs c, chord q b^j ≤
      C * ∑ b ∈ insideBonds (MeshCell.mk 0 N).boundary, chord q b^j := by
  classical
  let S := G.cells.filter (fun c => c.side = h)
  let B := insideBonds (MeshCell.mk 0 N).boundary
  let f (b : Bond 0) := chord q b^j
  have hsub (c) (hc : c ∈ S) : G.arcs c ⊆ B := (hG.1 c (Finset.mem_filter.mp hc).1).1
  have heq : ∀ c ∈ S, ∑ b ∈ G.arcs c, f b =
      ∑ b ∈ B, if b ∈ G.arcs c then f b else 0 := by
    intro c hc
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun hb => ⟨hsub c hc hb,hb⟩,fun h => h.2⟩
  change ∑ c ∈ S, ∑ b ∈ G.arcs c, f b ≤ C*∑ b ∈ B, f b
  rw [Finset.sum_congr rfl heq, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  have hfilter : S.filter (fun c => b ∈ G.arcs c) =
      G.cells.filter (fun c => c.side = h ∧ b ∈ G.arcs c) := by
    ext c
    simp [S,and_assoc]
  rw [hfilter]
  exact hG.2.2.2 h b

private theorem one_scale {N : ℕ} (G : Mesh N) {C D j : ℝ}
    (hG : G.Valid C) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hj : 2 ≤ j) (hj' : j ≤ 3)
    (v q : Config (Site 0 0) 3)
    (hv : ∀ c ∈ G.cells, ∀ e ∈ c.bonds, chord v e ≤ D/c.side ∧
      chord v e ≤ D*(∑ b ∈ G.arcs c, chord q b)/c.side)
    (h : ℕ) (hh : 0 < h) :
    ∑ c ∈ G.cells.filter (fun c => c.side = h), ∑ e ∈ c.bonds, chord v e^j ≤
      (8*D^3*C^3) * min ((h:ℝ) * ∑ b ∈ insideBonds (MeshCell.mk 0 N).boundary, chord q b^j)
        ((N:ℝ)*(h:ℝ)^(1-j)) := by
  let S := ∑ b ∈ insideBonds (MeshCell.mk 0 N).boundary, chord q b^j
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  let s := G.cells.filter (fun c => c.side = h)
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hcost (c : MeshCell) (hc : c ∈ s) :=
    cell_two_costs c (by have := (Finset.mem_filter.mp hc).2; omega)
      v q (G.arcs c) hD hC hj hj' (hG.2.1 c (Finset.mem_filter.mp hc).1).2
      (hv c (Finset.mem_filter.mp hc).1)
  change ∑ c ∈ s, ∑ e ∈ c.bonds, chord v e^j ≤
    (8*D^3*C^3) * min ((h:ℝ)*S) (N*(h:ℝ)^(1-j))
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · calc
      _ ≤ ∑ c ∈ s, (8*D^3*C^2*h)*(∑ b ∈ G.arcs c, chord q b^j) := by
        apply Finset.sum_le_sum
        intro c hc
        simpa only [(Finset.mem_filter.mp hc).2] using (hcost c hc).2
      _ = (8*D^3*C^2*h)*∑ c ∈ s, ∑ b ∈ G.arcs c, chord q b^j := by
        rw [Finset.mul_sum]
      _ ≤ (8*D^3*C^2*h)*(C*S) :=
        mul_le_mul_of_nonneg_left (arc_overlap G hG.2 h q j) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ ∑ c ∈ s, 8*D^3*(h:ℝ)^(2-j) := by
        apply Finset.sum_le_sum
        intro c hc
        simpa only [(Finset.mem_filter.mp hc).2] using (hcost c hc).1
      _ = (s.card : ℝ)*(8*D^3*(h:ℝ)^(2-j)) := by simp
      _ ≤ (C*N/h)*(8*D^3*(h:ℝ)^(2-j)) :=
        mul_le_mul_of_nonneg_right (hG.1.2.2.2.2.2.2.2.2 h hh) (by positivity)
      _ = (8*D^3*C)*(N*(h:ℝ)^(1-j)) := by
        have he : (h:ℝ)^(2-j)/h = (h:ℝ)^(1-j) := by
          have he := Real.rpow_sub hh' (2-j) 1
          rw [Real.rpow_one] at he
          rw [← he]
          congr 1
          ring
        calc
          _ = (8*D^3*C)*(N*((h:ℝ)^(2-j)/h)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := by
        have hC' : C ≤ C^3 := by
          nlinarith [mul_nonneg (sq_nonneg C) (show 0 ≤ C-1 by linarith)]
        gcongr

private theorem scale_partition {k : ℕ} (G : Mesh (2^k)) {C : ℝ}
    (hG : G.ValidGeometry C) (f : MeshCell → ℝ) :
    ∑ c ∈ G.cells, f c =
      ∑ i ∈ Finset.range (k+1), ∑ c ∈ G.cells.filter (fun c => c.side = 2^i), f c := by
  classical
  have hmaps : ∀ c ∈ G.cells, c.side ∈ (Finset.range (k+1)).image (fun i => 2^i) := by
    intro c hc
    obtain ⟨i,hi⟩ := (hG.1 c hc).2.1
    have hle := (hG.1 c hc).2.2.1
    have hik : i ≤ k := by
      rw [hi] at hle
      exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℕ) < 2)).mp hle
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),hi.symm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.sum_image]
  intro i hi l hl he
  exact (pow_right_injective₀ (by norm_num : (0:ℕ) < 2) (by norm_num)) he

/-- Global energy bound for a glued mesh configuration. -/
theorem mesh_total_cost {k : ℕ} (G : Mesh (2^k)) {C D j : ℝ}
    (hG : G.Valid C) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hj : 2 ≤ j) (hj' : j ≤ 3)
    (v q : Config (Site 0 0) 3)
    (hv : ∀ c ∈ G.cells, ∀ e ∈ c.bonds, chord v e ≤ D/c.side ∧
      chord v e ≤ D*(∑ b ∈ G.arcs c, chord q b)/c.side) :
    let c := MeshCell.mk 0 (2^k)
    let S := ∑ b ∈ insideBonds c.boundary, chord q b^j
    ∑ e ∈ c.bonds, chord v e^j ≤ (32*D^3*C^3) *
      min ((c.side : ℝ)*S) ((c.side : ℝ)^(1/j)*S^(1-1/j)) := by
  let c := MeshCell.mk 0 (2^k)
  let S := ∑ b ∈ insideBonds c.boundary, chord q b^j
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  change ∑ e ∈ c.bonds, chord v e^j ≤ _ 
  calc
    _ ≤ ∑ c' ∈ G.cells, ∑ e ∈ c'.bonds, chord v e^j :=
      sum_bonds_cover G.cells MeshCell.bonds c.bonds _
        (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hG.1.2.1
    _ = ∑ i ∈ Finset.range (k+1), ∑ c' ∈ G.cells.filter (fun c' => c'.side = 2^i),
        ∑ e ∈ c'.bonds, chord v e^j := scale_partition G hG.1 _
    _ ≤ ∑ i ∈ Finset.range (k+1), (8*D^3*C^3) *
        min ((2:ℝ)^i*S) ((2:ℝ)^k*((2:ℝ)^i)^(1-j)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [S,c,Nat.cast_pow,Nat.cast_ofNat] using
        one_scale G hG hC hD hj hj' v q hv (2^i) (by positivity)
    _ = (8*D^3*C^3)*∑ i ∈ Finset.range (k+1),
        min ((2:ℝ)^i*S) ((2:ℝ)^k*((2:ℝ)^i)^(1-j)) := by rw [Finset.mul_sum]
    _ ≤ (8*D^3*C^3)*(4*min ((2:ℝ)^k*S) (((2:ℝ)^k)^(1/j)*S^(1-1/j))) :=
      mul_le_mul_of_nonneg_left (sum_dyadic_cost k (by positivity) hS hj le_rfl) (by positivity)
    _ = _ := by simp only [Nat.cast_pow,Nat.cast_ofNat]; ring

end SigmaModel.ReplaceFilling
