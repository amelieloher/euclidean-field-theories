module

public import YMFlow.M3.Proofs.Annulus.Piece

/-!
# l.annulus, helper: the vertex weights of a piece (l.vertex, B:884-902)

`wgt δ α n s = [tⁿ]Φ'''(shape)(u_α)` (`Reindex.wgt`): exponentially decaying in the size `vd` of the shape, which
bounds the offsets `offE` (sup norm); zero sum (`vertex_facts`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

/-- The size of a shape. -/
def vdS (δ : D3) (s : Pt ℤ × Pt ℤ) : ℝ := vd ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 s

lemma vdS_nonneg (δ : D3) (s : Pt ℤ × Pt ℤ) : 0 ≤ vdS δ s := vd_nonneg _ _ _ _

lemma norm_offE_le (δ : D3) (s : Pt ℤ × Pt ℤ) : ‖offE δ s‖ ≤ vdS δ s := by
  refine (pi_norm_le_iff_of_nonneg (vdS_nonneg δ s)).2 fun b => (pi_norm_le_iff_of_nonneg (vdS_nonneg δ s)).2
    fun a => ?_
  rw [Real.norm_eq_abs]
  exact offset_le ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 s b a

/-- **The vertex weights.** -/
theorem weights {ε : ℝ} {K : Construction N ε} (hV : M3.Vertex.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q)
    (Fd : M2.PertFlow K q) : ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ X : Lie N, ‖X‖ = 1 →
      ∀ (δ : D3) (α : Fin 3 → LieIdx N) (n : Fin 3),
      (Summable fun s => |wgt (Fd.Winf 0).toLocalTerms X δ α n s| * Real.exp (c * vdS δ s)) ∧
      ∑' s, |wgt (Fd.Winf 0).toLocalTerms X δ α n s| * Real.exp (c * vdS δ s) ≤ A ∧
      (Summable fun s => |wgt (Fd.Winf 0).toLocalTerms X δ α n s| * (1 + ‖offE δ s‖) ^ 3) ∧
      ∑' s, |wgt (Fd.Winf 0).toLocalTerms X δ α n s| * (1 + ‖offE δ s‖) ^ 3 ≤ A ∧
      ∑' s, wgt (Fd.Winf 0).toLocalTerms X δ α n s = 0 := by
  obtain ⟨c, C, hc, hF⟩ := vertex_facts hV hq Fd
  obtain ⟨D, hD0, hD⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hc 3
  refine ⟨c, max C (D * C) ⊔ 0, hc, le_sup_right, fun X hX δ α n => ?_⟩
  obtain ⟨h1, h2, -⟩ := hF X hX
  obtain ⟨hs, hle⟩ := h1 n ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 α
  set a := wgt (Fd.Winf 0).toLocalTerms X δ α n
  have hs' : Summable fun s => |a s| * Real.exp (c * vdS δ s) := hs.congr fun s => mul_comm _ _
  have hle' : ∑' s, |a s| * Real.exp (c * vdS δ s) ≤ C := by
    refine le_of_eq_of_le (tsum_congr fun s => mul_comm _ _) hle
  have hb : ∀ s, |a s| * (1 + ‖offE δ s‖) ^ 3 ≤ D * (|a s| * Real.exp (c * vdS δ s)) := fun s => by
    have := (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_offE_le δ s) 1) 3).trans
      (hD _ (vdS_nonneg δ s))
    calc |a s| * (1 + ‖offE δ s‖) ^ 3 ≤ |a s| * (D * Real.exp (c * vdS δ s)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = D * (|a s| * Real.exp (c * vdS δ s)) := by ring
  have hs3 : Summable fun s => |a s| * (1 + ‖offE δ s‖) ^ 3 :=
    (hs'.mul_left D).of_nonneg_of_le (fun s => by positivity) hb
  refine ⟨hs', hle'.trans (le_trans (le_max_left _ _) le_sup_left), hs3, ?_, h2 n _ _ _ _⟩
  calc ∑' s, |a s| * (1 + ‖offE δ s‖) ^ 3 ≤ ∑' s, D * (|a s| * Real.exp (c * vdS δ s)) :=
        Summable.tsum_le_tsum hb hs3 (hs'.mul_left D)
    _ = D * ∑' s, |a s| * Real.exp (c * vdS δ s) := tsum_mul_left
    _ ≤ D * C := mul_le_mul_of_nonneg_left hle' hD0
    _ ≤ _ := le_trans (le_max_right _ _) le_sup_left

end YMFlow.M3.Proofs.Annulus
