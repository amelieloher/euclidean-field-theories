module

public import SigmaModel.Proofs.Exp.WeightLaw.StepKernels
public import SigmaModel.Proofs.Exp.WeightLaw.RowDifference

/-! # Uniform bounds for the finite sampling kernel entries (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

/-- A row bound for a kernel controls each entry after a common cutoff and fold. -/
theorem folded_cut_entry {X Y X' Y' : Type*}
    (lift : X' → X) (proj : Y → Y') (A : X → Y → ℝ)
    (P : X → Y → Prop) [∀ x y, Decidable (P x y)] (x : X') (y : Y')
    (d : X → Y → ℝ) (a B C : ℝ) (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y)
    (hA : KernelLe d a A B C) :
    ‖foldKernel lift proj (fun x y => if P x y then A x y else 0) x y‖ ≤ B := by
  have hh := hA.1 (lift x)
  have hle (z : Y) : ‖if P (lift x) z then A (lift x) z else 0‖ ≤
      Real.exp (a*d (lift x) z)*‖A (lift x) z‖ := by
    split
    · exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd _ _)))
    · simp only [norm_zero]
      positivity
  have hs := hh.1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have ht := (hs.tsum_le_tsum hle hh.1).trans hh.2
  simpa [foldKernel] using (fold_difference_le lift proj
    (fun x y => if P x y then A x y else 0) (fun _ _ => 0) x y hs
    (by simp) (by simpa using ht))

/-- The regularity of the plane kernels supplies uniform folded root and isometry entries. -/
theorem folded_step_entries {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') (g : StepGrid) (s : ℝ)
    (O : StepOps Lattice Lattice) (c B : ℝ) (hc : 0 ≤ c)
    (h : O.IsBounded g c B) :
    (∀ e f : EdgeOf G, ‖((O.cut g s).fold T T').root e f‖ ≤ B) ∧
    (∀ e f : EdgeOf G', ‖((O.cut g s).fold T T').root' e f‖ ≤ B) ∧
    ∀ (ρ : RowOf G ⊕ G') (r : RowOf G'),
      ‖((O.cut g s).fold T T').isoM ρ r‖ ≤ max (B/g.side) B := by
  classical
  refine ⟨fun e f => ?_,fun e f => ?_,fun ρ r => ?_⟩
  · exact folded_cut_entry (fun e => (T.lift e.1,e.2)) (fun e => (T.proj e.1,e.2))
      O.root (fun e f => placeDist (edgePlace e) (edgePlace f) ≤ s) e f
      _ c B B hc (fun _ _ => euclNorm_nonneg _) h.root
  · exact folded_cut_entry (fun e => (T'.lift e.1,e.2)) (fun e => (T'.proj e.1,e.2))
      O.root' (fun e f => placeDist (g.coarsePlace e) (g.coarsePlace f) ≤ s) e f
      _ c B B hc (fun _ _ => euclNorm_nonneg _) h.root'
  · let le (e : EdgeOf G) : EdgeOf Lattice := (T.lift e.1,e.2)
    let pe (e : EdgeOf Lattice) : EdgeOf G' := (T'.proj e.1,e.2)
    let pr (r : RowOf Lattice) : RowOf G' := Prod.map id pe r
    cases ρ with
    | inl ρ =>
      exact (folded_cut_entry (Prod.map id le) pr (fun ρ r => O.isoM (.inl ρ) r)
        (fun ρ r => placeDist (edgePlace ρ.2) (g.coarsePlace r.2) ≤ s) ρ r
        _ c (B/g.side) (B*g.side) hc
        (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        h.isoM_fine).trans (le_max_left _ _)
    | inr ρ =>
      exact (folded_cut_entry T'.lift pr (fun ρ r => O.isoM (.inr ρ) r)
        (fun ρ r => placeDist (g.blockPlace ρ) (g.coarsePlace r.2) ≤ s) ρ r
        _ c B B hc (fun _ _ => euclNorm_nonneg _) h.isoM_coarse).trans (le_max_right _ _)

/-- Uniform bounds on the fine rows of the sampling precision. -/
theorem rowKer_entry_bound {G : Type} [AddCommGroup G] (s : Fin 2 → G)
    (c₀ B : ℝ) (hB : 0 ≤ B) (A : EdgeOf G → EdgeOf G → ℝ)
    (hA : ∀ e f, ‖A e f‖ ≤ B) (r : RowOf G) (x : G) :
    ‖rowKer s c₀ A r x‖ ≤ max (√c₀) (4*B) := by
  classical
  by_cases hr : r.1 = 0
  · simp only [rowKer,hr,ite_true,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by
      unfold gradKer
      split_ifs <;> norm_num)).trans (le_max_left _ _)
  · have h := rowKer_entry_difference s c₀ A (fun _ _ => 0) hB (fun e f => by
      simpa using hA e f) r x
    simp only [rowKer,hr,ite_false,kerMul,zero_mul,tsum_zero,sub_zero] at h
    simpa only [rowKer,hr,ite_false,kerMul] using h.trans (le_max_right (√c₀) (4*B))

end SigmaModel.WeightLaw





