module

public import SigmaModel.Statements.Exp.Terms

/-!
# KineticTailConvergence (L1463–L1466, L1636–L1640)

Absolute summation takes place on pairs of plane edges, before any projection.
-/

public section

namespace SigmaModel

namespace ExpTail

private theorem chord_norm {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (q : Config G n) (e : EdgeOf G) : ‖T.diff q e‖ ≤ 2 := by
  have h (x : G) : ‖(q x : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp (q x).property
  unfold Periods.diff
  calc
    _ ≤ ‖(q (T.tip e) : Amb n)‖ + ‖(q e.1 : Amb n)‖ := norm_sub_le _ _
    _ = 2 := by rw [h, h]; norm_num

private theorem row_abs {R : EdgeOf Lattice → EdgeOf Lattice → ℝ} {c B : ℝ}
    (hc : 0 ≤ c) (h : KernelLe (fun e f => euclNorm (e.1 - f.1)) c R B B)
    (e : EdgeOf Lattice) : Summable fun f => |R e f| := by
  refine (h.1 e).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun f => ?_
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg hc (Real.sqrt_nonneg _)))

private theorem product_abs {I : Type} (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable a) : Summable fun f : I × I => a f.1 * a f.2 := by
  refine (summable_prod_of_nonneg (f := fun f : I × I => a f.1 * a f.2)
    (fun f => mul_nonneg (ha f.1) (ha f.2))).2 ?_
  constructor
  · intro i
    exact hs.mul_left (a i)
  · simp_rw [tsum_mul_left]
    exact hs.mul_right _

private theorem pair_abs {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (q : Config G n) (R : EdgeOf Lattice → ℝ)
    (hr : Summable fun f => |R f|) (keep : EdgeOf Lattice × EdgeOf Lattice → Prop)
    [DecidablePred keep] :
    Summable fun f => |if keep f then R f.1 * R f.2 *
      inner ℝ (T.diff q (T.projEdge f.1)) (T.diff q (T.projEdge f.2)) else 0| := by
  have hp := product_abs (fun f => |R f|) (fun f => abs_nonneg (R f)) hr
  refine (hp.mul_right (4 : ℝ)).of_nonneg_of_le (fun _ => abs_nonneg _) fun f => ?_
  split_ifs
  · rw [abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (by
      calc
        _ ≤ (2 : ℝ) * 2 := mul_le_mul (chord_norm T q _) (chord_norm T q _)
          (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num)
  · rw [abs_zero]
    positivity

private theorem convergence_at {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') {c B : ℝ} (hc : 0 ≤ c)
    (h : X.O.IsBounded X.g c B) (s : StepState n G G') (P : Finset G') :
    (∀ e, Summable fun f => |X.tailInSummand s P e f|) ∧
      ∀ e, Summable fun f => |X.tailOutSummand s P e f| := by
  classical
  constructor
  · intro e
    unfold StepOn.tailInSummand
    exact pair_abs X.T s.q _ (row_abs hc h.root _) _
  · intro e
    unfold StepOn.tailOutSummand
    exact pair_abs X.T' s.V _ (row_abs hc h.root' _) _

end ExpTail

theorem KineticTailConvergence.proof : KineticTailConvergence.Stmt := by
  intro n Cl _ hCl
  refine ⟨0, 0, 0, fun L _ σ a => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun Kc _ => ⟨1, le_rfl, fun P _ =>
      ⟨0, fun H _ k _ X hX => ?_⟩⟩⟩⟩⟩
  intro 𝕜 _ G G' _ _ Y r δ κ hY _
  obtain ⟨ε, form, C, _, h, _⟩ := hX.kernels
  cases hY
  exact ExpTail.convergence_at Y hCl.c_pos.le h.bounded

end SigmaModel
