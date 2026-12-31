module

public import SigmaModel.Proofs.Step.Exact.EnergyRows

/-! Action of the energy rows on bounded vector fields (L1934, L2068). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ObsFold ObsTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem kernel_action_summable {I J K : Type} {A : I → J → ℝ} {B : J → K → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) (i : I) (v : K → E)
    {R : ℝ} (hR : ∀ k, ‖v k‖ ≤ R) :
    Summable (fun p : J × K => ‖(A i p.1 * B p.1 p.2) • v p.2‖) := by
  refine ((hA.rowProduct hB i).mul_right R).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro p
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hR _) (norm_nonneg _)

/-- An absolutely summable kernel product acts by composition on a bounded vector field. -/
theorem kernel_action_comp {I J K : Type} {A : I → J → ℝ} {B : J → K → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) (i : I) (v : K → E)
    {R : ℝ} (hR : ∀ k, ‖v k‖ ≤ R) :
    (∑' k, kerMul A B i k • v k) =
      ∑' j, A i j • (∑' k, B j k • v k) := by
  let f : J × K → E := fun p => (A i p.1 * B p.1 p.2) • v p.2
  have hS : Summable f := (kernel_action_summable hA hB i v hR).of_norm
  have hs (k : K) : Summable (fun j => A i j * B j k) := ((hA.mul hB).1 i k).of_norm
  calc
    _ = ∑' k, ∑' j, f (j,k) := by
      apply tsum_congr
      intro k
      exact ((hs k).tsum_smul_const (v k)).symm
    _ = ∑' j, ∑' k, f (j,k) := Summable.tsum_comm (f := fun j k => f (j,k)) hS
    _ = _ := by
      apply tsum_congr
      intro j
      change (∑' k, (A i j * B j k) • v k) = _
      simp_rw [mul_smul]
      exact tsum_const_smul'' _

omit [CompleteSpace E] in
/-- The gradient kernel realizes the forward difference on any vector field. -/
theorem grad_action {G : Type} [AddCommGroup G] (s : Fin 2 → G) (e : EdgeOf G)
    (v : G → E) :
    (∑' x, gradKer s e x • v x) = v (e.1 + s e.2) - v e.1 := by
  let t := e.1 + s e.2
  have hs (x : G) : Summable (fun y => if y = x then v y else 0) :=
    summable_of_ne_finset_zero (s := {x}) (fun y hy => by
      have hn : y ≠ x := by simpa using hy
      simp [hn])
  simp only [gradKer, sub_smul, ite_smul, one_smul, zero_smul]
  rw [(hs t).tsum_sub (hs e.1)]
  simp [t]

/-- The two types of rows act as a scaled gradient and as a root applied to gradients. -/
theorem row_action (A : EdgeOf Lattice → EdgeOf Lattice → ℝ) (ha : AbsBound A)
    (c₀ : ℝ) (r : RowOf Lattice) (v : Lattice → E) {R : ℝ} (hR : ∀ x, ‖v x‖ ≤ R) :
    (∑' x, rowKer unitStep c₀ A r x • v x) =
      if r.1 = 0 then √c₀ • (v (r.2.1 + unitStep r.2.2) - v r.2.1) else
        ∑' f, A r.2 f • (v (f.1 + unitStep f.2) - v f.1) := by
  by_cases hr : r.1 = 0
  · simp only [rowKer, hr, ite_true, mul_smul, tsum_const_smul'']
    rw [grad_action]
  · simp only [rowKer, hr, ite_false]
    rw [kernel_action_comp ha grad_abs r.2 v hR]
    simp only [grad_action]

end SigmaModel.ModelTaylorAux

