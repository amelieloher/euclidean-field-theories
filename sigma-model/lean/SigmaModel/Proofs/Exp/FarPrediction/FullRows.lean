module

public import SigmaModel.Proofs.Exp.FarPrediction.KernelAction
public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-! Gradient and row-kernel actions used in the linear comparison (L1386–L1393). -/

public section

namespace SigmaModel.FarPrediction

open ObsFold

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem grad_abs_torus : AbsBound (gradKer T.step) := by
  have h := ObsEnergy.grad_bound T (a := 0) le_rfl
  exact AbsBound.of_weighted (by norm_num : (0 : ℝ) ≤ 0)
    (fun _ _ => by exact (ObsEnergy.dist_nonneg T _ _)) h

private theorem abs_scale {I J : Type} {A : I → J → ℝ} (hA : AbsBound A) (t : ℝ) :
    AbsBound (fun x y => t * A x y) := by
  obtain ⟨r, c, hr, hc, hb⟩ := hA
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hb
  refine ⟨‖t‖ * r, ‖t‖ * c, by positivity, by positivity, ?_, ?_⟩
  · intro x
    simp only [zero_mul, Real.exp_zero, one_mul, norm_mul]
    exact ⟨(hb.1 x).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hb.1 x).2 (norm_nonneg _)⟩
  · intro y
    simp only [zero_mul, Real.exp_zero, one_mul, norm_mul]
    exact ⟨(hb.2 y).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hb.2 y).2 (norm_nonneg _)⟩

private theorem abs_finite_tags {I X Y : Type} [Fintype I] {K : I × X → Y → ℝ}
    (h : ∀ i, AbsBound (fun x y => K (i, x) y)) : AbsBound K := by
  choose r c hr hc hb using h
  let r' := ∑ i, r i
  let c' := ∑ i, c i
  refine ⟨r', c', Finset.sum_nonneg (fun i _ => hr i),
    Finset.sum_nonneg (fun i _ => hc i), ?_, ?_⟩
  · rintro ⟨i, x⟩
    exact ⟨((hb i).1 x).1, (((hb i).1 x).2).trans
      (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i))⟩
  · intro y
    let f (p : I × X) := Real.exp (0 * 0) * ‖K p y‖
    have hf : Summable f := (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
      ⟨fun i => ((hb i).2 y).1, Summable.of_finite⟩
    refine ⟨hf, ?_⟩
    change (∑' p, f p) ≤ c'
    rw [hf.tsum_prod, tsum_fintype]
    exact Finset.sum_le_sum fun i _ => ((hb i).2 y).2

theorem row_abs_torus (c₀ : ℝ) {A : EdgeOf G → EdgeOf G → ℝ} (hA : AbsBound A) :
    AbsBound (rowKer T.step c₀ A) := by
  apply abs_finite_tags
  intro i
  by_cases hi : i = 0
  · simpa only [rowKer, hi, ite_true] using abs_scale (grad_abs_torus T) (√c₀)
  · simpa only [rowKer, hi, ite_false] using (hA.mul (grad_abs_torus T)).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Elementary gradient on any ambient vector field. -/
theorem act_grad (v : G → E) (e : EdgeOf G) :
    act (gradKer T.step) v e = v (T.tip e) - v e.1 := by
  classical
  simp only [act, gradKer, sub_smul, ite_smul, one_smul, zero_smul]
  have hsum (x : G) : Summable (fun y => if y = x then v y else 0) :=
    summable_of_ne_finset_zero (s := {x}) (fun y hy => by
      simp only [Finset.mem_singleton] at hy
      simp [hy])
  rw [(hsum (e.1 + T.step e.2)).tsum_sub (hsum e.1)]
  simp [Periods.tip]

/-- Square-root gradients, expressed in the same coordinates as the physical field. -/
theorem act_row (c₀ : ℝ) {A : EdgeOf G → EdgeOf G → ℝ} (hA : AbsBound A)
    (v : G → E) {B : ℝ} (hv : ∀ x, ‖v x‖ ≤ B) (r : RowOf G) :
    act (rowKer T.step c₀ A) v r =
      if r.1 = 0 then √c₀ • (v (T.tip r.2) - v r.2.1) else
        act A (fun e => v (T.tip e) - v e.1) r.2 := by
  classical
  by_cases hr : r.1 = 0
  · simp only [act, rowKer, hr, ite_true, mul_smul]
    have h : (∑' y, √c₀ • (gradKer T.step r.2 y • v y)) =
        √c₀ • act (gradKer T.step) v r.2 := by
      exact (act_summable (grad_abs_torus T) hv r.2).of_norm.tsum_const_smul (√c₀)
    rw [h, act_grad]
  · simp only [act, rowKer, hr, ite_false]
    change act (kerMul A (gradKer T.step)) v r.2 = _
    rw [act_comp hA (grad_abs_torus T) hv]
    congr 1
    funext e
    exact act_grad T v e

end SigmaModel.FarPrediction
