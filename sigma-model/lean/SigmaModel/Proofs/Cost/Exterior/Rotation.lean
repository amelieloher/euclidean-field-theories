module

public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.FormCalc.Subdivision.Integral
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
Cost of a rotation with a coefficient fixed on the fibre, L4814–L4819.
The scaling argument generalizes the one in this repository's
`SigmaModel/Proofs/FormCalc/Subdivision/CostSub.lean` to arbitrary restricted fields.
-/

public section

open MeasureTheory

namespace SigmaModel.CostExterior

open FormCalc FormCalc.Subdivision

/-- A field whose box restriction is a constant multiple of a rotation has the corresponding
scaled rotation cost. -/
theorem rotation_cost_of_restriction {n t w : ℕ} (hn : 0 < n) (β h : ℝ)
    (hβ : 0 < β) (hh : 0 < h) (Q : Finset (Site t w)) (hQ : Q.Nonempty)
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (U : Config (Site t w) n → Idx (Site t w) n 1 → ℝ) (a : ℝ)
    (hU : boxArr Q U η = a • boxArr Q (rotArr (fun _ => 1) fun _ => A) η) :
    minCost (fun _ : Q => h / Real.sqrt β) (boxCls β Q U η) =
      a ^ 2 * (Q.card * rotCost (condLaw β Q η) (β / h ^ 2) A) := by
  let W : Config (Site t w) n → Idx (Site t w) n 1 → ℝ :=
    rotArr (fun _ => 1) fun _ => A
  let ν := condLaw β Q η
  let V := boxCls β Q W η
  have hV : IsClass V (boxArr Q W η) := (BoxCost.proof n t w hn β h hβ hh Q hQ η A hA).1
  have hae : IsClass (a • V) (boxArr Q U η) := by
    rw [hU]
    filter_upwards [Lp.coeFn_smul a V.val, hV] with q hq hq'
    change (a • V.val) q = _
    rw [hq]
    change a • V.val q = _
    rw [show V.val q = arr (boxArr Q W η q) from hq']
    apply PiLp.ext
    intro J
    simp [W, arr, mul_left_comm]
  have hcls : boxCls β Q U η = a • V := by
    apply Subtype.ext
    apply Lp.ext
    have hfib : ∀ᵐ q ∂ν, arr (boxArr Q U η q) ∈ fibre ℝ q 1 := by
      filter_upwards [hae, (a • V).property] with q hq hfib
      rwa [← hq]
    exact ((Bg.FieldClass.proof ℝ Q n 1 ν).1 _ (class_memLp hae) hfib).trans hae.symm
  have he := (BoxCost.proof n t w hn β h hβ hh Q hQ η A hA).2.1
  rw [hcls, he]
  change ‖minPair (extGraph ℝ ν (fun _ => h / Real.sqrt β) 1) (a • V)‖ ^ 2 =
    a ^ 2 * ‖minPair (extGraph ℝ ν (fun _ => h / Real.sqrt β) 1) V‖ ^ 2
  unfold minPair
  rw [show WithLp.toLp 2 (a • V, (0 : FormSp ℝ ν 2)) =
    a • WithLp.toLp 2 (V, (0 : FormSp ℝ ν 2)) by
      apply WithLp.ofLp_injective 2
      simp]
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end SigmaModel.CostExterior
