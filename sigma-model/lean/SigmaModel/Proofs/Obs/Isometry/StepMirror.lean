module

public import SigmaModel.Proofs.Obs.Isometry.DefectSymmetry

/-!
# The reflected pair of preliminary defects (Isometry, L6699–L6704,
L6936–L6944).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold StepSymmetry
open scoped Matrix
local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀₖ" => kerT

theorem conj_sub {X Y : Type} (e : X ≃ X) (f : Y ≃ Y) (s : X → ℝ) (t : Y → ℝ)
    (K J : X → Y → ℝ) :
    conjKernel e f s t (K - J) = conjKernel e f s t K - conjKernel e f s t J := by
  funext x y
  simp only [conjKernel, Pi.sub_apply, mul_sub]

/-- The two preliminary steps at reflected grids and reflected forms. -/
structure MirrorInput {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B : ℝ} (d d' : StepInput A p a B) : Prop where
  grid : d'.g = d.g.swapGrid
  form : d'.κ = fun z => d.κ (swapAxes z)
  cov : d'.C = fun x y => d.C (swapAxes x) (swapAxes y)
  map : ∀ e f, d'.T (swapEdge e) (swapEdge f) = d.T e f

namespace MirrorInput
variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    {d d' : StepInput A p a B} (h : MirrorInput d d')

include h

theorem next : d'.κ' = fun z => d.κ' (swapAxes z) := by
  change d'.g.nextForm d'.C = _
  rw [h.grid, h.cov, StepGrid.nextForm_swap]

theorem β'_swap : d'.β' = d.β'.swap := by
  change p.β d'.κ' = _
  rw [h.next, p.swap d.κ' d.form']

theorem J_swap : d'.J = d.J.swap := by
  change p.J d'.κ = _
  rw [h.form, p.J_swap d.form]

theorem J'_swap : d'.J' = d.J'.swap := by
  change p.J d'.κ' = _
  rw [h.next, p.J_swap d.form']

omit h in
private theorem root_conj {β : EdgeCoef} :
    conjKernel swapEdgeEquiv swapEdgeEquiv (fun _ => 1) (fun _ => 1) (edgeKer β.swap) =
      edgeKer β := by
  funext e f
  change 1 * 1 * β (swapAxes (swapAxes f.1 - swapAxes e.1))
    (1 - (1 - e.2)) (1 - (1 - f.2)) = β (f.1 - e.1) e.2 f.2
  have he (i : Fin 2) : 1 - (1 - i) = i := by fin_cases i <;> decide
  rw [swapAxes_sub, swapAxes_swapAxes, swapAxes_swapAxes, he, he, one_mul, one_mul]

theorem H_conj :
    conjKernel swapEdgeEquiv swapEdgeEquiv (fun _ => 1) (fun _ => 1) d'.H = d.H := by
  let e := swapEdgeEquiv
  let f := StepSymmetry.swapEquiv
  have hT : conjKernel e e (fun _ => 1) (fun _ => 1) d'.T = d.T := by
    funext x y
    change 1 * 1 * d'.T (swapEdge x) (swapEdge y) = _
    rw [one_mul, one_mul, h.map]
  have hI : conjKernel e e (fun _ => 1) (fun _ => 1) (edgeKer d'.J) = edgeKer d.J := by
    rw [h.J_swap]
    exact root_conj
  have hI' : conjKernel e e (fun _ => 1) (fun _ => 1) (edgeKer d'.J') = edgeKer d.J' := by
    rw [h.J'_swap]
    exact root_conj
  have hB' : conjKernel e e (fun _ => 1) (fun _ => 1) (edgeKer d'.β') = edgeKer d.β' := by
    rw [h.β'_swap]
    exact root_conj
  have hD : conjKernel e f (fun _ => 1) (fun _ => 1) (gradKer unitStep) = gradKer unitStep :=
    conj_of_moved (fun _ => one_mul _) (fun _ => one_mul _) (swapEdges.grad_move)
  have hU : conjKernel e e (fun _ => 1) (fun _ => 1) d'.U = d.U := by
    rw [StepInput.U, StepInput.U, conj_sub, conj_sub, hI',
      ← conj_product e e e _ _ _ (fun _ => one_mul _), conj_transpose, hT,
      ← conj_product e e e _ _ _ (fun _ => one_mul _), hI, hT,
      ← conj_product e f e _ _ _ (fun _ => one_mul _), conj_transpose, hD]
  rw [StepInput.H, StepInput.H, ← conj_product e e e _ _ _ (fun _ => one_mul _), hB',
    ← conj_product e e e _ _ _ (fun _ => one_mul _), hU, hB']

theorem W_conj :
    conjKernel StepSymmetry.swapEquiv swapEdgeEquiv (fun _ => -1) (fun _ => 1) d'.W = d.W := by
  let e := swapEdgeEquiv
  let f := StepSymmetry.swapEquiv
  have hT : conjKernel e e (fun _ => 1) (fun _ => 1) d'.T = d.T := by
    funext x y
    change 1 * 1 * d'.T (swapEdge x) (swapEdge y) = _
    rw [one_mul, one_mul, h.map]
  have hI : conjKernel e e (fun _ => 1) (fun _ => 1) (edgeKer d'.J) = edgeKer d.J := by
    rw [h.J_swap]
    exact root_conj
  have hB' : conjKernel e e (fun _ => 1) (fun _ => 1) (edgeKer d'.β') = edgeKer d.β' := by
    rw [h.β'_swap]
    exact root_conj
  have hC : conjKernel f e (fun _ => -1) (fun _ => 1) curlKer = curlKer := by
    funext Y e
    change (-1 : ℝ) * 1 * curlKer (swapAxes Y) (swapEdge e) = _
    rw [curl_swap]
    ring
  rw [StepInput.W, StepInput.W, ← conj_product f e e _ _ _ (fun _ => one_mul _), hC,
    ← conj_product e e e _ _ _ (fun _ => one_mul _), hI,
    ← conj_product e e e _ _ _ (fun _ => one_mul _), hT, hB']

theorem W_move (x : Lattice) (f : EdgeOf Lattice) :
    d'.W (swapAxes x) (swapEdge f) = -d.W x f := by
  have he := moved_of_conj (fun _ => by norm_num) (fun _ => one_mul _) h.W_conj x f
  change d'.W (swapAxes x) (swapEdge f) = (-1) * 1 * d.W x f at he
  simpa only [one_mul, mul_one, neg_one_mul] using he

end MirrorInput
namespace DefectFamily
variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (D : DefectFamily A p a B) {d d' : StepInput A p a B} (h : MirrorInput d d')

include h

theorem a_swap (z : Lattice) : D.acoef d' (swapAxes z) = D.acoef d z := by
  let e := swapEdgeEquiv
  let f := StepSymmetry.swapEquiv
  let K := convKer (D.acoef d')
  let K' := conjKernel f f (fun _ => -1) (fun _ => -1) K
  have hC : conjKernel f e (fun _ => -1) (fun _ => 1) curlKer = curlKer := by
    funext Y e
    change (-1 : ℝ) * 1 * curlKer (swapAxes Y) (swapEdge e) = _
    rw [curl_swap]; ring
  have hh := congrArg (conjKernel e e (fun _ => 1) (fun _ => 1)) (D.factor_a d')
  change conjKernel e e (fun _ => 1) (fun _ => 1) d'.H =
    conjKernel e e (fun _ => 1) (fun _ => 1) (curlKerᵀₖ ⬝ (K ⬝ curlKer)) at hh
  rw [h.H_conj, ← conj_product e f e _ (fun _ => -1) _ (fun _ => by norm_num),
    ← conj_product f f e _ (fun _ => -1) _ (fun _ => by norm_num),
    conj_transpose, hC] at hh
  have hK' : AbsBound K' := conj_abs f f _ _ (fun _ => by norm_num) (fun _ => by norm_num)
    (D.a_abs d')
  have he := double_factor_unique hK' (D.a_abs d) curl_abs (hh.symm.trans (D.factor_a d))
  have hh' := congrFun (congrFun he 0) z
  change (-1 : ℝ) * (-1) * D.acoef d' (swapAxes z - swapAxes 0) = D.acoef d (z - 0) at hh'
  simpa only [show swapAxes (0 : Lattice) = 0 by
    funext i; fin_cases i <;> simp [swapAxes], sub_zero, neg_mul_neg, one_mul] using hh'

theorem lift_swap (x Y : Lattice) : D.lift d' (swapAxes x) (swapAxes Y) = D.lift d x Y := by
  have hs (x : Lattice) : Summable (D.lift d x) := ((D.lift_abs d).row x).of_norm
  have hs' (x : Lattice) : Summable (D.lift d' x) := ((D.lift_abs d').row x).of_norm
  have hh := factor_equivariant (J := D.lift d) (J' := D.lift d') (K := d.W) (K' := d'.W)
    swapAxes StepSymmetry.swapEquiv swapEdgeEquiv (fun _ => -1) (fun _ => -1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => one_mul _) (fun _ => by norm_num)
    hs hs' (D.factor_lift d) (D.factor_lift d')
    (fun Y e => by
      change curlKer (swapAxes Y) (swapEdge e) = _
      simpa only [mul_one, neg_one_mul] using curl_swap Y e)
    (fun x f => by
      change d'.W (swapAxes x) (swapEdge f) = _
      simpa only [mul_one, neg_one_mul] using h.W_move x f) x Y
  change D.lift d' (swapAxes x) (swapAxes Y) = (-1) * (-1) * D.lift d x Y at hh
  simpa only [neg_mul_neg, one_mul] using hh

theorem v_swap (z : Lattice) : D.vcoef d' (swapAxes z) = D.vcoef d z := by
  let f := StepSymmetry.swapEquiv
  have hv : conjKernel f f (fun _ => 1) (fun _ => 1) (D.lift d') = D.lift d := by
    funext x y
    change 1 * 1 * D.lift d' (swapAxes x) (swapAxes y) = _
    rw [one_mul, one_mul, D.lift_swap h]
  have hh := congrArg (conjKernel f f (fun _ => 1) (fun _ => 1)) (D.factor_v d')
  rw [← conj_product f f f _ _ _ (fun _ => one_mul _), conj_transpose, hv, D.factor_v d] at hh
  have he := congrFun (congrFun hh 0) z
  change D.vcoef d (z - 0) = 1 * 1 * D.vcoef d' (swapAxes z - swapAxes 0) at he
  simpa only [show swapAxes (0 : Lattice) = 0 by
    funext i; fin_cases i <;> simp [swapAxes], sub_zero, one_mul] using he.symm

end DefectFamily
end SigmaModel.ObsIsometry
