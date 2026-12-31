module

public import SigmaModel.Proofs.Obs.Isometry.DefectFamily

/-!
# Symmetries of the scalar transverse factors (L946, L990–L1006).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift StepSymmetry
open scoped Matrix

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀₖ" => kerT

theorem conj_transpose {X Y : Type} (e : X ≃ X) (f : Y ≃ Y) (s : X → ℝ) (t : Y → ℝ)
    (K : X → Y → ℝ) :
    conjKernel f e t s Kᵀₖ = (conjKernel e f s t K)ᵀₖ := by
  funext x y
  simp [conjKernel, kerT, mul_comm (t x) (s y)]

theorem conj_of_moved {X Y : Type} {e : X ≃ X} {f : Y ≃ Y} {s : X → ℝ} {t : Y → ℝ}
    {K K' : X → Y → ℝ} (hs : ∀ x, s x * s x = 1) (ht : ∀ y, t y * t y = 1)
    (h : ∀ x y, K' (e x) (f y) = s x * t y * K x y) :
    conjKernel e f s t K' = K := by
  funext x y
  rw [conjKernel, h]
  calc
    _ = (s x * s x) * (t y * t y) * K x y := by ring
    _ = _ := by rw [hs, ht, one_mul, one_mul]

theorem moved_of_conj {X Y : Type} {e : X ≃ X} {f : Y ≃ Y} {s : X → ℝ} {t : Y → ℝ}
    {K K' : X → Y → ℝ} (hs : ∀ x, s x * s x = 1) (ht : ∀ y, t y * t y = 1)
    (h : conjKernel e f s t K' = K) :
    ∀ x y, K' (e x) (f y) = s x * t y * K x y := by
  intro x y
  have he := congrFun (congrFun h x) y
  change s x * t y * K' (e x) (f y) = K x y at he
  have hh := congrArg (fun z => s x * t y * z) he
  rw [show s x * t y * (s x * t y * K' (e x) (f y)) =
    (s x * s x) * (t y * t y) * K' (e x) (f y) by ring,
    hs, ht, one_mul, one_mul] at hh
  exact hh

namespace DefectFamily

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (D : DefectFamily A p a B) (d : StepInput A p a B)

theorem a_abs : AbsBound (convKer (D.acoef d)) :=
  AbsBound.of_weighted D.b_pos.le (fun _ _ => Real.sqrt_nonneg _)
    (scalar_kernel_bound (D.a_bound d))

theorem v_abs : AbsBound (convKer (D.vcoef d)) :=
  AbsBound.of_weighted D.b_pos.le (fun _ _ => Real.sqrt_nonneg _)
    (scalar_kernel_bound (D.v_bound d))

theorem lift_abs : AbsBound (D.lift d) :=
  AbsBound.of_weighted D.b_pos.le
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (D.lift_bound d)

theorem a_even (ha : 0 ≤ a) (z : Lattice) : D.acoef d (-z) = D.acoef d z := by
  let K := convKer (D.acoef d)
  have he : d.H = curlKerᵀₖ ⬝ (Kᵀₖ ⬝ curlKer) := by
    have hh := congrArg kerT (D.factor_a d)
    rw [d.H_symm ha, transpose_mul, transpose_mul, transpose_transpose,
      kerMul_assoc curl_abs.transpose (D.a_abs d).transpose curl_abs] at hh
    exact hh
  have hh := double_factor_unique (D.a_abs d).transpose (D.a_abs d) curl_abs
    (he.symm.trans (D.factor_a d))
  simpa only [K, convKer, kerT, zero_sub, sub_zero] using congrFun (congrFun hh 0) z

theorem v_even (z : Lattice) : D.vcoef d (-z) = D.vcoef d z := by
  have hh := congrArg kerT (D.factor_v d)
  rw [transpose_mul, transpose_transpose, D.factor_v d] at hh
  simpa only [convKer, kerT, zero_sub, sub_zero] using (congrFun (congrFun hh 0) z).symm

private def plaqueTurn (c : Lattice) : Lattice ≃ Lattice :=
  StepSymmetry.quarterEquiv.trans (Equiv.addRight (c - unitStep 0))

private theorem curl_move_turn :
    KernelMoved (plaqueTurn 0) (turnEdges 0).edge (fun _ => 1) (turnEdges 0).sign curlKer := by
  intro Y e
  change curlKer (quarterTurn Y + (0 - unitStep 0)) ((turnEdge e).1 + 0, (turnEdge e).2) = _
  simpa only [zero_sub, ← sub_eq_add_neg, add_zero, one_mul, turn_sign] using curl_turn Y e

theorem a_turn (z : Lattice) : D.acoef d (quarterTurn z) = D.acoef d z := by
  let e := (turnEdges 0).edge
  let s := (turnEdges 0).sign
  let f := plaqueTurn 0
  let K := convKer (D.acoef d)
  let K' := conjKernel f f (fun _ => 1) (fun _ => 1) K
  have hH := conj_of_moved (turnEdges 0).sign_sq (turnEdges 0).sign_sq d.H_turn
  have hC := conj_of_moved (fun _ => one_mul _) (turnEdges 0).sign_sq curl_move_turn
  have hh := congrArg (conjKernel e e s s) (D.factor_a d)
  change conjKernel e e s s d.H = conjKernel e e s s (curlKerᵀₖ ⬝ (K ⬝ curlKer)) at hh
  rw [hH, ← conj_product e f e s (fun _ => 1) s (fun _ => one_mul _),
    ← conj_product f f e (fun _ => 1) (fun _ => 1) s (fun _ => one_mul _),
    conj_transpose, hC] at hh
  have hK' : AbsBound K' := conj_abs f f _ _ (fun _ => norm_one) (fun _ => norm_one)
    (D.a_abs d)
  have he := double_factor_unique hK' (D.a_abs d) curl_abs (hh.symm.trans (D.factor_a d))
  have h := congrFun (congrFun he 0) z
  change 1 * 1 * D.acoef d ((quarterTurn z + (0 - unitStep 0)) -
    (quarterTurn 0 + (0 - unitStep 0))) = D.acoef d (z - 0) at h
  simpa only [one_mul, add_sub_add_right_eq_sub, show quarterTurn 0 = 0 by
    funext i; fin_cases i <;> simp [quarterTurn], sub_zero] using h

theorem lift_turn (x Y : Lattice) :
    D.lift d (quarterTurn x - unitStep 0 + d.g.offset) (quarterTurn Y - unitStep 0) =
      D.lift d x Y := by
  have hs (x : Lattice) : Summable (D.lift d x) := ((D.lift_abs d).row x).of_norm
  have hh := factor_equivariant (J := D.lift d) (J' := D.lift d) (K := d.W) (K' := d.W)
    (fun x => quarterTurn x - unitStep 0 + d.g.offset) (plaqueTurn 0) (turnEdges 0).edge
    (fun _ => 1) (fun _ => 1) (turnEdges 0).sign
    (fun _ => one_mul _) (fun _ => one_mul _) (turnEdges 0).sign_sq (fun _ => norm_one)
    hs hs (D.factor_lift d) (D.factor_lift d) curl_move_turn
    (fun x e => by
      change d.W (quarterTurn x - unitStep 0 + d.g.offset)
        ((turnEdge e).1 + 0, (turnEdge e).2) = _
      simpa only [one_mul, turn_sign, add_zero, Prod.eta] using d.W_turn x e) x Y
  change D.lift d (quarterTurn x - unitStep 0 + d.g.offset)
    (quarterTurn Y + (0 - unitStep 0)) = 1 * 1 * D.lift d x Y at hh
  simpa only [one_mul, zero_sub, ← sub_eq_add_neg] using hh

theorem v_turn (z : Lattice) : D.vcoef d (quarterTurn z) = D.vcoef d z := by
  let f := plaqueTurn 0
  let e := plaqueTurn d.g.offset
  have hL : KernelMoved e f (fun _ => 1) (fun _ => 1) (D.lift d) := by
    intro x Y
    change D.lift d (quarterTurn x + (d.g.offset - unitStep 0))
      (quarterTurn Y + (0 - unitStep 0)) = _
    rw [show quarterTurn x + (d.g.offset - unitStep 0) =
      quarterTurn x - unitStep 0 + d.g.offset by abel,
      zero_sub, ← sub_eq_add_neg, one_mul]
    simpa only [one_mul] using D.lift_turn d x Y
  have h := kernel_mul_move (kernel_transpose_move hL) hL (fun _ => one_mul _)
  rw [D.factor_v d] at h
  have hh := h 0 z
  change D.vcoef d ((quarterTurn z + (0 - unitStep 0)) -
    (quarterTurn 0 + (0 - unitStep 0))) = 1 * 1 * D.vcoef d (z - 0) at hh
  simpa only [one_mul, add_sub_add_right_eq_sub, show quarterTurn 0 = 0 by
    funext i; fin_cases i <;> simp [quarterTurn], sub_zero] using hh

end DefectFamily
end SigmaModel.ObsIsometry
