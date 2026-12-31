module

public import SigmaModel.Proofs.Obs.Isometry.CurlKernel
public import SigmaModel.Proofs.Obs.Isometry.DepthZero
public import SigmaModel.Proofs.Obs.Isometry.EdgeInverse
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import Mathlib.Tactic.Ring

/-!
# Curl estimates and square symmetries (Isometry, L990–L1006).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

theorem curl_bound (a : ℝ) (ha : 0 ≤ a) :
    KernelLe (fun Y e => euclNorm (Y - e.1)) a curlKer
      (4 * Real.exp a) (2 * Real.exp a) := by
  classical
  have hnorm (Y : Lattice) (e : EdgeOf Lattice) : ‖curlKer Y e‖ ≤ 1 := by
    unfold curlKer; split_ifs <;> norm_num
  have hsupport (Y : Lattice) (e : EdgeOf Lattice) (h : curlKer Y e ≠ 0) :
      e.1 = Y ∨ e.1 = Y + unitStep (1 - e.2) := by
    by_contra! hh
    obtain ⟨h₀,h₁⟩ := hh
    rcases e with ⟨z,i⟩
    fin_cases i
    · exact h (by simpa [curlKer, h₀] using h₁)
    · exact h (by simpa [curlKer, h₀] using h₁)
  have hpt (Y : Lattice) (e : EdgeOf Lattice) :
      Real.exp (a * euclNorm (Y - e.1)) * ‖curlKer Y e‖ ≤ Real.exp a := by
    by_cases he : curlKer Y e = 0
    · simp [he, (Real.exp_pos _).le]
    have hd : euclNorm (Y - e.1) ≤ 1 := by
      rcases hsupport Y e he with hh | hh
      · simp [hh, euclNorm]
      · rw [hh, show Y - (Y + unitStep (1 - e.2)) = -unitStep (1 - e.2) by abel,
          ObsEdgeLift.euclNorm_neg, ObsEnergy.unit_length]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (hnorm Y e)).trans
      (Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left hd ha))
  refine ⟨?_, ?_⟩
  · intro Y
    let f (p : Fin 2 × Fin 2) : EdgeOf Lattice :=
      (if p.1 = 0 then Y else Y + unitStep (1 - p.2), p.2)
    let S := Finset.univ.image f
    refine ObsEnergy.sum_of_support _ S (fun e he => ?_) (Real.exp_pos _).le ?_
      (fun e _ => hpt Y e)
    · have hz : curlKer Y e = 0 := by
        by_contra hn
        apply he
        apply Finset.mem_image.mpr
        rcases hsupport Y e hn with hh | hh
        · exact ⟨(0, e.2), Finset.mem_univ _, by exact Prod.ext hh.symm rfl⟩
        · exact ⟨(1, e.2), Finset.mem_univ _, by exact Prod.ext hh.symm rfl⟩
      simp [hz]
    · have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (f := f)
      norm_num at hc
      exact_mod_cast hc
  · intro e
    let S : Finset Lattice := {e.1, e.1 - unitStep (1 - e.2)}
    refine ObsEnergy.sum_of_support _ S (fun Y hY => ?_) (Real.exp_pos _).le ?_
      (fun Y _ => hpt Y e)
    · have hz : curlKer Y e = 0 := by
        by_contra hn
        apply hY
        rcases hsupport Y e hn with hh | hh
        · simp [S, hh]
        · simp [S, show Y = e.1 - unitStep (1 - e.2) by rw [hh]; abel]
      simp [hz]
    · exact_mod_cast (Finset.card_insert_le _ _)

theorem curl_abs : AbsBound curlKer :=
  AbsBound.of_weighted le_rfl (fun _ _ => Real.sqrt_nonneg _) (curl_bound 0 le_rfl)

theorem curl_gradient_zero : curlKer ⬝ gradKer unitStep = 0 := by
  have h : kerMul (kerT (gradKer unitStep)) (kerT curlKer) = 0 := by
    funext x Y
    rw [grad_transpose_apply curl_abs.transpose, Fin.sum_univ_two]
    simp only [kerT, curlKer, Fin.zero_ne_one.symm, ite_true, ite_false,
      Pi.zero_apply]
    have he₀ : x - unitStep 0 = Y ↔ x = Y + unitStep 0 := by rw [sub_eq_iff_eq_add]
    have he₁ : x - unitStep 1 = Y ↔ x = Y + unitStep 1 := by rw [sub_eq_iff_eq_add]
    have he₂ : x - unitStep 0 = Y + unitStep 1 ↔
        x - unitStep 1 = Y + unitStep 0 := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
      abel_nf
    simp only [he₀, he₁, he₂]
    ring
  rw [← transpose_transpose (curlKer ⬝ gradKer unitStep), transpose_mul, h]
  rfl

theorem curlCoef_bound (a : ℝ) (ha : 0 ≤ a) :
    curlCoef.DistLe 0 a (16 * Real.exp (2 * a)) := by
  have hc := curl_bound a ha
  have hc' : KernelLe (fun e Y => euclNorm (e.1 - Y)) a (kerT curlKer)
      (2 * Real.exp a) (4 * Real.exp a) := by
    constructor
    · intro e; simpa only [kerT, euclNorm_sub_comm] using hc.2 e
    · intro Y; simpa only [kerT, euclNorm_sub_comm] using hc.1 Y
  have htri (e : EdgeOf Lattice) (Y : Lattice) (f : EdgeOf Lattice) :
      euclNorm (e.1 - f.1) ≤ euclNorm (e.1 - Y) + euclNorm (Y - f.1) := by
    rw [show e.1 - f.1 = (e.1 - Y) + (Y - f.1) by abel]
    exact euclNorm_triangle _ _
  have h := (Bg.KernelProduct.proof (EdgeOf Lattice) Lattice (EdgeOf Lattice) ℝ
    _ _ _ a (kerT curlKer) curlKer (2 * Real.exp a) (4 * Real.exp a)
    (4 * Real.exp a) (2 * Real.exp a) ha (by positivity) (by positivity)
    (by positivity) (by positivity) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ => Real.sqrt_nonneg _) htri hc' hc).2
  change KernelLe _ a (kerT curlKer ⬝ curlKer) _ _ at h
  rw [← curlCoef_gram] at h
  have he : (fun e f => edgeKer curlCoef e f - edgeKer 0 e f) = edgeKer curlCoef := by
    funext e f; simp [edgeKer]
  rw [← he] at h
  have hh := coef_bound_of_kernel h
  convert hh using 1
  rw [two_mul, Real.exp_add]
  ring

theorem curlCoef_symm : ∀ z i j, curlCoef (-z) j i = curlCoef z i j := by
  apply (coef_symm_iff curlCoef).mpr
  rw [curlCoef_gram, transpose_mul, transpose_transpose]

private def quarterPlaquette : Lattice ≃ Lattice where
  toFun Y := quarterTurn Y - unitStep 0
  invFun Y := -quarterTurn (Y + unitStep 0)
  left_inv Y := by dsimp only; rw [sub_add_cancel, turn_twice, neg_neg]
  right_inv Y := by
    have he : quarterTurn (-quarterTurn (Y + unitStep 0)) = Y + unitStep 0 := by
      funext i; fin_cases i <;> simp [quarterTurn]
    dsimp only
    rw [he, add_sub_cancel_right]

theorem curl_turn (Y : Lattice) (e : EdgeOf Lattice) :
    curlKer (quarterTurn Y - unitStep 0) (turnEdge e) =
      turnSign e.2 * curlKer Y e := by
  classical
  obtain ⟨x, i⟩ := e
  have hinj : Function.Injective quarterTurn := by
    intro z w h
    have he := congrArg quarterTurn h
    rwa [turn_twice, turn_twice, neg_inj] at he
  have he₀ : quarterTurn (Y + unitStep 0) = quarterTurn Y + unitStep 1 := by
    rw [quarter_add]
    congr 1
    funext k; fin_cases k <;> simp [quarterTurn, unitStep]
  have he₁ : quarterTurn (Y + unitStep 1) = quarterTurn Y - unitStep 0 := by
    rw [quarter_add, sub_eq_add_neg]
    congr 1
    funext k; fin_cases k <;> simp [quarterTurn, unitStep]
  fin_cases i
  · change curlKer (quarterTurn Y - unitStep 0) (quarterTurn x, 1) =
      1 * curlKer Y (x, 0)
    have he : quarterTurn (Y + unitStep 1) + unitStep 0 = quarterTurn Y := by
      rw [he₁]; abel
    simp [curlKer, ← he₁, he, hinj.eq_iff]
  · change curlKer (quarterTurn Y - unitStep 0) (quarterTurn x - unitStep 0, 0) =
      (-1) * curlKer Y (x, 1)
    have he : quarterTurn x - unitStep 0 = quarterTurn Y - unitStep 0 + unitStep 1 ↔
        x = Y + unitStep 0 := by
      rw [show quarterTurn Y - unitStep 0 + unitStep 1 =
        quarterTurn (Y + unitStep 0) - unitStep 0 by rw [he₀]; abel,
        sub_left_inj, hinj.eq_iff]
    simp [curlKer, he, hinj.eq_iff]

theorem curlCoef_turn : curlCoef.IsTurnInvariant := by
  intro e f
  rw [curlCoef_gram]
  change (∑' Y, curlKer Y (turnEdge e) * curlKer Y (turnEdge f)) =
    turnSign e.2 * turnSign f.2 * ∑' Y, curlKer Y e * curlKer Y f
  rw [← quarterPlaquette.tsum_eq (fun Y => curlKer Y (turnEdge e) * curlKer Y (turnEdge f)),
    ← tsum_mul_left]
  apply tsum_congr
  intro Y
  change curlKer (quarterTurn Y - unitStep 0) (turnEdge e) *
    curlKer (quarterTurn Y - unitStep 0) (turnEdge f) = _
  rw [curl_turn, curl_turn]
  ring

theorem curlCoef_swap : curlCoef.swap = curlCoef := by
  funext z i j
  change curlCoef (swapAxes z) (1 - i) (1 - j) = _
  have h (e f : EdgeOf Lattice) :
      edgeKer curlCoef (swapEdge e) (swapEdge f) = edgeKer curlCoef e f := by
    rw [curlCoef_gram]
    change (∑' Y, curlKer Y (swapEdge e) * curlKer Y (swapEdge f)) =
      ∑' Y, curlKer Y e * curlKer Y f
    rw [← swapEquiv.tsum_eq (fun Y => curlKer Y (swapEdge e) * curlKer Y (swapEdge f))]
    apply tsum_congr
    intro Y
    change curlKer (swapAxes Y) (swapEdge e) * curlKer (swapAxes Y) (swapEdge f) = _
    rw [curl_swap, curl_swap, neg_mul_neg]
  simpa only [edgeKer, swapEdge, swapAxes_eq_zero.mpr rfl, sub_zero] using h (0, i) (z, j)

end SigmaModel.ObsIsometry
