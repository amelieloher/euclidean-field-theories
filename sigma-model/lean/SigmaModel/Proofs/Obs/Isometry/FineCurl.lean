module

public import SigmaModel.Proofs.Obs.Isometry.CurlBounds
public import SigmaModel.Proofs.Obs.Isometry.MixedBounds
public import SigmaModel.Proofs.Obs.Isometry.Conjugation

/-!
# The fine curl gains an extra inverse block length (Isometry, L990–L993).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift Bg
open scoped Matrix

local infixr:75 " ⬝ " => kerMul

theorem curl_left {X : Type} {K : EdgeOf Lattice → X → ℝ}
    (hK : AbsBound K) (x : Lattice) (y : X) :
    kerMul curlKer K x y =
      K (x, 0) y - K (x + unitStep 1, 0) y +
        (K (x + unitStep 0, 1) y - K (x, 1) y) := by
  let E := Equiv.prodComm (Fin 2) Lattice
  let f (p : Fin 2 × Lattice) := curlKer x (p.2, p.1) * K (p.2, p.1) y
  have hf : Summable f := E.summable_iff.mpr ((curl_abs.mul hK).1 x y).of_norm
  change (∑' e : EdgeOf Lattice, curlKer x e * K e y) = _
  rw [← E.tsum_eq]
  change (∑' p, f p) = _
  rw [hf.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  have he₀ : (∑' z, f (0, z)) = K (x, 0) y - K (x + unitStep 1, 0) y := by
    simpa only [f, curlKer, ite_true, mul_comm] using
      delta_diff_sum (fun z => K (z, 0) y) x (x + unitStep 1)
  have he₁ : (∑' z, f (1, z)) = K (x + unitStep 0, 1) y - K (x, 1) y := by
    simpa only [f, curlKer, show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_comm] using
      delta_diff_sum (fun z => K (z, 1) y) (x + unitStep 0) x
  rw [he₀, he₁]

@[expose] def fineDiff {X : Type} (i : Fin 2) (K : EdgeOf Lattice → X → ℝ) :
    EdgeOf Lattice → X → ℝ :=
  fun e y => K (e.1 + unitStep i, e.2) y - K e y

theorem fineDiff_lift {X : Type} (i : Fin 2) (β : EdgeCoef) {T : EdgeOf Lattice → X → ℝ}
    (hβ : AbsBound (edgeKer β)) (hT : AbsBound T) :
    fineDiff i (kerMul (edgeKer β) T) = kerMul (edgeKer β) (fineDiff i T) := by
  funext e y
  let E : EdgeOf Lattice ≃ EdgeOf Lattice :=
    (Equiv.addRight (unitStep i)).prodCongr (Equiv.refl _)
  have h (f : EdgeOf Lattice) :
      edgeKer β (e.1 + unitStep i, e.2) (E f) = edgeKer β e f := by
    simp [edgeKer, E]
  have he : kerMul (edgeKer β) T (e.1 + unitStep i, e.2) y =
      ∑' f, edgeKer β e f * T (E f) y := by
    unfold kerMul
    rw [← E.tsum_eq]
    simp only [h]
  have hs : Summable (fun f => edgeKer β e f * T (E f) y) := by
    have hh := ((hβ.mul hT).1 (e.1 + unitStep i, e.2) y).of_norm
    have hs := E.summable_iff.mpr hh
    change Summable (fun f => edgeKer β (e.1 + unitStep i, e.2) (E f) * T (E f) y) at hs
    simp_rw [h] at hs
    exact hs
  rw [fineDiff, he]
  change _ = ∑' f, edgeKer β e f *
    (T (f.1 + unitStep i, f.2) y - T f y)
  simp only [mul_sub]
  exact (hs.tsum_sub ((hβ.mul hT).1 e y).of_norm).symm

theorem fineDiff_product {X Y : Type} (i : Fin 2) {T : EdgeOf Lattice → X → ℝ}
    {B : X → Y → ℝ} (hT : AbsBound T) (hB : AbsBound B) :
    fineDiff i (kerMul T B) = kerMul (fineDiff i T) B := by
  funext e y
  simp only [fineDiff, kerMul, sub_mul]
  exact (((hT.mul hB).1 (e.1 + unitStep i, e.2) y).of_norm.tsum_sub
    ((hT.mul hB).1 e y).of_norm).symm

theorem fineDiff_bounded {g : StepGrid} {T : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a B : ℝ} (h : EdgeMapBound g T a B) (i : Fin 2) :
    KernelLe (fun e f : EdgeOf Lattice => g.centreDist e.1 f.1 / g.side) a
      (fineDiff i T) (B / (g.side : ℝ) ^ 2) (2 * (B * g.side)) := by
  have hh := edgeMap_full h [i] (by simp)
  change KernelLe _ _ (fun e f => T (e.1 + unitStep i, e.2) f - T e f) _ _
  simpa only [latticeDiff, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd] using hh

/-- The derivative of the composed map retains the small fine-row budget of
the differentiated edge map. The coarse units are shared by all products. -/
theorem composed_derivative_bound {g : StepGrid} (hg : g.IsLawful)
    {I B' : EdgeCoef} {T : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a B C : ℝ} (ha : 0 < a) (hB : 0 < B) (hC : 0 < C)
    (hI : I.DistLe 0 a B) (hB' : B'.DistLe 0 a B)
    (hT : EdgeMapBound g T a C) (i : Fin 2) :
    KernelLe (fun e f : EdgeOf Lattice => g.centreDist e.1 f.1 / g.side) a
      (fineDiff i (kerMul (edgeKer I) (kerMul T (edgeKer B'))))
      (B ^ 2 * C / (g.side : ℝ) ^ 2) (2 * B ^ 2 * C * g.side) := by
  have hL : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have hL' : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  let x (e : EdgeOf Lattice) := finePlace g e.1
  let y (e : EdgeOf Lattice) := coarsePlace g e.1
  have hi : KernelLe (fun e f : EdgeOf Lattice => ‖x e - x f‖) a (edgeKer I) B B := by
    apply cost_weaken (kernel_bound hI)
    intro e f
    change a * ‖finePlace g e.1 - finePlace g f.1‖ ≤ _
    rw [finePlace_dist hg]
    exact mul_le_mul_of_nonneg_left
      (div_le_self (Real.sqrt_nonneg _) hL') ha.le
  have hb : KernelLe (fun e f : EdgeOf Lattice => ‖y e - y f‖) a (edgeKer B') B B := by
    simpa only [y, coarsePlace_dist hg] using kernel_bound hB'
  have ht : KernelLe (fun e f : EdgeOf Lattice => ‖x e - y f‖) a (fineDiff i T)
      (C / (g.side : ℝ)^2) (2 * (C * g.side)) := by
    simpa only [x, y, mixedPlace_dist hg] using fineDiff_bounded hT i
  have hT₀ := edgeMap_full hT [] (by simp)
  have hT₀' : KernelLe (fun e f : EdgeOf Lattice => g.centreDist e.1 f.1 / g.side) a T
      (C / (g.side : ℝ) ^ (1 + ([] : List (Fin 2)).length)) (2 * (C * g.side)) := by
    have he : (fun e f : EdgeOf Lattice => T (e.1, e.2) f) = T := by
      funext e f; cases e; rfl
    simpa only [latticeDiff, he] using hT₀
  have hTa : AbsBound T := AbsBound.of_weighted ha.le
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) hL.le) hT₀'
  have hIa := kernel_abs ha.le hI
  have hBa := kernel_abs ha.le hB'
  rw [fineDiff_lift i I hIa (hTa.mul hBa).2, fineDiff_product i hTa hBa]
  have he := position_mul x x y ha.le hB.le hB.le
    (by positivity : 0 ≤ C / (g.side : ℝ)^2 * B)
    (by positivity : 0 ≤ (2 * (C * (g.side : ℝ))) * B) hi
    (position_mul x y y ha.le (by positivity) (by positivity) hB.le hB.le ht hb)
  simp only [x, y, mixedPlace_dist hg] at he
  convert he using 1 <;> ring

end SigmaModel.ObsIsometry
