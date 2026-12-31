module

public import SigmaModel.Proofs.Moves.RemainderTrace.Calculus
public import SigmaModel.Proofs.Compact.MinimumMatch.WeightedHessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Ward cancellation in CompactRemainderTrace (P2:L1563–1574).
Use ambient basis velocities before normalization. Radial derivatives cancel
the resulting acceleration and the off-diagonal radial Hessian slots. -/

public section

namespace SigmaModel.MovesRemainderTrace

open Compact CompactQuartic ContinuousLinearMap Filter
open scoped Topology

noncomputable section

variable {R n : ℕ} [NeZero R]

abbrev Bilinear (R n : ℕ) := Field R n →L[ℝ] Field R n →L[ℝ] ℝ

def block (H : Bilinear R n) (x y : Site R R) (v w : Amb n) : ℝ :=
  H (Pi.single x v) (Pi.single y w)

def basisTrace (H : Bilinear R n) (x y : Site R R) : ℝ :=
  ∑ i, block H x y (basisVec i) (basisVec i)

theorem block_right_sum (H : Bilinear R n) (x : Site R R)
    (v : Amb n) (w : Field R n) :
    H (Pi.single x v) w = ∑ y, block H x y v (w y) := by
  have he : (∑ y, Pi.single y (w y)) = w := by
    ext y
    simp [Finset.sum_apply, Finset.sum_pi_single]
  unfold block
  rw [← map_sum, he]

theorem trace_raw (U : Config (Site R R) n → ℝ) (η : Site R R → ℝ)
    (q : Config (Site R R) n)
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n))) :
    flowTrace η U q =
      ∑ x, ∑ y, η x * η y * basisTrace
        (Hessian (normalizedExtension U) (fun x => (q x : Amb n))) x y := by
  let p : Field R n := fun x => q x
  let H := Hessian (normalizedExtension U) p
  let G := fderiv ℝ (normalizedExtension U) p
  let z (i : Fin n) : Sph n := ⟨EuclideanSpace.single i 1, by simp⟩
  have hz (i : Fin n) : (z i : Amb n) = basisVec i := by simp [z, basisVec]
  have he : flowTrace η U q = ∑ i : Fin n, flowSecond η U q (z i) := by
    unfold flowTrace flowSecond
    rfl
  rw [he]
  simp_rw [flowSecond_raw U η q _ hs, hz, Finset.sum_add_distrib]
  change (∑ i, H (fun x => η x • basisVec i) (fun x => η x • basisVec i)) +
    (∑ i, G (fun x => (η x ^ 2 * inner ℝ (basisVec i) (p x)) • basisVec i)) = _
  have ha : (∑ i, G (fun x => (η x ^ 2 * inner ℝ (basisVec i) (p x)) • basisVec i)) = 0 := by
    rw [← map_sum]
    have hsum : (∑ i, fun x => (η x ^ 2 * inner ℝ (basisVec i) (p x)) • basisVec i) =
        ∑ x, Pi.single x (η x ^ 2 • p x) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_pi_single]
      simp only [Finset.mem_univ, ite_true]
      rw [show (∑ i : Fin n, (η x ^ 2 * inner ℝ (basisVec i) (p x)) • basisVec i) =
        ∑ i, η x ^ 2 • (inner ℝ (p x) (basisVec i) • basisVec i) from
        Finset.sum_congr rfl fun i _ => by rw [smul_smul, real_inner_comm (p x)]]
      rw [← Finset.smul_sum, sum_basis_inner]
    rw [hsum, map_sum]
    apply Finset.sum_eq_zero
    intro x _
    rw [Pi.single_smul, map_smul, radial_gradient U (hs.differentiableAt (by decide)), smul_zero]
  rw [ha, add_zero]
  rw [show (∑ i : Fin n, H (fun x => η x • basisVec i) (fun x => η x • basisVec i)) =
      ∑ i, ∑ x, ∑ y, η x * (η y * block H x y (basisVec i) (basisVec i)) from
    Finset.sum_congr rfl fun i _ => by
      rw [CompactMinimumComparison.bilinear_site_sum H]
      simp only [block, Pi.single_smul, map_smul, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [basisTrace, block, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ward_row {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n)))
    (x : Site R R) :
    let p : Field R n := fun y => q y
    let H := Hessian (normalizedExtension U) p
    ∑ y, ∑ i : Fin n, block H x y (basisVec i)
      (skewMap (basisVec i) (p x) (p y)) = 0 := by
  intro p H
  let G := fderiv ℝ (normalizedExtension U) p
  rw [Finset.sum_comm]
  rw [show (∑ i : Fin n, ∑ y, block H x y (basisVec i)
      (skewMap (basisVec i) (p x) (p y))) = _ from
    Finset.sum_congr rfl fun i _ => (block_right_sum H x (basisVec i)
      (fun y => skewMap (basisVec i) (p x) (p y))).symm]
  have hh (i : Fin n) :
      H (Pi.single x (basisVec i)) (fun y => skewMap (basisVec i) (p x) (p y)) =
      -G (Pi.single x (skewMap (basisVec i) (p x) (basisVec i))) := by
    rw [skew_hessian hInv (coe_mem_ambient hq) hs _ (skewMap_skew _ _)]
    congr 2
    funext y
    by_cases h : y = x <;> simp [h]
  change (∑ i : Fin n, H (Pi.single x (basisVec i))
    (fun y => skewMap (basisVec i) (p x) (p y))) = 0
  simp_rw [hh]
  rw [Finset.sum_neg_distrib, ← map_sum]
  have he : (∑ i : Fin n, Pi.single x (skewMap (basisVec i) (p x) (basisVec i))) =
      (Pi.single x ((1 - (n : ℝ)) • p x) : Field R n) := by
    let L := ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb n) x
    change (∑ i : Fin n, L (skewMap (basisVec i) (p x) (basisVec i))) =
      L ((1 - (n : ℝ)) • p x)
    rw [← map_sum]
    congr 1
    simp only [skewMap_apply, show ∀ i : Fin n, inner ℝ (basisVec i) (basisVec i) = 1 by
      intro i; simp [basisVec], one_smul, Finset.sum_sub_distrib, sum_basis_inner,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [sub_smul, one_smul]
    simp [Nat.cast_smul_eq_nsmul]
  rw [he, Pi.single_smul, map_smul, radial_gradient U (hs.differentiableAt (by decide))]
  simp

theorem block_radial_right {U : Config (Site R R) n → ℝ} {p : Field R n}
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) p)
    (x y : Site R R) (hxy : x ≠ y) (v : Amb n) :
    block (Hessian (normalizedExtension U) p) x y v (p y) = 0 := by
  rw [block, radial_hessian U hs]
  simp [Pi.single_eq_of_ne (Ne.symm hxy)]

theorem block_symm {U : Config (Site R R) n → ℝ} {p : Field R n}
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) p)
    (x y : Site R R) (v w : Amb n) :
    block (Hessian (normalizedExtension U) p) x y v w =
      block (Hessian (normalizedExtension U) p) y x w v := by
  exact (hs.isSymmSndFDerivAt (by norm_num)).eq _ _

theorem block_cross_radial {U : Config (Site R R) n → ℝ} {p : Field R n}
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) p) (x y : Site R R) :
    let H := Hessian (normalizedExtension U) p
    block H x y (p y) (p x) = block H x y (p y - p x) (p x - p y) := by
  intro H
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, block, Pi.single_zero, map_zero]
    rw [radial_hessian U hs, Pi.single_eq_same, radial_gradient U
      (hs.differentiableAt (by decide)), neg_zero]
  · have hr (v : Amb n) : block H x y v (p y) = 0 :=
      block_radial_right hs x y hxy v
    have hl (v : Amb n) : block H x y (p x) v = 0 := by
      rw [block_symm hs]
      exact block_radial_right hs y x (Ne.symm hxy) v
    have h : block H x y (p y - p x) (p x - p y) =
        block H x y (p y) (p x) - block H x y (p y) (p y) -
          (block H x y (p x) (p x) - block H x y (p x) (p y)) := by
      simp only [block, Pi.single_sub, map_sub, sub_apply]
      ring
    rw [h, hr, hl, hl, sub_zero, sub_self, sub_zero]

theorem ward_corrected_row {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n)))
    (x : Site R R) :
    let p : Field R n := fun y => q y
    let H := Hessian (normalizedExtension U) p
    ∑ y, (inner ℝ (p x) (p y) * basisTrace H x y -
      block H x y (p y - p x) (p x - p y)) = 0 := by
  intro p H
  have h := ward_row hInv hq hs x
  dsimp only at h
  have he (y : Site R R) :
      (∑ i : Fin n, block H x y (basisVec i) (skewMap (basisVec i) (p x) (p y))) =
        inner ℝ (p x) (p y) * basisTrace H x y -
        block H x y (p y) (p x) := by
    simp only [skewMap_apply, block, Pi.single_sub, Pi.single_smul, map_sub, map_smul,
      smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, basisTrace]
    congr 1
    let L := ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb n) x
    change (∑ i : Fin n, inner ℝ (basisVec i) (p y) * H (L (basisVec i))
      (Pi.single y (p x))) = H (L (p y)) (Pi.single y (p x))
    calc
      _ = H (L (∑ i : Fin n, inner ℝ (p y) (basisVec i) • basisVec i))
          (Pi.single y (p x)) := by
        simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (basisVec i) (p y)]
      _ = _ := by rw [sum_basis_inner]
  change (∑ y, ∑ i : Fin n, block H x y (basisVec i)
    (skewMap (basisVec i) (p x) (p y))) = 0 at h
  calc
    _ = ∑ y, ∑ i : Fin n, block H x y (basisVec i)
        (skewMap (basisVec i) (p x) (p y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [he]
      congr 1
      exact (block_cross_radial hs x y).symm
    _ = 0 := h

omit [NeZero R] in
theorem trace_pair_symm (H : Bilinear R n)
    (hs : ∀ v w, H v w = H w v) (x y : Site R R) :
    basisTrace H x y = basisTrace H y x := by
  unfold basisTrace block
  exact Finset.sum_congr rfl fun i _ => hs _ _

theorem cutoff_symmetrize (T : Site R R → Site R R → ℝ)
    (hT : ∀ x y, T x y = T y x) (η : Site R R → ℝ) :
    (∑ x, ∑ y, η x * η y * T x y) =
      ∑ x, ∑ y, (-(η x - η y)^2 / 2 * T x y + η x ^ 2 * T x y) := by
  have hswap : (∑ x, ∑ y, η y ^ 2 * T x y) = ∑ x, ∑ y, η x ^ 2 * T x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hT y x]
  have h : (∑ x, ∑ y, (-(η x - η y)^2 / 2 * T x y + η x ^ 2 * T x y)) =
      (∑ x, ∑ y, η x * η y * T x y) +
      ((∑ x, ∑ y, η x ^ 2 * T x y) - (∑ x, ∑ y, η y ^ 2 * T x y)) / 2 := by
    rw [show (∑ x, ∑ y, (-(η x - η y)^2 / 2 * T x y + η x ^ 2 * T x y)) =
      ∑ x, ∑ y, (η x * η y * T x y + (η x ^ 2 * T x y - η y ^ 2 * T x y) / 2) from
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]
  rw [h, hswap, sub_self, zero_div, add_zero]

theorem trace_ward {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n)))
    (η : Site R R → ℝ) :
    let p : Field R n := fun y => q y
    let H := Hessian (normalizedExtension U) p
    flowTrace η U q =
      ∑ x, ∑ y, (-(η x - η y)^2 / 2 * basisTrace H x y +
        η x ^ 2 * ((1 - inner ℝ (p x) (p y)) * basisTrace H x y +
          block H x y (p y - p x) (p x - p y))) := by
  intro p H
  rw [trace_raw U η q hs, cutoff_symmetrize _
    (trace_pair_symm H (hs.isSymmSndFDerivAt (by norm_num)).eq) η]
  apply Finset.sum_congr rfl
  intro x _
  have hw := ward_corrected_row hInv hq hs x
  change (∑ y, (inner ℝ (p x) (p y) * basisTrace H x y -
      block H x y (p y - p x) (p x - p y))) = 0 at hw
  have he : (∑ y, basisTrace H x y) =
      ∑ y, ((1 - inner ℝ (p x) (p y)) * basisTrace H x y +
          block H x y (p y - p x) (p x - p y)) := by
    rw [show (∑ y, ((1 - inner ℝ (p x) (p y)) * basisTrace H x y +
          block H x y (p y - p x) (p x - p y))) =
      ∑ y, (basisTrace H x y - (inner ℝ (p x) (p y) * basisTrace H x y -
          block H x y (p y - p x) (p x - p y))) from
      Finset.sum_congr rfl fun y _ => by ring]
    rw [Finset.sum_sub_distrib, hw, sub_zero]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [he, Finset.sum_add_distrib]

theorem block_eq_jet (U : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (x y : Site R R) (v w : Amb n) :
    block (Hessian (normalizedExtension U) (fun z => (q z : Amb n))) x y v w =
      jet U q ![x,y] ![v,w] := by
  unfold block jet
  have h : (fun j => Pi.single (![x,y] j) (![v,w] j)) =
      (![Pi.single x v, Pi.single y w] : Fin 2 → Field R n) := by
    funext j
    fin_cases j <;> rfl
  rw [h, iteratedFDeriv_two_apply]
  rfl

omit [NeZero R] in
theorem block_bound (H : Bilinear R n) {B : ℝ}
    (x y : Site R R)
    (h : ∀ v w : Amb n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |block H x y v w| ≤ B)
    (v w : Amb n) :
    |block H x y v w| ≤ B * ‖v‖ * ‖w‖ := by
  by_cases hv : v = 0
  · simp [hv, block]
  by_cases hw : w = 0
  · simp [hw, block]
  have hvp := norm_pos_iff.mpr hv
  have hwp := norm_pos_iff.mpr hw
  let V := ‖v‖⁻¹ • v
  let W := ‖w‖⁻¹ • w
  have hV : ‖V‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp),
      inv_mul_cancel₀ hvp.ne']
  have hW : ‖W‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwp),
      inv_mul_cancel₀ hwp.ne']
  have hval := h V W hV.le hW.le
  have hv' : ‖v‖ • V = v := by dsimp [V]; rw [smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
  have hw' : ‖w‖ • W = w := by dsimp [W]; rw [smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
  calc
    _ = ‖v‖ * (‖w‖ * |block H x y V W|) := by
      rw [← hv', ← hw']
      simp only [block, Pi.single_smul, map_smul, smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (norm_nonneg _)]
      rw [hv', hw']
      ring
    _ ≤ _ := by
      calc
        _ ≤ ‖v‖ * (‖w‖ * B) := by gcongr
        _ = _ := by ring

omit [NeZero R] in
theorem basisTrace_bound (H : Bilinear R n) {B : ℝ} (x y : Site R R)
    (h : ∀ v w : Amb n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |block H x y v w| ≤ B) :
    |basisTrace H x y| ≤ n * B := by
  unfold basisTrace
  calc
    _ ≤ ∑ i : Fin n, |block H x y (basisVec i) (basisVec i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ =>
      h _ _ (by simp [basisVec]) (by simp [basisVec])
    _ = _ := by simp

theorem trace_ward_bound {τ B a : ℝ} {U : Config (Site R R) n → ℝ}
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n)))
    (hB : 0 ≤ B)
    (hjet : ∀ x y (v w : Amb n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |jet U q ![x,y] ![v,w]| ≤ B * Real.exp (-a * siteDist x y))
    (η : Site R R → ℝ) :
    |flowTrace η U q| ≤ (n + 1) * B *
      ∑ x, ∑ y, Real.exp (-a * siteDist x y) *
        ((η x - η y)^2 + η x^2 * ‖(q x : Amb n) - q y‖^2) := by
  let p : Field R n := fun x => q x
  let H := Hessian (normalizedExtension U) p
  let b (x y : Site R R) := B * Real.exp (-a * siteDist x y)
  have hb (x y : Site R R) : 0 ≤ b x y := by dsimp [b]; positivity
  have h (x y : Site R R) (v w : Amb n) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      |block H x y v w| ≤ b x y := by
    rw [block_eq_jet]
    exact hjet x y v w hv hw
  have ht (x y : Site R R) := basisTrace_bound H x y (h x y)
  have hc (x y : Site R R) := block_bound H x y (h x y) (p y - p x) (p x - p y)
  rw [trace_ward hInv hq hs η]
  change |∑ x, ∑ y, (-(η x - η y)^2 / 2 * basisTrace H x y +
    η x ^ 2 * ((1 - inner ℝ (p x) (p y)) * basisTrace H x y +
      block H x y (p y - p x) (p x - p y)))| ≤ _
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hinner : 1 - inner ℝ (p x) (p y) = ‖p x - p y‖^2 / 2 := by
    rw [norm_sub_sq_real]
    have hx : ‖p x‖ = 1 := by simp [p]
    have hy : ‖p y‖ = 1 := by simp [p]
    rw [hx, hy]
    ring
  calc
    _ ≤ |-(η x - η y)^2 / 2 * basisTrace H x y| +
        |η x ^ 2 * ((1 - inner ℝ (p x) (p y)) * basisTrace H x y +
          block H x y (p y - p x) (p x - p y))| := abs_add_le _ _
    _ ≤ (η x - η y)^2 / 2 * (n * b x y) +
        η x^2 * (‖p x - p y‖^2 / 2 * (n * b x y) +
          b x y * ‖p x - p y‖^2) := by
      rw [abs_mul (-(η x - η y)^2 / 2), abs_div, abs_neg,
        abs_of_nonneg (sq_nonneg (η x - η y)),
        abs_of_pos (by norm_num : 0 < (2 : ℝ)),
        abs_mul (η x^2), abs_of_nonneg (sq_nonneg (η x)), hinner]
      gcongr
      · exact ht x y
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p x - p y‖^2 / 2)]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (ht x y) (by positivity)
        · have hh := hc x y
          rw [norm_sub_rev (p y) (p x)] at hh
          convert hh using 1
          ring
    _ ≤ _ := by
      change _ ≤ (n + 1) * B * (Real.exp (-a * siteDist x y) *
        ((η x - η y)^2 + η x ^ 2 * ‖p x - p y‖^2))
      dsimp [b]
      nlinarith only [show 0 ≤ n * (b x y) * (η x - η y)^2 by positivity,
        show 0 ≤ n * (b x y) * η x^2 * ‖p x - p y‖^2 by positivity,
        show 0 ≤ b x y * (η x - η y)^2 by positivity]

end
end SigmaModel.MovesRemainderTrace
