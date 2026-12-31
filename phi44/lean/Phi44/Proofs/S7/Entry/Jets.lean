module

public import Phi44.Defs.S7.Admissible
public import Phi44.Defs.S7.FirstEnergy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Fréchet derivatives of a quadratic plus a sum of site potentials, as in
paper lines 914 and 946. The quadratic differentiation and the site-jet
calculation adapt proofs from the archived `Sec06/Notation/Jets.lean`
and `Frontier/W1A/ShootFieldJets.lean`. -/

open Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs.Entry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private noncomputable def halfMatrixBilinear (A : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.proj i)
    ((ContinuousLinearMap.proj i).comp A.mulVecLin.toContinuousLinearMap)

omit [DecidableEq ι] in
private theorem halfMatrixBilinear_apply (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    halfMatrixBilinear A x y = (x ⬝ᵥ A *ᵥ y) / 2 := by
  simp [halfMatrixBilinear, dotProduct, div_eq_mul_inv, mul_comm]

omit [DecidableEq ι] in
private theorem matrixQuadratic_fderiv (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    fderiv ℝ (fun y => (y ⬝ᵥ A *ᵥ y) / 2) x =
      (halfMatrixBilinear A + (halfMatrixBilinear A).flip) x := by
  have h := (halfMatrixBilinear A).hasFDerivAt_of_bilinear
    (hasFDerivAt_id x) (hasFDerivAt_id x)
  rw [show (fun y => (y ⬝ᵥ A *ᵥ y) / 2) = fun y => halfMatrixBilinear A (id y) (id y) by
    funext y
    exact (halfMatrixBilinear_apply A y y).symm]
  rw [h.fderiv]
  ext v
  simp

omit [DecidableEq ι] in
private theorem iteratedFDeriv_two_matrixQuadratic_eq (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    iteratedFDeriv ℝ 2 (fun y => (y ⬝ᵥ A *ᵥ y) / 2) x =
      iteratedFDeriv ℝ 2 (fun y => (y ⬝ᵥ A *ᵥ y) / 2) 0 := by
  ext v
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  rw [show fderiv ℝ (fun y => (y ⬝ᵥ A *ᵥ y) / 2) =
    ⇑(halfMatrixBilinear A + (halfMatrixBilinear A).flip) from
      funext (matrixQuadratic_fderiv A)]
  simp only [ContinuousLinearMap.fderiv]

omit [DecidableEq ι] in
private theorem iteratedFDeriv_matrixQuadratic_eq_zero (A : Matrix ι ι ℝ) {r : ℕ} (hr : 3 ≤ r) :
    iteratedFDeriv ℝ r (fun y => (y ⬝ᵥ A *ᵥ y) / 2) = 0 := by
  let q (y : ι → ℝ) := (y ⬝ᵥ A *ᵥ y) / 2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero =>
    have h : iteratedFDeriv ℝ 2 q = fun _ => iteratedFDeriv ℝ 2 q 0 :=
      funext (iteratedFDeriv_two_matrixQuadratic_eq A)
    rw [Nat.add_zero, iteratedFDeriv_succ_eq_comp_left, h, fderiv_fun_const]
    ext x v
    simp
  | succ k ih =>
    have h : iteratedFDeriv ℝ (3 + k) q = fun _ => 0 := ih
    rw [← Nat.add_assoc, iteratedFDeriv_succ_eq_comp_left, h, fderiv_fun_const]
    ext x v
    simp

omit [DecidableEq ι] in
private theorem iteratedFDeriv_siteSum (v : ι → ℝ → ℝ)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (k : ℕ) (x : ι → ℝ) (Y : Fin k → ι → ℝ) :
    iteratedFDeriv ℝ k (fun y => ∑ i, v i (y i)) x Y =
      ∑ i, iteratedDeriv k (v i) (x i) * ∏ j, Y j i := by
  let L (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hc (i : ι) : ContDiff ℝ k (v i ∘ L i) :=
    ((hv i).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp (L i).contDiff
  change (iteratedFDeriv ℝ k (fun y => ∑ i, (v i ∘ L i) y) x) Y = _
  rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ) (f := fun i => v i ∘ L i)
    (fun i _ => (hc i).contDiffAt), _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [(L i).iteratedFDeriv_comp_right ((hv i).of_le (by simp : (k : ℕ∞ω) ≤ ∞)) x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, mul_comm]
  rfl

omit [DecidableEq ι] in
private theorem entry_iteratedFDeriv_linear_zero (L : (ι → ℝ) →L[ℝ] ℝ) {k : ℕ} (hk : 2 ≤ k) :
    iteratedFDeriv ℝ k L = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero =>
    have h : iteratedFDeriv ℝ 1 L = fun _ => iteratedFDeriv ℝ 1 L 0 := by
      funext x
      ext Y
      simp only [iteratedFDeriv_one_apply, L.fderiv]
    rw [Nat.add_zero, iteratedFDeriv_succ_eq_comp_left, h, fderiv_fun_const]
    funext x
    exact (continuousMultilinearCurryLeftEquiv ℝ _ ℝ).symm.toLinearEquiv.map_zero
  | succ j ih =>
    rw [← Nat.add_assoc, iteratedFDeriv_succ_eq_comp_left, ih, fderiv_zero]
    funext x
    exact (continuousMultilinearCurryLeftEquiv ℝ _ ℝ).symm.toLinearEquiv.map_zero

private theorem entry_shift_coord (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (k : ℕ) (x y : ℝ) :
    iteratedDeriv k (fun z => (v (z + y) + v (z - y)) / 2 - v z) x =
      (iteratedDeriv k v (x + y) + iteratedDeriv k v (x - y)) / 2 - iteratedDeriv k v x ∧
    iteratedDeriv k (fun z => (v (z + y) - v (z - y)) / 2) x =
      (iteratedDeriv k v (x + y) - iteratedDeriv k v (x - y)) / 2 := by
  have h (f : ℝ → ℝ) : iteratedDeriv k (fun z => f z / 2) x = iteratedDeriv k f x / 2 := by
    simp only [div_eq_mul_inv, iteratedDeriv_mul_const_field]
  have hc (a : ℝ) : ContDiff ℝ k (fun z => v (z + a)) :=
    (hv.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp (contDiff_id.add contDiff_const)
  have hc' : ContDiff ℝ k (fun z => v (z - y)) := by simpa only [sub_eq_add_neg] using hc (-y)
  constructor
  · rw [iteratedDeriv_fun_sub (((hc y).add hc').div_const 2).contDiffAt
      (hv.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt, h,
      iteratedDeriv_fun_add (hc y).contDiffAt hc'.contDiffAt]
    simp only [sub_eq_add_neg, iteratedDeriv_comp_add_const]
  · rw [h, iteratedDeriv_fun_sub (hc y).contDiffAt hc'.contDiffAt]
    simp only [sub_eq_add_neg, iteratedDeriv_comp_add_const]


@[expose] public noncomputable def siteEnergy (A : Matrix ι ι ℝ) (v : ℝ → ℝ) (x : ι → ℝ) :=
  (x ⬝ᵥ (A *ᵥ x)) / 2 + ∑ i, v (x i)

omit [DecidableEq ι] in
private theorem quadratic_contDiff (A : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (fun x : ι → ℝ => (x ⬝ᵥ (A *ᵥ x)) / 2) := by
  simp only [dotProduct, mulVec]
  refine ContDiff.div_const (ContDiff.sum fun i _ => (contDiff_pi.mp contDiff_id i).mul ?_) _
  exact ContDiff.sum fun j _ => (contDiff_const.mul (contDiff_pi.mp contDiff_id j))

omit [DecidableEq ι] in
private theorem sum_contDiff (v : ι → ℝ → ℝ) (hv : ∀ i, ContDiff ℝ ∞ (v i)) :
    ContDiff ℝ ∞ (fun x : ι → ℝ => ∑ i, v i (x i)) :=
  ContDiff.sum fun i _ => (hv i).comp (contDiff_pi.mp contDiff_id i)

omit [DecidableEq ι] in
public theorem siteEnergy_contDiff (A : Matrix ι ι ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (siteEnergy A v) :=
  (quadratic_contDiff A).add (sum_contDiff _ fun _ => hv)

omit [DecidableEq ι] in
public theorem siteEnergy_iteratedFDeriv (A : Matrix ι ι ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    {k : ℕ} (hk : 3 ≤ k) (x : ι → ℝ) (Y : Fin k → ι → ℝ) :
    iteratedFDeriv ℝ k (siteEnergy A v) x Y =
      ∑ i, iteratedDeriv k v (x i) * ∏ j, Y j i := by
  unfold siteEnergy
  rw [fun_iteratedFDeriv_add_apply ((quadratic_contDiff A).of_le (by simp)).contDiffAt
    ((sum_contDiff _ fun _ => hv).of_le (by simp)).contDiffAt,
    iteratedFDeriv_matrixQuadratic_eq_zero A hk, Pi.zero_apply, zero_add]
  exact iteratedFDeriv_siteSum (fun _ => v) (fun _ => hv) _ _ _

omit [DecidableEq ι] in
private theorem quadratic_second (A : Matrix ι ι ℝ) (x : ι → ℝ) (Y : Fin 2 → ι → ℝ) :
    iteratedFDeriv ℝ 2 (fun z : ι → ℝ => (z ⬝ᵥ (A *ᵥ z)) / 2) x Y =
      (Y 0 ⬝ᵥ (A *ᵥ Y 1)) / 2 + (Y 1 ⬝ᵥ (A *ᵥ Y 0)) / 2 := by
  rw [iteratedFDeriv_two_apply]
  rw [show fderiv ℝ (fun y => (y ⬝ᵥ (A *ᵥ y)) / 2) =
    ⇑(halfMatrixBilinear A + (halfMatrixBilinear A).flip) from
      funext (matrixQuadratic_fderiv A)]
  rw [ContinuousLinearMap.fderiv, _root_.add_apply, _root_.add_apply,
    ContinuousLinearMap.flip_apply, halfMatrixBilinear_apply, halfMatrixBilinear_apply]

omit [DecidableEq ι] in
public theorem siteEnergy_second (A : Matrix ι ι ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (x : ι → ℝ) (Y : Fin 2 → ι → ℝ) :
    iteratedFDeriv ℝ 2 (siteEnergy A v) x Y =
      (Y 0 ⬝ᵥ (A *ᵥ Y 1)) / 2 + (Y 1 ⬝ᵥ (A *ᵥ Y 0)) / 2 +
        ∑ i, iteratedDeriv 2 v (x i) * ∏ j, Y j i := by
  unfold siteEnergy
  rw [fun_iteratedFDeriv_add_apply ((quadratic_contDiff A).of_le (by simp)).contDiffAt
    ((sum_contDiff _ fun _ => hv).of_le (by simp)).contDiffAt, _root_.add_apply, quadratic_second]
  rw [iteratedFDeriv_siteSum (fun _ => v) (fun _ => hv)]

omit [DecidableEq ι] in
public theorem siteEnergy_iteratedFDeriv_bound (A : Matrix ι ι ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) {k : ℕ} (hk : 2 ≤ k) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u, |iteratedDeriv k v u| ≤ C) :
    ∃ B, ∀ x, ‖iteratedFDeriv ℝ k (siteEnergy A v) x‖ ≤ B := by
  let Q (x : ι → ℝ) := (x ⬝ᵥ (A *ᵥ x)) / 2
  let P (x : ι → ℝ) := ∑ i, v (x i)
  refine ⟨‖iteratedFDeriv ℝ k Q 0‖ + Fintype.card ι * C, fun x => ?_⟩
  have hp : ‖iteratedFDeriv ℝ k P x‖ ≤ Fintype.card ι * C := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun Y => ?_
    unfold P
    rw [iteratedFDeriv_siteSum (fun _ => v) (fun _ => hv), Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _i : ι, C * ∏ j, ‖Y j‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul (h _) (Finset.prod_le_prod₀ (fun j _ => abs_nonneg (Y j i))
          (fun j _ => norm_le_pi_norm (Y j) i)) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hq : iteratedFDeriv ℝ k Q x = iteratedFDeriv ℝ k Q 0 := by
    rcases eq_or_lt_of_le hk with rfl | hk'
    · exact iteratedFDeriv_two_matrixQuadratic_eq A x
    · unfold Q
      simp only [iteratedFDeriv_matrixQuadratic_eq_zero A hk', Pi.zero_apply]
  have he : siteEnergy A v = Q + P := by
    funext x
    rfl
  rw [he, iteratedFDeriv_add ((quadratic_contDiff A).of_le (by simp))
    ((sum_contDiff _ fun _ => hv).of_le (by simp))]
  change ‖iteratedFDeriv ℝ k Q x + iteratedFDeriv ℝ k P x‖ ≤ _
  rw [hq]
  exact (norm_add_le ..).trans (add_le_add_right hp _)

omit [DecidableEq ι] in
public theorem siteEnergy_increment (A : Matrix ι ι ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (heven : ∀ z, v (-z) = v z) (η x : ι → ℝ) (Y : Fin 5 → ι → ℝ) :
    let d := iteratedDeriv 5 v
    iteratedFDeriv ℝ 5 (fun z =>
      (siteEnergy A v (η + z) + siteEnergy A v (η - z)) / 2 -
      siteEnergy A v η - siteEnergy A v z + siteEnergy A v 0) x Y =
      ∑ i, ((d (x i + η i) + d (x i - η i)) / 2 - d (x i)) * ∏ j, Y j i ∧
    iteratedFDeriv ℝ 5 (fun z =>
      (siteEnergy A v (η + z) - siteEnergy A v (η - z)) / 2 -
        fderiv ℝ (siteEnergy A v) η z) x Y =
      ∑ i, ((d (x i + η i) - d (x i - η i)) / 2) * ∏ j, Y j i := by
  intro d
  let e (i : ι) (z : ℝ) : ℝ := (v (z + η i) + v (z - η i)) / 2 - v z
  let o (i : ι) (z : ℝ) : ℝ := (v (z + η i) - v (z - η i)) / 2
  have hvE (i : ι) : ContDiff ℝ ∞ (e i) :=
    (((hv.comp (contDiff_id.add contDiff_const)).add
      (hv.comp (contDiff_id.sub contDiff_const))).div_const 2).sub hv
  have hvO (i : ι) : ContDiff ℝ ∞ (o i) :=
    ((hv.comp (contDiff_id.add contDiff_const)).sub
      (hv.comp (contDiff_id.sub contDiff_const))).div_const 2
  let Q (z : ι → ℝ) := halfMatrixBilinear A z z
  have hQ (z : ι → ℝ) : siteEnergy A v z = Q z + ∑ i, v (z i) := by
    unfold siteEnergy Q
    rw [halfMatrixBilinear_apply]
  have hE : (fun z =>
      (siteEnergy A v (η + z) + siteEnergy A v (η - z)) / 2 -
        siteEnergy A v η - siteEnergy A v z + siteEnergy A v 0) =
      fun z => (∑ i, e i (z i)) - ∑ i, (v (η i) - v 0) := by
    funext z
    simp only [hQ, Q, map_add, map_sub, map_zero, _root_.add_apply,
      _root_.sub_apply, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply]
    have hv' (i : ι) : v (η i - z i) = v (z i - η i) := by rw [← heven (z i - η i), neg_sub]
    simp only [e, hv', add_comm (η _) (z _), Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  let L := (halfMatrixBilinear A + (halfMatrixBilinear A).flip) η -
    fderiv ℝ (siteEnergy A v) η
  have hO : (fun z =>
      (siteEnergy A v (η + z) - siteEnergy A v (η - z)) / 2 -
        fderiv ℝ (siteEnergy A v) η z) =
      fun z => (∑ i, o i (z i)) + L z := by
    funext z
    simp only [hQ, Q, map_add, map_sub, _root_.add_apply,
      _root_.sub_apply, Pi.add_apply, Pi.sub_apply]
    have hv' (i : ι) : v (η i - z i) = v (z i - η i) := by rw [← heven (z i - η i), neg_sub]
    simp only [o, hv', add_comm (η _) (z _), ← Finset.sum_div, Finset.sum_sub_distrib,
      L, _root_.sub_apply, _root_.add_apply, ContinuousLinearMap.flip_apply]
    ring
  constructor
  · rw [hE, fun_iteratedFDeriv_sub_apply ((sum_contDiff e hvE).of_le (by simp)).contDiffAt
      contDiff_const.contDiffAt, iteratedFDeriv_const_of_ne (by decide : (5 : ℕ) ≠ 0),
      Pi.zero_apply, sub_zero, iteratedFDeriv_siteSum e hvE]
    exact Finset.sum_congr rfl fun i _ => by rw [(entry_shift_coord v hv 5 (x i) (η i)).1]
  · rw [hO, fun_iteratedFDeriv_add_apply ((sum_contDiff o hvO).of_le (by simp)).contDiffAt
      L.contDiff.contDiffAt, entry_iteratedFDeriv_linear_zero L (by decide : (2 : ℕ) ≤ 5),
      Pi.zero_apply, add_zero, iteratedFDeriv_siteSum o hvO]
    exact Finset.sum_congr rfl fun i _ => by rw [(entry_shift_coord v hv 5 (x i) (η i)).2]


end Phi44.Proofs.Entry
