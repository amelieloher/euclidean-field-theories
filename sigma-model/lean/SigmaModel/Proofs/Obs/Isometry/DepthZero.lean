module

public import SigmaModel.Proofs.Obs.Isometry.Convolution
public import SigmaModel.Proofs.Obs.EdgeLift.Average
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The depth-zero root (Isometry, L996).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

theorem grad_transpose_apply {Y : Type} {K : EdgeOf Lattice → Y → ℝ}
    (hK : AbsBound K) (x : Lattice) (y : Y) :
    kerMul (kerT (gradKer unitStep)) K x y =
      ∑ i, (K (x - unitStep i, i) y - K (x, i) y) := by
  classical
  let E := Equiv.prodComm (Fin 2) Lattice
  let f (p : Fin 2 × Lattice) := gradKer unitStep (p.2, p.1) x * K (p.2, p.1) y
  have hf : Summable f := by
    have h := ((ObsTorus.grad_abs.transpose.mul hK).1 x y).of_norm
    exact E.summable_iff.mpr h
  have he (i : Fin 2) (z : Lattice) :
      f (i, z) = (if z = x - unitStep i then K (z, i) y else 0) -
        (if z = x then K (z, i) y else 0) := by
    have h : z + unitStep i = x ↔ z = x - unitStep i :=
      eq_sub_iff_add_eq.symm
    simp only [f, gradKer, sub_mul, eq_comm (a := x), h, ite_mul, one_mul, zero_mul]
  have ht (i : Fin 2) : (∑' z, f (i, z)) =
      K (x - unitStep i, i) y - K (x, i) y := by
    simp_rw [he]
    have ha : Summable (fun z : Lattice => if z = x - unitStep i then K (z, i) y else 0) :=
      summable_of_ne_finset_zero (s := {x - unitStep i}) (fun z hz => by
        have hn : z ≠ x - unitStep i := by simpa using hz
        simp [hn])
    have hb : Summable (fun z : Lattice => if z = x then K (z, i) y else 0) :=
      summable_of_ne_finset_zero (s := {x}) (fun z hz => by
        have hn : z ≠ x := by simpa using hz
        simp [hn])
    rw [ha.tsum_sub hb, tsum_eq_single (x - unitStep i), tsum_eq_single x]
    · simp
    · intro z hz; simp [hz]
    · intro z hz; simp [hz]
  change (∑' e : EdgeOf Lattice, gradKer unitStep e x * K e y) = _
  rw [← E.tsum_eq]
  change (∑' p, f p) = _
  rw [hf.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => ht i

theorem grad_gram :
    kerMul (kerT (gradKer unitStep)) (gradKer unitStep) = convKer laplaceForm := by
  classical
  funext x y
  rw [grad_transpose_apply ObsTorus.grad_abs]
  have h i : ((gradKer unitStep (x - unitStep i, i) y -
      gradKer unitStep (x, i) y)) =
      (if y - x = 0 then 2 else 0) - (if y - x = -unitStep i then 1 else 0) -
      (if y - x = unitStep i then 1 else 0) := by
    have h₀ : y - x = 0 ↔ y = x := sub_eq_zero
    have h₁ : y - x = -unitStep i ↔ y = x - unitStep i := by
      rw [sub_eq_iff_eq_add]; simp [sub_eq_add_neg, add_comm]
    have h₂ : y - x = unitStep i ↔ y = x + unitStep i := by
      rw [sub_eq_iff_eq_add]; simp [add_comm]
    simp only [gradKer, h₀, h₁, h₂, sub_add_cancel]
    split_ifs <;> ring
  simp only [h, Fin.sum_univ_two, convKer, laplace_stencil]
  split_ifs <;> ring

theorem scalar_bound (t a : ℝ) :
    (edgeScalar t).DistLe 0 a (2 * |t|) := by
  classical
  intro S
  by_cases h : (0 : Lattice) ∈ S
  · rw [Finset.sum_eq_single_of_mem 0 h]
    · simp [edgeScalar, euclNorm, Fin.sum_univ_two]
      linarith
    · intro x hx hx₀
      simp [edgeScalar, hx₀]
  · have he := Finset.sum_eq_zero (s := S) (f := fun z =>
      Real.exp (a * euclNorm z) * ∑ i, ∑ j, |edgeScalar t z i j - 0|)
        (fun z hz => by have h₀ : z ≠ 0 := fun he => h (he ▸ hz); simp [edgeScalar, h₀])
    simpa only [Pi.zero_apply, he] using (show 0 ≤ 2 * |t| from by positivity)

theorem scalar_turn (t : ℝ) : (edgeScalar t).IsTurnInvariant := by
  rw [← fixed_iff_turn]
  have he : edgeScalar t = t • edgeScalar 1 := by
    funext z i j
    simp only [edgeScalar, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [he]
  funext z i j
  have h := congrFun (congrFun (congrFun identity_rotate z) i) j
  change rotate (edgeScalar 1) z i j = edgeScalar 1 z i j at h
  simp only [rotate, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [← h]
  ring

theorem scalar_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ∀ (S : Finset (EdgeOf Lattice)) (f : EdgeOf Lattice → ℝ),
      0 ≤ ∑ e ∈ S, ∑ e' ∈ S, f e * edgeKer (edgeScalar t) e e' * f e' := by
  classical
  intro S f
  rw [edgeKer_scalar]
  apply Finset.sum_nonneg
  intro e he
  rw [Finset.sum_eq_single_of_mem e he (fun e' _ he' => by
    simp [kerOne, Ne.symm he'])]
  simp only [Pi.smul_apply, smul_eq_mul, kerOne, ite_true, mul_one]
  rw [show f e * t * f e = t * (f e) ^ 2 by ring]
  positivity

theorem depth_zero_root {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) (a : ℝ) :
    (edgeScalar √(1 - c₀)).IsRoot laplaceForm c₀ a 2 := by
  let t := √(1 - c₀)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 - c₀ := Real.sq_sqrt (by linarith)
  have htl : t ≤ 1 := by nlinarith
  refine ⟨?_, ?_, scalar_nonneg ht, ?_, scalar_turn t⟩
  · intro z i j
    simp [edgeScalar, eq_comm (a := i)]
  · intro x y
    change c₀ * ((gradKer unitStep)ᵀ ⬝ gradKer unitStep) x y +
      ((edgeKer (edgeScalar t) ⬝ gradKer unitStep)ᵀ ⬝
        (edgeKer (edgeScalar t) ⬝ gradKer unitStep)) x y = _
    rw [edgeKer_scalar, kernel_smul_mul, kerMul_one_left]
    have he : (kerT (t • gradKer unitStep)) = t • kerT (gradKer unitStep) := rfl
    rw [he, kernel_smul_mul, kernel_mul_smul, smul_smul, grad_gram]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← pow_two, ht2]
    ring
  · exact fun S => (scalar_bound t a S).trans
      (by rw [abs_of_nonneg ht]; linarith)

end SigmaModel.ObsIsometry
