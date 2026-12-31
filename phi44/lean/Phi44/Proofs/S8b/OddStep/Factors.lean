module

public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Logic.Equiv.Fin.Basic

/-! Local factors of the covariance derivative in Lemma 8.21, paper line 2539. -/

open Finset
open scoped Matrix

namespace Phi44.Proofs.OddStep

variable {N : ℕ} [NeZero N]

private theorem envelope_nonneg (r : ℝ) {k : ℕ} (ys : Fin k → TorusSite N)
    (φ : TorusField N) : 0 ≤ envGrowth r 1 ys φ := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  exact sum_nonneg fun x _ => mul_nonneg (Real.exp_nonneg _)
    (sum_nonneg fun z _ => Real.exp_nonneg _)

private theorem envelope_term (r : ℝ) {k : ℕ} (ys : Fin k → TorusSite N)
    (φ : TorusField N) (x z : TorusSite N) :
    Real.exp (-r * ∑ i, torusDist x (ys i)) * Real.exp (-r * torusDist x z + |φ z|) ≤
      envGrowth r 1 ys φ := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  exact (mul_le_mul_of_nonneg_left (single_le_sum (fun z _ => Real.exp_nonneg
    (-r * torusDist x z + |φ z|)) (mem_univ z)) (Real.exp_nonneg _)).trans
      (single_le_sum (f := fun a => Real.exp (-r * ∑ i, torusDist a (ys i)) *
        ∑ u, Real.exp (-r * torusDist a u + |φ u|))
        (fun _ _ => mul_nonneg (Real.exp_nonneg _)
          (sum_nonneg fun _ _ => Real.exp_nonneg _)) (mem_univ x))

private theorem local_scalar {n : ℕ} (hn : n = 0) {r B a : ℝ} {F : TorusField N → ℝ}
    (hF : Differentiable ℝ F) (hdF : Differentiable ℝ (fderiv ℝ F))
    (h₁ : ∀ φ (xs : Fin 1 → TorusSite N), |derivEntry 1 F φ xs| ≤ B * envGrowth r 1 xs (a • φ))
    (h₂ : ∀ φ (xs : Fin 2 → TorusSite N), |derivEntry 2 F φ xs| ≤ B * envGrowth r 1 xs (a • φ)) :
    IsLocalFactor r a B 1 (fun (φ : TorusField N) (_ : Fin n → TorusSite N) => F φ) := by
  subst n
  have hp : 0 < envGrowth r 1 (fun _ : Fin 1 => (0 : TorusSite N)) (0 : TorusField N) := by
    have hh := envelope_term r (fun _ : Fin 1 => (0 : TorusSite N)) (0 : TorusField N) 0 0
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hh
  have hB := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (by simpa only [smul_zero] using h₁ 0 (fun _ => 0))) hp
  refine ⟨fun _ => hF, fun _ _ => hdF, hB, ?_⟩
  intro i hi φ ys xs
  change i = 1 ∨ i = 2 at hi
  have he : Fin.append ys xs = ys ∘ Fin.cast (Nat.add_zero i) := by
    funext j
    exact Fin.addCases (fun k => Fin.append_left ys xs k) (fun k => Fin.elim0 k) j
  rw [he]
  have henv : envGrowth r 1 (ys ∘ Fin.cast (Nat.add_zero i)) (a • φ) = envGrowth r 1 ys (a • φ) := by
    simp only [Nat.add_zero, Fin.cast_refl, Function.comp_id]
  rw [henv]
  rcases hi with rfl | rfl
  · exact h₁ φ ys
  · exact h₂ φ ys

private theorem local_spin {n : ℕ} (hn : n = 1) (r : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    IsLocalFactor r a 1 1 (fun (φ : TorusField N) (ys : Fin n → TorusSite N) =>
      φ (ys (Fin.cast hn.symm 0))) := by
  subst n
  simp only [Fin.cast_refl]
  refine ⟨fun _ => differentiable_apply _, by omega, zero_le_one, ?_⟩
  intro i hi φ ys xs
  simp only [show (1 : ℕ) ≠ 0 by decide, ite_false] at hi
  rw [one_mul]
  rcases hi with rfl | rfl
  · have hh := envelope_term r (Fin.append ys xs) (a • φ) (xs 0) (xs 0)
    rw [derivEntry, iteratedFDeriv_zero_apply]
    have hsum : ∑ j, torusDist (xs 0) (Fin.append ys xs j) = 0 := by
      rw [Fin.sum_univ_one, show Fin.append ys xs 0 = xs 0 from Fin.append_right ys xs 0,
        coercive_dist_self]
    rw [hsum, mul_zero, Real.exp_zero, one_mul, coercive_dist_self, mul_zero, zero_add] at hh
    exact ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
      ((Real.exp_le_exp.mpr (by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (zero_le_one.trans ha)]
        exact le_mul_of_one_le_left (abs_nonneg _) ha)).trans hh)
  · rw [derivEntry, iteratedFDeriv_one_apply]
    change |fderiv ℝ (fun ψ : TorusField N => ψ (xs 0)) φ (Pi.single (ys 0) 1)| ≤ _
    rw [show fderiv ℝ (fun ψ : TorusField N => ψ (xs 0)) φ =
      ContinuousLinearMap.proj (xs 0) from (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : TorusSite N => ℝ) (xs 0)).fderiv]
    simp only [ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases h : xs 0 = ys 0
    · rw [ite_eq_left h, abs_one]
      have hh := envelope_term r (Fin.append ys xs) (a • φ) (xs 0) (xs 0)
      rw [Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one, Fin.append_left, Fin.append_right,
        ← h, coercive_dist_self, add_zero, mul_zero, Real.exp_zero, one_mul, zero_add] at hh
      exact (Real.one_le_exp (abs_nonneg _)).trans hh
    · rw [ite_eq_right h, abs_zero]
      exact envelope_nonneg r _ _

private def arity (l k : ℕ) : Fin (l + k) → ℕ :=
  Fin.append (fun _ : Fin l => 0) (fun _ : Fin k => 1)

private theorem arity_left {l k : ℕ} (i : Fin l) : arity l k (Fin.castAdd k i) = 0 :=
  Fin.append_left ..

private theorem arity_right {l k : ℕ} (i : Fin k) : arity l k (Fin.natAdd l i) = 1 :=
  Fin.append_right ..

private def number {l k : ℕ} (p : Σ j, Fin (arity l k j)) : Fin k :=
  Fin.addCases
    (motive := fun j => Fin (arity l k j) → Fin k)
    (fun j i => Fin.elim0 (Fin.cast (arity_left j) i)) (fun j _ => j) p.1 p.2

private def numbering (l k : ℕ) : (Σ j, Fin (arity l k j)) ≃ Fin k where
  toFun := number
  invFun j := ⟨Fin.natAdd l j, Fin.cast (arity_right j).symm 0⟩
  left_inv := by
    rintro ⟨j, i⟩
    induction j using Fin.addCases with
    | left j => exact Fin.elim0 (Fin.cast (arity_left j) i)
    | right j =>
      have hn : number ⟨Fin.natAdd l j, i⟩ = j := by
        simp only [number, Fin.addCases_right]
      change (⟨Fin.natAdd l (number ⟨Fin.natAdd l j, i⟩), _⟩ : Σ j, Fin (arity l k j)) = _
      rw [hn]
      apply congrArg (Sigma.mk (Fin.natAdd l j))
      exact Fin.ext (by
        have h := (Fin.cast (arity_right j) i).isLt
        change i.val < 1 at h
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm)
  right_inv j := by simp only [number, Fin.addCases_right]

private def factors {l k : ℕ} (F : Fin l → TorusField N → ℝ) (j : Fin (l + k)) :
    TorusField N → (Fin (arity l k j) → TorusSite N) → ℝ :=
  Fin.addCases (motive := fun j => TorusField N → (Fin (arity l k j) → TorusSite N) → ℝ)
    (fun i φ _ => F i φ) (fun i φ ys => φ (ys (Fin.cast (arity_right i).symm 0))) j

private theorem local_factors {l k : ℕ} {r a : ℝ} (ha : 1 ≤ a) {F : Fin l → TorusField N → ℝ}
    {B : Fin l → ℝ} (hF : ∀ i, Differentiable ℝ (F i) ∧ Differentiable ℝ (fderiv ℝ (F i)))
    (h₁ : ∀ i φ (xs : Fin 1 → _), |derivEntry 1 (F i) φ xs| ≤ B i * envGrowth r 1 xs (a • φ)) (h₂ : ∀ i φ (xs : Fin 2 → _), |derivEntry 2 (F i) φ xs| ≤ B i * envGrowth r 1 xs (a • φ)) :
    ∀ j, IsLocalFactor r a (Fin.append B (fun _ : Fin k => 1) j) 1 (factors F j) := by
  intro j
  induction j using Fin.addCases with
  | left i =>
    simp only [factors, Fin.addCases_left, Fin.append_left]
    exact local_scalar (arity_left i) (hF i).1 (hF i).2 (h₁ i) (h₂ i)
  | right i =>
    simp only [factors, Fin.addCases_right, Fin.append_right]
    exact local_spin (arity_right i) r ha

private theorem contract_spin {n N' : ℕ} (hn : n = 1)
    (A : Matrix (TorusSite N) (TorusSite N') ℝ) (φ : TorusField N) (y : TorusSite N') :
    contract (fun _ : Fin n => A) (fun xs => φ (xs (Fin.cast hn.symm 0))) (fun _ => y) =
      ∑ x, A x y * φ x := by
  subst n
  unfold contract
  rw [← (Equiv.funUnique (Fin 1) (TorusSite N)).symm.sum_comp]
  simp [Equiv.funUnique, mul_comm]

/-- Scalar observables and inserted spin coordinates are the local factors of Proposition 7.11. -/
public theorem local_family {b N' l k : ℕ} [NeZero b] [NeZero N'] {r a : ℝ} (ha : 1 ≤ a)
    (F : Fin l → TorusField (b * N') → ℝ) (B : Fin l → ℝ)
    (hF : ∀ i, Differentiable ℝ (F i) ∧ Differentiable ℝ (fderiv ℝ (F i)))
    (h₁ : ∀ i φ (xs : Fin 1 → _), |derivEntry 1 (F i) φ xs| ≤ B i * envGrowth r 1 xs (a • φ)) (h₂ : ∀ i φ (xs : Fin 2 → _), |derivEntry 2 (F i) φ xs| ≤ B i * envGrowth r 1 xs (a • φ)) :
    ∃ (n : Fin (l + k) → ℕ) (e : (Σ j, Fin (n j)) ≃ Fin k)
      (G : (j : Fin (l + k)) → TorusField (b * N') → (Fin (n j) → TorusSite (b * N')) → ℝ),
      (∀ j, IsLocalFactor r a (Fin.append B (fun _ : Fin k => 1) j) 1 (G j)) ∧
      ∀ y : Fin k → TorusSite N',
        contractedFactor e (fun _ => (blockAvg b N')ᵀ) y G =
          Fin.append F (fun i φ => (blockAvg b N' *ᵥ φ) (y i)) := by
  refine ⟨arity l k, numbering l k, factors F, local_factors ha hF h₁ h₂, ?_⟩
  intro y
  funext j φ
  induction j using Fin.addCases with
  | left i =>
    simp only [contractedFactor, factors, Fin.addCases_left, Fin.append_left, contract]
    simp [arity_left, Finset.univ_eq_empty]
  | right i =>
    simp only [contractedFactor, factors, Fin.addCases_right, Fin.append_right,
      numbering, Equiv.coe_fn_mk, number]
    rw [contract_spin (arity_right i), Matrix.mulVec, dotProduct]
    rfl

end Phi44.Proofs.OddStep
