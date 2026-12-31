module

public import SigmaModel.Defs.Stable.Polynomials
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Exponentials on bounded-degree polynomials

Finite-sum identities for `RotorUndoDeformation.Stmt` and `RotorCollision.Stmt`,
L6432–L6438 of Paper 1.
-/

public section

open MvPolynomial

namespace SigmaModel.RotorCollision

noncomputable section

variable {σ : Type*}

/-- The operator strictly decreases degree whenever its output is nonzero. -/
@[expose] def Lowers (D : Module.End ℝ (MvPolynomial σ ℝ)) : Prop :=
  ∀ p a, p.totalDegree ≤ Finsupp.degree a → (D p).coeff a = 0

theorem Lowers.degree_succ {D : Module.End ℝ (MvPolynomial σ ℝ)}
    (hD : Lowers D) (p : MvPolynomial σ ℝ) (hp : D p ≠ 0) :
    (D p).totalDegree + 1 ≤ p.totalDegree := by
  have hs := support_nonempty.mpr hp
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ hs Finsupp.degree
  change (D p).totalDegree = Finsupp.degree a at he
  rw [he]
  exact Nat.succ_le_of_lt (lt_of_not_ge
    (fun h => (mem_support_iff.mp ha) (hD p a h)))

theorem Lowers.pow_bound {D : Module.End ℝ (MvPolynomial σ ℝ)}
    (hD : Lowers D) (p : MvPolynomial σ ℝ) (k : ℕ) :
    (D ^ k) p = 0 ∨ ((D ^ k) p).totalDegree + k ≤ p.totalDegree := by
  induction k with
  | zero => simp [Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases ih with h | h
    · simp [h]
    by_cases hq : D ((D ^ k) p) = 0
    · exact Or.inl hq
    · have := hD.degree_succ _ hq
      exact Or.inr (by omega)

theorem Lowers.pow_degree_le {D : Module.End ℝ (MvPolynomial σ ℝ)}
    (hD : Lowers D) (p : MvPolynomial σ ℝ) (k : ℕ) :
    ((D ^ k) p).totalDegree ≤ p.totalDegree := by
  rcases hD.pow_bound p k with h | h
  · simp [h]
  · omega

theorem Lowers.pow_apply_eq_zero {D : Module.End ℝ (MvPolynomial σ ℝ)}
    (hD : Lowers D) {p : MvPolynomial σ ℝ} {k : ℕ} (hk : p.totalDegree < k) :
    (D ^ k) p = 0 :=
  (hD.pow_bound p k).resolve_right (by omega)

theorem expNeg_eq_sum {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D)
    (p : MvPolynomial σ ℝ) (m : ℕ) (hm : p.totalDegree ≤ m) :
    rotorExpNeg D p =
      ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k / k.factorial) • (D ^ k) p := by
  unfold rotorExpNeg
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  rw [hD.pow_apply_eq_zero (p := p) (by simpa using hk), smul_zero]

private def boundedDegree (σ : Type*) (m : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) where
  carrier := {p | p.totalDegree ≤ m}
  zero_mem' := by simp
  add_mem' hp hq := (totalDegree_add _ _).trans (max_le hp hq)
  smul_mem' r _ hp := (totalDegree_smul_le r _).trans hp

private def restrictDegree {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D)
    (m : ℕ) : Module.End ℝ (boundedDegree σ m) :=
  D.restrict fun p hp => by
    change p.totalDegree ≤ m at hp
    change (D p).totalDegree ≤ m
    simpa using (hD.pow_degree_le p 1).trans hp

private theorem restrictDegree_pow {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D)
    {m : ℕ} (p : boundedDegree σ m) (k : ℕ) :
    (((restrictDegree hD m) ^ k) p : MvPolynomial σ ℝ) = (D ^ k) p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ', Module.End.mul_apply]
    change D (↑(((restrictDegree hD m) ^ k) p)) = _
    rw [ih]

private theorem restrictDegree_nil {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D)
    (m : ℕ) : restrictDegree hD m ^ (m + 1) = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [restrictDegree_pow]
  have hp : (p : MvPolynomial σ ℝ).totalDegree ≤ m := p.property
  exact hD.pow_apply_eq_zero (Nat.lt_succ_of_le hp)

theorem Lowers.add {D B : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D) (hB : Lowers B) :
    Lowers (D + B) := by
  intro p a h
  simp [hD p a h, hB p a h]

theorem Lowers.smul {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D) (r : ℝ) :
    Lowers (r • D) := by
  intro p a h
  simp [hD p a h]

theorem Lowers.neg {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D) :
    Lowers (-D) := by
  intro p a h
  simp [hD p a h]

private theorem restrictDegree_exp {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D)
    {m : ℕ} (p : boundedDegree σ m) :
    (IsNilpotent.exp (restrictDegree hD.neg m) p : MvPolynomial σ ℝ) = rotorExpNeg D p := by
  rw [IsNilpotent.exp_eq_sum (restrictDegree_nil hD.neg m),
    expNeg_eq_sum hD _ m (show (p : MvPolynomial σ ℝ).totalDegree ≤ m from p.property)]
  have hrat (k : ℕ) (A : Module.End ℝ (boundedDegree σ m)) :
      ((k.factorial : ℚ)⁻¹) • A = (k.factorial : ℝ)⁻¹ • A := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast]
  simp only [hrat, LinearMap.sum_apply, LinearMap.smul_apply]
  change (boundedDegree σ m).subtype (∑ k ∈ Finset.range (m + 1), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (k.factorial : ℝ)⁻¹ • (↑((restrictDegree hD.neg m ^ k) p) : MvPolynomial σ ℝ) = _
  rw [restrictDegree_pow]
  rw [show -D = (-1 : ℝ) • D from (neg_one_smul ℝ D).symm, smul_pow,
    LinearMap.smul_apply, smul_smul]
  rw [div_eq_mul_inv, mul_comm]

theorem expNeg_add {D B : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D) (hB : Lowers B)
    (hDB : Commute D B) (p : MvPolynomial σ ℝ) :
    rotorExpNeg (D + B) p = rotorExpNeg D (rotorExpNeg B p) := by
  let m := p.totalDegree
  let q : boundedDegree σ m := ⟨p, show p.totalDegree ≤ m from le_rfl⟩
  have hadd : restrictDegree (hD.add hB).neg m =
      restrictDegree hD.neg m + restrictDegree hB.neg m := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact neg_add _ _
  have hcomm : Commute (restrictDegree hD.neg m) (restrictDegree hB.neg m) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (hDB.neg_left.neg_right).eq (x : MvPolynomial σ ℝ)
  have hnD : IsNilpotent (restrictDegree hD.neg m) := ⟨m + 1, restrictDegree_nil hD.neg m⟩
  have hnB : IsNilpotent (restrictDegree hB.neg m) := ⟨m + 1, restrictDegree_nil hB.neg m⟩
  have hex := IsNilpotent.exp_add_of_commute (A := Module.End ℝ (boundedDegree σ m))
    hcomm hnD hnB
  rw [← hadd] at hex
  have happ := congrArg (fun P : boundedDegree σ m => (P : MvPolynomial σ ℝ))
    (LinearMap.congr_fun hex q)
  rw [Module.End.mul_apply, restrictDegree_exp (hD.add hB), restrictDegree_exp hD,
    restrictDegree_exp hB] at happ
  exact happ

theorem expNeg_zero (p : MvPolynomial σ ℝ) :
    rotorExpNeg 0 p = p := by
  rw [rotorExpNeg, Finset.sum_eq_single 0]
  · simp [Module.End.one_apply]
  · intro k _ hk
    simp [zero_pow hk]
  · simp

theorem expNeg_inverse {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D)
    (p : MvPolynomial σ ℝ) :
    rotorExpNeg D (rotorExpNeg (-D) p) = p := by
  rw [← expNeg_add hD hD.neg (Commute.refl D).neg_right, add_neg_cancel, expNeg_zero]

theorem expNeg_semiconj {D B A : Module.End ℝ (MvPolynomial σ ℝ)}
    (hB : Lowers B) (h : SemiconjBy A D B)
    (p : MvPolynomial σ ℝ) (hle : (A p).totalDegree ≤ p.totalDegree) :
    A (rotorExpNeg D p) = rotorExpNeg B (A p) := by
  rw [expNeg_eq_sum hB _ p.totalDegree hle, rotorExpNeg, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  exact congrArg (_ • ·) (LinearMap.congr_fun (h.pow_right k).eq p)

theorem expNeg_smul_input {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : Lowers D)
    (p : MvPolynomial σ ℝ) (r : ℝ) :
    rotorExpNeg D (r • p) = r • rotorExpNeg D p := by
  have h : Commute (r • (1 : Module.End ℝ (MvPolynomial σ ℝ))) D :=
    (Commute.one_left D).smul_left r
  exact (expNeg_semiconj hD h p (totalDegree_smul_le r p)).symm

end

end SigmaModel.RotorCollision
