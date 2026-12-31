module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Real.Basic

/-!
# x.heatgauss, helper: the formal logarithm and its heat equation

For derivations `D_a`, `∂_t` of a commutative algebra, `𝓛 = ½ Σ G_ab D_a D_b`, `𝔅(x,y) = Σ G_ab D_a x D_b y`: if
`∂_t M = 𝓛 M` and `Q M ≡ 1` modulo an ideal stable under the `D_a`, then `Λ` with `E Λ = -Q E M` for every derivation
solves `∂_t Λ = 𝓛 Λ - ½ 𝔅(Λ,Λ)` modulo the ideal. The truncated `-log`, `logS M n = Σ_{r=1}^n (-1)^r/r (M-1)^r`, has
`E(logS M n) = -(Σ_{r<n}(1-M)^r) E M`. Coefficientwise lifts of derivations to polynomials and power series.
-/

public section

noncomputable section

open Finset

namespace YMFlow.M2.Proofs.HeatGauss

section Abstract

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]

/-- `𝓛 x = Σ_{a,b} G_ab/2 D_a D_b x`. -/
@[expose] def lapD (D : ι → Derivation ℝ A A) (G : ι → ι → ℝ) (x : A) : A :=
  ∑ a, ∑ b, (G a b / 2) • D a (D b x)

/-- `𝔅(x,y) = Σ_{a,b} G_ab D_a x D_b y`. -/
@[expose] def bilD (D : ι → Derivation ℝ A A) (G : ι → ι → ℝ) (x y : A) : A :=
  ∑ a, ∑ b, G a b • (D a x * D b y)

theorem logODE (D : ι → Derivation ℝ A A) (Dt : Derivation ℝ A A) (G : ι → ι → ℝ) (I : Ideal A)
    (hI : ∀ a, ∀ x ∈ I, D a x ∈ I) (M Q Λ : A) (hQM : Q * M - 1 ∈ I)
    (hΛ : ∀ E : Derivation ℝ A A, E Λ = -(Q * E M)) (hM : Dt M = lapD D G M) :
    Dt Λ - lapD D G Λ + (1 / 2 : ℝ) • bilD D G Λ Λ ∈ I := by
  set π := Ideal.Quotient.mkₐ ℝ I
  have hmem : ∀ x, π x = 0 ↔ x ∈ I := fun x => by
    rw [show π x = Ideal.Quotient.mk I x from by rw [Ideal.Quotient.mkₐ_eq_mk]]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← hmem]
  have h1 : π Q * π M = 1 := by
    have := (hmem _).2 hQM
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have hQa : ∀ a, π (D a Q) = -(π Q ^ 2 * π (D a M)) := by
    intro a
    have h := (hmem _).2 (hI a _ hQM)
    rw [map_sub, Derivation.leibniz, Derivation.map_one_eq_zero, sub_zero, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul] at h
    calc π (D a Q) = π (D a Q) * (π Q * π M) := by rw [h1, mul_one]
      _ = π Q * (π Q * π (D a M) + π M * π (D a Q)) - π Q ^ 2 * π (D a M) := by ring
      _ = _ := by rw [h]; ring
  have hab : ∀ a b, π (D a (D b Λ)) = π Q ^ 2 * π (D a M) * π (D b M) - π Q * π (D a (D b M)) := by
    intro a b
    rw [hΛ (D b), map_neg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_neg, map_add, map_mul,
      map_mul, hQa]
    ring
  have hb : ∀ a, π (D a Λ) = -(π Q * π (D a M)) := fun a => by rw [hΛ, map_neg, map_mul]
  have ht : π (Dt Λ) = -(π Q * π (lapD D G M)) := by rw [hΛ, map_neg, map_mul, hM]
  rw [map_add, map_sub, map_smul, ht]
  simp only [lapD, bilD, map_sum, map_smul, map_mul, hab, hb, Finset.mul_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  simp only [Algebra.smul_def, div_eq_mul_inv, map_mul, map_one]
  ring

end Abstract

section Log

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℚ A]

/-- The truncated `-log M`: `Σ_{r=1}^n (-1)^r/r (M-1)^r`. -/
@[expose] def logS (M : A) (n : ℕ) : A := ∑ r ∈ Icc 1 n, ((-1) ^ r / r : ℚ) • (M - 1) ^ r

/-- `Σ_{r<n} (1-M)^r`, an inverse of `M` modulo `(1-M)^n`. -/
@[expose] def geomS (M : A) (n : ℕ) : A := ∑ r ∈ range n, (1 - M) ^ r

omit [Algebra ℚ A] in
theorem geomS_mul (M : A) (n : ℕ) : geomS M n * M - 1 = -(1 - M) ^ n := by
  have h := mul_neg_geom_sum (1 - M) n
  unfold geomS
  rw [sub_sub_cancel] at h
  rw [mul_comm, h]
  ring

theorem derivation_logS (E : Derivation K A A) (M : A) (n : ℕ) : E (logS M n) = -(geomS M n * E M) := by
  unfold logS geomS
  rw [map_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    show Icc 1 n = Ico 1 (n + 1) from by ext; simp only [mem_Icc, mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_rat_smul, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero, sub_zero,
    show 1 + r - 1 = r by omega, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_eq_mul]
  have hc : ((-1) ^ (1 + r) / ((1 + r : ℕ) : ℚ) : ℚ) * ((1 + r : ℕ) : ℚ) = (-1) ^ (1 + r) :=
    div_mul_cancel₀ _ (by positivity)
  rw [hc, Algebra.smul_def, map_pow, map_neg, map_one,
    show (1 - M) ^ r = (-1) ^ r * (M - 1) ^ r by rw [← mul_pow]; ring]
  ring

end Log

section Lift

variable {S : Type*} [CommRing S] [Algebra ℝ S]

/-- The coefficientwise map of a derivation, on polynomials. -/
@[expose] def liftPf (D : Derivation ℝ S S) (p : Polynomial S) : Polynomial S :=
  p.sum fun n a => Polynomial.monomial n (D a)

theorem coeff_liftPf (D : Derivation ℝ S S) (p : Polynomial S) (n : ℕ) :
    (liftPf D p).coeff n = D (p.coeff n) := by
  unfold liftPf Polynomial.sum
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

/-- The coefficientwise derivation on polynomials. -/
@[expose] def liftP (D : Derivation ℝ S S) : Derivation ℝ (Polynomial S) (Polynomial S) :=
  Derivation.mk'
    { toFun := liftPf D
      map_add' := fun f g => by ext n; simp [coeff_liftPf]
      map_smul' := fun c f => by
        ext n
        simp only [coeff_liftPf, RingHom.id_apply, Polynomial.coeff_smul, D.map_smul] }
    fun f g => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_liftPf, smul_eq_mul, Polynomial.coeff_add,
        Polynomial.coeff_mul, map_sum, Derivation.leibniz, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun p _ => by simp only [Prod.fst_swap, Prod.snd_swap]

theorem coeff_liftP (D : Derivation ℝ S S) (p : Polynomial S) (n : ℕ) :
    (liftP D p).coeff n = D (p.coeff n) := coeff_liftPf D p n

end Lift

end YMFlow.M2.Proofs.HeatGauss
