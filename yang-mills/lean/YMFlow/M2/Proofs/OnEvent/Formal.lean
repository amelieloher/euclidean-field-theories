module

public import YMFlow.Lib.Poly.Poly04

/-!
# OnEvent: the formal derivation of the cumulant formulas (09:336-356)

A linear map `E : A → R` between commutative algebras (the Gaussian expectation, from the polynomials in
`(A, B)` to those in `B`), derivations `dA b`, `dR b` (`∂/∂B_b`), `lam b ∈ A` (`∂_b Y_0`), `kap b ∈ R`
(`(K'B)_b`) with `∂_b E p = E(∂_b p) - E(λ_b p) + κ_b E p`. For vertices `y_j`, `j ≥ 1`, and
`e = exp(-Σ s^j y_j)`, the formal average `⟨F⟩ = E(F e)/E(e)` satisfies
`∂_b⟨F⟩ = ⟨D_b F⟩ - ⟨F⟩⟨D_b 1⟩` with `D_b F = ∂_b F - F L_b`, `L_b = λ_b + Σ s^j ∂_b y_j`, and
`𝒫 = -log E(e)` satisfies `∂_b 𝒫 + κ_b = -⟨D_b 1⟩`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open PowerSeries Finset YMFlow.Lib.Series YMFlow.Lib.Poly

/-! ## The logarithm -/

section Log

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The series `-log Nu`, for a series `Nu` with constant coefficient one. -/
def logN (Nu : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun j => ∑ r ∈ Icc (1 : ℕ) j, ((-1 : ℝ) ^ r / r) • sumCompR r j fun ks => ∏ i, coeff (ks i) Nu

private theorem coeff_logN {Nu : PowerSeries R} (h : constantCoeff Nu = 1) {j k : ℕ} (hj : j ≤ k) :
    coeff j (logN Nu) = coeff j (∑ r ∈ Icc (1 : ℕ) k, ((-1 : ℝ) ^ r / r) • (Nu - 1) ^ r) := by
  have h0 : constantCoeff (Nu - 1) = 0 := by simp [h]
  have e : ∀ r : ℕ, coeff j (((-1 : ℝ) ^ r / r) • (Nu - 1) ^ r) =
      ((-1 : ℝ) ^ r / r) • sumCompR r j fun ks => ∏ i, coeff (ks i) Nu := fun r => by
    rw [PowerSeries.coeff_smul, coeff_pow_eq _ h0]
    congr 1
    refine sumCompR_congr fun ks h1 _ => Finset.prod_congr rfl fun i _ => ?_
    have := h1 i
    rw [map_sub, coeff_one, if_neg (by omega), sub_zero]
  rw [logN, coeff_mk, map_sum]
  simp only [e]
  refine Finset.sum_subset (Icc_subset_Icc le_rfl hj) fun r hr hr' => ?_
  simp only [mem_Icc] at hr hr'
  rw [sumCompR_eq_zero (by omega), smul_zero]

/-- `Nu ∂(-log Nu) = -∂Nu`. -/
theorem mul_liftS_logN {Nu : PowerSeries R} (h : constantCoeff Nu = 1) (D : Derivation ℝ R R) :
    Nu * liftS D (logN Nu) = -liftS D Nu := by
  ext j
  set U := Nu - 1 with hU
  have h0 : constantCoeff U = 0 := by simp [hU, h]
  set Q := ∑ r ∈ Icc (1 : ℕ) (j + 1), ((-1 : ℝ) ^ r / r) • U ^ r with hQ
  have hDU : liftS D U = liftS D Nu := by rw [hU, map_sub, Derivation.map_one_eq_zero, sub_zero]
  have h1 : coeff j (Nu * liftS D (logN Nu)) = coeff j (Nu * liftS D Q) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.mem_antidiagonal.1 hx
    rw [coeff_liftS, coeff_liftS, coeff_logN h (by omega : x.2 ≤ j + 1)]
  have h2 : liftS D Q = -(∑ i ∈ range (j + 1), (-U) ^ i) * liftS D Nu := by
    rw [hQ, map_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    have : Icc 1 (j + 1) = Ico (0 + 1) (j + 1 + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [this, ← Finset.sum_Ico_add' (fun r : ℕ => liftS D (((-1 : ℝ) ^ r / r) • U ^ r)) 0 (j + 1) 1,
      ← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, Derivation.leibniz_pow, hDU, add_tsub_cancel_right,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (by positivity), smul_eq_mul, neg_pow U i,
      pow_succ, mul_neg_one, neg_smul, Algebra.smul_def, map_pow, map_neg, map_one]
    ring
  have h3 : Nu * liftS D Q = -liftS D Nu + (-U) ^ (j + 1) * liftS D Nu := by
    have hg := mul_neg_geom_sum (-U) (j + 1)
    have hN : Nu = 1 - -U := by rw [hU]; ring
    rw [h2]
    calc _ = -((1 - -U) * ∑ i ∈ range (j + 1), (-U) ^ i) * liftS D Nu := by rw [← hN]; ring
      _ = _ := by rw [hg]; ring
  rw [h1, h3, map_add, add_eq_left]
  have hd : X ^ (j + 1) ∣ (-U) ^ (j + 1) * liftS D Nu :=
    Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp [h0])) _) _
  exact X_pow_dvd_iff.1 hd j (by omega)

end Log

/-! ## Formal averages -/

section Avg

variable {A R ι : Type*} [CommRing A] [Algebra ℝ A] [CommRing R] [Algebra ℝ R]

/-- The data of the formal averages: the expectation `E` with the rule of Gaussian integration by parts, and
the vertices `y_j`, `j ≥ 1`. -/
structure FormalData (A R ι : Type*) [CommRing A] [Algebra ℝ A] [CommRing R] [Algebra ℝ R] where
  E : A →ₗ[ℝ] R
  E_one : E 1 = 1
  dA : ι → Derivation ℝ A A
  dR : ι → Derivation ℝ R R
  lam : ι → A
  kap : ι → R
  rule : ∀ b p, dR b (E p) = E (dA b p) - E (lam b * p) + kap b * E p
  y : ℕ → A

namespace FormalData

variable (F : FormalData A R ι)

/-- The coefficientwise expectation. -/
def Es (f : PowerSeries A) : PowerSeries R := PowerSeries.mk fun k => F.E (coeff k f)

theorem coeff_Es (f : PowerSeries A) (k : ℕ) : coeff k (F.Es f) = F.E (coeff k f) := by simp [Es]

theorem Es_add (f g : PowerSeries A) : F.Es (f + g) = F.Es f + F.Es g := by
  ext k; simp [coeff_Es]

theorem Es_sub (f g : PowerSeries A) : F.Es (f - g) = F.Es f - F.Es g := by
  ext k; simp [coeff_Es]

/-- The series `exp(-Σ_{j ≥ 1} s^j y_j)`. -/
def ex : PowerSeries A := PowerSeries.mk fun k => ek F.y k

/-- The series `L_b = λ_b + Σ_{j ≥ 1} s^j ∂_b y_j`. -/
def Ls (b : ι) : PowerSeries A := C (F.lam b) + liftS (F.dA b) (ySer F.y)

/-- `D_b F = ∂_b F - F L_b`. -/
def Dd (b : ι) (f : PowerSeries A) : PowerSeries A := liftS (F.dA b) f - f * F.Ls b

theorem liftS_ex (D : Derivation ℝ A A) : liftS D F.ex = -(liftS D (ySer F.y) * F.ex) := by
  ext k
  rw [coeff_liftS, ex, coeff_mk, derivation_ek, map_neg, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (liftS D (ySer F.y)) * coeff b (PowerSeries.mk fun k => ek F.y k)),
    Finset.sum_range_succ']
  simp [coeff_liftS, ySer]

/-- The numerator `E(F e)`. -/
def num (f : PowerSeries A) : PowerSeries R := F.Es (f * F.ex)

theorem rule_Es (b : ι) (f : PowerSeries A) :
    liftS (F.dR b) (F.Es f) = F.Es (liftS (F.dA b) f) - F.Es (C (F.lam b) * f) + C (F.kap b) * F.Es f := by
  ext k
  simp only [coeff_liftS, coeff_Es, map_add, map_sub, coeff_C_mul, F.rule]

/-- `∂_b E(F e) = E(D_bF e) + κ_b E(F e)`. -/
theorem liftS_num (b : ι) (f : PowerSeries A) :
    liftS (F.dR b) (F.num f) = F.num (F.Dd b f) + C (F.kap b) * F.num f := by
  rw [num, rule_Es, ← Es_sub, num]
  congr 2
  rw [Derivation.leibniz, liftS_ex, Dd, Ls]
  simp only [smul_eq_mul]
  ring

theorem const_num_one : constantCoeff (F.num 1) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, num, one_mul, coeff_Es, ex, coeff_mk, ek_zero, F.E_one]

/-- The formal average: `avg F · E(e) = E(F e)`. -/
def avg (f : PowerSeries A) : PowerSeries R := F.num f * invOfUnit (F.num 1) 1

theorem avg_mul (f : PowerSeries A) : F.avg f * F.num 1 = F.num f := by
  rw [avg, mul_assoc, mul_comm (invOfUnit _ _), mul_invOfUnit _ _ (by simp [const_num_one]), mul_one]

theorem isUnit_num_one : IsUnit (F.num 1) :=
  isUnit_iff_constantCoeff.2 (by rw [const_num_one]; exact isUnit_one)

theorem eq_avg {f : PowerSeries A} {g : PowerSeries R} (h : g * F.num 1 = F.num f) : g = F.avg f :=
  F.isUnit_num_one.mul_right_cancel (h.trans (F.avg_mul f).symm)

/-- `∂_b⟨F⟩ = ⟨D_bF⟩ - ⟨F⟩⟨D_b1⟩`. -/
theorem liftS_avg (b : ι) (f : PowerSeries A) :
    liftS (F.dR b) (F.avg f) = F.avg (F.Dd b f) - F.avg f * F.avg (F.Dd b 1) := by
  have h := congrArg (liftS (F.dR b)) (F.avg_mul f)
  rw [Derivation.leibniz, liftS_num, liftS_num, smul_eq_mul, smul_eq_mul] at h
  refine F.isUnit_num_one.mul_right_cancel ?_
  linear_combination h - F.avg_mul (F.Dd b f) + F.avg f * F.avg_mul (F.Dd b 1) -
    C (F.kap b) * F.avg_mul f

/-- `𝒫 = -log E(e)`. -/
def Pser : PowerSeries R := logN (F.num 1)

/-- `∂_b 𝒫 = -⟨D_b 1⟩ - κ_b`. -/
theorem liftS_Pser (b : ι) : liftS (F.dR b) F.Pser = -F.avg (F.Dd b 1) - C (F.kap b) := by
  have h := mul_liftS_logN F.const_num_one (F.dR b)
  rw [liftS_num] at h
  refine F.isUnit_num_one.mul_right_cancel ?_
  rw [Pser]
  linear_combination h + F.avg_mul (F.Dd b 1)

/-- The coefficients of the average of a series of polynomials. -/
theorem coeff_avg (f : PowerSeries A) (k : ℕ) :
    coeff k (F.avg f) = ∑ x ∈ antidiagonal k, coeff x.2 (F.avg (C (coeff x.1 f))) := by
  have h : (PowerSeries.mk fun k => ∑ x ∈ antidiagonal k, coeff x.2 (F.avg (C (coeff x.1 f)))) = F.avg f := by
    refine F.eq_avg ?_
    ext k
    have h1 : coeff k (F.num f) = ∑ x ∈ antidiagonal k, coeff x.2 (F.num (C (coeff x.1 f))) := by
      simp only [num, coeff_Es, coeff_C_mul]
      rw [coeff_mul, map_sum]
    have h2 : ∀ x ∈ antidiagonal k, coeff x.2 (F.num (C (coeff x.1 f))) =
        ∑ y ∈ antidiagonal x.2, coeff y.1 (F.avg (C (coeff x.1 f))) * coeff y.2 (F.num 1) := fun x _ => by
      rw [← F.avg_mul, coeff_mul]
    rw [h1, Finset.sum_congr rfl h2, coeff_mul]
    simp only [coeff_mk, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨⟨i, j⟩, ⟨k', l⟩⟩ hx
      simp only [mem_sigma, mem_antidiagonal] at hx
      obtain ⟨g1, g2⟩ := hx
      subst g1 g2
      simp [add_assoc]
  rw [← h, coeff_mk]

/-! ### The derivatives of `𝒫` of the orders one, two, three -/

/-- `D_{b(i_1)} ⋯ D_{b(i_k)} 1` for a list of indices. -/
def Dl : List ι → PowerSeries A
  | [] => 1
  | b :: L => F.Dd b (Dl L)

theorem liftS_avg_Dl (b : ι) (L : List ι) :
    liftS (F.dR b) (F.avg (F.Dl L)) = F.avg (F.Dl (b :: L)) - F.avg (F.Dl L) * F.avg (F.Dl [b]) :=
  F.liftS_avg b _

theorem deriv_one (a : ι) : liftS (F.dR a) F.Pser + C (F.kap a) = -F.avg (F.Dl [a]) := by
  rw [liftS_Pser]
  simp only [Dl]
  ring

theorem deriv_two (a b : ι) :
    liftS (F.dR b) (liftS (F.dR a) F.Pser + C (F.kap a)) =
      -F.avg (F.Dl [b, a]) + F.avg (F.Dl [a]) * F.avg (F.Dl [b]) := by
  rw [deriv_one, map_neg, liftS_avg_Dl]
  ring

theorem deriv_three (a b c : ι) :
    liftS (F.dR c) (liftS (F.dR b) (liftS (F.dR a) F.Pser + C (F.kap a))) =
      -F.avg (F.Dl [c, b, a]) + F.avg (F.Dl [b, a]) * F.avg (F.Dl [c]) +
        F.avg (F.Dl [c, a]) * F.avg (F.Dl [b]) + F.avg (F.Dl [c, b]) * F.avg (F.Dl [a]) -
        2 * (F.avg (F.Dl [a]) * F.avg (F.Dl [b]) * F.avg (F.Dl [c])) := by
  rw [deriv_two, map_add, map_neg, Derivation.leibniz, liftS_avg_Dl, liftS_avg_Dl, liftS_avg_Dl]
  simp only [smul_eq_mul]
  ring

end FormalData

end Avg

end YMFlow.M2.Proofs.OnEvent
