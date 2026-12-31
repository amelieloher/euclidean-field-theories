module

public import YMFlow.M2.Proofs.HeatGauss.LogExp
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M2.Statements.Heat
public import Mathlib.Logic.Equiv.Fin.Basic
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Series.Series01

/-!
# x.heatgauss, helper: `Λ = -log T_t exp(-y)` solves the heat recursion

In `B = (ℝ[σ][t])⟦s⟧`: `M = Σ_k s^k T_t E_k` with `T_t p = Σ_m t^m 𝓛^m p / m!` solves `∂_t M = 𝓛 M`, so
`Λ = logS M (n+1)` solves `∂_t Λ = 𝓛 Λ - ½ 𝔅(Λ, Λ)` modulo `s^{n+1}` (`logODE`). In coefficients `Λ_{j,k}` (of `s^j t^k`):
`(k+1) Λ_{j,k+1} = 𝓛 Λ_{j,k} - ½ Σ 𝔅(Λ_{i,a}, Λ_{j-i,k-a})`, `Λ_{0,k} = 0`, and `Λ_{j,0} = y_j` for `E = expS y n`.
-/

public section

noncomputable section

open Finset MvPolynomial

namespace YMFlow.M2.Proofs.HeatGauss

section Lifts

variable {S : Type*} [CommRing S] [Algebra ℝ S] {ι : Type*} [Fintype ι]

theorem coeff_lapD_liftS (D : ι → Derivation ℝ S S) (G : ι → ι → ℝ) (x : PowerSeries S) (j : ℕ) :
    PowerSeries.coeff j (lapD (fun a => Lib.Series.liftS (D a)) G x) = lapD D G (PowerSeries.coeff j x) := by
  simp only [lapD, map_sum, PowerSeries.coeff_smul, Lib.Series.coeff_liftS]

theorem coeff_bilD_liftS (D : ι → Derivation ℝ S S) (G : ι → ι → ℝ) (x y : PowerSeries S) (j : ℕ) :
    PowerSeries.coeff j (bilD (fun a => Lib.Series.liftS (D a)) G x y) =
      ∑ p ∈ antidiagonal j, bilD D G (PowerSeries.coeff p.1 x) (PowerSeries.coeff p.2 y) := by
  simp only [bilD, map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_mul, Lib.Series.coeff_liftS, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem coeff_lapD_liftP (D : ι → Derivation ℝ S S) (G : ι → ι → ℝ) (x : Polynomial S) (k : ℕ) :
    (lapD (fun a => liftP (D a)) G x).coeff k = lapD D G (x.coeff k) := by
  simp only [lapD, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, coeff_liftP]

theorem coeff_bilD_liftP (D : ι → Derivation ℝ S S) (G : ι → ι → ℝ) (x y : Polynomial S) (k : ℕ) :
    (bilD (fun a => liftP (D a)) G x y).coeff k =
      ∑ p ∈ antidiagonal k, bilD D G (x.coeff p.1) (y.coeff p.2) := by
  simp only [bilD, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_mul, coeff_liftP,
    Finset.smul_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

end Lifts

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem lapD_pderiv (G : σ → σ → ℝ) (p : MvPolynomial σ ℝ) :
    lapD (fun a => (pderiv a : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ))) G p = Lib.Gaussian.lapP G p := by
  simp only [lapD, Lib.Gaussian.lapP, C_mul']

theorem bilD_pderiv (G : σ → σ → ℝ) (f g : MvPolynomial σ ℝ) :
    bilD (fun a => (pderiv a : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ))) G f g = Lib.Gaussian.bilP G f g := by
  simp only [bilD, Lib.Gaussian.bilP, C_mul', smul_mul_assoc]

/-- The derivations `∂_a` on `ℝ[σ][t]`. -/
@[expose] def DA (a : σ) : Derivation ℝ (Polynomial (MvPolynomial σ ℝ)) (Polynomial (MvPolynomial σ ℝ)) :=
  liftP (pderiv a)

/-- `∂_t` on `ℝ[σ][t]`. -/
@[expose] def DtA : Derivation ℝ (Polynomial (MvPolynomial σ ℝ)) (Polynomial (MvPolynomial σ ℝ)) :=
  (Polynomial.derivative' (R := MvPolynomial σ ℝ)).restrictScalars ℝ

omit [Fintype σ] [DecidableEq σ] in
theorem DA_eq : (DA : σ → _) = fun a => liftP (pderiv a) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem coeff_DtA (x : Polynomial (MvPolynomial σ ℝ)) (k : ℕ) :
    (DtA x).coeff k = x.coeff (k + 1) * ((k : MvPolynomial σ ℝ) + 1) := by
  simp [DtA, Polynomial.coeff_derivative]

/-- `T_t p = Σ_m t^m 𝓛^m p / m!`. -/
@[expose] def Tt (G : σ → σ → ℝ) (p : MvPolynomial σ ℝ) : Polynomial (MvPolynomial σ ℝ) :=
  ∑ m ∈ range (p.totalDegree + 1), Polynomial.monomial m (C ((m.factorial : ℝ)⁻¹) * (Lib.Gaussian.lapP G)^[m] p)

theorem coeff_Tt (G : σ → σ → ℝ) (p : MvPolynomial σ ℝ) (k : ℕ) :
    (Tt G p).coeff k = C ((k.factorial : ℝ)⁻¹) * (Lib.Gaussian.lapP G)^[k] p := by
  unfold Tt
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Lib.Gaussian.iterate_lapP_eq_zero G (by simp only [mem_range] at h; omega), mul_zero]

theorem Tt_ode (G : σ → σ → ℝ) (p : MvPolynomial σ ℝ) : DtA (Tt G p) = lapD DA G (Tt G p) := by
  ext k
  rw [coeff_DtA, DA_eq, coeff_lapD_liftP, coeff_Tt, coeff_Tt, lapD_pderiv, Lib.Gaussian.lapP_C_mul,
    ← Function.iterate_succ_apply' (Lib.Gaussian.lapP G)]
  have e : ((k : MvPolynomial σ ℝ) + 1) = C ((k : ℝ) + 1) := by simp
  rw [e, mul_comm, ← mul_assoc, ← map_mul, Nat.factorial_succ, Nat.cast_mul]
  congr 2
  push_cast
  field_simp

omit [DecidableEq σ] in
theorem Tt_one (G : σ → σ → ℝ) : Tt G 1 = 1 := by
  simp [Tt]

omit [DecidableEq σ] in
theorem eval₂_Tt (G : σ → σ → ℝ) (p : MvPolynomial σ ℝ) (V : σ → ℝ) :
    (Tt G p).eval₂ (eval V) 1 = eval V (Lib.Gaussian.heatT G p) := by
  simp [Tt, Lib.Gaussian.heatT, Lib.Gaussian.heatN, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, map_sum]

/-- The derivations `∂_a`, `∂_t` on `ℝ[σ][t]⟦s⟧`. -/
@[expose] def DB (a : σ) : Derivation ℝ (PowerSeries (Polynomial (MvPolynomial σ ℝ)))
    (PowerSeries (Polynomial (MvPolynomial σ ℝ))) := Lib.Series.liftS (DA a)

@[expose] def DtB : Derivation ℝ (PowerSeries (Polynomial (MvPolynomial σ ℝ)))
    (PowerSeries (Polynomial (MvPolynomial σ ℝ))) := Lib.Series.liftS DtA

/-- `M = Σ_k s^k T_t E_k`. -/
@[expose] def flowM (G : σ → σ → ℝ) (E : PowerSeries (MvPolynomial σ ℝ)) :
    PowerSeries (Polynomial (MvPolynomial σ ℝ)) := PowerSeries.mk fun k => Tt G (PowerSeries.coeff k E)

omit [Fintype σ] [DecidableEq σ] in
theorem DB_eq : (DB : σ → _) = fun a => Lib.Series.liftS (DA a) := rfl

theorem flowM_ode (G : σ → σ → ℝ) (E : PowerSeries (MvPolynomial σ ℝ)) :
    DtB (flowM G E) = lapD DB G (flowM G E) := by
  refine PowerSeries.ext fun j => ?_
  rw [DtB, Lib.Series.coeff_liftS, DB_eq, coeff_lapD_liftS]
  simp only [flowM, PowerSeries.coeff_mk]
  exact Tt_ode G _

omit [DecidableEq σ] in
theorem constantCoeff_flowM (G : σ → σ → ℝ) {E : PowerSeries (MvPolynomial σ ℝ)}
    (hE : PowerSeries.constantCoeff E = 1) : PowerSeries.constantCoeff (flowM G E) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, flowM, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hE, Tt_one]

theorem constantCoeff_logS {A : Type*} [CommRing A] [Algebra ℚ A] {M : PowerSeries A}
    (hM : PowerSeries.constantCoeff M = 1) (n : ℕ) : PowerSeries.constantCoeff (logS M n) = 0 := by
  unfold logS
  rw [map_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [map_rat_smul, map_pow, map_sub, hM, map_one, sub_self,
    zero_pow (by simp only [mem_Icc] at hr; omega), smul_zero]

theorem flow_dvd (G : σ → σ → ℝ) {E : PowerSeries (MvPolynomial σ ℝ)} (hE : PowerSeries.constantCoeff E = 1)
    (n : ℕ) : PowerSeries.X ^ (n + 1) ∣ DtB (logS (flowM G E) (n + 1)) - lapD DB G (logS (flowM G E) (n + 1)) +
      (1 / 2 : ℝ) • bilD DB G (logS (flowM G E) (n + 1)) (logS (flowM G E) (n + 1)) := by
  rw [← Ideal.mem_span_singleton]
  refine logODE DB DtB G _ ?_ (flowM G E) (geomS (flowM G E) (n + 1)) _ ?_
    (fun E' => derivation_logS E' _ _) (flowM_ode G E)
  · intro a x hx
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hx ⊢
    intro m hm
    simp only [DB_eq, Lib.Series.coeff_liftS, hx m hm, map_zero]
  · have hX : (PowerSeries.X : PowerSeries (Polynomial (MvPolynomial σ ℝ))) ∣ 1 - flowM G E :=
      PowerSeries.X_dvd_iff.2 (by rw [map_sub, map_one, constantCoeff_flowM G hE, sub_self])
    rw [geomS_mul, Ideal.mem_span_singleton]
    exact (dvd_neg).2 (pow_dvd_pow_of_dvd hX _)

/-- `Λ_{j,k}`, the coefficient of `s^j t^k` of `Λ = logS M (n+1)`. -/
@[expose] def lam (G : σ → σ → ℝ) (E : PowerSeries (MvPolynomial σ ℝ)) (n j k : ℕ) : MvPolynomial σ ℝ :=
  (PowerSeries.coeff j (logS (flowM G E) (n + 1))).coeff k

theorem lam_rec (G : σ → σ → ℝ) {E : PowerSeries (MvPolynomial σ ℝ)} (hE : PowerSeries.constantCoeff E = 1)
    (n j : ℕ) (hj : j ≤ n) (k : ℕ) :
    lam G E n j (k + 1) * ((k : MvPolynomial σ ℝ) + 1) - Lib.Gaussian.lapP G (lam G E n j k) +
      (1 / 2 : ℝ) • ∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal k,
        Lib.Gaussian.bilP G (lam G E n p.1 q.1) (lam G E n p.2 q.2) = 0 := by
  have h := PowerSeries.X_pow_dvd_iff.1 (flow_dvd G hE n) j (by omega)
  have h2 := congrArg (fun x => Polynomial.coeff x k) h
  rw [DB_eq, DA_eq] at h2
  simp only [map_add, map_sub, PowerSeries.coeff_smul, DtB, Lib.Series.coeff_liftS, coeff_lapD_liftS,
    coeff_bilD_liftS, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_smul, coeff_DtA,
    coeff_lapD_liftP, Polynomial.finsetSum_coeff, coeff_bilD_liftP, lapD_pderiv, bilD_pderiv,
    Polynomial.coeff_zero] at h2
  simp only [lam]
  exact h2

omit [DecidableEq σ] in
theorem lam_zero (G : σ → σ → ℝ) {E : PowerSeries (MvPolynomial σ ℝ)} (hE : PowerSeries.constantCoeff E = 1)
    (n k : ℕ) : lam G E n 0 k = 0 := by
  rw [lam, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logS (constantCoeff_flowM G hE),
    Polynomial.coeff_zero]

theorem lam_time_zero (G : σ → σ → ℝ) {y : PowerSeries (MvPolynomial σ ℝ)}
    (hy : PowerSeries.constantCoeff y = 0) (n j : ℕ) (hj : j ≤ n) :
    lam G (expS y n) n j 0 = PowerSeries.coeff j y := by
  set φ := PowerSeries.map (Polynomial.constantCoeff (R := MvPolynomial σ ℝ))
  have hM : φ (flowM G (expS y n)) = expS y n := by
    ext k
    simp only [φ, PowerSeries.coeff_map, flowM, PowerSeries.coeff_mk, Polynomial.constantCoeff_apply,
      coeff_Tt]
    simp
  have hL : φ (logS (flowM G (expS y n)) (n + 1)) = logS (expS y n) (n + 1) := by
    unfold logS
    simp only [map_sum, map_rat_smul, map_pow, map_sub, map_one, hM]
  have h := PowerSeries.X_pow_dvd_iff.1 (logS_expS y hy n) j (by omega)
  rw [map_sub, sub_eq_zero, ← hL, PowerSeries.coeff_map, Polynomial.constantCoeff_apply] at h
  exact h

omit [DecidableEq σ] in
/-- At `t = 1` and at the point `V`, `Λ_j` is `[s^j] logS (Σ_k s^k (T E_k)(V))`. -/
theorem coeff_logS_eval (G : σ → σ → ℝ) (E : PowerSeries (MvPolynomial σ ℝ)) (n j : ℕ) (V : σ → ℝ) :
    ∃ K0, ∀ K, K0 ≤ K → PowerSeries.coeff j
      (logS (PowerSeries.mk fun k => eval V (Lib.Gaussian.heatT G (PowerSeries.coeff k E))) (n + 1)) =
        ∑ k ∈ range K, eval V (lam G E n j k) := by
  set Φ := PowerSeries.map (Polynomial.eval₂RingHom (eval V) 1)
  have hM : Φ (flowM G E) = PowerSeries.mk fun k => eval V (Lib.Gaussian.heatT G (PowerSeries.coeff k E)) := by
    refine PowerSeries.ext fun k => ?_
    simp only [Φ, PowerSeries.coeff_map, flowM, PowerSeries.coeff_mk, Polynomial.coe_eval₂RingHom, eval₂_Tt]
  have hL : Φ (logS (flowM G E) (n + 1)) =
      logS (PowerSeries.mk fun k => eval V (Lib.Gaussian.heatT G (PowerSeries.coeff k E))) (n + 1) := by
    unfold logS
    simp only [map_sum, map_rat_smul, map_pow, map_sub, map_one, hM]
  refine ⟨(PowerSeries.coeff j (logS (flowM G E) (n + 1))).natDegree + 1, fun K hK => ?_⟩
  rw [← hL, PowerSeries.coeff_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (n := K) (by omega)]
  simp [lam]

end YMFlow.M2.Proofs.HeatGauss
