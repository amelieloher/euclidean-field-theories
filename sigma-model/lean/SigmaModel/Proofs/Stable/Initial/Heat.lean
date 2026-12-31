module

public import SigmaModel.Statements.Stable.Lines
public import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz
public import SigmaModel.Proofs.Bg.Complex.Roots.LogDerivativeRoots
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Topology.MetricSpace.Algebra

/-!
# Directional heat on longitudinal lines

Proof of `RotorAxisHeat.Stmt` (L6426).
-/

public section

noncomputable section

namespace SigmaModel

open MvPolynomial Filter
open scoped Topology

variable {V : Type*} {d : ℕ}

private def axisLine (x : V × Fin (d + 1) → ℝ) : RotorPoly V d →ₐ[ℝ] Polynomial ℝ :=
  aeval fun j => Polynomial.C (x j) + Polynomial.C (rotorAxis V d j) * Polynomial.X

private theorem aeval_axisLine (x : V × Fin (d + 1) → ℝ) (p : RotorPoly V d) (s : ℂ) :
    Polynomial.aeval s (axisLine x p) =
      aeval (fun j => (x j : ℂ) + s * (rotorAxis V d j : ℂ)) p := by
  unfold axisLine
  rw [comp_aeval_apply]
  congr 2
  funext j
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  simp only [Complex.coe_algebraMap, mul_comm s]

private theorem axisLine_degree (x : V × Fin (d + 1) → ℝ) (p : RotorPoly V d) :
    (axisLine x p).natDegree ≤ p.totalDegree := by
  have hvar (j : V × Fin (d + 1)) : (axisLine x (X j)).natDegree ≤ 1 := by
    rw [axisLine, aeval_X]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  unfold axisLine at hvar ⊢
  rw [aeval_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun j _ =>
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m j) (hvar j)))
      |>.trans (le_totalDegree hm))

private theorem axisDeriv_apply [Fintype V] (p : RotorPoly V d) :
    rotorAxisDeriv d p = ∑ i : V, pderiv (i, (0 : Fin (d + 1))) p := by
  simp [rotorAxisDeriv, rotorPartial, LinearMap.sum_apply]

private theorem axisDeriv_X [Fintype V] (j : V × Fin (d + 1)) :
    rotorAxisDeriv d (X j : RotorPoly V d) = C (rotorAxis V d j) := by
  classical
  rw [axisDeriv_apply]
  by_cases h : j.2 = 0
  · obtain ⟨i, a⟩ := j
    change a = 0 at h
    subst a
    rw [Finset.sum_eq_single i]
    · simp [rotorAxis]
    · intro k _ hk
      exact pderiv_X_of_ne (fun hki => hk (congrArg Prod.fst hki).symm)
    · simp
  · simp only [rotorAxis, ite_eq_right h, map_zero]
    exact Finset.sum_eq_zero fun i _ =>
      pderiv_X_of_ne (fun hj => h (congrArg Prod.snd hj))

private theorem axisLine_derivative [Fintype V] (x : V × Fin (d + 1) → ℝ)
    (p : RotorPoly V d) :
    (axisLine x p).derivative = axisLine x (rotorAxisDeriv d p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [axisLine, axisDeriv_apply]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hmul : rotorAxisDeriv d (p * X j) =
        rotorAxisDeriv d p * X j + p * rotorAxisDeriv d (X j) := by
      simp only [axisDeriv_apply, pderiv_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
    have hj : (axisLine x (X j)).derivative = axisLine x (rotorAxisDeriv d (X j)) := by
      simp [axisDeriv_X, axisLine, Polynomial.derivative_mul]
    rw [map_mul, Polynomial.derivative_mul, hp, hj, hmul, map_add, map_mul, map_mul]

private abbrev derivEnd : Module.End ℝ (Polynomial ℝ) := Polynomial.derivative

private theorem axisLine_pow_deriv [Fintype V] (x : V × Fin (d + 1) → ℝ)
    (p : RotorPoly V d) (k : ℕ) :
    axisLine x ((rotorAxisDeriv d ^ k) p) = (derivEnd ^ k) (axisLine x p) := by
  induction k with
  | zero => rfl
  | succ k hk =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      ← axisLine_derivative, hk]

private def heatSum (p : Polynomial ℝ) (m : ℕ) (c : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 1), c k • (derivEnd ^ (2 * k)) p

private theorem axisLine_expNeg [Fintype V] (x : V × Fin (d + 1) → ℝ)
    (p : RotorPoly V d) (δ : ℝ) :
    axisLine x (rotorExpNeg (δ • rotorAxisDeriv d ^ 2) p) =
      heatSum (axisLine x p) p.totalDegree (fun k => (-δ) ^ k / k.factorial) := by
  unfold rotorExpNeg heatSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← pow_mul, LinearMap.smul_apply, smul_smul, map_smul, axisLine_pow_deriv]
  congr 1
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

private theorem heatSum_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) (m : ℕ)
    (c : ℕ → ℝ) (hc : c 0 = 1) : heatSum p m c ≠ 0 := by
  have hcoeff : (heatSum p m c).coeff p.natDegree = p.leadingCoeff := by
    change Polynomial.lcoeff ℝ p.natDegree (heatSum p m c) = p.leadingCoeff
    rw [heatSum, map_sum, Finset.sum_eq_single 0]
    · simp [hc]
    · intro k _ hk
      rw [map_smul]
      change c k • (((derivEnd ^ (2 * k)) p).coeff p.natDegree) = 0
      rw [Module.End.pow_apply]
      change c k • (Polynomial.derivative^[2 * k] p).coeff p.natDegree = 0
      rw [Polynomial.coeff_iterate_derivative,
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega)]
      simp
    · simp
  exact fun h => Polynomial.leadingCoeff_ne_zero.mpr hp (by simpa [h] using hcoeff.symm)

private def eulerOp (δ : ℝ) (n : ℕ) : Module.End ℝ (Polynomial ℝ) :=
  (-δ / (n : ℝ)) • derivEnd ^ 2 + 1

private def eulerCoeff (δ : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (-δ / (n : ℝ)) ^ k

private theorem euler_power_eq_heatSum (δ : ℝ) (p : Polynomial ℝ) {m n : ℕ}
    (hp : p.natDegree ≤ m) (hmn : m ≤ n) :
    (eulerOp δ n ^ n) p = heatSum p m (eulerCoeff δ n) := by
  calc
    (eulerOp δ n ^ n) p = heatSum p n (eulerCoeff δ n) := by
      rw [eulerOp, (Commute.one_right _).add_pow, LinearMap.sum_apply, heatSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, smul_pow, ← pow_mul, Module.End.mul_apply,
        Module.End.natCast_apply, LinearMap.smul_apply, map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, eulerCoeff, mul_comm]
    _ = heatSum p m (eulerCoeff δ n) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      have hk' : p.natDegree < 2 * k := by
        simp only [Finset.mem_range] at hk
        omega
      rw [Module.End.pow_apply]
      change eulerCoeff δ n k • Polynomial.derivative^[2 * k] p = 0
      rw [Polynomial.iterate_derivative_eq_zero hk', smul_zero]

private theorem eulerOp_factor (δ : ℝ) (n : ℕ) (hδ : 0 ≤ δ)
    (q : Polynomial ℝ) :
    let c := Real.sqrt (δ / (n : ℝ))
    let r := q + Polynomial.C c * q.derivative
    eulerOp δ n q = r + Polynomial.C (-c) * r.derivative := by
  dsimp only
  let c := Real.sqrt (δ / (n : ℝ))
  have hc : c ^ 2 = δ / (n : ℝ) := Real.sq_sqrt (by positivity)
  change eulerOp δ n q =
    (q + Polynomial.C c * q.derivative) +
      Polynomial.C (-c) * (q + Polynomial.C c * q.derivative).derivative
  simp only [eulerOp, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    pow_two, Module.End.mul_apply, map_add, Polynomial.derivative_C_mul,
    Polynomial.smul_eq_C_mul, Polynomial.C_neg]
  rw [neg_div, Polynomial.C_neg, ← hc, map_pow]
  ring

private theorem euler_power_real_roots (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ)
    (p : Polynomial ℝ) (hp : p ≠ 0)
    (hr : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) (j : ℕ) :
    let q := (eulerOp δ n ^ j) p
    q ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z q = 0 → z.im = 0 := by
  induction j with
  | zero => simpa using And.intro hp hr
  | succ j ih =>
    obtain ⟨hnz, hroots⟩ := ih
    let c := Real.sqrt (δ / (n : ℝ))
    obtain ⟨hnz', hroots'⟩ := Bg.RealRoots.proof _ hnz hroots c
    rw [pow_succ', Module.End.mul_apply, eulerOp_factor δ n hδ]
    exact Bg.RealRoots.proof _ hnz' hroots' (-c)

private theorem tendsto_eulerCoeff (δ : ℝ) (k : ℕ) :
    Tendsto (fun n => eulerCoeff δ n k) atTop (𝓝 ((-δ) ^ k / k.factorial)) := by
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k / (k.factorial : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) hfac
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_choose k)
  have hlim := h.const_mul ((-δ) ^ k / (k.factorial : ℝ))
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [eulerCoeff, div_pow, Pi.div_apply]
  field_simp

private theorem tendsto_aeval_smul (q : Polynomial ℝ) {c : ℕ → ℝ} {a : ℝ}
    (hc : Tendsto c atTop (𝓝 a)) :
    TendstoLocallyUniformly (fun n (z : ℂ) => Polynomial.aeval z (c n • q))
      (fun z : ℂ => Polynomial.aeval z (a • q)) atTop := by
  have hscalar : TendstoLocallyUniformly (fun n (_ : ℂ) => (c n : ℂ))
      (fun _ => (a : ℂ)) atTop :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).tendstoUniformly_const
      |>.tendstoLocallyUniformly
  have hfixed : TendstoLocallyUniformly (fun (_ : ℕ) (z : ℂ) => Polynomial.aeval z q)
      (fun z => Polynomial.aeval z q) atTop := by
    apply TendstoUniformly.tendstoLocallyUniformly
    rw [Metric.tendstoUniformly_iff]
    exact fun ε hε => Eventually.of_forall fun _ _ => by simpa using hε
  have h := hscalar.mul₀ hfixed continuous_const q.differentiable_aeval.continuous
  change TendstoLocallyUniformly (fun n z => (c n : ℂ) * Polynomial.aeval z q)
    (fun z => (a : ℂ) * Polynomial.aeval z q) atTop at h
  simpa only [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C,
    Complex.coe_algebraMap] using h

private theorem tendsto_euler_heatSum (δ : ℝ) (p : Polynomial ℝ) (m : ℕ) :
    TendstoLocallyUniformly
      (fun n (z : ℂ) => Polynomial.aeval z (heatSum p m (eulerCoeff δ n)))
      (fun z => Polynomial.aeval z (heatSum p m (fun k => (-δ) ^ k / k.factorial)))
      atTop := by
  classical
  let q (k : ℕ) := (derivEnd ^ (2 * k)) p
  have hsum (S : Finset ℕ) :
      TendstoLocallyUniformly
        (fun n (z : ℂ) => Polynomial.aeval z (∑ k ∈ S, eulerCoeff δ n k • q k))
        (fun z => Polynomial.aeval z (∑ k ∈ S, ((-δ) ^ k / k.factorial) • q k))
        atTop := by
    induction S using Finset.induction_on with
    | empty =>
      simpa using tendsto_aeval_smul (0 : Polynomial ℝ)
        (c := fun _ => 0) (a := 0) tendsto_const_nhds
    | insert k S hk ih =>
      simp only [Finset.sum_insert hk, map_add]
      exact (tendsto_aeval_smul (q k) (tendsto_eulerCoeff δ k)).add ih
  exact hsum _

private theorem heatSum_real_roots (δ : ℝ) (hδ : 0 ≤ δ) (p : Polynomial ℝ)
    (hp : p ≠ 0) (hr : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0)
    (m : ℕ) (hm : p.natDegree ≤ m) :
    ∀ z : ℂ, Polynomial.aeval z (heatSum p m (fun k => (-δ) ^ k / k.factorial)) = 0 →
      z.im = 0 := by
  let q := heatSum p m (fun k => (-δ) ^ k / k.factorial)
  let qn (n : ℕ) := heatSum p m (eulerCoeff δ n)
  let U : Set ℂ := {z | z.im ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun Complex.continuous_im continuous_const
  have hqn : ∀ᶠ n in atTop, ∀ z ∈ U, Polynomial.aeval z (qn n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop m] with n hn z hz
    change Polynomial.aeval z (heatSum p m (eulerCoeff δ n)) ≠ 0
    rw [← euler_power_eq_heatSum δ p hm hn]
    exact fun h => hz ((euler_power_real_roots δ hδ n p hp hr n).2 z h)
  have hq : q ≠ 0 := heatSum_ne_zero hp m _ (by simp)
  have hw : ∃ w : ℂ, Polynomial.aeval w q ≠ 0 := by
    by_contra! h
    apply hq
    apply Polynomial.funext
    intro r
    apply (algebraMap ℝ ℂ).injective
    have hval := h ((algebraMap ℝ ℂ) r)
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hval
    simpa only [Polynomial.eval_zero, map_zero] using hval
  have hlimit := Bg.Hurwitz.proof U hU
    (fun n z => Polynomial.aeval z (qn n)) (fun z => Polynomial.aeval z q)
    (fun n => (qn n).differentiable_aeval) (tendsto_euler_heatSum δ p m) hqn hw
  intro z hz
  by_contra h
  exact hlimit z h hz

theorem RotorAxisHeat.proof : RotorAxisHeat.Stmt := by
  intro d V _ p δ hδ hp x s hs
  have hr (z : ℂ) (hz : Polynomial.aeval z (axisLine x p) = 0) : z.im = 0 := by
    rw [aeval_axisLine] at hz
    exact hp x z hz
  have hnz : axisLine x p ≠ 0 := by
    intro h
    have hi := hr Complex.I (by rw [h, map_zero])
    simp at hi
  rw [← aeval_axisLine, axisLine_expNeg] at hs
  exact heatSum_real_roots δ hδ (axisLine x p) hnz hr _ (axisLine_degree x p) s hs

end SigmaModel
