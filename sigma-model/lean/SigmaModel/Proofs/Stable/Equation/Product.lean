module

public import SigmaModel.Statements.Stable.PDE
import SigmaModel.Proofs.Stable.Equation.Site
import SigmaModel.Proofs.Bg.Complex.Roots.Laguerre
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shifted Euler equation for the limit product, `RotorLimitProductEquation`,
L6452–L6456. -/

public section

open MvPolynomial

namespace SigmaModel

private theorem totalDegree_pow_eq {σ : Type*} {p : MvPolynomial σ ℝ} (hp : p ≠ 0)
    (k : ℕ) : (p ^ k).totalDegree = k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

private theorem totalDegree_aeval_eq {σ : Type*} (q : MvPolynomial σ ℝ)
    (hq : 0 < q.totalDegree) (f : Polynomial ℝ) (hf : f ≠ 0) :
    (Polynomial.aeval q f).totalDegree = f.natDegree * q.totalDegree := by
  have hq₀ : q ≠ 0 := by
    intro h
    simp [h] at hq
  have htop : (C (f.coeff f.natDegree) : MvPolynomial σ ℝ) ≠ 0 := by
    simp [Polynomial.coeff_natDegree, hf]
  have hdegree :
      (C (f.coeff f.natDegree) * q ^ f.natDegree).totalDegree = f.natDegree * q.totalDegree := by
    rw [totalDegree_mul_of_isDomain htop (pow_ne_zero _ hq₀), totalDegree_C, zero_add,
      totalDegree_pow_eq hq₀]
  have h := congrArg (Polynomial.aeval q) f.as_sum_range_C_mul_X_pow
  change Polynomial.aeval q f = Polynomial.aeval q
    (∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff j) * Polynomial.X ^ j) at h
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq] at h
  rw [Finset.sum_range_succ] at h
  rw [h]
  cases hk : f.natDegree with
  | zero => simp
  | succ k =>
    have hl : (∑ j ∈ Finset.range f.natDegree, C (f.coeff j) * q ^ j).totalDegree ≤
        k * q.totalDegree := by
      apply totalDegree_finsetSum_le
      intro j hj
      rw [Finset.mem_range, hk] at hj
      calc
        _ ≤ (q ^ j).totalDegree := by rw [C_mul']; exact totalDegree_smul_le _ _
        _ ≤ _ := (totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj))
    rw [hk] at hl hdegree
    rw [totalDegree_add_eq_right_of_totalDegree_lt (hl.trans_lt ?_), hdegree]
    rw [hdegree]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hq

private theorem shifted_X_degree {σ : Type*} (j : σ) (c : ℝ) :
    (X j + C c : MvPolynomial σ ℝ).totalDegree = 1 := by
  rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X]
  simp

private theorem quad_degree {V : Type*} {d : ℕ} (i : V) (a : Fin (d + 1) → ℝ) :
    (lorentzSquare (fun j => X (i, j) + C (a j)) : RotorPoly V d).totalDegree = 2 := by
  classical
  let q : RotorPoly V d := lorentzSquare (fun j => X (i, j) + C (a j))
  have h₁ (j : Fin (d + 1)) : ((X (i, j) + C (a j)) ^ 2 : RotorPoly V d).totalDegree = 2 := by
    have h : (X (i, j) + C (a j) : RotorPoly V d) ≠ 0 := by
      intro hz
      simpa [hz] using shifted_X_degree (i, j) (a j)
    rw [totalDegree_pow_eq h, shifted_X_degree, mul_one]
  have hub : q.totalDegree ≤ 2 := by
    simp only [q, lorentzSquare, lorentzPair, ← pow_two]
    exact (totalDegree_sub _ _).trans (max_le (h₁ 0).le
      (totalDegree_finsetSum_le fun j _ => (h₁ j.succ).le))
  let m := Finsupp.single (i, (0 : Fin (d + 1))) 2
  have hc : q.coeff m = 1 := by
    have hstep (j : Fin (d + 1)) :
        ((X (i, j) + C (a j)) ^ 2 : RotorPoly V d) =
          X (i, j) ^ 2 + C (2 * a j) * X (i, j) + C (a j ^ 2) := by
      rw [map_mul, map_ofNat, map_pow]
      ring
    have hm₀ : m ≠ 0 := by simp [m]
    have hcoeff (j : Fin (d + 1)) :
        (((X (i, j) + C (a j)) ^ 2 : RotorPoly V d)).coeff m = if j = 0 then 1 else 0 := by
      rw [hstep]
      change coeffAddMonoidHom m (_ + _ + _) = _
      rw [map_add, map_add]
      change (X (i, j) ^ 2 : RotorPoly V d).coeff m +
        (C (2 * a j) * X (i, j)).coeff m + (C (a j ^ 2)).coeff m = _
      rw [coeff_C_of_ne_zero hm₀, coeff_C_mul]
      simp [m, coeff_X_pow, Finsupp.single_eq_single_iff]
    simp only [q, lorentzSquare, lorentzPair, ← pow_two, coeff_sub, coeff_sum, hcoeff,
      ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const_zero, sub_zero]
  refine le_antisymm hub ?_
  have hle := le_totalDegree (p := q) (s := m) (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
  simpa [m, Finsupp.sum_single_index] using hle

private theorem siteFactor_degree {V : Type*} {d : ℕ} (i : V) (N : ℕ) (a : Fin (d + 1) → ℝ) :
    (rotorSiteFactor i N a).totalDegree = 2 * N := by
  let b : ℝ := (d + 1 : ℕ) / 2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨hne, hdeg, _⟩ := Bg.Laguerre.proof b N hb
  rw [rotorSiteFactor, totalDegree_aeval_eq _ (by rw [quad_degree]; omega) _ hne,
    hdeg, quad_degree, Nat.mul_comm]

private noncomputable def siteAffine {V : Type*} {d : ℕ} (i : V) (c : ℝ)
    (l : Fin (d + 1) → ℝ) : RotorPoly V d :=
  C c + ∑ j, C (l j) * X (i, j)

private theorem partial_affine {V : Type*} [DecidableEq V] {d : ℕ} (i : V) (c : ℝ)
    (l : Fin (d + 1) → ℝ) (v : V) (j : Fin (d + 1)) :
    pderiv (v, j) (siteAffine i c l) = if v = i then C (l j) else 0 := by
  classical
  simp only [siteAffine, map_add, pderiv_C, zero_add, map_sum, pderiv_C_mul]
  by_cases hv : v = i
  · subst v
    have h (k : Fin (d + 1)) :
        pderiv (i, j) (X (i, k) : RotorPoly V d) = if k = j then 1 else 0 := by
      by_cases hj : k = j
      · subst k
        simp
      · rw [ite_eq_right hj, pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))]
    simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have h (k : Fin (d + 1)) :
        pderiv (v, j) (X (i, k) : RotorPoly V d) = 0 :=
      pderiv_X_of_ne (fun h => hv (congrArg Prod.fst h).symm)
    simp [h, hv]

private theorem affine_degree {V : Type*} {d : ℕ} (i : V)
    (c : ℝ) (l : Fin (d + 1) → ℝ) (k : Fin (d + 1)) (hk : l k ≠ 0) :
    (siteAffine i c l).totalDegree = 1 := by
  classical
  let m := Finsupp.single (i, k) 1
  have hm₀ : m ≠ 0 := by simp [m]
  have hcoeff : (siteAffine i c l).coeff m = l k := by
    rw [siteAffine]
    change coeffAddMonoidHom m (_ + _) = _
    rw [map_add, map_sum]
    change (C c).coeff m + ∑ j, (C (l j) * X (i, j)).coeff m = _
    rw [coeff_C_of_ne_zero hm₀, zero_add]
    simp [m, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
  refine le_antisymm ?_ ?_
  · apply (totalDegree_add _ _).trans
    rw [totalDegree_C, Nat.zero_max]
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
  · have h := le_totalDegree (p := siteAffine i c l) (s := m) (mem_support_iff.mpr (hcoeff ▸ hk))
    simpa [m, Finsupp.sum_single_index] using h

private theorem affine_wave_power {V : Type*} {d : ℕ} (i : V)
    (c : ℝ) (l : Fin (d + 1) → ℝ) (N : ℕ) (hl : lorentzSquare l = 0) :
    rotorBondDeriv d i i (siteAffine i c l ^ N) = 0 := by
  classical
  let q := siteAffine i c l
  have hw : rotorBondDeriv d i i q = 0 := by
    simp [RotorEquation.wave_apply, q, partial_affine]
  have hs : lorentzSquare (fun j => pderiv (i, j) q) = 0 := by
    simp only [q, partial_affine, ite_true, lorentzSquare, lorentzPair]
    simp_rw [← (C : ℝ →+* RotorPoly V d).map_mul]
    rw [← map_sum, ← map_sub]
    exact (congrArg (C : ℝ →+* RotorPoly V d) hl).trans C_0
  have h := RotorEquation.wave_aeval i q ((Polynomial.X : Polynomial ℝ) ^ N)
  rw [hw, hs, zero_mul, zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
  exact h

private noncomputable def siteEuler {V : Type*} {d : ℕ} (i : V)
    (a : Fin (d + 1) → ℝ) (p : RotorPoly V d) : RotorPoly V d :=
  ∑ j, (X (i, j) + C (a j)) * pderiv (i, j) p

private theorem affine_shift {V : Type*} {d : ℕ} (i : V)
    (c : ℝ) (l : Fin (d + 1) → ℝ) (k : Fin (d + 1)) (hk : l k ≠ 0) :
    ∃ a : Fin (d + 1) → ℝ,
      (∑ j, (X (i, j) + C (a j)) * C (l j) : RotorPoly V d) = siteAffine i c l := by
  classical
  let a (j : Fin (d + 1)) := if j = k then c / l k else 0
  refine ⟨a, ?_⟩
  have ha : ∑ j, a j * l j = c := by
    rw [Finset.sum_eq_single k]
    · simp [a, hk]
    · intro j _ hj
      simp [a, hj]
    · simp
  simp only [add_mul, mul_comm (X _), Finset.sum_add_distrib, ← map_mul, ← map_sum, ha,
    siteAffine]
  exact add_comm _ _

private theorem affine_euler_power {V : Type*} {d : ℕ} (i : V)
    (c : ℝ) (l : Fin (d + 1) → ℝ) (N : ℕ) (a : Fin (d + 1) → ℝ)
    (ha : (∑ j, (X (i, j) + C (a j)) * C (l j) : RotorPoly V d) = siteAffine i c l) :
    siteEuler i a (siteAffine i c l ^ N) = (N : ℝ) • siteAffine i c l ^ N := by
  classical
  let q := siteAffine i c l
  calc
    siteEuler i a (q ^ N) =
        ((N : RotorPoly V d) * q ^ (N - 1)) * ∑ j, (X (i, j) + C (a j)) * C (l j) := by
      rw [siteEuler, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pderiv_pow, partial_affine, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      ring
    _ = (N : ℝ) • q ^ N := by
      rw [ha, ← C_mul', map_natCast]
      cases N with
      | zero => simp
      | succ k => rw [mul_assoc, Nat.add_sub_cancel, ← pow_succ]

private theorem factor_equation {V : Type} [Fintype V] {d : ℕ} (i : V) (N : ℕ)
    (hN : 0 < N) (p : RotorPoly V d) (hp : RotorLimitFactor i N p) :
    p ≠ 0 ∧ (∀ j : V × Fin (d + 1), j.1 ≠ i → pderiv j p = 0) ∧
      ∃ a : Fin (d + 1) → ℝ,
        ((2 * N : ℕ) : ℝ) • rotorBondDeriv d i i p =
          siteEuler i a p - (p.totalDegree : ℝ) • p := by
  classical
  rcases hp with ⟨a, rfl⟩ | ⟨c, l, hl, hn, rfl⟩
  · have hdeg := siteFactor_degree i N a
    have hne : rotorSiteFactor i N a ≠ 0 := by
      intro hz
      rw [hz, totalDegree_zero] at hdeg
      omega
    have hoff := RotorEquation.siteFactor_partial_off i N a
    refine ⟨hne, hoff, a, ?_⟩
    have h := RotorSiteEquation.proof d V i N (fun j => a j.2) hN
    dsimp only at h
    rw [RotorEquation.euler_at_site i _ _ hoff] at h
    simpa only [hdeg, siteEuler] using h
  · change _ ∧ _ ∧ ∃ a, _ = siteEuler i a (siteAffine i c l ^ N) - _
    by_cases h : ∃ k, l k ≠ 0
    · obtain ⟨k, hk⟩ := h
      obtain ⟨a, ha⟩ := affine_shift i c l k hk
      have hdeg := affine_degree i c l k hk
      have hne : siteAffine i c l ≠ 0 := by
        intro hz
        rw [hz, totalDegree_zero] at hdeg
        contradiction
      refine ⟨pow_ne_zero _ hne, fun j hj => ?_, a, ?_⟩
      · rcases j with ⟨v, j⟩
        change pderiv (v, j) (siteAffine i c l ^ N) = 0
        rw [pderiv_pow, partial_affine, ite_eq_right hj, mul_zero]
      · change ((2 * N : ℕ) : ℝ) • rotorBondDeriv d i i (siteAffine i c l ^ N) = _
        rw [affine_wave_power i c l N hl, smul_zero, affine_euler_power i c l N a ha]
        change 0 = (N : ℝ) • siteAffine i c l ^ N -
          ((siteAffine i c l ^ N).totalDegree : ℝ) • siteAffine i c l ^ N
        rw [totalDegree_pow_eq hne, hdeg, mul_one, sub_self]
    · have hz : l = 0 := funext fun k => not_not.mp (fun hh => h ⟨k, hh⟩)
      subst l
      have hc : c ≠ 0 := by
        intro hh
        simp [hh] at hn
      have he : siteAffine i c (0 : Fin (d + 1) → ℝ) ^ N = C (c ^ N) := by
        simp [siteAffine]
      let p := siteAffine i c (0 : Fin (d + 1) → ℝ) ^ N
      change p ≠ 0 ∧ (∀ j : V × Fin (d + 1), j.1 ≠ i → pderiv j p = 0) ∧
        ∃ a, ((2 * N : ℕ) : ℝ) • rotorBondDeriv d i i p = siteEuler i a p - (p.totalDegree : ℝ) • p
      rw [show p = C (c ^ N) from he]
      exact ⟨C_ne_zero.mpr (pow_ne_zero _ hc), fun _ _ => pderiv_C, 0,
        by rw [totalDegree_C]; simp [RotorEquation.wave_apply, siteEuler]⟩

private theorem totalDegree_prod_eq {V σ : Type*} (s : Finset V) (p : V → MvPolynomial σ ℝ)
    (hp : ∀ i, p i ≠ 0) : (∏ i ∈ s, p i).totalDegree = ∑ i ∈ s, (p i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, totalDegree_mul_of_isDomain (hp _)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hp j), ih]

private theorem pderiv_prod_zero {V σ : Type*} (s : Finset V) (p : V → MvPolynomial σ ℝ)
    (j : σ) (h : ∀ i ∈ s, pderiv j (p i) = 0) : pderiv j (∏ i ∈ s, p i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, pderiv_mul, h i (Finset.mem_insert_self _ _),
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk)), mul_zero, zero_mul, add_zero]

private theorem product_equation {V : Type*} [Fintype V] {d : ℕ}
    (N : V → ℕ) (p : V → RotorPoly V d) (a : V → Fin (d + 1) → ℝ)
    (hp : ∀ i, p i ≠ 0)
    (hoff : ∀ (i : V) (j : V × Fin (d + 1)), j.1 ≠ i → pderiv j (p i) = 0)
    (he : ∀ i, ((2 * N i : ℕ) : ℝ) • rotorBondDeriv d i i (p i) =
        siteEuler i (a i) (p i) - ((p i).totalDegree : ℝ) • p i) :
    let Q := ∏ i, p i
    (∑ i, ((2 * N i : ℕ) : ℝ) • rotorBondDeriv d i i) Q =
      rotorEuler (fun j => a j.1 j.2) Q - (Q.totalDegree : ℝ) • Q := by
  classical
  let Q := ∏ i, p i
  let rest (i : V) := ∏ v ∈ Finset.univ.erase i, p v
  have hsplit (i : V) : rest i * p i = Q := Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  have hrest (i : V) (j : Fin (d + 1)) : pderiv (i, j) (rest i) = 0 :=
    pderiv_prod_zero _ _ _ fun v hv => hoff v (i, j) (Finset.ne_of_mem_erase hv).symm
  have hpartial (i : V) (j : Fin (d + 1)) :
      pderiv (i, j) Q = rest i * pderiv (i, j) (p i) := by
    rw [← hsplit i, pderiv_mul, hrest, zero_mul, zero_add]
  have hwave (i : V) : rotorBondDeriv d i i Q = rest i * rotorBondDeriv d i i (p i) := by
    simp only [RotorEquation.wave_apply, hpartial, pderiv_mul, hrest, zero_mul, zero_add,
      ← Finset.mul_sum, mul_sub]
  change _ = rotorEuler (fun j => a j.1 j.2) Q - (Q.totalDegree : ℝ) • Q
  have hdegree : Q.totalDegree = ∑ i, (p i).totalDegree := totalDegree_prod_eq _ _ hp
  calc
    (∑ i, ((2 * N i : ℕ) : ℝ) • rotorBondDeriv d i i) Q =
        ∑ i, rest i * (siteEuler i (a i) (p i) - ((p i).totalDegree : ℝ) • p i) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hwave, ← mul_smul_comm, he]
    _ = (∑ i, rest i * siteEuler i (a i) (p i)) - (Q.totalDegree : ℝ) • Q := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_smul_comm, hsplit, hdegree,
        Nat.cast_sum, Finset.sum_smul]
    _ = _ := by
      congr 1
      rw [rotorEuler, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      simp only [siteEuler, Finset.mul_sum, rotorPartial, Derivation.coeFn_coe, hpartial]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem RotorLimitProductEquation.proof : RotorLimitProductEquation.Stmt := by
  intro d V _ N P hN hP
  obtain ⟨c, p, hc, hp, rfl⟩ := hP
  have hsite i := factor_equation i (N i) (hN i) (p i) (hp i)
  choose a ha using fun i => (hsite i).2.2
  let Q := ∏ i, p i
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hsite i).1
  have h := product_equation N p a (fun i => (hsite i).1) (fun i => (hsite i).2.1) ha
  have hdegree : (c • Q).totalDegree = Q.totalDegree := by
    rw [← C_mul', totalDegree_mul_of_isDomain (C_ne_zero.mpr hc) hQ, totalDegree_C, zero_add]
  refine ⟨fun j => a j.1 j.2, ?_⟩
  change (∑ i, ((2 * N i : ℕ) : ℝ) • rotorBondDeriv d i i) (c • Q) =
    rotorEuler (fun j => a j.1 j.2) (c • Q) - ((c • Q).totalDegree : ℝ) • (c • Q)
  rw [hdegree, map_smul]
  simp only [rotorEuler, rotorPartial, Derivation.coeFn_coe, map_smul, mul_smul_comm,
    ← Finset.smul_sum, smul_comm (Q.totalDegree : ℝ) c, ← smul_sub]
  exact congrArg (c • ·) h

end SigmaModel
