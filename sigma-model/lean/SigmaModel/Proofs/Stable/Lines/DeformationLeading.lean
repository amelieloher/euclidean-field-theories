module

public import SigmaModel.Statements.Stable.Lines
import SigmaModel.Proofs.Bg.Complex.Roots.Laguerre
import Mathlib.Tactic.Ring

/-!
# Leading component of the rotor deformation

`RotorDeformationLeading.Stmt`, L6395–L6398, L6418, L6426 and L6491.
-/

public section

open MvPolynomial

namespace SigmaModel

private theorem totalDegree_sum_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (m : ℕ)
    (h : ∀ j ∈ s, (f j).totalDegree ≤ m) : (∑ j ∈ s, f j).totalDegree ≤ m :=
  (totalDegree_finsetSum s f).trans (Finset.sup_le h)

private theorem partial_degree_le {σ : Type*} (j : σ) (p : MvPolynomial σ ℝ) :
    (pderiv j p).totalDegree ≤ p.totalDegree - 1 := by
  refine Finset.sup_le fun a ha => ?_
  have hp : a + Finsupp.single j 1 ∈ p.support := by
    rw [mem_support_iff, coeff_pderiv] at ha
    exact mem_support_iff.mpr (left_ne_zero_of_mul ha)
  have h := le_totalDegree hp
  change Finsupp.degree (a + Finsupp.single j 1) ≤ p.totalDegree at h
  change Finsupp.degree a ≤ p.totalDegree - 1
  rw [map_add, Finsupp.degree_single] at h
  omega

private theorem axis_degree_le {V : Type*} [Fintype V] (d : ℕ) (p : RotorPoly V d) :
    (rotorAxisDeriv d p).totalDegree ≤ p.totalDegree - 1 := by
  rw [rotorAxisDeriv, LinearMap.sum_apply]
  exact totalDegree_sum_le _ _ _ fun i _ => partial_degree_le (i, 0) p

private theorem bond_degree_le {V : Type*} (d : ℕ) (i j : V) (p : RotorPoly V d) :
    (rotorBondDeriv d i j p).totalDegree ≤ p.totalDegree - 1 := by
  rw [rotorBondDeriv, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]
  have h (a : Fin (d + 1)) :
      (rotorPartial (i, a) (rotorPartial (j, a) p)).totalDegree ≤ p.totalDegree - 1 :=
    (partial_degree_le _ _).trans (Nat.sub_le ..) |>.trans (partial_degree_le _ _)
  exact (totalDegree_sub _ _).trans
    (max_le (h 0) (totalDegree_sum_le _ _ _ fun a _ => h a.succ))

private theorem deformation_degree_le {V : Type*} [Fintype V] (g : SpinGraph V)
    (d : ℕ) (δ t : ℝ) (p : RotorPoly V d) :
    (g.deformationOp d δ t p).totalDegree ≤ p.totalDegree - 1 := by
  rw [SpinGraph.deformationOp, LinearMap.add_apply, LinearMap.smul_apply, pow_two,
    Module.End.mul_apply, LinearMap.smul_apply, SpinGraph.bondOp, LinearMap.sum_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_smul_le _ _).trans <|
      (axis_degree_le d _).trans (Nat.sub_le ..) |>.trans (axis_degree_le d p)
  · exact (totalDegree_smul_le _ _).trans <|
      totalDegree_sum_le _ _ _ fun e _ =>
        (totalDegree_smul_le _ _).trans (bond_degree_le d e.1 e.2 p)

private theorem quadratic_homogeneous {V : Type*} {d : ℕ} (i : V) :
    (lorentzSquare (fun a : Fin (d + 1) => X (i, a)) : RotorPoly V d).IsHomogeneous 2 := by
  unfold lorentzSquare lorentzPair
  exact ((isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _)).sub
    (IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _))

private theorem site_expansion {V : Type*} {d : ℕ} (i : V) (N : ℕ) :
    let P := Bg.laguerreFactor ((d + 1 : ℕ) / 2 : ℝ) N
    let Q : RotorPoly V d := lorentzSquare (fun a : Fin (d + 1) => X (i, a))
    ∃ r : RotorPoly V d, (r = 0 ∨ r.totalDegree < 2 * N) ∧ P.leadingCoeff ≠ 0 ∧
      rotorSiteFactor i N 0 = C P.leadingCoeff * Q ^ N + r := by
  classical
  dsimp only
  let P := Bg.laguerreFactor ((d + 1 : ℕ) / 2 : ℝ) N
  let Q : RotorPoly V d := lorentzSquare (fun a : Fin (d + 1) => X (i, a))
  have ha : 0 < ((d + 1 : ℕ) / 2 : ℝ) := by positivity
  obtain ⟨hne, hdeg, _⟩ := Bg.Laguerre.proof _ N ha
  change P ≠ 0 at hne
  change P.natDegree = N at hdeg
  let r : RotorPoly V d := ∑ k ∈ Finset.range N, C (P.coeff k) * Q ^ k
  refine ⟨r, ?_, Polynomial.leadingCoeff_ne_zero.mpr hne, ?_⟩
  · by_cases hN : N = 0
    · left
      simp [r, hN]
    · right
      have hr : r.totalDegree ≤ 2 * (N - 1) := by
        refine totalDegree_sum_le _ _ _ fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        exact ((quadratic_homogeneous i).pow k |>.C_mul _).totalDegree_le.trans (by omega)
      omega
  · have hex := P.as_sum_range_C_mul_X_pow
    rw [hdeg, Finset.sum_range_succ] at hex
    have hc : P.coeff N = P.leadingCoeff := hdeg ▸ P.coeff_natDegree
    have hsite : rotorSiteFactor i N 0 = Polynomial.aeval Q P := by
      simp only [rotorSiteFactor, Q, Pi.zero_apply, C_0, add_zero]
      rfl
    rw [hsite, hex, map_add, map_sum]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    rw [add_comm, hc]

private theorem add_below {σ : Type*} {p q : MvPolynomial σ ℝ} {m : ℕ}
    (hp : p = 0 ∨ p.totalDegree < m) (hq : q = 0 ∨ q.totalDegree < m) :
    p + q = 0 ∨ (p + q).totalDegree < m := by
  rcases hp with rfl | hp
  · simpa using hq
  rcases hq with rfl | hq
  · simpa using Or.inr hp
  exact Or.inr ((totalDegree_add _ _).trans_lt (max_lt hp hq))

private theorem mul_below {σ : Type*} {p q : MvPolynomial σ ℝ} {m n : ℕ}
    (hp : p = 0 ∨ p.totalDegree < m) (hq : q.totalDegree ≤ n) :
    p * q = 0 ∨ (p * q).totalDegree < m + n := by
  rcases hp with rfl | hp
  · simp
  exact Or.inr ((totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_lt_of_le hp hq))

private theorem degree_le_of_below {σ : Type*} {p : MvPolynomial σ ℝ} {m : ℕ}
    (hp : p = 0 ∨ p.totalDegree < m) : p.totalDegree ≤ m := by
  rcases hp with rfl | h
  · simp
  exact h.le

private theorem product_expansion {ι σ : Type*} (s : Finset ι)
    (p top tail : ι → MvPolynomial σ ℝ) (m : ι → ℕ)
    (hp : ∀ j ∈ s, p j = top j + tail j)
    (ht : ∀ j ∈ s, (top j).IsHomogeneous (m j))
    (hr : ∀ j ∈ s, tail j = 0 ∨ (tail j).totalDegree < m j) :
    (∏ j ∈ s, top j).IsHomogeneous (∑ j ∈ s, m j) ∧
      ∃ r : MvPolynomial σ ℝ, (r = 0 ∨ r.totalDegree < ∑ j ∈ s, m j) ∧
        (∏ j ∈ s, p j) = (∏ j ∈ s, top j) + r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHomogeneous_one]
  | insert j s hj ih =>
    have hj' := Finset.mem_insert_self j s
    obtain ⟨hts, r, hrs, heq⟩ := ih
      (fun i hi => hp i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    refine ⟨(ht j hj').mul hts, ?_⟩
    refine ⟨tail j * ((∏ i ∈ s, top i) + r) + top j * r, add_below ?_ ?_, ?_⟩
    · exact mul_below (hr j hj') ((totalDegree_add _ _).trans
        (max_le hts.totalDegree_le (degree_le_of_below hrs)))
    · rw [mul_comm, add_comm (m j)]
      exact mul_below hrs (ht j hj').totalDegree_le
    · rw [hp j hj', heq]
      ring

private theorem component_of_expansion {σ : Type*} {p top r : MvPolynomial σ ℝ} {m : ℕ}
    (ht : top.IsHomogeneous m) (hne : top ≠ 0) (hr : r = 0 ∨ r.totalDegree < m)
    (hp : p = top + r) : p.totalDegree = m ∧ homogeneousComponent m p = top := by
  subst p
  have hd := ht.totalDegree hne
  rcases hr with rfl | hr
  · simp [hd, homogeneousComponent_eq_self ht]
  exact ⟨(totalDegree_add_eq_left_of_totalDegree_lt (hd.symm ▸ hr)).trans hd,
    by rw [map_add, homogeneousComponent_eq_self ht, homogeneousComponent_eq_zero _ _ hr, add_zero]⟩

private theorem product_leading {V : Type*} [Fintype V] {d : ℕ} (N : V → ℕ) :
    (rotorProduct (d := d) N).HasRotorLeading N := by
  classical
  let c (i : V) := (Bg.laguerreFactor ((d + 1 : ℕ) / 2 : ℝ) (N i)).leadingCoeff
  let Q (i : V) : RotorPoly V d := lorentzSquare (fun a : Fin (d + 1) => X (i, a))
  let top (i : V) := C (c i) * Q i ^ N i
  have hs (i : V) : ∃ r : RotorPoly V d, (r = 0 ∨ r.totalDegree < 2 * N i) ∧
      c i ≠ 0 ∧ rotorSiteFactor i (N i) 0 = top i + r :=
    site_expansion i (N i)
  choose tail hr hc heq using hs
  obtain ⟨ht, r, hbelow, hp⟩ :=
    product_expansion Finset.univ _ top tail (fun i => 2 * N i)
      (fun i _ => heq i) (fun i _ => ((quadratic_homogeneous i).pow _).C_mul _)
      (fun i _ => hr i)
  have hcprod : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  have htop : (∏ i, top i) = (∏ i, c i) • rotorTop N := by
    simp only [top, rotorTop, Q]
    rw [Finset.prod_mul_distrib, ← map_prod, C_mul']
  have hne : (∏ i, top i) ≠ 0 := by
    apply ne_of_apply_ne (eval (rotorAxis V d))
    rw [htop, ← C_mul']
    simpa [rotorTop, lorentzSquare, lorentzPair, rotorAxis, Fin.succ_ne_zero] using hcprod
  obtain ⟨hd, hm⟩ := component_of_expansion ht hne hbelow hp
  rw [← Finset.mul_sum] at hd hm
  exact ⟨hd, ∏ i, c i, hcprod, hd.symm ▸ hm.trans htop⟩

private theorem exp_preserves_leading {σ : Type*} (D : Module.End ℝ (MvPolynomial σ ℝ))
    (hD : ∀ p, (D p).totalDegree ≤ p.totalDegree - 1) (p : MvPolynomial σ ℝ) :
    (rotorExpNeg D p).totalDegree = p.totalDegree ∧
      homogeneousComponent p.totalDegree (rotorExpNeg D p) =
        homogeneousComponent p.totalDegree p := by
  by_cases hp : p.totalDegree = 0
  · simp [rotorExpNeg, hp, Module.End.one_apply]
  let tail := ∑ k ∈ Finset.range p.totalDegree,
    ((-1 : ℝ) ^ (k + 1) / (k + 1).factorial) • (D ^ (k + 1)) p
  have hpow (k : ℕ) : ((D ^ k) p).totalDegree ≤ p.totalDegree := by
    induction k with
    | zero => simp [Module.End.one_apply]
    | succ k hk =>
      rw [pow_succ', Module.End.mul_apply]
      exact (hD _).trans ((Nat.sub_le ..).trans hk)
  have ht : tail.totalDegree < p.totalDegree := by
    have h : tail.totalDegree ≤ p.totalDegree - 1 := by
      refine totalDegree_sum_le _ _ _ fun k _ => (totalDegree_smul_le _ _).trans ?_
      rw [pow_succ', Module.End.mul_apply]
      exact (hD _).trans (Nat.sub_le_sub_right (hpow k) _)
    omega
  have hex : rotorExpNeg D p = p + tail := by
    rw [rotorExpNeg, Finset.sum_range_succ', add_comm]
    simp [tail, Module.End.one_apply]
  rw [hex]
  exact ⟨totalDegree_add_eq_left_of_totalDegree_lt ht,
    by rw [map_add, homogeneousComponent_eq_zero _ _ ht, add_zero]⟩

theorem RotorDeformationLeading.proof : RotorDeformationLeading.Stmt := by
  intro d V _ g N δ t _
  obtain ⟨hd, c, hc, htop⟩ := product_leading (d := d) N
  obtain ⟨hdeg, hcomp⟩ := exp_preserves_leading (g.deformationOp d δ t)
    (deformation_degree_le g d δ t) (rotorProduct N)
  change RotorPoly.HasRotorLeading (rotorExpNeg (g.deformationOp d δ t) (rotorProduct N)) N
  exact ⟨hdeg.trans hd, c, hc, hdeg.symm ▸ hcomp.trans htop⟩

end SigmaModel
