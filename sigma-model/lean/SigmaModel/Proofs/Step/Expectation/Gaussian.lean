module

public import SigmaModel.Statements.Step.Formal
public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# FormalExpectation
The finite polynomial heat calculation for the Gaussian expectation in L1904-L1932.
-/

public section

namespace SigmaModel
namespace FormalGaussian

open Classical Finset MvPolynomial MeasureTheory Matrix

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private abbrev Q (κ : Type) := MvPolynomial κ ℝ

private def moment (S : Matrix κ κ ℝ) : Q κ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂Bg.gaussianCoords 0 S
  map_add' p q := by
    simp only [map_add]
    exact integral_add (Bg.WickStep.integrableEval S p) (Bg.WickStep.integrableEval S q)
  map_smul' c p := by
    simp only [RingHom.id_apply, ← C_mul', eval_mul, eval_C]
    exact integral_const_mul c _

private theorem moment_const (S : Matrix κ κ ℝ) (c : ℝ) : moment S (C c) = c := by
  change (∫ x, (C c : Q κ).eval x ∂Bg.gaussianCoords 0 S) = c
  simp

private def heat (S : Matrix κ κ ℝ) : Q κ →ₗ[ℝ] Q κ where
  toFun p := (1 / 2 : ℝ) • ∑ i, ∑ j, S i j • pderiv j (pderiv i p)
  map_add' p q := by simp [smul_add, sum_add_distrib]
  map_smul' c p := by
    simp only [Derivation.map_smul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    ring

omit [DecidableEq κ] in
private theorem heat_apply (S : Matrix κ κ ℝ) (p : Q κ) :
    heat S p = (1 / 2 : ℝ) • ∑ i, ∑ j, S i j • pderiv j (pderiv i p) := rfl

omit [DecidableEq κ] in
private theorem heat_hom (S : Matrix κ κ ℝ) {p : Q κ} {r : ℕ} (hp : p.IsHomogeneous r) :
    (heat S p).IsHomogeneous (r - 2) := by
  rw [heat_apply, ← mem_homogeneousSubmodule]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  rw [mem_homogeneousSubmodule]
  have h := hp.pderiv (i := i) |>.pderiv (i := j)
  exact h

omit [DecidableEq κ] in
private theorem heat_zero (S : Matrix κ κ ℝ) {p : Q κ} {r : ℕ} (hr : r < 2)
    (hp : p.IsHomogeneous r) : heat S p = 0 := by
  have h (i : κ) : pderiv i p = C ((pderiv i p).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (by
      have h := (hp.pderiv (i := i)).totalDegree_le
      omega)
  have hz (i j : κ) : pderiv j (pderiv i p) = 0 := by rw [h i, pderiv_C]
  simp [heat_apply, hz]

omit [Fintype κ] [DecidableEq κ] in
private theorem eval_zero_hom {p : Q κ} {r : ℕ} (hr : r ≠ 0)
    (hp : p.IsHomogeneous r) : p.eval 0 = 0 := by
  rw [MvPolynomial.eval_zero]
  exact hp.coeff_eq_zero (d := 0) (by simpa using hr.symm)

private theorem moment_hom_zero (S : Matrix κ κ ℝ) {p : Q κ}
    (hp : p.IsHomogeneous 0) : moment S p = p.eval 0 := by
  have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp.totalDegree_le)
  rw [h, moment_const, eval_C]

private theorem moment_heat (S : Matrix κ κ ℝ) (hS : S.PosSemidef) {p : Q κ} {r : ℕ}
    (hp : p.IsHomogeneous r) : (r : ℝ) * moment S p = 2 * moment S (heat S p) := by
  have he : (∑ i, moment S (X i * pderiv i p)) = (r : ℝ) * moment S p := by
    rw [← map_sum, hp.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, smul_eq_mul]
  have hs (i : κ) : moment S (X i * pderiv i p) =
      ∑ j, S i j * moment S (pderiv j (pderiv i p)) := by
    have h := (Bg.WickStep.proof S i (pderiv i p) hS).2
    simpa only [moment, LinearMap.coe_mk, AddHom.coe_mk, eval_mul, eval_X] using h
  rw [← he]
  simp only [hs, heat_apply, map_smul, map_sum, smul_eq_mul]
  ring

omit [DecidableEq κ] in
private theorem heat_iterate_zero (S : Matrix κ κ ℝ) (k : ℕ) :
    (heat S)^[k] (0 : Q κ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

omit [DecidableEq κ] in
private theorem eval_iterate_zero (S : Matrix κ κ ℝ) (k : ℕ) {p : Q κ} {r : ℕ}
    (hp : p.IsHomogeneous r) (hr : r ≠ 2 * k) :
    ((heat S)^[k] p).eval 0 = 0 := by
  induction k generalizing p r with
  | zero => exact eval_zero_hom (by omega) hp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : r < 2
    · rw [heat_zero S h hp]
      rw [heat_iterate_zero, map_zero]
    · exact ih (heat_hom S hp) (by omega)

private theorem moment_even (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (k : ℕ) {p : Q κ} (hp : p.IsHomogeneous (2 * k)) :
    moment S p = (k.factorial : ℝ)⁻¹ * ((heat S)^[k] p).eval 0 := by
  induction k generalizing p with
  | zero => simpa using moment_hom_zero S hp
  | succ k ih =>
    have hhom : (heat S p).IsHomogeneous (2 * k) := by
      have h := heat_hom S hp
      rwa [show 2 * (k + 1) - 2 = 2 * k by omega] at h
    have hh := moment_heat S hS hp
    rw [ih hhom] at hh
    rw [Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_inv]
    push_cast at hh
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    field_simp at hh
    nlinarith

private theorem moment_odd (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (k : ℕ) {p : Q κ} (hp : p.IsHomogeneous (2 * k + 1)) : moment S p = 0 := by
  induction k generalizing p with
  | zero =>
    have hh := moment_heat S hS hp
    rw [heat_zero S (by omega) hp, map_zero] at hh
    norm_num at hh
    exact hh
  | succ k ih =>
    have hhom : (heat S p).IsHomogeneous (2 * k + 1) := by
      have h := heat_hom S hp
      rwa [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega] at h
    have hh := moment_heat S hS hp
    rw [ih hhom, mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)

private def heatPower (S : Matrix κ κ ℝ) : ℕ → Q κ →ₗ[ℝ] Q κ
  | 0 => LinearMap.id
  | k + 1 => (heatPower S k).comp (heat S)

omit [DecidableEq κ] in
private theorem heatPower_apply (S : Matrix κ κ ℝ) (k : ℕ) (p : Q κ) :
    heatPower S k p = (heat S)^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [heatPower, LinearMap.comp_apply, ih, Function.iterate_succ_apply]

private def heatMoment (S : Matrix κ κ ℝ) (D : ℕ) : Q κ →ₗ[ℝ] ℝ :=
  ∑ k ∈ range (D + 1), (k.factorial : ℝ)⁻¹ •
    (((aeval (0 : κ → ℝ)).toLinearMap).comp (heatPower S k))

omit [DecidableEq κ] in
private theorem heatMoment_apply (S : Matrix κ κ ℝ) (D : ℕ) (p : Q κ) :
    heatMoment S D p = ∑ k ∈ range (D + 1), (k.factorial : ℝ)⁻¹ * ((heat S)^[k] p).eval 0 := by
  simp [heatMoment, heatPower_apply, MvPolynomial.eval,
    MvPolynomial.eval₂Hom]

private theorem heatMoment_hom (S : Matrix κ κ ℝ) (hS : S.PosSemidef) {D r : ℕ}
    {p : Q κ} (hp : p.IsHomogeneous r) (hr : r ≤ 2 * D) :
    moment S p = heatMoment S D p := by
  rw [heatMoment_apply]
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : r = 2 * k := by omega
    rw [he] at hr hp
    rw [moment_even S hS k hp, Finset.sum_eq_single k]
    · intro j hj hne
      rw [eval_iterate_zero S j hp (by omega), mul_zero]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  · have ho : r = 2 * k + 1 := by omega
    rw [ho] at hp
    rw [moment_odd S hS k hp]
    symm
    exact Finset.sum_eq_zero fun j hj => by rw [eval_iterate_zero S j hp (by omega), mul_zero]

private theorem heatMoment_eq (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (D : ℕ)
    (p : Q κ) (hp : p.totalDegree ≤ 2 * D) :
    moment S p = heatMoment S D p := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
  conv_rhs => rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_congr rfl fun r hr => heatMoment_hom S hS
    (homogeneousComponent_isHomogeneous r p) (by have := mem_range.mp hr; omega)

section Chain

variable {σ : Type}

omit [Fintype κ] [DecidableEq κ] in
private theorem chain_extend (f : σ → Q κ) (p : Q σ) (i : κ)
    (T : Finset σ) (hT : p.vars ⊆ T) :
    ∑ s ∈ p.vars, aeval f (pderiv s p) * pderiv i (f s) =
      ∑ s ∈ T, aeval f (pderiv s p) * pderiv i (f s) := by
  apply sum_subset hT
  intro s hs hn
  simp [pderiv_eq_zero_of_notMem_vars hn]

omit [Fintype κ] [DecidableEq κ] in
private theorem chain (f : σ → Q κ) (p : Q σ) (i : κ) :
    pderiv i (aeval f p) = ∑ s ∈ p.vars, aeval f (pderiv s p) * pderiv i (f s) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [vars_C]
  | add p q hp hq =>
    let T := p.vars ∪ q.vars
    rw [chain_extend f _ i T (vars_add_subset _ _), map_add, map_add, hp, hq,
      chain_extend f p i T subset_union_left, chain_extend f q i T subset_union_right]
    simp only [map_add, add_mul, sum_add_distrib]
  | mul_X p s hp =>
    let T := insert s p.vars
    have hT : (p * X s).vars ⊆ T := by
      refine (vars_mul _ _).trans ?_
      simp [T, vars_X]
    rw [chain_extend f _ i T hT, map_mul, aeval_X, pderiv_mul, hp,
      chain_extend f p i T (subset_insert _ _)]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, sum_add_distrib]
    congr 1
    · rw [sum_mul]
      exact sum_congr rfl fun t _ => by ring
    · rw [sum_eq_single s]
      · simp
      · intro t _ hts
        simp [pderiv_X_of_ne hts.symm]
      · intro hs
        exact (hs (mem_insert_self _ _)).elim

private theorem vars_pderiv_subset {p : Q σ} (s : σ) : (pderiv s p).vars ⊆ p.vars := by
  intro t ht
  obtain ⟨m, hm, htm⟩ := (mem_vars_iff_mem_support t).mp ht
  apply (mem_vars_iff_mem_support t).mpr
  refine ⟨m + Finsupp.single s 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (mul_ne_zero_iff.mp hm).1
  · rw [Finsupp.mem_support_iff] at htm ⊢
    simp only [Finsupp.add_apply]
    omega

omit [Fintype κ] [DecidableEq κ] in
private theorem chain_second (f : σ → Q κ) (p : Q σ) (i j : κ) :
    pderiv j (pderiv i (aeval f p)) =
      (∑ s ∈ p.vars, ∑ t ∈ p.vars,
        aeval f (pderiv t (pderiv s p)) * (pderiv i (f s) * pderiv j (f t))) +
      ∑ s ∈ p.vars, aeval f (pderiv s p) * pderiv j (pderiv i (f s)) := by
  rw [chain f p i, map_sum]
  simp only [pderiv_mul]
  rw [sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [chain f (pderiv s p) j,
    chain_extend f (pderiv s p) j p.vars (vars_pderiv_subset s), sum_mul]
  exact sum_congr rfl fun t _ => by ring

private theorem commute_deriv {σ : Type} (p : Q σ) (s t : σ) :
    pderiv s (pderiv t p) = pderiv t (pderiv s p) := by
  classical
  by_cases h : s = t
  · rw [h]
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h), add_zero]
  rw [add_right_comm m]
  ring

private theorem sum_rotate {α β γ M : Type*} [AddCommMonoid M]
    (A : Finset α) (B : Finset β) (C : Finset γ) (f : α → β → γ → M) :
    ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, f i j k =
      ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, f i j k := by
  calc
    _ = ∑ i ∈ A, ∑ k ∈ C, ∑ j ∈ B, f i j k :=
      sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_comm

omit [DecidableEq κ] in
private theorem heat_chain (S : Matrix κ κ ℝ) (f : σ → Q κ) (p : Q σ) :
    heat S (aeval f p) =
      (∑ s ∈ p.vars, aeval f (pderiv s p) * heat S (f s)) +
      (1 / 2 : ℝ) • ∑ s ∈ p.vars, ∑ t ∈ p.vars,
        aeval f (pderiv s (pderiv t p)) *
          (∑ i, ∑ j, S i j • (pderiv i (f s) * pderiv j (f t))) := by
  simp only [heat_apply, chain_second, smul_add, sum_add_distrib]
  rw [add_comm]
  congr 1
  · simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
    exact sum_rotate univ univ p.vars _
  · congr 1
    simp only [Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
    rw [sum_rotate univ univ p.vars]
    apply sum_congr rfl
    intro s hs
    rw [sum_rotate univ univ p.vars]
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [commute_deriv p t s]

end Chain

section Coordinates

variable {n : ℕ} {I J : Type}

private abbrev R (I : Type) (n : ℕ) := Q (I × Fin n)

private def legCoord (e : Amb n) (v : J → Amb n) :
    Leg I J → Fin n → R I n
  | .pole, i => C (e.ofLp i)
  | .out y, i => C ((v y).ofLp i)
  | .noise x, i => X (x, i)

private def letterCoord (e : Amb n) (v : J → Amb n) :
    Sym2 (Leg I J) → R I n :=
  Sym2.lift ⟨fun a b => ∑ i, legCoord e v a i * legCoord e v b i,
    fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _⟩

private def pull (e : Amb n) (v : J → Amb n) :
    Q (Sym2 (Leg I J)) →ₐ[ℝ] R I n := aeval (letterCoord e v)

private theorem legCoord_eval (e : Amb n) (v : J → Amb n) (Z : I × Fin n → ℝ)
    (a : Leg I J) (i : Fin n) :
    (legCoord e v a i).eval Z =
      (legValue e v (fun x => WithLp.toLp 2 fun j => Z (x, j)) a).ofLp i := by
  cases a <;> simp [legCoord, legValue]

private theorem letterCoord_eval (e : Amb n) (v : J → Amb n) (Z : I × Fin n → ℝ)
    (s : Sym2 (Leg I J)) :
    (letterCoord e v s).eval Z =
      letterEval (legValue e v (fun x => WithLp.toLp 2 fun i => Z (x, i))) s := by
  induction s using Sym2.ind with
  | _ a b =>
    simp [letterCoord, letterEval, PiLp.inner_apply, legCoord_eval, mul_comm]

private theorem pull_eval (e : Amb n) (v : J → Amb n) (Z : I × Fin n → ℝ)
    (p : Q (Sym2 (Leg I J))) :
    (pull e v p).eval Z =
      p.eval (letterEval (legValue e v (fun x => WithLp.toLp 2 fun i => Z (x, i)))) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [pull]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rw [pull, aeval_X, letterCoord_eval, eval_X]

private theorem pull_letterPoly (e : Amb n) (v : J → Amb n)
    (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0) (a b : Leg I J) :
    pull e v (letterPoly a b) = letterCoord e v s(a,b) := by
  have hi (u w : Amb n) : ∑ i, u.ofLp i * w.ofLp i = inner ℝ u w := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => (Real.inner_apply _ _).symm
  have hnorm : ∑ i, e.ofLp i * e.ofLp i = 1 := by
    rw [hi, real_inner_self_eq_norm_sq, he, one_pow]
  have hortho (y : J) : ∑ i, e.ofLp i * (v y).ofLp i = 0 := by rw [hi, hv]
  have hortho' (y : J) : ∑ i, (v y).ofLp i * e.ofLp i = 0 := by
    rw [hi, real_inner_comm, hv]
  cases a <;> cases b <;>
    simp only [pull, letterPoly, map_one, map_zero, aeval_X, letterCoord, Sym2.lift_mk, legCoord]
  all_goals simp only [← C_mul, ← map_sum, hnorm, hortho, hortho', map_one, map_zero]

private theorem td_legCoord (e : Amb n) (v : J → Amb n) (a : Leg I J) (i : Fin n) :
    (legCoord e v a i).totalDegree ≤ 1 := by
  cases a <;> simp [legCoord]

private theorem td_letterCoord (e : Amb n) (v : J → Amb n) (s : Sym2 (Leg I J)) :
    (letterCoord e v s).totalDegree ≤ 2 := by
  induction s using Sym2.ind with
  | _ a b =>
    simp only [letterCoord, Sym2.lift_mk]
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by
      have ha := td_legCoord e v a i
      have hb := td_legCoord e v b i
      omega)

private theorem td_pull (e : Amb n) (v : J → Amb n) (p : Q (Sym2 (Leg I J))) :
    (pull e v p).totalDegree ≤ 2 * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [pull, aeval_monomial]
  apply (totalDegree_mul _ _).trans
  have hC : (algebraMap ℝ (R I n) (p.coeff m)).totalDegree = 0 := totalDegree_C _
  rw [hC, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ m.support, (m s) * 2 := by
      exact sum_le_sum fun s _ => (totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (td_letterCoord e v s))
    _ = 2 * (m.sum fun _ k => k) := by simp [Finsupp.sum, mul_comm, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (le_totalDegree hm)

variable [Fintype I] [DecidableEq I]

private def siteDelta (a : Leg I J) (x : I) : ℝ :=
  match a with
  | .noise y => if x = y then 1 else 0
  | _ => 0

omit [Fintype I] in
private theorem deriv_legCoord (e : Amb n) (v : J → Amb n) (a : Leg I J)
    (x : I) (i j : Fin n) :
    pderiv (x,i) (legCoord e v a j) =
      siteDelta a x • (if i = j then 1 else 0 : R I n) := by
  cases a with
  | pole => simp [legCoord, siteDelta]
  | out y => simp [legCoord, siteDelta]
  | noise y =>
    by_cases hxy : x = y <;> by_cases hij : i = j <;>
      simp [legCoord, siteDelta, pderiv_X, hxy, hij, eq_comm]

omit [Fintype I] in
private theorem deriv_letterCoord (e : Amb n) (v : J → Amb n) (a b : Leg I J)
    (x : I) (i : Fin n) :
    pderiv (x,i) (letterCoord e v s(a,b)) =
      siteDelta a x • legCoord e v b i + siteDelta b x • legCoord e v a i := by
  simp only [letterCoord, Sym2.lift_mk, map_sum, pderiv_mul, deriv_legCoord,
    sum_add_distrib, smul_mul_assoc, mul_smul_comm]
  congr 1 <;> rw [← Finset.smul_sum] <;> congr 1 <;>
    simp [ite_mul, mul_ite, Finset.sum_ite_eq]

private def covariance (C : Matrix I I ℝ) : Matrix (I × Fin n) (I × Fin n) ℝ :=
  Matrix.kronecker C 1

omit [Fintype I] [DecidableEq I] in
private theorem covariance_apply (C : Matrix I I ℝ) (p q : I × Fin n) :
    covariance C p q = C p.1 q.1 * (if p.2 = q.2 then 1 else 0) := by
  rcases p with ⟨x,i⟩
  rcases q with ⟨y,j⟩
  change Matrix.kroneckerMap (fun (a b : ℝ) => a * b) C (1 : Matrix (Fin n) (Fin n) ℝ)
    (x,i) (y,j) = _
  rw [Matrix.kronecker_apply, Matrix.one_apply]

private theorem contract (C : Matrix I I ℝ) (hC : C.IsSymm) (a b : Leg I J)
    (F : Fin n → Fin n → R I n) :
    (∑ p : I × Fin n, ∑ q : I × Fin n, covariance C p q •
      (siteDelta a p.1 • (siteDelta b q.1 • F p.2 q.2))) =
      legCov C a b • ∑ i, F i i := by
  cases a <;> cases b <;> simp [siteDelta, legCov]
  rename_i x y
  simp only [Fintype.sum_prod_type, covariance_apply]
  simp only [ite_smul, mul_ite, mul_one, mul_zero, zero_smul]
  rw [hC.apply x y]
  simp [← Finset.smul_sum]

omit [Fintype I] in
private theorem deriv_letterCoord_pair (e : Amb n) (v : J → Amb n) (a b : Leg I J)
    (p : I × Fin n) :
    pderiv p (letterCoord e v s(a,b)) =
      siteDelta a p.1 • legCoord e v b p.2 + siteDelta b p.1 • legCoord e v a p.2 := by
  rcases p with ⟨x,i⟩
  exact deriv_letterCoord e v a b x i

omit [Fintype I] in
private theorem deriv_legCoord_pair (e : Amb n) (v : J → Amb n) (a : Leg I J)
    (p : I × Fin n) (j : Fin n) :
    pderiv p (legCoord e v a j) =
      siteDelta a p.1 • (if p.2 = j then 1 else 0 : R I n) := by
  rcases p with ⟨x,i⟩
  exact deriv_legCoord e v a x i j

omit [Fintype I] [DecidableEq I] in
private theorem legCov_comm (C : Matrix I I ℝ) (a b : Leg I J) :
    legCov C a b = legCov C b a := by
  cases a <;> cases b <;> simp [legCov, add_comm]

private theorem letter_trace (C : Matrix I I ℝ) (hC : C.IsSymm)
    (e : Amb n) (v : J → Amb n) (s : Sym2 (Leg I J)) :
    heat (covariance C) (letterCoord e v s) = MvPolynomial.C (letterTrace n C s) := by
  induction s using Sym2.ind with
  | _ a b =>
    simp only [heat_apply, deriv_letterCoord_pair, map_add, Derivation.map_smul,
      deriv_legCoord_pair, smul_add, sum_add_distrib]
    rw [contract C hC a b (fun i j => if j = i then 1 else 0),
      contract C hC b a (fun i j => if j = i then 1 else 0)]
    simp only [sum_const, card_univ, Fintype.card_fin, legCov_comm C b a,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, letterTrace, Sym2.lift_mk,
      MvPolynomial.C_eq_smul_one, ← add_smul]
    congr 1
    ring

private theorem contract_rev (C : Matrix I I ℝ) (hC : C.IsSymm) (a b : Leg I J)
    (F : Fin n → Fin n → R I n) :
    (∑ p : I × Fin n, ∑ q : I × Fin n, covariance C p q •
      (siteDelta b q.1 • (siteDelta a p.1 • F p.2 q.2))) =
      legCov C a b • ∑ i, F i i := by
  rw [← contract C hC a b F]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    congrArg (fun x : R I n => covariance C p q • x) (smul_comm _ _ _)

private theorem letter_join (C : Matrix I I ℝ) (hC : C.IsSymm) (e : Amb n) (v : J → Amb n)
    (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0) (s t : Sym2 (Leg I J)) :
    (∑ i : I × Fin n, ∑ j : I × Fin n, covariance C i j •
      (pderiv i (letterCoord e v s) * pderiv j (letterCoord e v t))) =
      pull e v (letterJoin C s t) := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      simp only [deriv_letterCoord_pair, add_mul, mul_add, smul_add, sum_add_distrib,
        smul_mul_assoc, mul_smul_comm]
      rw [contract_rev C hC a c (fun i j => legCoord e v b i * legCoord e v d j),
        contract_rev C hC a d (fun i j => legCoord e v b i * legCoord e v c j),
        contract_rev C hC b c (fun i j => legCoord e v a i * legCoord e v d j),
        contract_rev C hC b d (fun i j => legCoord e v a i * legCoord e v c j)]
      simp only [letterJoin, Sym2.lift₂_mk, map_add, map_smul, pull_letterPoly e v he hv,
        letterCoord, Sym2.lift_mk]
      abel

private theorem heat_pull (C : Matrix I I ℝ) (hC : C.IsSymm)
    (e : Amb n) (v : J → Amb n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (p : Q (Sym2 (Leg I J))) :
    heat (covariance C) (pull e v p) = pull e v (gramHeat n C p) := by
  change heat (covariance C) (aeval (letterCoord e v) p) = _
  rw [heat_chain]
  unfold gramHeat
  rw [map_add]
  congr 1
  · rw [map_sum]
    apply sum_congr rfl
    intro s hs
    rw [letter_trace C hC, map_smul, C_eq_smul_one, mul_smul_comm, mul_one]
    rfl
  · rw [map_smul]
    congr 1
    rw [map_sum]
    apply sum_congr rfl
    intro s hs
    rw [map_sum]
    apply sum_congr rfl
    intro t ht
    rw [letter_join C hC e v he hv, map_mul]
    exact mul_comm _ _

private theorem heat_iterate_pull (C : Matrix I I ℝ) (hC : C.IsSymm)
    (e : Amb n) (v : J → Amb n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (p : Q (Sym2 (Leg I J))) (k : ℕ) :
    (heat (covariance (n := n) C))^[k] (pull e v p) = pull e v ((gramHeat n C)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, heat_pull C hC e v he hv,
      Function.iterate_succ_apply']

omit [Fintype I] [DecidableEq I] in
private theorem eval_outer_letter (e : Amb n) (v : J → Amb n) (s : Sym2 (Leg I J)) :
    (if IsOuter s then letterEval (legValue e v 0) s else 0) =
      letterEval (legValue e v 0) s := by
  classical
  split
  · rfl
  · rename_i h
    unfold IsOuter at h
    push Not at h
    obtain ⟨a, ha, x, rfl⟩ := h
    induction s using Sym2.ind with
    | _ b c =>
      rcases Sym2.mem_iff.mp ha with h | h
      · subst b
        simp [letterEval, legValue]
      · subst c
        simp [letterEval, legValue]

omit [Fintype I] [DecidableEq I] in
private theorem eval_outer (e : Amb n) (v : J → Amb n) (p : Q (Sym2 (Leg I J))) :
    (aeval (fun s => if IsOuter s then X s else 0) p).eval (letterEval (legValue e v 0)) =
      p.eval (letterEval (legValue e v 0)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p s hp =>
    simp only [map_mul, aeval_X, hp]
    congr 1
    by_cases h : IsOuter s
    · rw [ite_eq_left h, eval_X]
    · rw [ite_eq_right h, map_zero, eval_X]
      simpa only [ite_eq_right h] using eval_outer_letter e v s

omit [Fintype I] [DecidableEq I] in
private theorem pull_eval_zero (e : Amb n) (v : J → Amb n) (p : Q (Sym2 (Leg I J))) :
    (pull e v p).eval 0 = p.eval (letterEval (legValue e v 0)) := by
  rw [pull_eval]
  rfl

private theorem formal_expectation (C : Matrix I I ℝ) (hC : C.PosSemidef)
    (e : Amb n) (v : J → Amb n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (p : Q (Sym2 (Leg I J))) :
    (∫ Z, p.eval (letterEval (legValue e v (fun x => WithLp.toLp 2 fun i => Z (x,i))))
      ∂Bg.gaussianCoords 0 (covariance C)) =
      (polyMean n C p).eval (letterEval (legValue e v 0)) := by
  have hs : (covariance (n := n) C).PosSemidef :=
    hC.kronecker Matrix.PosSemidef.one
  have heval : (fun Z : I × Fin n → ℝ => p.eval
      (letterEval (legValue e v (fun x => WithLp.toLp 2 fun i => Z (x,i))))) =
      fun Z => (pull e v p).eval Z := funext fun Z => (pull_eval e v Z p).symm
  rw [heval]
  change moment (covariance C) (pull e v p) = _
  rw [heatMoment_eq _ hs _ _ (td_pull e v p), heatMoment_apply]
  simp only [heat_iterate_pull C hC.isHermitian.isSymm e v he hv, pull_eval_zero]
  unfold polyMean
  rw [eval_outer, map_sum]
  simp only [← C_mul', eval_mul, eval_C]

end Coordinates

end
end FormalGaussian

theorem FormalExpectation.proof : FormalExpectation.Stmt := by
  intro n I J _ _ C hC e v he hv p
  constructor
  · simp_rw [← FormalGaussian.pull_eval]
    exact Bg.WickStep.integrableEval _ _
  · exact FormalGaussian.formal_expectation C hC e v he hv p

end SigmaModel
