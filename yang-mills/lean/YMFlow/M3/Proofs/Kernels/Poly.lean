module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import YMFlow.Defs.Lattice

/-!
# l.kernels, helper: polynomial functions on `ℝ⁴`

`IsPolyD m h`: on every coordinate line, `h` is a polynomial of degree at most `m`. By Lagrange interpolation at
the nodes `0, …, m` this class is closed under integrals and absolutely convergent sums of families in the class
(the values at the nodes determine the line), and a function of the class which tends to `0` along a ray of a
coordinate direction vanishes at the origin of the ray.
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology MeasureTheory

namespace YMFlow.M3.Proofs.Kernels

/-- `h` is a polynomial of degree at most `m` on every coordinate line. -/
def IsPolyD (m : ℕ) (h : (Dir → ℝ) → ℂ) : Prop :=
  ∀ (a : Dir) (d : Dir → ℝ), ∃ P : ℂ[X], P.natDegree ≤ m ∧
    ∀ t : ℝ, h (Function.update d a t) = P.eval (t : ℂ)

/-- `h` is a polynomial (of some degree). -/
def IsPoly (h : (Dir → ℝ) → ℂ) : Prop := ∃ m, IsPolyD m h

/-- The nodes `0, …, m`. -/
def nodes (m : ℕ) : Finset ℕ := Finset.range (m + 1)

/-- The node values. -/
def nodeV (i : ℕ) : ℂ := (i : ℂ)

lemma injOn_nodeV (s : Finset ℕ) : Set.InjOn nodeV s := fun i _ j _ h => by
  simpa [nodeV] using h

/-- The Lagrange basis at the nodes `0, …, m`. -/
def lb (m j : ℕ) : ℂ[X] := Lagrange.basis (nodes m) nodeV j

lemma natDegree_le_of_lt_card {m : ℕ} {P : ℂ[X]} (h : P.degree < (nodes m).card) : P.natDegree ≤ m := by
  rw [nodes, Finset.card_range] at h
  rcases eq_or_ne P 0 with hP | hP
  · simp [hP]
  · have := (natDegree_lt_iff_degree_lt hP).2 h
    omega

lemma interp_eq {m : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ m) (z : ℂ) :
    P.eval z = ∑ j ∈ nodes m, P.eval (j : ℂ) * (lb m j).eval z := by
  have hdeg : P.degree < (nodes m).card := by
    rw [nodes, Finset.card_range]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast Nat.lt_succ_of_le hP
  conv_lhs => rw [Lagrange.eq_interpolate (injOn_nodeV _) hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  simp [eval_mul, eval_C, lb, nodeV]

/-- The combination `Σ_j c_j ℓ_j`. -/
def comb (m : ℕ) (c : ℕ → ℂ) : ℂ[X] := ∑ j ∈ nodes m, C (c j) * lb m j

lemma natDegree_comb (m : ℕ) (c : ℕ → ℂ) : (comb m c).natDegree ≤ m := by
  refine natDegree_le_of_lt_card ?_
  have h := Lagrange.degree_interpolate_lt (s := nodes m) (v := nodeV) c (injOn_nodeV _)
  rwa [Lagrange.interpolate_apply] at h

lemma eval_comb (m : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    (comb m c).eval z = ∑ j ∈ nodes m, c j * (lb m j).eval z := by
  simp [comb, eval_finsetSum]

/-! ## Closure properties -/

lemma IsPolyD.mono {m m' : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (hm : m ≤ m') : IsPolyD m' h :=
  fun a d => by
    obtain ⟨P, hP, e⟩ := hh a d
    exact ⟨P, hP.trans hm, e⟩

lemma isPolyD_const (c : ℂ) : IsPolyD 0 fun _ => c :=
  fun _ _ => ⟨C c, by simp, fun _ => by simp⟩

lemma IsPolyD.add {m : ℕ} {h g : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (hg : IsPolyD m g) :
    IsPolyD m fun d => h d + g d := fun a d => by
  obtain ⟨P, hP, e⟩ := hh a d
  obtain ⟨Q, hQ, e'⟩ := hg a d
  exact ⟨P + Q, (natDegree_add_le _ _).trans (max_le hP hQ), fun t => by beta_reduce; rw [e, e', eval_add]⟩

lemma IsPolyD.const_mul {m : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (c : ℂ) :
    IsPolyD m fun d => c * h d := fun a d => by
  obtain ⟨P, hP, e⟩ := hh a d
  exact ⟨C c * P, (natDegree_C_mul_le _ _).trans hP, fun t => by beta_reduce; rw [e, eval_mul, eval_C]⟩

lemma IsPolyD.neg {m : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) : IsPolyD m fun d => -h d := by
  have := hh.const_mul (-1)
  simpa using this

lemma IsPolyD.sub {m : ℕ} {h g : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (hg : IsPolyD m g) :
    IsPolyD m fun d => h d - g d := by
  have := hh.add hg.neg
  simpa [sub_eq_add_neg] using this

lemma IsPolyD.mul {m m' : ℕ} {h g : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (hg : IsPolyD m' g) :
    IsPolyD (m + m') fun d => h d * g d := fun a d => by
  obtain ⟨P, hP, e⟩ := hh a d
  obtain ⟨Q, hQ, e'⟩ := hg a d
  exact ⟨P * Q, (natDegree_mul_le).trans (add_le_add hP hQ), fun t => by beta_reduce; rw [e, e', eval_mul]⟩

lemma isPolyD_coord (b : Dir) : IsPolyD 1 fun d => (d b : ℂ) := fun a d => by
  by_cases hab : b = a
  · subst hab
    exact ⟨X, natDegree_X_le, fun t => by simp⟩
  · exact ⟨C (d b : ℂ), by simp, fun t => by simp [Function.update_of_ne hab]⟩

lemma isPolyD_sum {ι : Type*} (s : Finset ι) {m : ℕ} {h : ι → (Dir → ℝ) → ℂ}
    (hh : ∀ i ∈ s, IsPolyD m (h i)) : IsPolyD m fun d => ∑ i ∈ s, h i d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isPolyD_const 0).mono (Nat.zero_le m)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self i s)).add (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

lemma IsPolyD.pow {m : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (n : ℕ) :
    IsPolyD (m * n) fun d => h d ^ n := by
  induction n with
  | zero => simpa using isPolyD_const 1
  | succ n ih =>
    have := ih.mul hh
    simpa [pow_succ, Nat.mul_succ] using this

/-- Translates. -/
lemma IsPolyD.comp_sub {m : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (u : Dir → ℝ) :
    IsPolyD m fun d => h (d - u) := fun a d => by
  obtain ⟨P, hP, e⟩ := hh a (d - u)
  refine ⟨P.comp (X - C (u a : ℂ)), ?_, fun t => ?_⟩
  · refine natDegree_comp_le.trans ?_
    have : (X - C (u a : ℂ)).natDegree ≤ 1 := by
      rw [natDegree_X_sub_C]
    calc P.natDegree * (X - C (u a : ℂ)).natDegree ≤ m * 1 := Nat.mul_le_mul hP this
      _ = m := mul_one m
  · have h1 : Function.update d a t - u = Function.update (d - u) a (t - u a) := by
      funext b
      by_cases hb : b = a
      · subst hb; simp
      · simp [Function.update_of_ne hb]
    beta_reduce
    rw [h1, e, eval_comp]
    simp

/-- The values on a line are given by those at the nodes. -/
lemma IsPolyD.line {m : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (a : Dir) (d : Dir → ℝ) (t : ℝ) :
    h (Function.update d a t) =
      ∑ j ∈ nodes m, h (Function.update d a (j : ℝ)) * (lb m j).eval (t : ℂ) := by
  obtain ⟨P, hP, e⟩ := hh a d
  rw [e, interp_eq hP]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e]
  push_cast
  rfl

/-- **Integrals** of families of polynomials. -/
lemma isPolyD_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
    {B : α → (Dir → ℝ) → ℂ} (hB : ∀ x, IsPolyD m (B x)) (hi : ∀ d, Integrable (fun x => B x d) μ) :
    IsPolyD m fun d => ∫ x, B x d ∂μ := fun a d => by
  refine ⟨comb m fun j => ∫ x, B x (Function.update d a (j : ℝ)) ∂μ, natDegree_comb m _, fun t => ?_⟩
  rw [eval_comb]
  beta_reduce
  have e : (fun x => B x (Function.update d a t)) = fun x =>
      ∑ j ∈ nodes m, B x (Function.update d a (j : ℝ)) * (lb m j).eval (t : ℂ) :=
    funext fun x => (hB x).line a d t
  rw [show (∫ x, B x (Function.update d a t) ∂μ) = ∫ x, (fun x => B x (Function.update d a t)) x ∂μ from rfl,
    e, integral_finsetSum _ fun j _ => (hi _).mul_const _]
  exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _

/-- **Sums** of families of polynomials. -/
lemma isPolyD_tsum {ι : Type*} {m : ℕ} {B : ι → (Dir → ℝ) → ℂ} (hB : ∀ i, IsPolyD m (B i))
    (hs : ∀ d, Summable fun i => B i d) : IsPolyD m fun d => ∑' i, B i d := fun a d => by
  refine ⟨comb m fun j => ∑' i, B i (Function.update d a (j : ℝ)), natDegree_comb m _, fun t => ?_⟩
  rw [eval_comb]
  beta_reduce
  have e : (fun i => B i (Function.update d a t)) = fun i =>
      ∑ j ∈ nodes m, B i (Function.update d a (j : ℝ)) * (lb m j).eval (t : ℂ) :=
    funext fun i => (hB i).line a d t
  rw [show (∑' i, B i (Function.update d a t)) = ∑' i, (fun i => B i (Function.update d a t)) i from rfl,
    e, Summable.tsum_finsetSum fun j _ => (hs _).mul_right _]
  exact Finset.sum_congr rfl fun j _ => (hs _).tsum_mul_right _

/-- A polynomial which tends to `0` along a ray of a coordinate direction vanishes at its origin. -/
lemma IsPolyD.eq_zero_of_tendsto {m : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (a : Dir) (d : Dir → ℝ)
    (ht : Tendsto (fun n : ℕ => h (Function.update d a (d a + n))) atTop (𝓝 0)) : h d = 0 := by
  obtain ⟨P, -, e⟩ := hh a d
  set Q : ℂ[X] := P.comp (C (d a : ℂ) + X)
  have hQ : ∀ n : ℕ, h (Function.update d a (d a + n)) = Q.eval (n : ℂ) := fun n => by
    rw [e]; simp [Q, eval_comp]
  simp only [hQ] at ht
  have hdeg : Q.degree ≤ 0 := by
    by_contra hc
    have h3 := Polynomial.tendsto_norm_atTop Q (lt_of_not_ge hc) (z := fun n : ℕ => (n : ℂ))
      (l := atTop) (by simpa using tendsto_natCast_atTop_atTop)
    have h4 : Tendsto (fun n : ℕ => ‖Q.eval (n : ℂ)‖) atTop (𝓝 0) := by
      simpa using ht.norm
    exact not_tendsto_nhds_of_tendsto_atTop h3 0 h4
  rw [eq_C_of_degree_le_zero hdeg] at ht
  simp only [eval_C] at ht
  have hc : Q.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  have : h d = Q.eval 0 := by
    have := hQ 0
    simpa using this
  rw [this, eq_C_of_degree_le_zero hdeg, eval_C, hc]

end YMFlow.M3.Proofs.Kernels
