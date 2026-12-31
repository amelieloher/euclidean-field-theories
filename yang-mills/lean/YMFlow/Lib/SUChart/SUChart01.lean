module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Local
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc09

/-!
# YMFlow.Lib.SUChart.SUChart01

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Covariance.Chol`
- `YMFlow.M1.Proofs.Covariance.Decay`
- `YMFlow.M1.Proofs.F2_1`
- `YMFlow.M1.Proofs.F2_5.Ambient`
- `YMFlow.M1.Proofs.F2_5.Dim`
- `YMFlow.M1.Proofs.F2_6.Diag`
- `YMFlow.M1.Proofs.Ibp.Exp`
- `YMFlow.M1.Proofs.LocalFn.Quad`
- `YMFlow.M1.Proofs.LocalFn.Sand`
- `YMFlow.M1.Proofs.LocalFn.Unit`
- `YMFlow.M1.Proofs.Mixed.Calc`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

/-- The linear algebra step: the vectors `u i` and the data `γ i`, `δ` form a positive semidefinite
Gram array, so there is `w` with `⟨w, u i⟩ = γ i` and `‖w‖² ≤ δ`. -/
theorem chol_solve {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (γ : Fin n → ℝ) (δ : ℝ)
    (h : ∀ (c : Fin n → ℝ) (t : ℝ),
      0 ≤ ‖∑ i, c i • u i‖ ^ 2 + 2 * t * ∑ i, c i * γ i + t ^ 2 * δ) :
    ∃ w : EuclideanSpace ℝ (Fin n), (∀ i, inner ℝ w (u i) = γ i) ∧ ‖w‖ ^ 2 ≤ δ := by
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => WithLp.toLp 2 fun i => inner ℝ x (u i)
      map_add' := fun x y => by ext i; simp [inner_add_left]
      map_smul' := fun a x => by ext i; simp [inner_smul_left] }
  have hA : ∀ x i, (A x) i = inner ℝ x (u i) := fun x i => rfl
  let S := LinearMap.range A
  have hγ : (WithLp.toLp 2 γ : EuclideanSpace ℝ (Fin n)) ∈ S := by
    rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal']
    intro c hc
    have hc' : ∀ x, inner ℝ (A x) c = 0 := fun x =>
      (Submodule.mem_orthogonal' _ _).1 hc _ ⟨x, rfl⟩ |> fun h => by
        rw [real_inner_comm]; exact h
    have key : ∀ x, inner ℝ x (∑ i, c i • u i) = inner ℝ (A x) c := by
      intro x
      rw [inner_sum]
      simp [PiLp.inner_apply, hA, inner_smul_right, mul_comm]
    have hT : ∑ i, c i • u i = 0 := by
      have h1 : inner ℝ (∑ i, c i • u i) (∑ i, c i • u i) = 0 := by
        rw [key]; exact hc' _
      exact inner_self_eq_zero.1 h1
    have hs : ∑ i, c i * γ i = 0 := by
      by_contra hne
      set s := ∑ i, c i * γ i with hsdef
      set κ : ℝ := 1 / (|δ| + 1) with hκ
      have hpos : 0 < κ := by positivity
      have hκδ : κ * δ < 1 := by
        have h1 : κ * δ ≤ κ * |δ| := mul_le_mul_of_nonneg_left (le_abs_self δ) hpos.le
        have h2 : κ * |δ| < 1 := by
          rw [hκ, one_div, inv_mul_lt_iff₀ (by positivity)]; linarith
        linarith
      have h0 := h c (-s * κ)
      rw [hT, norm_zero] at h0
      have hs2 : 0 < s ^ 2 := by positivity
      have : 2 * (-s * κ) * s + (-s * κ) ^ 2 * δ = s ^ 2 * κ * (κ * δ - 2) := by ring
      have hneg : s ^ 2 * κ * (κ * δ - 2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      nlinarith
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← hs]
  obtain ⟨x, hx⟩ := hγ
  let V := Submodule.span ℝ (Set.range u)
  let w : EuclideanSpace ℝ (Fin n) := V.starProjection x
  have hwV : w ∈ V := Submodule.starProjection_apply_mem V x
  have hwi : ∀ i, inner ℝ w (u i) = γ i := by
    intro i
    have h1 := Submodule.starProjection_inner_eq_zero (K := V) x (u i) (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : inner ℝ x (u i) = γ i := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hx
      simpa [hA] using this
    rw [inner_sub_left] at h1
    linarith
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwV
  refine ⟨w, hwi, ?_⟩
  have hnorm : ‖w‖ ^ 2 = ∑ i, c i * γ i := by
    rw [← real_inner_self_eq_norm_sq]
    calc inner ℝ w w = inner ℝ w (∑ i, c i • u i) := by rw [hc]
      _ = ∑ i, c i * γ i := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, hwi]
  have h0 := h c (-1)
  rw [hc, ← hnorm] at h0
  nlinarith

/-- The `ℕ`-indexed form of `chol_solve`. -/
theorem chol_solve' (n : ℕ) (U : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (δ : ℝ)
    (h : ∀ (c : ℕ → ℝ) (t : ℝ), 0 ≤ ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range n, c i * U i k) ^ 2 +
      2 * t * ∑ i ∈ Finset.range n, c i * γ i + t ^ 2 * δ) :
    ∃ w : ℕ → ℝ, (∀ i < n, ∑ k ∈ Finset.range n, w k * U i k = γ i) ∧
      ∑ k ∈ Finset.range n, w k ^ 2 ≤ δ := by
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ 2 = ∑ k ∈ Finset.range n,
      (if hk : k < n then v ⟨k, hk⟩ else 0) ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun k => (if hk : k < n then v ⟨k, hk⟩ else 0) ^ 2) n]
    simp
  obtain ⟨w, hw1, hw2⟩ := chol_solve (n := n)
    (fun i => WithLp.toLp 2 fun k : Fin n => U i k) (fun i => γ i) δ (by
      intro c t
      have := h (fun i => if hi : i < n then c ⟨i, hi⟩ else 0) t
      beta_reduce at this
      have e1 : ∑ i ∈ Finset.range n, (if hi : i < n then c ⟨i, hi⟩ else 0) * γ i =
          ∑ i : Fin n, c i * γ i := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => (if hi : i < n then c ⟨i, hi⟩ else 0) * γ i) n]
        simp
      have e2 : ‖∑ i : Fin n, c i • (WithLp.toLp 2 fun k : Fin n => U i k : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range n,
            (if hi : i < n then c ⟨i, hi⟩ else 0) * U i k) ^ 2 := by
        rw [hnorm]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < n := Finset.mem_range.1 hk
        rw [dif_pos hk']
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun i => (if hi : i < n then c ⟨i, hi⟩ else 0) * U i k) n]
        simp
      rw [e2]
      rw [e1] at this
      exact this)
  refine ⟨fun k => if hk : k < n then w ⟨k, hk⟩ else 0, ?_, ?_⟩
  · intro i hi
    have := hw1 ⟨i, hi⟩
    rw [← this]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← Fin.sum_univ_eq_sum_range (fun k => (if hk : k < n then w ⟨k, hk⟩ else 0) * U i k) n]
    simp [mul_comm]
  · rw [← hnorm]; exact hw2

/-- The sum of squares form of a Gram sum. -/
theorem gram_sq (n : ℕ) (c : ℕ → ℝ) (U : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i * c j * ∑ k ∈ Finset.range n, U i k * U j k =
      ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range n, c i * U i k) ^ 2 := by
  have h1 : ∀ i j, c i * c j * ∑ k ∈ Finset.range n, U i k * U j k =
      ∑ k ∈ Finset.range n, c i * U i k * (c j * U j k) := by
    intro i j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1, sq, Finset.sum_mul_sum]
  calc _ = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        c i * U i k * (c j * U j k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The partial factorization property: the rows `i < n` of `L` are triangular and reproduce the
block `Γ[0,n)`. -/
def CholP (Γ : ℕ → ℕ → ℝ) (n : ℕ) (L : ℕ → ℕ → ℝ) : Prop :=
  (∀ i < n, ∀ k, i < k → L i k = 0) ∧
    ∀ i < n, ∀ j < n, ∑ k ∈ Finset.range n, L i k * L j k = Γ i j

/-- A symmetric kernel on `ℕ` whose finite principal blocks are positive semidefinite. -/
def PsdBlocks (Γ : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, Γ i j = Γ j i) ∧
    ∀ (n : ℕ) (c : ℕ → ℝ), 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i * c j * Γ i j

/-- One step of the Cholesky recursion. -/
theorem chol_step {Γ : ℕ → ℕ → ℝ} (hΓ : PsdBlocks Γ) {n : ℕ} {L : ℕ → ℕ → ℝ} (hL : CholP Γ n L) :
    ∃ L', CholP Γ (n + 1) L' ∧ ∀ i < n, L' i = L i := by
  obtain ⟨hsym, hpsd⟩ := hΓ
  obtain ⟨htri, hgram⟩ := hL
  obtain ⟨w, hw1, hw2⟩ := chol_solve' n L (Γ n) (Γ n n) (by
    intro c t
    set c' : ℕ → ℝ := fun i => if i < n then c i else t with hc'
    have h1 : ∀ i ∈ Finset.range n, c' i = c i := fun i hi => if_pos (Finset.mem_range.1 hi)
    have hn : c' n = t := if_neg (lt_irrefl n)
    have h0 := hpsd (n + 1) c'
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib] at h0
    have e1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c' i * c' j * Γ i j =
        ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range n, c i * L i k) ^ 2 := by
      rw [← gram_sq n c L]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [h1 i hi, h1 j hj, hgram i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)]
    have e2 : ∑ i ∈ Finset.range n, c' i * c' n * Γ i n = t * ∑ i ∈ Finset.range n, c i * Γ n i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h1 i hi, hn, hsym i n]; ring
    have e3 : ∑ j ∈ Finset.range n, c' n * c' j * Γ n j = t * ∑ i ∈ Finset.range n, c i * Γ n i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h1 j hj, hn]; ring
    rw [e1, e2, e3, hn] at h0
    nlinarith)
  have hnn : 0 ≤ Γ n n - ∑ k ∈ Finset.range n, w k ^ 2 := by linarith
  let row : ℕ → ℝ := fun k => if k < n then w k else if k = n then Real.sqrt (Γ n n - ∑ k ∈ Finset.range n, w k ^ 2) else 0
  refine ⟨Function.update L n row, ⟨?_, ?_⟩, fun i hi => Function.update_of_ne hi.ne row L⟩
  · intro i hi k hik
    by_cases hin : i = n
    · subst hin
      simp only [Function.update_self, row]
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [Function.update_of_ne hin]
      exact htri i (by omega) k hik
  · have hrow : ∀ j < n, ∑ k ∈ Finset.range (n + 1), row k * L j k = Γ n j := by
      intro j hj
      rw [Finset.sum_range_succ, htri j hj n hj, mul_zero, add_zero, ← hw1 j hj]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [row, if_pos (Finset.mem_range.1 hk)]
    intro i hi j hj
    have hL' : ∀ i < n, Function.update L n row i = L i := fun i hi => Function.update_of_ne hi.ne row L
    by_cases hin : i = n
    · subst hin
      by_cases hjn : j = i
      · subst hjn
        simp only [Function.update_self]
        rw [Finset.sum_range_succ]
        have : ∑ k ∈ Finset.range j, row k * row k = ∑ k ∈ Finset.range j, w k ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [row, if_pos (Finset.mem_range.1 hk)]; ring
        rw [this]
        simp only [row, lt_irrefl, if_false, if_true]
        rw [← sq, Real.sq_sqrt hnn]; ring
      · have hjn' : j < i := by omega
        simp only [Function.update_self, hL' j hjn']
        exact hrow j hjn'
    · have hi' : i < n := by omega
      rw [hL' i hi']
      by_cases hjn : j = n
      · subst hjn
        simp only [Function.update_self]
        rw [hsym i j, ← hrow i hi']
        exact Finset.sum_congr rfl fun k _ => by ring
      · have hj' : j < n := by omega
        rw [hL' j hj', Finset.sum_range_succ, htri i hi' n hi', zero_mul, add_zero]
        exact hgram i hi' j hj'

/-- The infinite Cholesky factorization. -/
theorem chol_exists {Γ : ℕ → ℕ → ℝ} (hΓ : PsdBlocks Γ) :
    ∃ L : ℕ → ℕ → ℝ, (∀ i k, i < k → L i k = 0) ∧
      ∀ n i j, i < n → j < n → ∑ k ∈ Finset.range n, L i k * L j k = Γ i j := by
  classical
  have hstep : ∀ n (L : {L : ℕ → ℕ → ℝ // CholP Γ n L}), ∃ L' : {L : ℕ → ℕ → ℝ // CholP Γ (n + 1) L},
      ∀ i < n, L'.1 i = L.1 i := by
    intro n L
    obtain ⟨L', h1, h2⟩ := chol_step hΓ L.2
    exact ⟨⟨L', h1⟩, h2⟩
  choose nxt hnxt using hstep
  have h0 : CholP Γ 0 (fun _ _ => 0) := ⟨fun i hi => by omega, fun i hi => by omega⟩
  let F : ∀ n, {L : ℕ → ℕ → ℝ // CholP Γ n L} := fun n =>
    Nat.rec ⟨fun _ _ => 0, h0⟩ (fun n L => nxt n L) n
  have hF : ∀ n, F (n + 1) = nxt n (F n) := fun n => rfl
  have hcons : ∀ i n, i < n → (F n).1 i = (F (i + 1)).1 i := by
    intro i n hin
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [hF, hnxt n (F n) i (by omega), ih]
  refine ⟨fun i => (F (i + 1)).1 i, ?_, ?_⟩
  · intro i k hik
    exact (F (i + 1)).2.1 i (by omega) k hik
  · intro n i j hi hj
    have := (F n).2.2 i hi j hj
    rw [hcons i n hi, hcons j n hj] at this
    exact this

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow

theorem act_def (K : Kern) (B : Field ℤ ℝ) (e : Link ℤ) : K.act B e = ∑' f, K e f * B f := by
  simp [Kern.act]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Complex

theorem ewave_eq_prod (k : Dir → ℝ) (z : Pt ℤ) :
    ewave k z = ∏ i, Complex.exp (((k i * (z i : ℝ) : ℝ) : ℂ) * I) := by
  unfold ewave kdot
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]

theorem integral_exp_Icc (n : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (((t * (n : ℝ) : ℝ) : ℂ) * I) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hn : n = 0
  · simp [hn]
    ring_nf
  · rw [if_neg hn]
    have hc : ((n : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) I_ne_zero
    have := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    have e : ∀ t : ℝ, Complex.exp (((t * (n : ℝ) : ℝ) : ℂ) * I) = Complex.exp (((n : ℂ) * I) * t) := by
      intro t; congr 1; push_cast; ring
    simp_rw [e]
    rw [this]
    have h2 : Complex.exp ((n : ℂ) * I * Real.pi) = Complex.exp ((n : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show Complex.exp ((n : ℂ) * I * Real.pi) = Complex.exp ((n : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) *
        Complex.exp (n * (2 * Real.pi * I)) by rw [← Complex.exp_add]; congr 1; push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2]; simp

theorem integral_wave_box (z : Pt ℤ) :
    ∫ k in kbox, ewave k z = if z = 0 then (((2 * Real.pi) ^ 4 : ℝ) : ℂ) else 0 := by
  have h1 : ∫ k in kbox, ewave k z = ∏ i : Dir, ∫ t in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (((t * (z i : ℝ) : ℝ) : ℂ) * I) := by
    simp_rw [ewave_eq_prod]
    rw [YMFlow.Lib.Misc.kbox_eq, show (volume : Measure (Dir → ℝ)) = Measure.pi (fun _ => volume) from volume_pi,
      Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun i (t : ℝ) => Complex.exp (((t * (z i : ℝ) : ℝ) : ℂ) * I))
  simp_rw [integral_exp_Icc] at h1
  rw [h1]
  by_cases hz : z = 0
  · simp [hz]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    rw [if_neg hz]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Complex
attribute [local instance] YMFlow.Lib.Misc.instIsProbabilityMeasureForallDirRealFourierMeasure

theorem star_ewave (k : Dir → ℝ) (y : Pt ℤ) : star (ewave k y) = ewave k (-y) := by
  unfold ewave kdot
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Finset.sum_neg_distrib, map_sum]

/-- The span of the plane waves `e^{ik·x}`. -/
def W : Submodule ℂ ((Dir → ℝ) → ℂ) := Submodule.span ℂ (Set.range fun x : Pt ℤ => fun k => ewave k x)

theorem wave_mem_W (x : Pt ℤ) : (fun k => ewave k x) ∈ W := Submodule.subset_span ⟨x, rfl⟩

theorem one_mem_W : (1 : (Dir → ℝ) → ℂ) ∈ W := by
  have : (fun k => ewave k 0) = (1 : (Dir → ℝ) → ℂ) := by
    funext k; simp [ewave, kdot]
  rw [← this]; exact wave_mem_W 0

theorem mul_mem_W {f g : (Dir → ℝ) → ℂ} (hf : f ∈ W) (hg : g ∈ W) : f * g ∈ W := by
  refine Submodule.span_induction (p := fun f _ => f * g ∈ W) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨x, rfl⟩
    refine Submodule.span_induction (p := fun g _ => (fun k => ewave k x) * g ∈ W) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨y, rfl⟩
      have : (fun k => ewave k x) * (fun k => ewave k y) = fun k => ewave k (x + y) := by
        funext k; simp [ewave_add]
      rw [this]; exact wave_mem_W _
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact W.smul_mem c ha
  · simp
  · intro a b _ _ ha hb; rw [add_mul]; exact add_mem ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact W.smul_mem c ha

theorem star_mem_W {f : (Dir → ℝ) → ℂ} (hf : f ∈ W) : star f ∈ W := by
  refine Submodule.span_induction (p := fun f _ => star f ∈ W) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨x, rfl⟩
    have : star (fun k => ewave k x) = fun k => ewave k (-x) := by
      funext k; simp [star_ewave]
    rw [this]; exact wave_mem_W _
  · simp
  · intro a b _ _ ha hb; rw [star_add]; exact add_mem ha hb
  · intro c a _ ha; rw [star_smul]; exact W.smul_mem _ ha

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace
open scoped Matrix.Norms.Frobenius

/-- The matrix space. -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Module
variable {N : ℕ}

/-- The real subspace of Hermitian matrices. -/
def herSub (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | star X = X}
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at *
    rw [star_add, hX, hY]
  zero_mem' := by simp
  smul_mem' := by
    intro c X hX
    simp only [Set.mem_setOf_eq] at *
    rw [star_smul, hX, star_trivial]

/-- The real subspace of skew-Hermitian matrices. -/
def skewSub (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | star X = -X}
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at *
    rw [star_add, hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c X hX
    simp only [Set.mem_setOf_eq] at *
    rw [star_smul, hX, smul_neg, star_trivial]

theorem isCompl_her_skew : IsCompl (herSub N) (skewSub N) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro X h1 h2
    have h1' : star X = X := h1
    have h2' : star X = -X := h2
    have : X = -X := h1'.symm.trans h2'
    have h3 : (2 : ℂ) • X = 0 := by
      rw [two_smul]
      calc X + X = X + -X := by rw [← this]
        _ = 0 := add_neg_cancel X
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    have : X = ((1/2 : ℝ) • (X + star X)) + ((1/2 : ℝ) • (X - star X)) := by
      rw [← smul_add]
      have : X + star X + (X - star X) = (2 : ℝ) • X := by rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    rw [this]
    refine Submodule.add_mem_sup ?_ ?_
    · show star ((1/2 : ℝ) • (X + star X)) = _
      rw [star_smul, star_add, star_star, add_comm, star_trivial]
    · show star ((1/2 : ℝ) • (X - star X)) = -((1/2 : ℝ) • (X - star X))
      rw [star_smul, star_sub, star_star, star_trivial, ← smul_neg, neg_sub]

theorem finrank_mat : finrank ℝ (Matrix (Fin N) (Fin N) ℂ) = 2 * (N * N) := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Matrix (Fin N) (Fin N) ℂ), Complex.finrank_real_complex,
    Module.finrank_matrix]
  simp

theorem finrank_her_eq_skew : finrank ℝ (herSub N) = finrank ℝ (skewSub N) := by
  apply le_antisymm
  · let f : herSub N →ₗ[ℝ] skewSub N :=
      { toFun := fun X => ⟨Complex.I • (X : Matrix (Fin N) (Fin N) ℂ), by
          show star (Complex.I • (X : Matrix (Fin N) (Fin N) ℂ)) = -(Complex.I • _)
          have hX : star (X : Matrix (Fin N) (Fin N) ℂ) = X := X.2
          rw [star_smul, hX, Complex.star_def, Complex.conj_I, neg_smul]⟩
        map_add' := fun X Y => by ext1; simp [smul_add]
        map_smul' := fun c X => by
          ext1
          exact smul_comm Complex.I c (X : Matrix (Fin N) (Fin N) ℂ) }
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun X Y h => ?_
    have h' : Complex.I • (X : Matrix (Fin N) (Fin N) ℂ) = Complex.I • (Y : Matrix (Fin N) (Fin N) ℂ) :=
      congrArg Subtype.val h
    ext1
    exact smul_right_injective _ Complex.I_ne_zero h'
  · let f : skewSub N →ₗ[ℝ] herSub N :=
      { toFun := fun X => ⟨Complex.I • (X : Matrix (Fin N) (Fin N) ℂ), by
          show star (Complex.I • (X : Matrix (Fin N) (Fin N) ℂ)) = (Complex.I • _)
          have hX : star (X : Matrix (Fin N) (Fin N) ℂ) = -X := X.2
          rw [star_smul, hX, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]⟩
        map_add' := fun X Y => by ext1; simp [smul_add]
        map_smul' := fun c X => by
          ext1
          exact smul_comm Complex.I c (X : Matrix (Fin N) (Fin N) ℂ) }
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun X Y h => ?_
    have h' : Complex.I • (X : Matrix (Fin N) (Fin N) ℂ) = Complex.I • (Y : Matrix (Fin N) (Fin N) ℂ) :=
      congrArg Subtype.val h
    ext1
    exact smul_right_injective _ Complex.I_ne_zero h'

theorem finrank_skew : finrank ℝ (skewSub N) = N * N := by
  have h := Submodule.finrank_add_eq_of_isCompl (isCompl_her_skew (N := N))
  rw [finrank_mat, finrank_her_eq_skew] at h
  omega

/-- The imaginary part of the trace, a real linear form on the skew-Hermitian matrices. -/
def imTr (N : ℕ) : skewSub N →ₗ[ℝ] ℝ :=
  Complex.imLm ∘ₗ (Matrix.traceLinearMap (Fin N) ℝ ℂ) ∘ₗ (skewSub N).subtype

theorem lieSub_eq_map : lieSub N = (LinearMap.ker (imTr N)).map (skewSub N).subtype := by
  ext X
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨⟨X, hs⟩, by simp [imTr, ht], rfl⟩
  · rintro ⟨⟨Y, hY⟩, h0, rfl⟩
    have hY' : star Y = -Y := hY
    have h1 : (Y.trace).im = 0 := by simpa [imTr] using h0
    have h2 : (Y.trace).re = 0 := by
      have := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) hY'
      have h3 : (star Y).trace = star Y.trace := Matrix.trace_conjTranspose Y
      rw [h3, Matrix.trace_neg] at this
      have := congrArg Complex.re this
      simp at this
      linarith
    exact ⟨hY', Complex.ext (by simpa using h2) (by simpa using h1)⟩

theorem finrank_lie : finrank ℝ (Lie N) = N ^ 2 - 1 := by
  have h1 : finrank ℝ (Lie N) = finrank ℝ (LinearMap.ker (imTr N)) := by
    show finrank ℝ (lieSub N) = _
    rw [lieSub_eq_map, Submodule.finrank_map_subtype_eq]
  have h2 := LinearMap.finrank_range_add_finrank_ker (imTr N)
  rw [finrank_skew] at h2
  rw [h1]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have h3 : finrank ℝ (LinearMap.ker (imTr 0)) = 0 := by
      have : finrank ℝ (LinearMap.ker (imTr 0)) ≤ 0 * 0 := by omega
      omega
    rw [h3]; rfl
  · have hr : LinearMap.range (imTr N) = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨⟨(r : ℂ) • Complex.I • Matrix.single ⟨0, h⟩ ⟨0, h⟩ (1 : ℂ), ?_⟩, ?_⟩
      · show star _ = -_
        ext i j
        simp only [Matrix.single_apply, Matrix.star_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul]
        by_cases hij : (⟨0, h⟩ : Fin N) = i ∧ (⟨0, h⟩ : Fin N) = j
        · obtain ⟨rfl, rfl⟩ := hij
          simp
        · have : ¬ ((⟨0, h⟩ : Fin N) = j ∧ (⟨0, h⟩ : Fin N) = i) := fun h' => hij ⟨h'.2, h'.1⟩
          simp [hij, this]
      · simp [imTr, Matrix.trace]
    rw [hr, finrank_top, Module.finrank_self] at h2
    have : N ^ 2 = N * N := sq N
    omega

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Module.End Matrix
open scoped Matrix ComplexConjugate
variable {N : ℕ}

/-- The real part `(V + V*)/2`. -/
def reMat (V : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := (2⁻¹ : ℂ) • (V + Vᴴ)

/-- The imaginary part `(V - V*)/(2i)`. -/
def imMat (V : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (-(Complex.I / 2)) • (V - Vᴴ)

theorem reMat_isHermitian (V : Matrix (Fin N) (Fin N) ℂ) : (reMat V).IsHermitian := by
  unfold reMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]
  simp

theorem imMat_isHermitian (V : Matrix (Fin N) (Fin N) ℂ) : (imMat V).IsHermitian := by
  unfold imMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  have : star (-(Complex.I / 2)) • (Vᴴ - V) = (-(Complex.I / 2)) • (V - Vᴴ) := by
    rw [← neg_sub V, smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]
  exact this

theorem re_add_im (V : Matrix (Fin N) (Fin N) ℂ) : reMat V + Complex.I • imMat V = V := by
  unfold reMat imMat
  rw [smul_smul]
  have : Complex.I * -(Complex.I / 2) = 2⁻¹ := by
    rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; norm_num
  rw [this, ← smul_add]
  module

theorem re_im_commute {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) :
    reMat V * imMat V = imMat V * reMat V := by
  have h1 : Vᴴ * V = V * Vᴴ := by
    rw [show Vᴴ = star V from rfl, Unitary.star_mul_self_of_mem hV, Unitary.mul_star_self_of_mem hV]
  unfold reMat imMat
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub]
  rw [h1]
  module

theorem exists_eigenbasis {V : Matrix (Fin N) (Fin N) ℂ}
    (hV : V ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (μ : Fin N → ℂ),
      ∀ k, toEuclideanLin V (b k) = μ k • b k := by
  classical
  set A := toEuclideanLin (reMat V) with hAdef
  set B := toEuclideanLin (imMat V) with hBdef
  have hA : A.IsSymmetric := isSymmetric_toEuclideanLin_iff.2 (reMat_isHermitian V)
  have hB : B.IsSymmetric := isSymmetric_toEuclideanLin_iff.2 (imMat_isHermitian V)
  have hAB : Commute A B := by
    show A * B = B * A
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, hAdef, hBdef, ← toLpLin_mul_same,
      ← toLpLin_mul_same, re_im_commute hV]
  have hT : toEuclideanLin V = A + Complex.I • B := by
    conv_lhs => rw [← re_add_im V]
    simp [hAdef, hBdef]
  have hint0 := LinearMap.IsSymmetric.directSum_isInternal_of_commute hA hB hAB
  have horth0 := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hA hB
  have hfin : Finite {i : ℂ × ℂ // eigenspace A i.2 ⊓ eigenspace B i.1 ≠ ⊥} :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep hint0.submodule_iSupIndep).to_subtype
  have := Fintype.ofFinite {i : ℂ × ℂ // eigenspace A i.2 ⊓ eigenspace B i.1 ≠ ⊥}
  have hint := DirectSum.isInternal_ne_bot_iff.2 hint0
  have horth := horth0.comp (Subtype.val_injective (p := fun i : ℂ × ℂ =>
    eigenspace A i.2 ⊓ eigenspace B i.1 ≠ ⊥))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  refine ⟨hint.subordinateOrthonormalBasis hn horth, fun k =>
    (hint.subordinateOrthonormalBasisIndex hn k horth).1.2 +
      Complex.I * (hint.subordinateOrthonormalBasisIndex hn k horth).1.1, fun k => ?_⟩
  have hm := hint.subordinateOrthonormalBasis_subordinate hn k horth
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hm
  rw [mem_eigenspace_iff] at h1 h2
  rw [hT, LinearMap.add_apply, LinearMap.smul_apply, h1, h2, smul_smul, add_smul]

theorem norm_toEuclideanLin_apply {V : Matrix (Fin N) (Fin N) ℂ}
    (hV : V ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) (x : EuclideanSpace ℂ (Fin N)) :
    ‖toEuclideanLin V x‖ = ‖x‖ := by
  have h1 : inner ℂ (toEuclideanLin V x) (toEuclideanLin V x) = inner ℂ x x := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
    have h2 : toEuclideanLin Vᴴ (toEuclideanLin V x) = x := by
      have := congrArg (fun M => toEuclideanLin M x) this
      simpa using this
    rw [h2]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h3 : ‖toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- Fact 2.6(a). -/
theorem diag_unitary {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ W ∈ unitary (Matrix (Fin N) (Fin N) ℂ), ∃ θ : Fin N → ℝ,
      V = W * Matrix.diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * star W := by
  classical
  obtain ⟨b, μ, hb⟩ := exists_eigenbasis hV
  have hμ : ∀ k, ‖μ k‖ = 1 := fun k => by
    have := norm_toEuclideanLin_apply hV (b k)
    rwa [hb k, norm_smul, b.norm_eq_one, mul_one] at this
  choose θ hθ using fun k => (Complex.norm_eq_one_iff _).1 (hμ k)
  set W := (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.toMatrix b with hW
  have hWu : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ) :=
    (EuclideanSpace.basisFun (Fin N) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hWe : ∀ i k, W i k = b k i := fun i k => by
    rw [hW, Module.Basis.toMatrix_apply]; simp
  have key : V * W = W * Matrix.diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) := by
    ext i k
    rw [Matrix.mul_diagonal, hθ, hWe]
    have := congrArg (fun x : EuclideanSpace ℂ (Fin N) => x i) (hb k)
    simp only [toLpLin_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [mul_comm, ← this, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hWe]
  refine ⟨W, hWu, θ, ?_⟩
  rw [← key, Matrix.mul_assoc, Unitary.mul_star_self_of_mem hWu, Matrix.mul_one]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ} {R : Type}

theorem expSU_coe (X : Lie N) : ((expSU X : SU N) : Matrix (Fin N) (Fin N) ℂ) =
    NormedSpace.exp X.mat := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

/-- A symbol `Y` which is positive semidefinite away from `0`, has integrable entries, and whose
quadratic form is at most `Cq |h|⁻² |v|²` (the consequences of Statements 4.4 and 4.10). -/
def GoodSym (Cq : ℝ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) : Prop :=
  (∀ k ∈ kbox, k ≠ 0 → 0 ≤ Y k) ∧ (∀ i i' : Dir, IntegrableOn (fun k => Y k i i') kbox) ∧
    ∀ k ∈ kbox, k ≠ 0 → ∀ v : Dir → ℂ,
      (star v ⬝ᵥ (Y k *ᵥ v)).re ≤ Cq * (hsq k)⁻¹ * (star v ⬝ᵥ v).re

/-- The vector `v(k)` of the quadratic form of the kernel on the links `es`. -/
def vv {ι : Type} [Fintype ι] (es : ι → Link ℤ) (y : ι → ℝ) (k : Dir → ℝ) : Dir → ℂ :=
  fun d => ∑ i, if (es i).2 = d then (y i : ℂ) * star (ewave k (es i).1) else 0

theorem integrand_eq {ι : Type} [Fintype ι] (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (es : ι → Link ℤ)
    (y : ι → ℝ) (k : Dir → ℝ) :
    star (vv es y k) ⬝ᵥ (Y k *ᵥ vv es y k) =
      ∑ i, ∑ j, ((y i * y j : ℝ) : ℂ) * (ewave k (es i).1 * star (ewave k (es j).1) *
        Y k (es i).2 (es j).2) := by
  unfold vv
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, Finset.mul_sum, Finset.sum_mul,
    apply_ite star, star_zero, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have key : ∀ f : Dir → Dir → ι → ι → ℂ, ∑ d, ∑ d', ∑ j, ∑ i, f d d' j i =
      ∑ i, ∑ j, ∑ d, ∑ d', f d d' j i := by
    intro f
    calc ∑ d, ∑ d', ∑ j, ∑ i, f d d' j i = ∑ d, ∑ d', ∑ i, ∑ j, f d d' j i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d, ∑ i, ∑ d', ∑ j, f d d' j i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ d, ∑ d', ∑ j, f d d' j i := Finset.sum_comm
      _ = ∑ i, ∑ d, ∑ j, ∑ d', f d d' j i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ d, ∑ d', f d d' j i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [key]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  push_cast
  ring

theorem integrable_term (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i' : Dir, IntegrableOn (fun k => Y k i i') kbox) (i i' : Dir) (x x' : Pt ℤ) (a : ℝ) :
    Integrable (fun k => (a : ℂ) * (ewave k x * star (ewave k x') * Y k i i'))
      (volume.restrict kbox) := by
  refine Integrable.const_mul ?_ _
  refine (hY i i').bdd_mul (c := 1) ?_ ?_
  · exact ((continuous_ewave x).mul (continuous_ewave x').star).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k => ?_
    rw [norm_mul, norm_star, norm_ewave, norm_ewave, one_mul]

theorem qform_eq {ι : Type} [Fintype ι] (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i' : Dir, IntegrableOn (fun k => Y k i i') kbox) (es : ι → Link ℤ) (y : ι → ℝ) :
    ∑ i, ∑ j, y i * y j * covKernel Y (es i) (es j) =
      ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, star (vv es y k) ⬝ᵥ (Y k *ᵥ vv es y k)).re := by
  simp_rw [integrand_eq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_term Y hY _ _ _ _ _]
  simp_rw [integral_finsetSum _ fun j _ => integrable_term Y hY _ _ _ _ _]
  simp_rw [integral_const_mul, Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold covKernel
  ring

theorem integral_re_complex {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := by
  simpa using integral_re hf

theorem integrable_integrand {ι : Type} [Fintype ι] (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i' : Dir, IntegrableOn (fun k => Y k i i') kbox) (es : ι → Link ℤ) (y : ι → ℝ) :
    Integrable (fun k => star (vv es y k) ⬝ᵥ (Y k *ᵥ vv es y k)) (volume.restrict kbox) := by
  simp_rw [integrand_eq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_term Y hY _ _ _ _ _

theorem qform_nonneg {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : GoodSym Cq Y) {ι : Type}
    [Fintype ι] (es : ι → Link ℤ) (y : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, y i * y j * covKernel Y (es i) (es j) := by
  rw [qform_eq Y hY.2.1]
  refine mul_nonneg (by positivity) ?_
  rw [← integral_re_complex (integrable_integrand Y hY.2.1 es y)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [YMFlow.Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem (by unfold kbox; exact measurableSet_Icc)]
    with k hk0 hk
  have := (Matrix.nonneg_iff_posSemidef.1 (hY.1 k hk hk0)).dotProduct_mulVec_nonneg (vv es y k)
  exact (Complex.nonneg_iff.1 this).1

theorem norm_vv_le {ι : Type} [Fintype ι] (es : ι → Link ℤ) (y : ι → ℝ) (k : Dir → ℝ) (d : Dir) :
    ‖vv es y k d‖ ≤ ∑ i, if (es i).2 = d then |y i| else 0 := by
  unfold vv
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : (es i).2 = d
  · simp [h, norm_ewave]
  · simp [h]

theorem re_star_vv_le {ι : Type} [Fintype ι] (es : ι → Link ℤ) (y : ι → ℝ) (k : Dir → ℝ) :
    (star (vv es y k) ⬝ᵥ vv es y k).re ≤ (∑ i, |y i|) ^ 2 := by
  have h1 : (star (vv es y k) ⬝ᵥ vv es y k).re = ∑ d, ‖vv es y k d‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1]
  calc ∑ d, ‖vv es y k d‖ ^ 2 ≤ ∑ d, (∑ i, if (es i).2 = d then |y i| else 0) ^ 2 :=
        Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (norm_nonneg _) (norm_vv_le es y k d) 2
    _ ≤ (∑ d, ∑ i, if (es i).2 = d then |y i| else 0) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun d _ =>
          Finset.sum_nonneg fun i _ => by split_ifs <;> simp
    _ = (∑ i, |y i|) ^ 2 := by
        rw [Finset.sum_comm]
        simp

theorem qform_le {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : GoodSym Cq Y) (hCq : 0 ≤ Cq)
    (hI : IntegrableOn (fun k => (hsq k)⁻¹) kbox) {ι : Type} [Fintype ι]
    (es : ι → Link ℤ) (y : ι → ℝ) :
    ∑ i, ∑ j, y i * y j * covKernel Y (es i) (es j) ≤
      ((2 * Real.pi) ^ 4)⁻¹ * (Cq * ∫ k in kbox, (hsq k)⁻¹) * (∑ i, |y i|) ^ 2 := by
  rw [qform_eq Y hY.2.1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_re_complex (integrable_integrand Y hY.2.1 es y)]
  have hint : IntegrableOn (fun k => Cq * (hsq k)⁻¹ * (∑ i, |y i|) ^ 2) kbox :=
    (hI.const_mul Cq).mul_const _
  calc ∫ k in kbox, (star (vv es y k) ⬝ᵥ (Y k *ᵥ vv es y k)).re
      ≤ ∫ k in kbox, Cq * (hsq k)⁻¹ * (∑ i, |y i|) ^ 2 := by
        refine integral_mono_ae (Complex.reCLM.integrable_comp
          (integrable_integrand Y hY.2.1 es y)) hint ?_
        filter_upwards [YMFlow.Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem (by unfold kbox; exact measurableSet_Icc)]
          with k hk0 hk
        refine (hY.2.2 k hk hk0 _).trans ?_
        have : 0 ≤ Cq * (hsq k)⁻¹ :=
          mul_nonneg hCq (inv_nonneg.2 (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _))
        exact mul_le_mul_of_nonneg_left (re_star_vv_le es y k) this
    _ = Cq * (∫ k in kbox, (hsq k)⁻¹) * (∑ i, |y i|) ^ 2 := by
        rw [integral_mul_const, integral_const_mul]

theorem covKernel_symm {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : GoodSym Cq Y)
    (e e' : Link ℤ) : covKernel Y e e' = covKernel Y e' e := by
  unfold covKernel
  congr 1
  have h : ∫ k in kbox, ewave k e'.1 * star (ewave k e.1) * Y k e'.2 e.2 =
      starRingEnd ℂ (∫ k in kbox, ewave k e.1 * star (ewave k e'.1) * Y k e.2 e'.2) := by
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [YMFlow.Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem (by unfold kbox; exact measurableSet_Icc)]
      with k hk0 hk
    have hh := (Matrix.nonneg_iff_posSemidef.1 (hY.1 k hk hk0)).1
    have h2 : Y k e'.2 e.2 = star (Y k e.2 e'.2) := (hh.apply e'.2 e.2).symm
    simp only [map_mul, h2, Complex.star_def, Complex.conj_conj]
    ring
  rw [h, Complex.conj_re]

theorem covKernel_psd {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : GoodSym Cq Y) (l : ℕ)
    (es : Fin l → Link ℤ) :
    (Matrix.of fun i j : Fin l => covKernel Y (es i) (es j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.of_apply, star_trivial]
    exact covKernel_symm hY _ _
  · intro x
    have := qform_nonneg hY es x
    have e : star x ⬝ᵥ ((Matrix.of fun i j : Fin l => covKernel Y (es i) (es j)) *ᵥ x) =
        ∑ i, ∑ j, x i * x j * covKernel Y (es i) (es j) := by
      simp only [dotProduct, mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact this

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

/-- For a Hermitian idempotent `P`, `v* P v = (Pv)* (Pv)`. -/
theorem star_mulVec_herm_idem {P : Matrix Dir Dir ℂ} (hh : Pᴴ = P) (hi : P * P = P) (v : Dir → ℂ) :
    star v ⬝ᵥ (P *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
  calc star v ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ ((P * P) *ᵥ v) := by rw [hi]
    _ = star v ⬝ᵥ (P *ᵥ (P *ᵥ v)) := by rw [← mulVec_mulVec]
    _ = (star v ᵥ* P) ⬝ᵥ (P *ᵥ v) := by rw [dotProduct_mulVec]
    _ = _ := by rw [star_mulVec, hh]

/-- `|Pv|² ≤ |v|²` for a Hermitian idempotent `P`, in real parts. -/
theorem re_star_mulVec_le {P : Matrix Dir Dir ℂ} (hh : Pᴴ = P) (hi : P * P = P) (v : Dir → ℂ) :
    (star (P *ᵥ v) ⬝ᵥ (P *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hh]
  have hQi : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hi]; simp
  have h1 := star_mulVec_herm_idem hQh hQi v
  have h2 : 0 ≤ star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) := dotProduct_star_self_nonneg _
  rw [← h1, sub_mulVec, one_mulVec, dotProduct_sub, star_mulVec_herm_idem hh hi v] at h2
  have := (Complex.nonneg_iff.1 h2).1
  rw [Complex.sub_re] at this
  linarith

/-- The sandwich `Π G Π` of a matrix `G ≤ c` has quadratic form at most `c |v|²`. -/
theorem re_sandwich_le {P G : Matrix Dir Dir ℂ} (hh : Pᴴ = P) (hi : P * P = P) {c : ℝ} (hc : 0 ≤ c)
    (hG : G ≤ (c : ℂ) • (1 : Matrix Dir Dir ℂ)) (v : Dir → ℂ) :
    (star v ⬝ᵥ ((P * G * P) *ᵥ v)).re ≤ c * (star v ⬝ᵥ v).re := by
  have h1 : star v ⬝ᵥ ((P * G * P) *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (G *ᵥ (P *ᵥ v)) := by
    rw [star_mulVec, hh, ← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_mulVec]
  have h2 : 0 ≤ star (P *ᵥ v) ⬝ᵥ (((c : ℂ) • (1 : Matrix Dir Dir ℂ) - G) *ᵥ (P *ᵥ v)) :=
    (Matrix.le_iff.1 hG).dotProduct_mulVec_nonneg _
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul] at h2
  have h3 := (Complex.nonneg_iff.1 h2).1
  rw [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h3
  rw [h1]
  have h4 := re_star_mulVec_le hh hi v
  nlinarith [mul_le_mul_of_nonneg_left h4 hc]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem lie_nontrivial (hN : 2 ≤ N) : ∃ X : Lie N, X ≠ 0 := by
  classical
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.single i0 i1 1 - Matrix.single i1 i0 1
  have hM : M ∈ lieSub N := by
    refine ⟨?_, ?_⟩
    · show star M = -M
      simp [M, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
    · show M.trace = 0
      rw [Matrix.trace_sub, Matrix.trace_single_eq_of_ne i0 i1 (1 : ℂ) h01,
      Matrix.trace_single_eq_of_ne i1 i0 (1 : ℂ) h01.symm, sub_zero]
  refine ⟨(⟨M, hM⟩ : ↥(lieSub N)), fun h => ?_⟩
  have h2 : (M i0 i1) = 0 := by
    have := congrArg (fun X : Lie N => X.mat i0 i1) h
    exact this
  have h3 : (M i0 i1) = 1 := by simp [M, h01]
  rw [h3] at h2
  exact one_ne_zero h2

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

variable {E A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A]
  [NormedAlgebra ℝ A]

/-- A list product of smooth functions is smooth. -/
theorem contDiff_listProd {n : WithTop ℕ∞} (φ : ι → E → A) (hφ : ∀ i, ContDiff ℝ n (φ i))
    (l : List ι) : ContDiff ℝ n (fun x => (l.map fun i => φ i x).prod) := by
  induction l with
  | nil => simpa using contDiff_const
  | cons a l ih => simpa using (hφ a).mul ih

end YMFlow.Lib.SUChart
