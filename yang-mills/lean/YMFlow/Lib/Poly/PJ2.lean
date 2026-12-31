module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Topology.MetricSpace.Thickening
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Poly.PJ1
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Defs.Group
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Main
public import YMFlow.Paper.Defs.S12

/-!
# YMFlow.Lib.Poly.PJ2

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.LocalCoeff.JetBd`: `PolyB`, `base_pos`, `nn`, `pow_le_pow_base`, `of_bound`, `const`, `add`, `neg`, `mul`, `sum`, `cumsum`, `shift`, …
- `YMFlow.M2.Proofs.LocalCoeff.ZPKer`: `coef_le_toForm`, `single_sum_finite`, `tk_eq_of_eval`
- `YMFlow.M2.Proofs.LocalCoeff.ZPNorm`: `toForm_add`, `toForm_smul`, `wnorm_mono`, `wnorm_add_le`, `wnorm_smul_le`, `wnorm_neg_le`, `wnorm_sub_le`, `wnorm_zero`, `wnorm_sum_le`, `summable_coef`, `fin0_eq`, `norm_toForm_zero`, …
- `YMFlow.M2.Proofs.LocalCoeff.Bridge`: `toForm_coordZ`, `toZ_symm`, `toZ_toPoly`, `toPoly_toZ`, `wnorm_toZ`, `wnorm_nonConst_toZ`, `constTerm_toZ`, `bounded_of_fin`, `growsPoly_of_fin`, `eval_toZ`, `eq_of_eval_fin`, `Jexp_smul`, …
- `YMFlow.M2.Proofs.LocalCoeff.StepA`: `dsc`, `dsc_apply`, `dsc_add`, `dsc_sub`, `dsc_zero`, `dsc_degLE`, `dsc_symm`, `dsc_parity`, `wnorm_dsc_le`, `exists_uniform`, `stepCoeff_eq`, `Tm`, …
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset Filter Topology

/-- Polynomial growth in `i`, uniformly in `m`. -/
def PolyB (u : ℕ → ℕ → ℝ) : Prop := ∃ C : ℝ, ∃ M : ℕ, ∀ m i, |u m i| ≤ C * (1 + (i : ℝ)) ^ M

theorem base_pos (i : ℕ) : (0 : ℝ) < 1 + (i : ℝ) := lt_of_lt_of_le one_pos (YMFlow.Lib.Misc.one_le_one_add i)

theorem PolyB.nn {u : ℕ → ℕ → ℝ} (h : PolyB u) :
    ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ m i, |u m i| ≤ C * (1 + (i : ℝ)) ^ M := by
  obtain ⟨C, M, hC⟩ := h
  refine ⟨|C|, M, abs_nonneg C, fun m i => (hC m i).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (base_pos i).le M)

theorem pow_le_pow_base (i : ℕ) {M M' : ℕ} (h : M ≤ M') :
    (1 + (i : ℝ)) ^ M ≤ (1 + (i : ℝ)) ^ M' :=
  pow_le_pow_right₀ (YMFlow.Lib.Misc.one_le_one_add i) h

theorem PolyB.of_bound {u : ℕ → ℕ → ℝ} (A : ℝ) (h : ∀ m i, |u m i| ≤ A) : PolyB u :=
  ⟨A, 0, fun m i => by simpa using h m i⟩

theorem PolyB.const (c : ℝ) : PolyB (fun _ _ => c) := PolyB.of_bound |c| fun _ _ => le_rfl

theorem PolyB.add {u v : ℕ → ℕ → ℝ} (hu : PolyB u) (hv : PolyB v) :
    PolyB (fun m i => u m i + v m i) := by
  obtain ⟨C, M, hC, h1⟩ := hu.nn
  obtain ⟨C', M', hC', h2⟩ := hv.nn
  refine ⟨C + C', M + M', fun m i => (abs_add_le _ _).trans ?_⟩
  have e1 := mul_le_mul_of_nonneg_left (pow_le_pow_base i (Nat.le_add_right M M')) hC
  have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_base i (Nat.le_add_left M' M)) hC'
  nlinarith [h1 m i, h2 m i]

theorem PolyB.neg {u : ℕ → ℕ → ℝ} (hu : PolyB u) : PolyB (fun m i => -u m i) := by
  obtain ⟨C, M, h⟩ := hu
  exact ⟨C, M, fun m i => by rw [abs_neg]; exact h m i⟩

theorem PolyB.mul {u v : ℕ → ℕ → ℝ} (hu : PolyB u) (hv : PolyB v) :
    PolyB (fun m i => u m i * v m i) := by
  obtain ⟨C, M, hC, h1⟩ := hu.nn
  obtain ⟨C', M', hC', h2⟩ := hv.nn
  refine ⟨C * C', M + M', fun m i => ?_⟩
  rw [abs_mul, pow_add]
  calc |u m i| * |v m i| ≤ (C * (1 + (i : ℝ)) ^ M) * (C' * (1 + (i : ℝ)) ^ M') :=
        mul_le_mul (h1 m i) (h2 m i) (abs_nonneg _) (mul_nonneg hC (pow_nonneg (base_pos i).le _))
    _ = C * C' * ((1 + (i : ℝ)) ^ M * (1 + (i : ℝ)) ^ M') := by ring

theorem PolyB.sum {ι : Type} (s : Finset ι) {u : ι → ℕ → ℕ → ℝ} (h : ∀ x ∈ s, PolyB (u x)) :
    PolyB (fun m i => ∑ x ∈ s, u x m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyB.const 0
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (mem_insert_self x s)).add (ih fun y hy => h y (mem_insert_of_mem hy))

theorem PolyB.cumsum {v : ℕ → ℕ → ℝ} (hv : PolyB v) :
    PolyB (fun m i => ∑ i' ∈ range i, v m i') := by
  obtain ⟨C, M, hC, h⟩ := hv.nn
  refine ⟨C, M + 1, fun m i => (abs_sum_le_sum_abs _ _).trans ?_⟩
  calc ∑ i' ∈ range i, |v m i'| ≤ ∑ _i' ∈ range i, C * (1 + (i : ℝ)) ^ M := by
        refine Finset.sum_le_sum fun i' hi' => (h m i').trans ?_
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (base_pos i').le ?_ M) hC
        have : (i' : ℝ) ≤ i := by exact_mod_cast (mem_range.1 hi').le
        linarith
    _ = (i : ℝ) * (C * (1 + (i : ℝ)) ^ M) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (1 + (i : ℝ)) * (C * (1 + (i : ℝ)) ^ M) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC (pow_nonneg (base_pos i).le _))
    _ = C * (1 + (i : ℝ)) ^ (M + 1) := by ring

theorem PolyB.shift {u : ℕ → ℕ → ℝ} (hu : PolyB u) : PolyB (fun m i => u m (i + 1)) := by
  obtain ⟨C, M, hC, h⟩ := hu.nn
  refine ⟨C * 2 ^ M, M, fun m i => (h m (i + 1)).trans ?_⟩
  have : (1 + ((i + 1 : ℕ) : ℝ)) ≤ 2 * (1 + (i : ℝ)) := by push_cast; linarith [YMFlow.Lib.Misc.one_le_one_add i]
  calc C * (1 + ((i + 1 : ℕ) : ℝ)) ^ M ≤ C * (2 * (1 + (i : ℝ))) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (base_pos _).le this M) hC
    _ = C * 2 ^ M * (1 + (i : ℝ)) ^ M := by rw [mul_pow]; ring

theorem PolyB.uniform {ι : Type} (s : Finset ι) {u : ι → ℕ → ℕ → ℝ} (h : ∀ x ∈ s, PolyB (u x)) :
    ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ x ∈ s, ∀ m i, |u x m i| ≤ C * (1 + (i : ℝ)) ^ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x s hx ih =>
    obtain ⟨C, M, hC, h1⟩ := ih fun y hy => h y (mem_insert_of_mem hy)
    obtain ⟨C', M', hC', h2⟩ := (h x (mem_insert_self x s)).nn
    refine ⟨C + C', M + M', add_nonneg hC hC', fun y hy m i => ?_⟩
    have e1 := mul_le_mul_of_nonneg_left (pow_le_pow_base i (Nat.le_add_right M M')) hC
    have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_base i (Nat.le_add_left M' M)) hC'
    have hp : 0 ≤ (1 + (i : ℝ)) ^ (M + M') := pow_nonneg (base_pos i).le _
    rcases mem_insert.1 hy with rfl | hy
    · nlinarith [h2 m i, mul_nonneg hC hp]
    · nlinarith [h1 y hy m i, mul_nonneg hC' hp]

/-! ## Families of functions with polynomially bounded coefficients -/

/-- The functions are `C^∞` at `0` and their Taylor coefficients of order `≤ J` are `PolyB`. -/
def PBt (J : ℕ) (φ : ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∀ m i, Sm (φ m i)) ∧ ∀ j ≤ J, PolyB (fun m i => taylorCoeff j (φ m i))

theorem PBt.mono {J J' : ℕ} {φ : ℕ → ℕ → ℝ → ℝ} (h : PBt J φ) (hJ : J' ≤ J) : PBt J' φ :=
  ⟨h.1, fun j hj => h.2 j (hj.trans hJ)⟩

theorem PBt.const (J : ℕ) {c : ℕ → ℕ → ℝ} (hc : PolyB c) : PBt J (fun m i _ => c m i) := by
  refine ⟨fun _ _ => contDiffAt_const, fun j _ => ?_⟩
  simp_rw [YMFlow.Lib.Misc.tc_const]
  rcases j with _ | j
  · simpa using hc
  · simpa using PolyB.const 0

theorem PBt.add {J : ℕ} {φ ψ : ℕ → ℕ → ℝ → ℝ} (hφ : PBt J φ) (hψ : PBt J ψ) :
    PBt J (fun m i s => φ m i s + ψ m i s) := by
  refine ⟨fun m i => (hφ.1 m i).add (hψ.1 m i), fun j hj => ?_⟩
  simp_rw [tc_add (hφ.1 _ _) (hψ.1 _ _)]
  exact (hφ.2 j hj).add (hψ.2 j hj)

theorem PBt.mul {J : ℕ} {φ ψ : ℕ → ℕ → ℝ → ℝ} (hφ : PBt J φ) (hψ : PBt J ψ) :
    PBt J (fun m i s => φ m i s * ψ m i s) := by
  refine ⟨fun m i => (hφ.1 m i).mul (hψ.1 m i), fun j hj => ?_⟩
  simp_rw [tc_mul (hφ.1 _ _) (hψ.1 _ _)]
  refine PolyB.sum _ fun l hl => ?_
  have hl' : l ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hl)
  exact (hφ.2 l (hl'.trans hj)).mul (hψ.2 (j - l) ((Nat.sub_le j l).trans hj))

theorem PBt.pow {J : ℕ} {φ : ℕ → ℕ → ℝ → ℝ} (hφ : PBt J φ) :
    ∀ p : ℕ, PBt J (fun m i s => φ m i s ^ p)
  | 0 => by simpa using PBt.const J (PolyB.const 1)
  | p + 1 => by simpa [pow_succ] using (hφ.pow p).mul hφ

theorem PBt.sum {J : ℕ} {ι : Type} (s : Finset ι) {φ : ι → ℕ → ℕ → ℝ → ℝ}
    (h : ∀ x ∈ s, PBt J (φ x)) : PBt J (fun m i t => ∑ x ∈ s, φ x m i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PBt.const J (PolyB.const 0)
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (mem_insert_self x s)).add (ih fun y hy => h y (mem_insert_of_mem hy))

theorem PBt.smul_s {J : ℕ} {φ : ℕ → ℕ → ℝ → ℝ} (hφ : PBt J φ) :
    PBt (J + 1) (fun m i s => s * φ m i s) := by
  refine ⟨fun m i => contDiffAt_id.mul (hφ.1 m i), fun j hj => ?_⟩
  have e : ∀ m i, taylorCoeff j (fun s => s * φ m i s) =
      if 1 ≤ j then taylorCoeff (j - 1) (φ m i) else 0 := by
    intro m i
    have := tc_pow_mul (hφ.1 m i) 1 j
    simpa using this
  simp_rw [e]
  by_cases h1 : 1 ≤ j
  · simpa [h1] using hφ.2 (j - 1) (by omega)
  · simpa [h1] using PolyB.const 0

theorem PBt.shift {J : ℕ} {φ : ℕ → ℕ → ℝ → ℝ} (hφ : PBt J φ) :
    PBt J (fun m i => φ m (i + 1)) :=
  ⟨fun m i => hφ.1 m (i + 1), fun j hj => (hφ.2 j hj).shift⟩

/-- `c_j(1/φ) = -Σ_{l<j} c_{l+1}(φ) c_{j-1-l}(1/φ)` for `j ≥ 1` when `φ(0) = 1`. -/
theorem tc_inv_succ {f : ℝ → ℝ} (hf : Sm f) (h0 : f 0 = 1) (j : ℕ) :
    taylorCoeff (j + 1) (fun s => (f s)⁻¹) =
      -∑ l ∈ range (j + 1), taylorCoeff (l + 1) f * taylorCoeff (j + 1 - (l + 1)) (fun s => (f s)⁻¹) := by
  have hi : Sm (fun s => (f s)⁻¹) := hf.inv (by rw [h0]; exact one_ne_zero)
  have hev : (fun s => f s * (f s)⁻¹) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
    have hc : ContinuousAt f 0 := hf.continuousAt
    have : ∀ᶠ s in 𝓝 (0 : ℝ), f s ≠ 0 := hc.eventually_ne (by rw [h0]; exact one_ne_zero)
    filter_upwards [this] with s hs
    exact mul_inv_cancel₀ hs
  have h := YMFlow.Lib.Misc.taylorCoeff_congr hev (j + 1)
  rw [tc_mul hf hi, YMFlow.Lib.Misc.tc_const, if_neg (Nat.succ_ne_zero j), Finset.sum_range_succ', YMFlow.Lib.Taylor.taylorCoeff_zero_eq f, h0,
    one_mul, Nat.sub_zero] at h
  linarith

theorem PBt.inv {J : ℕ} {φ : ℕ → ℕ → ℝ → ℝ} (hφ : PBt J φ) (h0 : ∀ m i, φ m i 0 = 1) :
    PBt J (fun m i s => (φ m i s)⁻¹) := by
  refine ⟨fun m i => (hφ.1 m i).inv (by rw [h0]; exact one_ne_zero), fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · simp_rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq, h0, inv_one]
      exact PolyB.const 1
    · simp_rw [tc_inv_succ (hφ.1 _ _) (h0 _ _) j]
      refine (PolyB.sum _ fun l hl => ?_).neg
      have hl' : l < j + 1 := mem_range.1 hl
      exact (hφ.2 (l + 1) (by omega)).mul (ih _ (by omega) (by omega))

/-- `2c_j(√φ) = c_j(φ) - Σ_{0<l<j} c_l(√φ)c_{j-l}(√φ)` for `j ≥ 1`, `φ(0) = 1`. -/
theorem tc_sqrt_succ {f : ℝ → ℝ} (hf : Sm f) (h0 : f 0 = 1) (j : ℕ) :
    taylorCoeff (j + 1) (fun s => Real.sqrt (f s)) =
      (taylorCoeff (j + 1) f - ∑ l ∈ range j, taylorCoeff (l + 1) (fun s => Real.sqrt (f s)) *
        taylorCoeff (j - l) (fun s => Real.sqrt (f s))) / 2 := by
  have hq : Sm (fun s => Real.sqrt (f s)) := sqrt_sm hf h0
  have hev : (fun s => Real.sqrt (f s) * Real.sqrt (f s)) =ᶠ[𝓝 0] f := by
    have hc : ContinuousAt f 0 := hf.continuousAt
    have : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < f s := hc.eventually (lt_mem_nhds (by rw [h0]; exact one_pos))
    filter_upwards [this] with s hs
    exact Real.mul_self_sqrt hs.le
  have h := YMFlow.Lib.Misc.taylorCoeff_congr hev (j + 1)
  have hq0 : taylorCoeff 0 (fun s => Real.sqrt (f s)) = 1 := by rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq, h0, Real.sqrt_one]
  rw [tc_mul hq hq, Finset.sum_range_succ, Finset.sum_range_succ', hq0, Nat.sub_self, hq0,
    Nat.sub_zero] at h
  have e : ∀ l ∈ range j, taylorCoeff (l + 1) (fun s => Real.sqrt (f s)) *
      taylorCoeff (j + 1 - (l + 1)) (fun s => Real.sqrt (f s)) =
      taylorCoeff (l + 1) (fun s => Real.sqrt (f s)) * taylorCoeff (j - l) (fun s => Real.sqrt (f s)) := by
    intro l _
    congr 2
    omega
  rw [Finset.sum_congr rfl e] at h
  linarith

theorem PBt.sqrt {J : ℕ} {φ : ℕ → ℕ → ℝ → ℝ} (hφ : PBt J φ) (h0 : ∀ m i, φ m i 0 = 1) :
    PBt J (fun m i s => Real.sqrt (φ m i s)) := by
  refine ⟨fun m i => sqrt_sm (hφ.1 m i) (h0 m i), fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · simp_rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq, h0, Real.sqrt_one]
      exact PolyB.const 1
    · simp_rw [tc_sqrt_succ (hφ.1 _ _) (h0 _ _) j, div_eq_mul_inv]
      refine PolyB.mul ?_ (PolyB.const _)
      refine (hφ.2 (j + 1) hj).add (PolyB.neg (PolyB.sum _ fun l hl => ?_))
      have hl' : l < j := mem_range.1 hl
      exact (ih _ (by omega) (by omega)).mul (ih _ (by omega) (by omega))

/-! ## The bounds for `Ĝ_i` and `τ` -/

section Bounds

variable {a : ℕ → ℕ → ℝ} {n : ℕ} {A : ℝ}

theorem PBt.denom (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) {J : ℕ} {φ : ℕ → ℕ → ℝ → ℝ}
    (hφ : PBt J φ) : PBt (J + 2) (fun m i s => denom a m n i (φ m i s) s) := by
  have h2 : PBt (J + 2) (fun m i s => s ^ 2 * φ m i s) := by
    have := hφ.smul_s.smul_s
    refine ⟨fun m i => (contDiffAt_id.pow 2).mul (hφ.1 m i), fun j hj => ?_⟩
    have e : ∀ m i, (fun s => s ^ 2 * φ m i s) = fun s => s * (s * φ m i s) := by
      intro m i; funext s; ring
    simp_rw [e]
    exact this.2 j hj
  unfold YMFlow.Lib.Poly.denom
  refine (PBt.const _ (PolyB.const 1)).add (PBt.sum _ fun h hh => ?_)
  exact (PBt.const _ (PolyB.of_bound A fun m i => hA (m + i) h hh)).mul (h2.pow h)

theorem gh_coeff_succ {m i : ℕ} (J : ℕ) :
    taylorCoeff (J + 1) (gh a m n (i + 1)) = taylorCoeff (J + 1) (gh a m n i) +
      ∑ l ∈ range (J + 1), taylorCoeff l (gh a m n i) *
        taylorCoeff (J + 1 - l) (fun s => (denom a m n i (gh a m n i s) s)⁻¹) := by
  have hD : Sm (fun s => denom a m n i (gh a m n i s) s) := denom_sm a m n i (gh_sm a m n i)
  have hDi : Sm (fun s => (denom a m n i (gh a m n i s) s)⁻¹) :=
    hD.inv (by simp [denom_zero])
  have e : gh a m n (i + 1) = fun s => gh a m n i s * (denom a m n i (gh a m n i s) s)⁻¹ := by
    funext s; rw [gh, div_eq_mul_inv]
  rw [e, tc_mul (gh_sm a m n i) hDi, Finset.sum_range_succ, Nat.sub_self, YMFlow.Lib.Taylor.taylorCoeff_zero_eq (fun s => _)]
  simp only [denom_zero, inv_one, mul_one]
  ring

theorem gh_PolyB (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) :
    ∀ j, PolyB (fun m i => taylorCoeff j (gh a m n i)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | J
    · simp_rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq, gh_zero]
      exact PolyB.const 1
    · have hP : PBt J (fun m i => gh a m n i) :=
        ⟨fun m i => gh_sm a m n i, fun l hl => ih l (by omega)⟩
      have hD := (hP.denom hA).inv (fun m i => denom_zero a m n i _)
      set w : ℕ → ℕ → ℝ := fun m i => ∑ l ∈ range (J + 1), taylorCoeff l (gh a m n i) *
        taylorCoeff (J + 1 - l) (fun s => (denom a m n i (gh a m n i s) s)⁻¹) with hw
      have hwB : PolyB w := PolyB.sum _ fun l hl => by
        have hl' : l < J + 1 := mem_range.1 hl
        exact (ih l (by omega)).mul (hD.2 (J + 1 - l) (by omega))
      have hsum : ∀ m i, taylorCoeff (J + 1) (gh a m n i) = ∑ i' ∈ range i, w m i' := by
        intro m i
        induction i with
        | zero => simp [gh, YMFlow.Lib.Misc.tc_const]
        | succ i ihi => rw [gh_coeff_succ J, ihi, Finset.sum_range_succ (fun i' => w m i') i]
      simp_rw [hsum]
      exact hwB.cumsum

theorem gh_PBt (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) (J : ℕ) :
    PBt J (fun m i => gh a m n i) :=
  ⟨fun m i => gh_sm a m n i, fun j _ => gh_PolyB hA j⟩

theorem sr_PBt (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) (J p d : ℕ) :
    PBt J (fun m i => sr a m n i p d) := by
  have hg := gh_PBt hA J
  have hsq := hg.sqrt (fun m i => gh_zero a m n i)
  have hrh : PBt J (fun m i => rh a m n i) := by
    have h1 := (hg.shift.mul (hg.inv fun m i => gh_zero a m n i)).sqrt
      (fun m i => by simp [gh_zero])
    refine ⟨fun m i => rh_sm a m n i, fun j hj => ?_⟩
    have e : ∀ m i, rh a m n i = fun s => Real.sqrt (gh a m n (i + 1) s * (gh a m n i s)⁻¹) := by
      intro m i; funext s; rw [rh, div_eq_mul_inv]
    simp_rw [e]
    exact h1.2 j hj
  have hid : PBt J (fun _ _ s => s ^ p) := by
    have h1 : ∀ q, PBt J (fun _ _ s => s ^ q) := by
      intro q
      induction q with
      | zero => simpa using PBt.const J (PolyB.const 1)
      | succ q ihq =>
        have := (ihq.smul_s).mono (Nat.le_succ J)
        refine ⟨fun _ _ => contDiffAt_id.pow _, fun j hj => ?_⟩
        have e : (fun s : ℝ => s ^ (q + 1)) = fun s => s * s ^ q := by funext s; ring
        simp_rw [e]
        exact this.2 j hj
    exact h1 p
  have hall := hid.mul ((hsq.pow p).mul (hrh.pow d))
  refine ⟨fun m i => sr_sm a m n i p d, fun j hj => ?_⟩
  simp_rw [sr_eq]
  exact hall.2 j hj

/-- **The bound for `τ`** (12:238, with polynomial growth in `i`). -/
theorem tau_PolyB (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) (j p d : ℕ) :
    PolyB (fun m i => tau a m n i j p d) :=
  (sr_PBt hA j p d).2 j le_rfl

/-- The bound for `τ`, uniform over `j ≤ J`, `p ≤ P`, `d ≤ D`. -/
theorem tau_bound (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) (J P D : ℕ) :
    ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ j ≤ J, ∀ p ≤ P, ∀ d ≤ D, ∀ m i,
      |tau a m n i j p d| ≤ C * (1 + (i : ℝ)) ^ M := by
  obtain ⟨C, M, hC, h⟩ := PolyB.uniform (range (J + 1) ×ˢ range (P + 1) ×ˢ range (D + 1))
    (u := fun x m i => tau a m n i x.1 x.2.1 x.2.2) fun x _ => tau_PolyB hA _ _ _
  refine ⟨C, M, hC, fun j hj p hp d hd m i => h (j, p, d) ?_ m i⟩
  simp only [mem_product, mem_range]
  omega

end Bounds

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset

variable {N : ℕ}

theorem coef_le_toForm {m : ℕ} (F : CKern (Link ℤ) N m) (es : Fin m → Link ℤ) (α : Fin m → LieIdx N) :
    |F (fun i => (es i, α i))| ≤ ‖CKern.toForm F es‖ := by
  have h := (CKern.toForm F es).le_opNorm (fun i => lieBasis N (α i))
  simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] at h
  rw [YMFlow.Lib.Misc.toForm_basis] at h
  rwa [Real.norm_eq_abs] at h

/-! ## `(P∘𝒲)_0 = P` -/

theorem single_sum_finite {l : ℕ} (t : Fin l → ℝ) (z : Fin l → YMFlow.Lib.Taylor.Slot N) :
    {e | (∑ i, t i • Pi.single (z i).1 (lieBasis N (z i).2) : Field ℤ (Lie N)) e ≠ 0}.Finite := by
  classical
  refine (univ.image fun i => (z i).1).finite_toSet.subset fun e he => ?_
  simp only [Set.mem_setOf_eq] at he
  rw [coe_image]
  by_contra h
  apply he
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
  intro heq
  exact h ⟨i, mem_coe.2 (mem_univ _), heq.symm⟩

/-- **The identity theorem**: the Taylor kernels of a function which equals `R(A)` on the finitely
supported fields are the kernels of `R`, for `R` symmetric of finite degree. -/
theorem tk_eq_of_eval {G : Field ℤ (Lie N) → ℝ} {R : ZPoly N} {d : ℕ} (hd : R.DegLE d) (hS : R.IsSymm)
    (hG : ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → G A = R.eval A) (l : ℕ) :
    taylorKernelZ G l = R l := by
  funext z
  have hfun : (fun t : Fin l → ℝ => G (∑ i, t i • Pi.single (z i).1 (lieBasis N (z i).2))) =
      fun t => ZPoly.eval R (∑ i, t i • Pi.single (z i).1 (lieBasis N (z i).2)) := by
    funext t
    exact hG _ (single_sum_finite t z)
  unfold taylorKernelZ
  rw [hfun]
  change taylorKernelZ (ZPoly.eval R) l z = R l z
  rw [YMFlow.Lib.Taylor.tk_kernel (YMFlow.Lib.Taylor.eval_polyRep hd)]
  split_ifs with hl
  · rw [Finset.sum_congr rfl fun σ _ => hS l z σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast l.factorial_ne_zero), one_mul]
  · rw [hd l (by omega)]
    rfl

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset M2
open scoped ENNReal NNReal

variable {N : ℕ}

theorem toForm_add {l : ℕ} (F G : CKern (Link ℤ) N l) :
    CKern.toForm (F + G) = CKern.toForm F + CKern.toForm G := by
  funext es
  simp only [CKern.toForm, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem toForm_smul {l : ℕ} (r : ℝ) (F : CKern (Link ℤ) N l) :
    CKern.toForm (r • F) = r • CKern.toForm F := by
  funext es
  simp only [CKern.toForm, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem wnorm_mono {ν ν' : ℝ} (h : ν ≤ ν') (P : ZPoly N) : ZPoly.wnorm ν P ≤ ZPoly.wnorm ν' P := by
  refine ENNReal.tsum_le_tsum fun d => ENNReal.tsum_le_tsum fun es => ?_
  refine mul_le_mul_left ?_ _
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

theorem wnorm_add_le (ν : ℝ) (P Q : ZPoly N) :
    ZPoly.wnorm ν (P + Q) ≤ ZPoly.wnorm ν P + ZPoly.wnorm ν Q := by
  unfold ZPoly.wnorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rw [Pi.add_apply, toForm_add, Pi.add_apply, ← ENNReal.coe_add]
  exact ENNReal.coe_le_coe.2 (nnnorm_add_le ((P d).toForm es) ((Q d).toForm es))

theorem wnorm_smul_le (ν r : ℝ) (P : ZPoly N) :
    ZPoly.wnorm ν (r • P) ≤ (‖r‖₊ : ℝ≥0∞) * ZPoly.wnorm ν P := by
  unfold ZPoly.wnorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [Pi.smul_apply, toForm_smul, Pi.smul_apply, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.2 (nnnorm_smul_le r ((P d).toForm es))

theorem wnorm_neg_le (ν : ℝ) (P : ZPoly N) : ZPoly.wnorm ν (-P) ≤ ZPoly.wnorm ν P := by
  rw [← neg_one_smul ℝ P]
  refine (wnorm_smul_le ν (-1) P).trans (le_of_eq ?_)
  simp

theorem wnorm_sub_le (ν : ℝ) (P Q : ZPoly N) :
    ZPoly.wnorm ν (P - Q) ≤ ZPoly.wnorm ν P + ZPoly.wnorm ν Q := by
  rw [sub_eq_add_neg]
  exact (wnorm_add_le ν P (-Q)).trans (add_le_add le_rfl (wnorm_neg_le ν Q))

theorem wnorm_zero (ν : ℝ) : ZPoly.wnorm ν (0 : ZPoly N) = 0 := by
  unfold ZPoly.wnorm
  refine ENNReal.tsum_eq_zero.2 fun d => ENNReal.tsum_eq_zero.2 fun es => ?_
  rw [Pi.zero_apply, YMFlow.Lib.Taylor.toForm_zero, Pi.zero_apply, nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin _ => Lie N) ℝ), ENNReal.coe_zero,
    mul_zero]

theorem wnorm_sum_le {ι : Type} (ν : ℝ) (s : Finset ι) (f : ι → ZPoly N) :
    ZPoly.wnorm ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ZPoly.wnorm ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wnorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wnorm_add_le ν _ _).trans (add_le_add le_rfl ih)

theorem summable_coef {ν : ℝ} (hν : 0 ≤ ν) {P : ZPoly N} (hP : ZPoly.wnorm ν P ≠ ⊤) (d : ℕ) :
    Summable fun x : Fin d → YMFlow.Lib.Taylor.Slot N => |P d x| := by
  have h1 : ∑' x : Fin d → YMFlow.Lib.Taylor.Slot N, (‖P d x‖₊ : ℝ≥0∞) ≤
      (Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) * ZPoly.wnorm ν P := by
    rw [← (YMFlow.Lib.Taylor.slotEquiv d).tsum_eq, ENNReal.tsum_prod']
    calc ∑' es : Fin d → Link ℤ, ∑' α : Fin d → LieIdx N, (‖P d (YMFlow.Lib.Taylor.slotEquiv d (es, α))‖₊ : ℝ≥0∞)
        ≤ ∑' es : Fin d → Link ℤ, (Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) *
            (ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (P d) es‖₊ : ℝ≥0∞)) := by
          refine ENNReal.tsum_le_tsum fun es => ?_
          rw [tsum_fintype]
          calc ∑ α : Fin d → LieIdx N, (‖P d (YMFlow.Lib.Taylor.slotEquiv d (es, α))‖₊ : ℝ≥0∞)
              ≤ ∑ _α : Fin d → LieIdx N, (‖CKern.toForm (P d) es‖₊ : ℝ≥0∞) := by
                refine Finset.sum_le_sum fun α _ => ?_
                have h := coef_le_toForm (P d) es α
                rw [← Real.norm_eq_abs] at h
                exact_mod_cast h
            _ ≤ _ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                refine mul_le_mul_right ?_ _
                refine le_mul_of_one_le_left zero_le ?_
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _)))
      _ = (Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) * ∑' es : Fin d → Link ℤ,
            ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (P d) es‖₊ : ℝ≥0∞) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (ENNReal.le_tsum (f := fun d => ∑' es : Fin d → Link ℤ,
            ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (P d) es‖₊ : ℝ≥0∞)) d) _
  have hne : ∑' x : Fin d → YMFlow.Lib.Taylor.Slot N, (‖P d x‖₊ : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hP) h1
  have h2 := ENNReal.tsum_coe_ne_top_iff_summable.1 hne
  exact (NNReal.summable_coe.2 h2).congr fun x => by simp

/-! ## The constant term -/

theorem fin0_eq {X : Type} (g : Fin 0 → X) : g = Fin.elim0 := funext fun i => i.elim0

theorem norm_toForm_zero (F : CKern (Link ℤ) N 0) (es : Fin 0 → Link ℤ) :
    ‖CKern.toForm F es‖ = |F Fin.elim0| := by
  refine le_antisymm ?_ ?_
  · refine (YMFlow.Lib.Misc.norm_toForm_le F es).trans (le_of_eq ?_)
    rw [Fintype.sum_unique]
    rw [fin0_eq (fun i => (es i, (default : Fin 0 → LieIdx N) i))]
  · have h := coef_le_toForm F es Fin.elim0
    rwa [fin0_eq (fun i => (es i, (Fin.elim0 : Fin 0 → LieIdx N) i))] at h

theorem tupleRadius_zero (es : Fin 0 → Link ℤ) : tupleRadius es = 0 := by
  simp [tupleRadius]

theorem nonConst_zero (P : ZPoly N) : YMFlow.M2.nonConst P 0 = 0 := by simp [YMFlow.M2.nonConst]

theorem nonConst_succ (P : ZPoly N) (d : ℕ) : YMFlow.M2.nonConst P (d + 1) = P (d + 1) := by simp [YMFlow.M2.nonConst]

theorem wnorm_split (ν : ℝ) (P : ZPoly N) :
    ZPoly.wnorm ν P = ENNReal.ofReal |YMFlow.M2.constTerm P| + ZPoly.wnorm ν (YMFlow.M2.nonConst P) := by
  unfold ZPoly.wnorm
  rw [ENNReal.tsum_eq_add_tsum_ite 0]
  congr 1
  · rw [tsum_eq_single (Fin.elim0 : Fin 0 → Link ℤ) fun b hb => absurd (fin0_eq b) hb]
    rw [tupleRadius_zero, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      YMFlow.M2.constTerm, ← norm_toForm_zero (P 0) Fin.elim0]
    show _ = ((‖CKern.toForm (P 0) Fin.elim0‖).toNNReal : ℝ≥0∞)
    congr 1
    apply NNReal.eq
    rw [coe_nnnorm]
    exact (Real.coe_toNNReal _ (norm_nonneg _)).symm
  · refine tsum_congr fun d => ?_
    split_ifs with hd
    · subst hd
      symm
      refine ENNReal.tsum_eq_zero.2 fun es => ?_
      rw [nonConst_zero, YMFlow.Lib.Taylor.toForm_zero, Pi.zero_apply, nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin _ => Lie N) ℝ), ENNReal.coe_zero,
    mul_zero]
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
      rw [nonConst_succ]

theorem wnorm_nonConst_le (ν : ℝ) (P : ZPoly N) : ZPoly.wnorm ν (YMFlow.M2.nonConst P) ≤ ZPoly.wnorm ν P := by
  rw [wnorm_split ν P]
  exact le_add_self

theorem abs_const_le_wnorm (ν : ℝ) (P : ZPoly N) : ENNReal.ofReal |YMFlow.M2.constTerm P| ≤ ZPoly.wnorm ν P := by
  rw [wnorm_split ν P]
  exact le_self_add

theorem abs_const_le {ν C : ℝ} {P : ZPoly N} (hC : 0 ≤ C) (h : ZPoly.wnorm ν P ≤ ENNReal.ofReal C) :
    |constTerm P| ≤ C :=
  (ENNReal.ofReal_le_ofReal_iff hC).1 ((abs_const_le_wnorm ν P).trans h)

theorem nonConst_add (P Q : ZPoly N) : YMFlow.M2.nonConst (P + Q) = YMFlow.M2.nonConst P + YMFlow.M2.nonConst Q := by
  funext d
  by_cases hd : d = 0 <;> simp [YMFlow.M2.nonConst, hd]

theorem nonConst_smul (r : ℝ) (P : ZPoly N) : YMFlow.M2.nonConst (r • P) = r • YMFlow.M2.nonConst P := by
  funext d
  by_cases hd : d = 0 <;> simp [YMFlow.M2.nonConst, hd]

theorem constTerm_add (P Q : ZPoly N) : YMFlow.M2.constTerm (P + Q) = YMFlow.M2.constTerm P + YMFlow.M2.constTerm Q := rfl

theorem constTerm_sub (P Q : ZPoly N) : YMFlow.M2.constTerm (P - Q) = YMFlow.M2.constTerm P - YMFlow.M2.constTerm Q := rfl

theorem constTerm_smul (r : ℝ) (P : ZPoly N) : YMFlow.M2.constTerm (r • P) = r * YMFlow.M2.constTerm P := rfl

theorem wnorm_le_split {ν A B : ℝ} {P : ZPoly N} (hA : |YMFlow.M2.constTerm P| ≤ A) (hB0 : 0 ≤ B)
    (hB : ZPoly.wnorm ν (YMFlow.M2.nonConst P) ≤ ENNReal.ofReal B) : ZPoly.wnorm ν P ≤ ENNReal.ofReal (A + B) := by
  rw [wnorm_split, ENNReal.ofReal_add ((abs_nonneg _).trans hA) hB0]
  exact add_le_add (ENNReal.ofReal_le_ofReal hA) hB

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset M2 MeasureTheory
open scoped ENNReal

variable {N : ℕ}

theorem toForm_coordZ {l : ℕ} (F : Form N l) : CKern.toForm (Form.coordZ F) = F := by
  funext es
  refine ContinuousMultilinearMap.toMultilinearMap_injective
    (Module.Basis.ext_multilinear (fun _ => (lieBasis N).toBasis) fun α => ?_)
  simp only [ContinuousMultilinearMap.coe_coe, OrthonormalBasis.coe_toBasis]
  rw [YMFlow.Lib.Misc.toForm_basis]
  rfl

variable {d : ℕ}

theorem toZ_symm (Q : Poly N d) : Q.toZ.IsSymm := by
  intro l s σ
  exact Q.symm l σ (fun i => (s i).1) (fun i => lieBasis N (s i).2)

theorem toZ_toPoly (R : ZPoly N) (hd : R.DegLE d) (hS : R.IsSymm) : (YMFlow.Lib.Taylor.toPoly R hd hS).toZ = R := by
  funext l
  exact YMFlow.Lib.Misc.coordZ_toForm (R l)

theorem toPoly_toZ (Q : Poly N d) : YMFlow.Lib.Taylor.toPoly Q.toZ (YMFlow.Lib.OneStep.toZ_degLE Q) (toZ_symm Q) = Q := by
  obtain ⟨c, h1, h2⟩ := Q
  simp only [YMFlow.Lib.Taylor.toPoly, Poly.mk.injEq]
  funext l
  exact toForm_coordZ _

theorem wnorm_toZ (Q : Poly N d) (ν : ℝ) : ZPoly.wnorm ν Q.toZ = Q.wnorm ν := by
  unfold ZPoly.wnorm Poly.wnorm
  simp only [Poly.toZ, toForm_coordZ]
  refine tsum_eq_sum fun l hl => ?_
  rw [mem_range, not_lt] at hl
  rw [Q.coef_eq_zero l (by omega)]
  simp [nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)]

theorem wnorm_nonConst_toZ (Q : Poly N d) (ν : ℝ) : ZPoly.wnorm ν (YMFlow.M2.nonConst Q.toZ) = Q.wnormNC ν := by
  unfold ZPoly.wnorm Poly.wnormNC
  rw [tsum_eq_sum (s := Ico 1 (d + 1)) fun l hl => ?_]
  · refine sum_congr rfl fun l hl => ?_
    have hl0 : l ≠ 0 := by rw [mem_Ico] at hl; omega
    simp only [YMFlow.M2.nonConst, if_neg hl0, Poly.toZ, toForm_coordZ]
  · rw [mem_Ico, not_and_or, not_le, not_lt] at hl
    rcases hl with hl | hl
    · have : l = 0 := by omega
      subst this
      simp [YMFlow.M2.nonConst, YMFlow.Lib.Taylor.toForm_zero, nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Lie N) ℝ)]
    · have hl0 : l ≠ 0 := by omega
      simp only [YMFlow.M2.nonConst, if_neg hl0, Poly.toZ, toForm_coordZ, Q.coef_eq_zero l (by omega)]
      simp [nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)]

theorem constTerm_toZ (Q : Poly N d) : YMFlow.M2.constTerm Q.toZ = Q.const := by
  unfold YMFlow.M2.constTerm Poly.toZ Form.coordZ Poly.const
  congr 1
  · exact congrArg _ (Subsingleton.elim _ _)
  · exact Subsingleton.elim _ _

theorem bounded_of_fin {A : Field ℤ (Lie N)} (hA : {e | A e ≠ 0}.Finite) :
    ∃ M : ℝ, ∀ e, ‖A e‖ ≤ M := by
  refine ⟨∑ e ∈ hA.toFinset, ‖A e‖, fun e => ?_⟩
  by_cases he : A e = 0
  · rw [he, norm_zero]; exact sum_nonneg fun _ _ => norm_nonneg _
  · exact single_le_sum (f := fun e => ‖A e‖) (fun _ _ => norm_nonneg _)
      (hA.mem_toFinset.2 he)

theorem growsPoly_of_fin {A : Field ℤ (Lie N)} (hA : {e | A e ≠ 0}.Finite) : GrowsPoly A := by
  obtain ⟨M, hM⟩ := bounded_of_fin hA
  exact ⟨M, 0, fun e => by simpa using hM e⟩

theorem eval_toZ (Q : Poly N d) {ν : ℝ} (hν : 0 ≤ ν) (hQ : Q.wnorm ν ≠ ⊤) {A : Field ℤ (Lie N)}
    (hA : {e | A e ≠ 0}.Finite) : Q.toZ.eval A = Q.eval A := by
  obtain ⟨M, hM⟩ := bounded_of_fin hA
  have h := YMFlow.Lib.Taylor.eval_toPoly Q.toZ (YMFlow.Lib.OneStep.toZ_degLE Q) (toZ_symm Q)
    (summable_coef hν (by rwa [wnorm_toZ])) A M hM
  rw [toPoly_toZ] at h
  exact h.symm

theorem eq_of_eval_fin {R R' : ZPoly N} {D : ℕ} (hR : R.DegLE D) (hS : R.IsSymm) (hR' : R'.DegLE D)
    (hS' : R'.IsSymm) (h : ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → R.eval A = R'.eval A) :
    R = R' := by
  funext l
  rw [← tk_eq_of_eval hR hS (G := R.eval) (fun _ _ => rfl) l,
    tk_eq_of_eval hR' hS' (G := R.eval) h l]

theorem Jexp_smul (p : BlockParams) (m i : ℕ) {P P' : Poly N d} (c : ℝ)
    (h : ∀ l, P.coef l = c • P'.coef l) (B : Field ℤ (Lie N)) :
    Jexp p m i P B = c * Jexp p m i P' B := by
  unfold Jexp gaussPolyExp
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun es => ?_
  unfold gaussTerm
  rw [h l, ← integral_const_mul]
  rfl

theorem gaussTerm_fin0 (Γ : Kern) (μ : Field ℤ (Lie N)) (es : Fin 0 → Link ℤ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Lie N) ℝ) :
    gaussTerm Γ μ es F = F (fun i => i.elim0) := by
  unfold gaussTerm
  have e : ∀ x : EuclideanSpace ℝ (Fin 0 × LieIdx N),
      F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a) = F (fun i => i.elim0) :=
    fun x => congrArg F (funext fun i => i.elim0)
  simp only [e, integral_const, probReal_univ, one_smul]

theorem eval_deg0 (P : Poly N 0) (A : Field ℤ (Lie N)) : P.eval A = P.const := by
  unfold Poly.eval Poly.const
  rw [sum_range_one, tsum_eq_single (fun i => i.elim0) fun b hb => absurd (funext fun i => i.elim0) hb]
  exact congrArg _ (funext fun i => i.elim0)

theorem Jexp_deg0 (p : BlockParams) (m i : ℕ) (P : Poly N 0) (B : Field ℤ (Lie N)) :
    Jexp p m i P B = P.const := by
  unfold Jexp gaussPolyExp
  rw [sum_range_one, tsum_eq_single (fun i => i.elim0) fun b hb => absurd (funext fun i => i.elim0) hb,
    gaussTerm_fin0]
  unfold Poly.const
  exact congrArg _ (funext fun i => i.elim0)

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset M2
open scoped ENNReal

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Degreewise scaling -/

/-- Multiplication of the kernel of degree `d` by `f d`. -/
def dsc (f : ℕ → ℝ) (R : ZPoly N) : ZPoly N := fun d x => f d * R d x

theorem dsc_apply (f : ℕ → ℝ) (R : ZPoly N) (d : ℕ) : dsc f R d = f d • R d := rfl

theorem dsc_add (f : ℕ → ℝ) (R R' : ZPoly N) : dsc f (R + R') = dsc f R + dsc f R' := by
  funext d x; simp [dsc, mul_add]

theorem dsc_sub (f : ℕ → ℝ) (R R' : ZPoly N) : dsc f (R - R') = dsc f R - dsc f R' := by
  funext d x; simp [dsc, mul_sub]

theorem dsc_zero (f : ℕ → ℝ) : dsc f (0 : ZPoly N) = 0 := by
  funext d x; simp [dsc]

theorem dsc_degLE {f : ℕ → ℝ} {R : ZPoly N} {D : ℕ} (h : R.DegLE D) : (dsc f R).DegLE D := by
  intro d hd; rw [dsc_apply, h d hd, smul_zero]

theorem dsc_symm {f : ℕ → ℝ} {R : ZPoly N} (h : R.IsSymm) : (dsc f R).IsSymm := by
  intro d s σ; simp only [dsc, h d s σ]

theorem dsc_parity {f : ℕ → ℝ} {R : ZPoly N} {j : ℕ} (h : YMFlow.M2.ZPolyParity R j) : YMFlow.M2.ZPolyParity (dsc f R) j := by
  intro l hl; rw [dsc_apply, h l hl, smul_zero]

theorem wnorm_dsc_le {f : ℕ → ℝ} {R : ZPoly N} {D : ℕ} (hR : R.DegLE D) {B : ℝ}
    (hf : ∀ d ≤ D, |f d| ≤ B) (ν : ℝ) : ZPoly.wnorm ν (dsc f R) ≤ ENNReal.ofReal B * ZPoly.wnorm ν R := by
  unfold ZPoly.wnorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  by_cases hd : d ≤ D
  · rw [dsc_apply, toForm_smul, mul_left_comm]
    refine mul_le_mul_right ?_ _
    calc (‖f d • CKern.toForm (R d) es‖₊ : ℝ≥0∞) ≤ (‖f d‖₊ : ℝ≥0∞) * ‖CKern.toForm (R d) es‖₊ := by
          rw [← ENNReal.coe_mul]
          exact ENNReal.coe_le_coe.2 (nnnorm_smul_le (f d) (CKern.toForm (R d) es))
      _ ≤ ENNReal.ofReal B * ‖CKern.toForm (R d) es‖₊ := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (hf d hd)
  · rw [dsc_apply, hR d (by omega), smul_zero, YMFlow.Lib.Taylor.toForm_zero, Pi.zero_apply,
      nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin d => Lie N) ℝ), ENNReal.coe_zero,
      mul_zero]
    exact zero_le

/-! ## A finite family of rates and constants -/

theorem exists_uniform {ι : Type} (s : Finset ι) (Q : ι → ℝ → ℝ → Prop)
    (hmono : ∀ x ν₁ ν₂ C₁ C₂, 0 < ν₁ → ν₁ ≤ ν₂ → C₂ ≤ C₁ → Q x ν₂ C₂ → Q x ν₁ C₁)
    (h : ∀ x ∈ s, ∃ ν C, 0 < ν ∧ 0 ≤ C ∧ Q x ν C) : ∃ ν C, 0 < ν ∧ 0 ≤ C ∧ ∀ x ∈ s, Q x ν C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, one_pos, le_rfl, fun x hx => by simp at hx⟩
  | insert a s ha ih =>
    obtain ⟨ν, C, hν, hC, hQ⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨ν', C', hν', hC', hQ'⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min ν ν', max C C', lt_min hν hν', le_max_of_le_left hC, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hmono _ _ _ _ _ (lt_min hν hν') (min_le_right _ _) (le_max_right _ _) hQ'
    · exact hmono _ _ _ _ _ (lt_min hν hν') (min_le_left _ _) (le_max_left _ _) (hQ x hx)

/-! ## The step -/

variable (K : Construction N ε) (H : HaarChart N) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj)
  (a : ℕ → ℕ → ℝ)

theorem stepCoeff_eq (m i J : ℕ) (P : ZPoly N) :
    stepCoeff K H n W a m i J P = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
      dsc (fun d => tau a m n i J (k + j) d) (avgLevel K H n W (m + i) (compWPoly P k) j) := by
  funext d x
  simp only [Finset.sum_apply, dsc]
  unfold stepCoeff stepMap
  have e : (fun s => ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
      sTilde a m n i s ^ (k + j) * rhoTilde a m n i s ^ d *
        avgLevel K H n W (m + i) (compWPoly P k) j d x) =
      fun s => ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
        sr a m n i (k + j) d s * avgLevel K H n W (m + i) (compWPoly P k) j d x := by
    funext s; rfl
  rw [e, tc_sum _ (fun k _ => ContDiffAt.sum fun j _ => (sr_sm a m n i _ d).mul contDiffAt_const)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tc_sum _ (fun j _ => (sr_sm a m n i _ d).mul contDiffAt_const)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tc_mul_const]; rfl

/-- `T_{m'} G = ⟨(G∘𝒲)_0⟩^{(m')}_0`. -/
def Tm (m' : ℕ) (G : ZPoly N) : ZPoly N := avgLevel K H n W m' (compWPoly G 0) 0

theorem stepCoeff_zero (m i : ℕ) (P : ZPoly N) :
    stepCoeff K H n W a m i 0 P = Tm K H n W (m + i) P := by
  rw [stepCoeff_eq, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · funext d x; simp [dsc, tau_zero, Tm]
    · intro j _ hj; funext d x; simp [dsc, tau_zero, hj]
    · intro h; simp at h
  · intro k _ hk
    refine Finset.sum_eq_zero fun j _ => ?_
    funext d x; simp [dsc, tau_zero, hk]
  · intro h; simp at h

theorem Ploc_succ (m : ℕ) (F : Field ℤ (SU N) → ℝ) (i j : ℕ) :
    Ploc K H n W a m F (i + 1) j = Tm K H n W (m + i) (Ploc K H n W a m F i j) +
      ∑ j' ∈ range j, stepCoeff K H n W a m i (j - j') (Ploc K H n W a m F i j') := by
  have e : Ploc K H n W a m F (i + 1) j =
      ∑ j' ∈ range (j + 1), stepCoeff K H n W a m i (j - j') (Ploc K H n W a m F i j') := by
    funext d x; simp only [Finset.sum_apply]; rfl
  rw [e, Finset.sum_range_succ, Nat.sub_self, stepCoeff_zero, add_comm]

end YMFlow.Lib.Poly
end
end
