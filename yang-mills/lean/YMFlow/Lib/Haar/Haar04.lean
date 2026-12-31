module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06

/-!
# YMFlow.Lib.Haar.Haar04

Library subject `Haar`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CovOps.QLog`
- `YMFlow.M2.Proofs.HSForm.Chart`
- `YMFlow.M2.Proofs.HSForm.Calc`
- `YMFlow.M2.Proofs.HSForm.Poly`
- `YMFlow.M2.Proofs.HSForm.Lap`
- `YMFlow.M2.Proofs.HSForm.Poinc`
- `YMFlow.M2.Proofs.HSForm.Haar`
- `YMFlow.M2.Proofs.HSForm.Bochner`
- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.HSForm.Frame`
- `YMFlow.M2.Proofs.HSForm.Connect`
- `YMFlow.M2.Proofs.HSForm.PartF`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem absSU_hol_gauge (g : Gauge ℤ N) (U : Field ℤ (SU N)) (p : Plaq ℤ) :
    absSU (hol (gaugeAct g U) p) = absSU (hol U p) := by
  rw [YMFlow.Lib.Misc.hol_gaugeAct_CovOps, absSU_conj]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ι : Type}

theorem hasDerivAt_cf_curve (v : ι → Lie N) (U : ι → SU N) :
    HasDerivAt (fun t : ℝ => YMFlow.Lib.SUChart.cf (HS.expMul (t • v) U)) (dir v U) 0 := by
  refine hasDerivAt_pi.2 fun e => ?_
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (v e).mat (0 : ℝ)).mul_const (U e : YMFlow.Lib.SUChart.Mat N)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hasDerivAt_cfA_curve (v : ι → Lie N) (U : ι → SU N) :
    HasDerivAt (fun t : ℝ => cfA (HS.expMul (t • v) U)) (dirA v U) 0 :=
  (toAmb ι N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_cf_curve v U)

omit [DecidableEq ι] in
theorem continuous_cfA : Continuous (cfA : (ι → SU N) → Amb ι N) :=
  (toAmb ι N).continuous.comp YMFlow.Lib.SUChart.continuous_cf

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology Pointwise
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinate function. -/
def coordC (k : Cd ι N) : C(ι → SU N, ℝ) :=
  ⟨fun U => coordL k (cfA U), (coordL k).continuous.comp continuous_cfA⟩

/-- The monomial of a list of coordinates. -/
def mono (l : List (Cd ι N)) : C(ι → SU N, ℝ) := (l.map coordC).prod

/-- The span of the monomials of exactly `n` coordinates. -/
def SL (ι : Type) [Fintype ι] (N : ℕ) (n : ℕ) : Submodule ℝ C(ι → SU N, ℝ) :=
  Submodule.span ℝ (mono '' {l | l.length = n})

/-- `V_m`, the span of the monomials of at most `m` coordinates. -/
def Vm (ι : Type) [Fintype ι] (N : ℕ) (m : ℕ) : Submodule ℝ C(ι → SU N, ℝ) :=
  Submodule.span ℝ (mono '' {l | l.length ≤ m})

instance  instFiniteDimensionalRealSubtypeContinuousMapForallSUMemSubmoduleVm (m : ℕ) : FiniteDimensional ℝ (Vm ι N m) :=
  FiniteDimensional.span_of_finite ℝ ((List.finite_length_le _ _).image _)

omit [DecidableEq ι] in
theorem Vm_mono : Monotone (Vm ι N) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ (hl : _ ≤ _) => hl.trans h)

omit [DecidableEq ι] in
theorem SL_le {n m : ℕ} (h : n ≤ m) : SL ι N n ≤ Vm ι N m :=
  Submodule.span_mono (Set.image_mono fun _ (hl : _ = _) => hl.le.trans h)

omit [DecidableEq ι] in
theorem mono_append (l₁ l₂ : List (Cd ι N)) : mono (l₁ ++ l₂) = mono l₁ * mono l₂ := by
  simp [mono, List.map_append, List.prod_append]

omit [DecidableEq ι] in
theorem mono_cons (k : Cd ι N) (l : List (Cd ι N)) : mono (k :: l) = coordC k * mono l := by
  simp [mono]

omit [DecidableEq ι] in
theorem mono_single (k : Cd ι N) : mono [k] = coordC k := by simp [mono]

omit [DecidableEq ι] in
theorem SL_mul {n₁ n₂ : ℕ} {f g : C(ι → SU N, ℝ)} (hf : f ∈ SL ι N n₁) (hg : g ∈ SL ι N n₂) :
    f * g ∈ SL ι N (n₁ + n₂) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [SL, SL, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l₁, hl₁, rfl⟩, _, ⟨l₂, hl₂, rfl⟩, rfl⟩
  exact ⟨l₁ ++ l₂, by simp only [Set.mem_setOf_eq] at hl₁ hl₂ ⊢; simp [hl₁, hl₂],
    mono_append _ _⟩

omit [DecidableEq ι] in
theorem Vm_mul {m₁ m₂ : ℕ} {f g : C(ι → SU N, ℝ)} (hf : f ∈ Vm ι N m₁) (hg : g ∈ Vm ι N m₂) :
    f * g ∈ Vm ι N (m₁ + m₂) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Vm, Vm, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l₁, hl₁, rfl⟩, _, ⟨l₂, hl₂, rfl⟩, rfl⟩
  exact ⟨l₁ ++ l₂, by simp only [Set.mem_setOf_eq] at hl₁ hl₂ ⊢; simp; omega, mono_append _ _⟩

omit [DecidableEq ι] in
theorem coordC_mem (k : Cd ι N) : coordC k ∈ SL ι N 1 :=
  Submodule.subset_span ⟨[k], rfl, mono_single k⟩

/-- The derivative `R_a` of a coordinate, a combination of coordinates of the same link. -/
def dcoord (k : Cd ι N) (a : HS.VecIdx ι N) : C(ι → SU N, ℝ) :=
  ∑ l : Fin N,
    ((if k.2.2.2 then (((HS.basisAt a) k.1).mat k.2.1 l).re
        else (((HS.basisAt a) k.1).mat k.2.1 l).im) • coordC (k.1, l, k.2.2.1, true) +
      (if k.2.2.2 then -(((HS.basisAt a) k.1).mat k.2.1 l).im
        else (((HS.basisAt a) k.1).mat k.2.1 l).re) • coordC (k.1, l, k.2.2.1, false))

theorem dcoord_mem (k : Cd ι N) (a : HS.VecIdx ι N) : dcoord k a ∈ SL ι N 1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.add_mem _ (Submodule.smul_mem _ _ (coordC_mem _))
    (Submodule.smul_mem _ _ (coordC_mem _))

theorem vD_coordC (k : Cd ι N) (a : HS.VecIdx ι N) (U : ι → SU N) :
    vD (coordC k : (ι → SU N) → ℝ) a U = dcoord k a U := by
  have h := ((coordL k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_cfA_curve (HS.basisAt a) U))
  unfold vD HS.vDeriv
  rw [show (fun t : ℝ => (coordC k : (ι → SU N) → ℝ) (HS.expMul (t • HS.basisAt a) U)) =
    (coordL k) ∘ (fun t : ℝ => cfA (HS.expMul (t • HS.basisAt a) U)) from rfl, h.deriv]
  simp only [dcoord, ContinuousMap.coe_sum, ContinuousMap.coe_add, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordC, ContinuousMap.coe_mk,
    coordL_apply, dirA, cfA, Matrix.mul_apply]
  cases k.2.2.2
  · simp [Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
    ring
  · simp [Complex.re_sum, Complex.mul_re, Finset.sum_add_distrib, sub_eq_add_neg]

/-- The algebra generated by the coordinates. -/
def polyAlg (ι : Type) [Fintype ι] (N : ℕ) : Subalgebra ℝ C(ι → SU N, ℝ) :=
  Algebra.adjoin ℝ (Set.range coordC)

omit [DecidableEq ι] in
theorem polyAlg_separates : (polyAlg ι N).SeparatesPoints := by
  intro U V hUV
  have : cfA U ≠ cfA V := fun h => hUV (by
    funext e
    exact Subtype.ext (by funext i j; exact congrFun (congrFun (congrFun h e) i) j))
  obtain ⟨e, he⟩ := Function.ne_iff.1 this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  have hre : (cfA U e i j).re ≠ (cfA V e i j).re ∨ (cfA U e i j).im ≠ (cfA V e i j).im := by
    by_contra h
    push Not at h
    exact hj (Complex.ext h.1 h.2)
  rcases hre with h | h
  · exact ⟨_, ⟨coordC (e, i, j, true), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩,
      by simpa [coordC, coordL_apply] using h⟩
  · exact ⟨_, ⟨coordC (e, i, j, false), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩,
      by simpa [coordC, coordL_apply] using h⟩

omit [DecidableEq ι] in
theorem polyAlg_sub_Vm {f : C(ι → SU N, ℝ)} (hf : f ∈ polyAlg ι N) : ∃ m, f ∈ Vm ι N m := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨1, SL_le le_rfl (coordC_mem k)⟩
  | algebraMap r =>
    refine ⟨0, ?_⟩
    have h1 : (1 : C(ι → SU N, ℝ)) ∈ Vm ι N 0 := Submodule.subset_span ⟨[], by simp, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ h1
  | add x y _ _ hx hy =>
    obtain ⟨m₁, h₁⟩ := hx
    obtain ⟨m₂, h₂⟩ := hy
    exact ⟨max m₁ m₂, Submodule.add_mem _ (Vm_mono (le_max_left _ _) h₁)
      (Vm_mono (le_max_right _ _) h₂)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m₁, h₁⟩ := hx
    obtain ⟨m₂, h₂⟩ := hy
    exact ⟨m₁ + m₂, Vm_mul h₁ h₂⟩

/-- The image of `V_m` in `L²(ν)`. -/
def Wm (ν : Measure (ι → SU N)) [IsFiniteMeasure ν] (m : ℕ) : Submodule ℝ (Lp ℝ 2 ν) :=
  (Vm ι N m).map (ContinuousMap.toLp (E := ℝ) 2 ν ℝ).toLinearMap

instance  instFiniteDimensionalRealSubtypeAEEqFunForallSUMemAddSubgroupLpOfNatENNRealSubmoduleWm (ν : Measure (ι → SU N)) [IsFiniteMeasure ν] (m : ℕ) : FiniteDimensional ℝ (Wm ν m) :=
  Module.Finite.map _ _

omit [DecidableEq ι] in
theorem Wm_mono (ν : Measure (ι → SU N)) [IsFiniteMeasure ν] : Monotone (Wm ν) :=
  fun _ _ h => Submodule.map_mono (Vm_mono h)

omit [DecidableEq ι] in
/-- `⋃_m V_m` is dense in `L²(ν)`. -/
theorem dense_Wm (ν : Measure (ι → SU N)) [IsFiniteMeasure ν] :
    ⊤ ≤ (⨆ m, Wm ν m).topologicalClosure := by
  intro x _
  have hd := ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := ν) ℝ (by simp)
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (polyAlg_separates (ι := ι) (N := N))
  have hsub : ((ContinuousMap.toLp (E := ℝ) 2 ν ℝ) '' (polyAlg ι N : Set C(ι → SU N, ℝ))) ⊆
      ((⨆ m, Wm ν m : Submodule ℝ (Lp ℝ 2 ν)) : Set (Lp ℝ 2 ν)) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨m, hm⟩ := polyAlg_sub_Vm hf
    exact (le_iSup (Wm ν) m) ⟨f, hm, rfl⟩
  have hrange : Set.range (ContinuousMap.toLp (E := ℝ) 2 ν ℝ) ⊆
      closure ((⨆ m, Wm ν m : Submodule ℝ (Lp ℝ 2 ν)) : Set (Lp ℝ 2 ν)) := by
    rintro _ ⟨f, rfl⟩
    have hf : f ∈ closure (polyAlg ι N : Set C(ι → SU N, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe, hA]; trivial
    exact closure_mono hsub (image_closure_subset_closure_image
      (ContinuousMap.toLp (E := ℝ) 2 ν ℝ).continuous ⟨f, hf, rfl⟩)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  have := closure_mono hrange (hd x)
  rwa [closure_closure] at this

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ν : Measure (ι → SU N)} [IsFiniteMeasure ν]

omit [DecidableEq ι] in
/-- A closed condition on `L²(ν)` which holds on `⋃_m V_m` holds everywhere. -/
theorem closure_principle (P : Lp ℝ 2 ν → Prop) (hP : IsClosed {x | P x})
    (h : ∀ m, ∀ p ∈ Vm ι N m, P (ContinuousMap.toLp (E := ℝ) 2 ν ℝ p)) (x : Lp ℝ 2 ν) : P x := by
  have hsub : ((⨆ m, Wm ν m : Submodule ℝ (Lp ℝ 2 ν)) : Set (Lp ℝ 2 ν)) ⊆ {x | P x} := by
    intro y hy
    rw [SetLike.mem_coe, Submodule.mem_iSup_of_directed _ (Wm_mono ν).directed_le] at hy
    obtain ⟨m, p, hp, rfl⟩ := hy
    exact h m p hp
  have := closure_minimal hsub hP
  rw [← Submodule.topologicalClosure_coe] at this
  exact this (dense_Wm ν trivial)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The functions of mean zero in `V_m`. -/
def V0 (m : ℕ) : Submodule ℝ (Vm ι N m) := LinearMap.ker (meanL ι N ∘ₗ (Vm ι N m).subtype)

omit [DecidableEq ι] in
theorem one_mem_Vm (m : ℕ) : (1 : C(ι → SU N, ℝ)) ∈ Vm ι N m :=
  Vm_mono (Nat.zero_le m) (Submodule.subset_span ⟨[], by simp, by simp [mono]⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem vDeriv_zero_dir (F : (ι → SU N) → ℝ) (U : ι → SU N) : HS.vDeriv F U 0 = 0 := by
  simp [HS.vDeriv, YMFlow.Lib.SUChart.expMul_zero]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The derivative of `t ↦ F(e^{tv}U)` at every `t₀`. -/
theorem hasDerivAt_curve {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    (v : ι → Lie N) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => F (HS.expMul (t • v) U))
      (HS.vDeriv F (HS.expMul (t₀ • v) U) v) t₀ := by
  have h := hasDerivAt_vDeriv hF (HS.expMul (t₀ • v) U) v
  rw [← vDeriv_eq_fderiv hF] at h
  have hs : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have := HasDerivAt.scomp_of_eq (h := fun t : ℝ => t - t₀) t₀ h hs (by simp)
  simp only [one_smul] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show F (HS.expMul (t • v) U) = F (HS.expMul ((t - t₀) • v) (HS.expMul (t₀ • v) U))
  rw [← YMFlow.Lib.SUChart.expMul_add_smul, sub_add_cancel]

omit [DecidableEq ι] in
/-- The Hessian along the geodesic is the second derivative `R_B R_B H`. -/
theorem vHess_eq {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) (U : ι → SU N) (B : ι → Lie N) :
    HS.vHess H U B = HS.vDeriv (fun V => HS.vDeriv H V B) U B := by
  have hd : deriv (fun t : ℝ => H (HS.expMul (t • B) U)) =
      fun t => HS.vDeriv H (HS.expMul (t • B) U) B :=
    funext fun t => (hasDerivAt_curve hH U B t).deriv
  simp only [HS.vHess, iteratedDeriv_succ, iteratedDeriv_zero, hd]
  rfl

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι]

theorem hasDerivAt_dir {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    (v : ι → Lie N) :
    HasDerivAt (fun t : ℝ => F (HS.expMul (t • v) U)) (HS.vDeriv F U v) 0 := by
  have := hasDerivAt_curve hF U v 0
  rwa [zero_smul, YMFlow.Lib.SUChart.expMul_zero] at this

theorem vDeriv_add {F G : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (hG : HS.IsSmooth G)
    (U : ι → SU N) (v : ι → Lie N) :
    HS.vDeriv (fun V => F V + G V) U v = HS.vDeriv F U v + HS.vDeriv G U v :=
  ((hasDerivAt_dir hF U v).add (hasDerivAt_dir hG U v)).deriv

theorem vDeriv_sub {F G : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (hG : HS.IsSmooth G)
    (U : ι → SU N) (v : ι → Lie N) :
    HS.vDeriv (fun V => F V - G V) U v = HS.vDeriv F U v - HS.vDeriv G U v :=
  ((hasDerivAt_dir hF U v).sub (hasDerivAt_dir hG U v)).deriv

theorem vDeriv_neg {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F)
    (U : ι → SU N) (v : ι → Lie N) :
    HS.vDeriv (fun V => -F V) U v = -HS.vDeriv F U v :=
  (hasDerivAt_dir hF U v).neg.deriv

theorem vDeriv_mul {F G : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (hG : HS.IsSmooth G)
    (U : ι → SU N) (v : ι → Lie N) :
    HS.vDeriv (fun V => F V * G V) U v = HS.vDeriv F U v * G U + F U * HS.vDeriv G U v := by
  have h := (hasDerivAt_dir hF U v).mul (hasDerivAt_dir hG U v)
  simp only [zero_smul, YMFlow.Lib.SUChart.expMul_zero] at h
  exact h.deriv

theorem vDeriv_const_mul {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (c : ℝ)
    (U : ι → SU N) (v : ι → Lie N) :
    HS.vDeriv (fun V => c * F V) U v = c * HS.vDeriv F U v :=
  ((hasDerivAt_dir hF U v).const_mul c).deriv

theorem vDeriv_sum {α : Type*} (s : Finset α) {F : α → (ι → SU N) → ℝ}
    (hF : ∀ i ∈ s, HS.IsSmooth (F i)) (U : ι → SU N) (v : ι → Lie N) :
    HS.vDeriv (fun V => ∑ i ∈ s, F i V) U v = ∑ i ∈ s, HS.vDeriv (F i) U v := by
  have h := HasDerivAt.fun_sum (u := s) (fun i hi => hasDerivAt_dir (hF i hi) U v)
  exact h.deriv

theorem vDeriv_comp {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (U : ι → SU N) (v : ι → Lie N) :
    HS.vDeriv (fun V => g (F V)) U v = deriv g (F U) * HS.vDeriv F U v := by
  have h := (hg (F U)).hasDerivAt.comp_of_eq (0 : ℝ) (hasDerivAt_dir hF U v)
    (by rw [zero_smul, YMFlow.Lib.SUChart.expMul_zero])
  exact h.deriv

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem vD_rho {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) (a : HS.VecIdx ι N) (U : ι → SU N) :
    vD (rho H) a U = -rho H U * vD H a U := by
  have hg : Differentiable ℝ (fun t : ℝ => Real.exp (-t)) :=
    Real.differentiable_exp.comp differentiable_neg
  have := vDeriv_comp hH hg U (HS.basisAt a)
  have hd : deriv (fun t : ℝ => Real.exp (-t)) (H U) = -Real.exp (-H U) := by
    have := ((hasDerivAt_neg (H U)).exp).deriv
    simpa using this
  rw [hd] at this
  exact this

/-- `R_a(ρ f) = ρ (R_a f - f R_a H)`. -/
theorem vD_rho_mul {H f : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) (hf : HS.IsSmooth f)
    (a : HS.VecIdx ι N) (U : ι → SU N) :
    vD (fun V => rho H V * f V) a U = rho H U * (vD f a U - f U * vD H a U) := by
  unfold vD
  rw [vDeriv_mul (isSmooth_rho hH) hf]
  rw [show HS.vDeriv (rho H) U (HS.basisAt a) = vD (rho H) a U from rfl, vD_rho hH]
  unfold vD; ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem vHess_zero (U : ι → SU N) (B : ι → Lie N) :
    HS.vHess (fun _ : ι → SU N => (0 : ℝ)) U B = 0 := by
  rw [vHess_eq (isSmooth_const 0)]
  simp [vDeriv_const]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Ad_V` on every link of `Y`. -/
def adY (V : SU N) (Y : Finset (Link ℤ)) : (Y → Lie N) ≃ₗᵢ[ℝ] (Y → Lie N) :=
  YMFlow.Lib.SUChart.reindexLIE (Equiv.refl Y) fun _ => YMFlow.Lib.SUChart.adLIE V

theorem adY_apply (V : SU N) (Y : Finset (Link ℤ)) (b : Y → Lie N) (j : Y) :
    adY V Y b j = adSU V (b j) := rfl

theorem adY_single (V : SU N) (Y : Finset (Link ℤ)) (k : Y) (Z : Lie N) :
    adY V Y (Pi.single k Z) = Pi.single k (adSU V Z) := by
  funext j
  rw [adY_apply]
  by_cases h : j = k
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.adSU_zero]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix
open YMFlow
variable {N : ℕ}

theorem lieBracketPair_eq (X A B : Lie N) : lieBracketPair X A B = inner ℝ X (YMFlow.Lib.SUChart.br_HSForm A B) := rfl

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Q_ab = ½ δ_{ef} ⟪x_e, [A, B]⟫`. -/
def qf (x : ι → Lie N) (a b : HS.VecIdx ι N) : ℝ :=
  if a.1 = b.1 then (1 / 2) * inner ℝ (x a.1) (YMFlow.Lib.SUChart.br_HSForm (bs N a.2) (bs N b.2)) else 0

omit [Fintype ι] in
theorem ite_lbp (x : ι → Lie N) (a b : HS.VecIdx ι N) :
    (if a.1 = b.1 then lieBracketPair (x a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) =
      2 * qf x a b := by
  unfold qf
  split_ifs
  · rw [lieBracketPair_eq]; ring
  · ring

theorem isSmooth_qf {X : (ι → SU N) → (ι → Lie N)} (hX : ∀ a, HS.IsSmooth (xc X a))
    (a b : HS.VecIdx ι N) : HS.IsSmooth (fun U => qf (X U) a b) := by
  unfold qf
  split_ifs
  · exact isSmooth_mul (isSmooth_const _) (isSmooth_inner hX _ _)
  · exact isSmooth_const _

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix
open YMFlow
variable {N : ℕ}

/-- Ad-invariance: `⟪[A,X], Y⟫ = -⟪X, [A,Y]⟫`. -/
theorem inner_br_left (A X Y : Lie N) : inner ℝ (YMFlow.Lib.SUChart.br_HSForm A X) Y = -inner ℝ X (YMFlow.Lib.SUChart.br_HSForm A Y) := by
  simp only [YMFlow.Lib.Misc.inner_eq, YMFlow.Lib.SUChart.br_mat_HSForm]
  have h1 : ((A.mat * X.mat - X.mat * A.mat) * Y.mat).trace =
      (A.mat * X.mat * Y.mat).trace - (X.mat * A.mat * Y.mat).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub]
  have h2 : (X.mat * (A.mat * Y.mat - Y.mat * A.mat)).trace =
      (X.mat * A.mat * Y.mat).trace - (A.mat * X.mat * Y.mat).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle X.mat Y.mat A.mat]
  rw [h1, h2]
  simp only [Complex.sub_re]
  ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem br_zero_left (Y : Lie N) : YMFlow.Lib.SUChart.br_HSForm 0 Y = 0 := YMFlow.Lib.SUChart.mat_injective (by simp [YMFlow.Lib.SUChart.br_mat_HSForm, YMFlow.Lib.SUChart.mat_zero])

theorem br_zero_right (Y : Lie N) : YMFlow.Lib.SUChart.br_HSForm Y 0 = 0 := YMFlow.Lib.SUChart.mat_injective (by simp [YMFlow.Lib.SUChart.br_mat_HSForm, YMFlow.Lib.SUChart.mat_zero])

theorem br_add_right (X Y Z : Lie N) : YMFlow.Lib.SUChart.br_HSForm X (Y + Z) = YMFlow.Lib.SUChart.br_HSForm X Y + YMFlow.Lib.SUChart.br_HSForm X Z :=
  YMFlow.Lib.SUChart.mat_injective (by simp only [YMFlow.Lib.SUChart.br_mat_HSForm, YMFlow.Lib.SUChart.lie_mat_add]; noncomm_ring)

theorem br_smul_right (X Y : Lie N) (c : ℝ) : YMFlow.Lib.SUChart.br_HSForm X (c • Y) = c • YMFlow.Lib.SUChart.br_HSForm X Y :=
  YMFlow.Lib.SUChart.mat_injective (by simp only [YMFlow.Lib.SUChart.br_mat_HSForm, YMFlow.Lib.SUChart.mat_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub])

theorem br_sum_right {α : Type*} (s : Finset α) (X : Lie N) (f : α → Lie N) :
    YMFlow.Lib.SUChart.br_HSForm X (∑ i ∈ s, f i) = ∑ i ∈ s, YMFlow.Lib.SUChart.br_HSForm X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, br_add_right, ih]

omit [Fintype ι] in
theorem cov_entry (x : ι → Lie N) (a c : HS.VecIdx ι N) :
    (if a.1 = c.1 then (1 / 2 : ℝ) * lieBracketPair (lieBasis N c.2) (lieBasis N a.2) (x a.1)
      else 0) = -qf x a c := by
  unfold qf
  split_ifs
  · rw [lieBracketPair_eq, real_inner_comm, inner_br_left]; ring
  · ring

/-- `Σ_a x^a [u_b, u_a] = [B, x_f]` at the link `f` of `b`. -/
theorem sum_cmp_br (x : ι → Lie N) (b : HS.VecIdx ι N) :
    ∑ a : HS.VecIdx ι N, cmp x a • (fun e => YMFlow.Lib.SUChart.br_HSForm (HS.basisAt b e) (HS.basisAt a e)) =
      Pi.single b.1 (YMFlow.Lib.SUChart.br_HSForm (bs N b.2) (x b.1)) := by
  funext e
  rw [Finset.sum_apply]
  by_cases he : e = b.1
  · subst he
    simp only [Pi.smul_apply, Pi.single_eq_same, HS.basisAt]
    rw [← recon_link x b.1, br_sum_right, Fintype.sum_prod_type, Finset.sum_eq_single b.1]
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [Pi.single_eq_same, br_smul_right]
    · intro f _ hf
      refine Finset.sum_eq_zero fun A _ => ?_
      rw [Pi.single_eq_of_ne (Ne.symm hf), br_zero_right, smul_zero]
    · simp
  · rw [Pi.single_eq_of_ne he]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Pi.smul_apply, HS.basisAt, Pi.single_eq_of_ne he, br_zero_left, smul_zero]

omit [Fintype ι] in
theorem cmp_single_br (x : ι → Lie N) (b c : HS.VecIdx ι N) :
    cmp (Pi.single b.1 (YMFlow.Lib.SUChart.br_HSForm (bs N b.2) (x b.1))) c = -2 * qf x b c := by
  rw [cmp_single]
  unfold qf
  by_cases h : c.1 = b.1
  · rw [if_pos h, if_pos h.symm, inner_br_left]; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem covDerivSq_eq {Y : (ι → SU N) → (ι → Lie N)} (U : ι → SU N) :
    _root_.YMFlow.M2.HSForm.covDerivSq Y U = ∑ a, ∑ b, (vD (xc Y b) a U + qf (Y U) a b) ^ 2 := by
  unfold _root_.YMFlow.M2.HSForm.covDerivSq
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [cov_entry, sub_neg_eq_add]
  rfl

theorem covDerivSq_nonneg (Y : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) :
    0 ≤ _root_.YMFlow.M2.HSForm.covDerivSq Y U := by
  rw [covDerivSq_eq]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

omit [Fintype ι] in
/-- The direction of `[R_a, R_b]`. -/
theorem dir_br (a b : HS.VecIdx ι N) :
    (fun e => YMFlow.Lib.SUChart.br_HSForm (HS.basisAt b e) (HS.basisAt a e)) =
      if a.1 = b.1 then Pi.single a.1 (YMFlow.Lib.SUChart.br_HSForm (bs N b.2) (bs N a.2)) else 0 := by
  funext e
  split_ifs with h
  · by_cases he : e = a.1
    · subst he
      simp only [HS.basisAt, Pi.single_eq_same, h]
    · rw [Pi.single_eq_of_ne he]
      simp only [HS.basisAt, Pi.single_eq_of_ne he, br_zero_right]
  · simp only [HS.basisAt, Pi.zero_apply]
    by_cases he : e = a.1
    · subst he
      rw [Pi.single_eq_of_ne h, br_zero_left]
    · rw [Pi.single_eq_of_ne he, br_zero_right]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open Complex
open YMFlow
variable {N : ℕ}
open scoped Matrix.Norms.Frobenius

/-- Every element of `SU(N)` is `exp(B₁) exp(B₂)` with `B₁`, `B₂` in the Lie algebra. -/
theorem su_decomp (W : SU N) : ∃ B₁ B₂ : Lie N, W = expSU B₁ * expSU B₂ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  have hW := Matrix.mem_specialUnitaryGroup_iff.1 W.2
  obtain ⟨B, hBs, hBe'⟩ := YMFlow.Lib.SUChart.exists_skew_exp (W : Matrix (Fin N) (Fin N) ℂ) hW.1
  have hBe : NormedSpace.exp B = (W : Matrix (Fin N) (Fin N) ℂ) := hBe'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set θ : ℂ := B.trace / N with hθdef
  have htrB : star B.trace = -B.trace := by
    rw [← Matrix.trace_conjTranspose]
    change (star B).trace = _
    rw [hBs, Matrix.trace_neg]
  have hθ : star θ = -θ := by
    rw [hθdef, star_div₀, htrB, Complex.star_def, Complex.conj_natCast, neg_div]
  set B0 : Matrix (Fin N) (Fin N) ℂ := B - θ • (1 : Matrix (Fin N) (Fin N) ℂ) with hB0def
  have hB0s : star B0 = -B0 := by
    rw [hB0def, star_sub, star_smul, star_one, hBs, hθ, neg_smul]; abel
  have hB0t : B0.trace = 0 := by
    rw [hB0def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hθdef,
      smul_eq_mul, div_mul_cancel₀ _ hN0, sub_self]
  have hsplit : NormedSpace.exp B = NormedSpace.exp B0 * (Complex.exp θ • 1) := by
    rw [← YMFlow.Lib.SUChart.exp_scalar]
    rw [show B = B0 + θ • (1 : Matrix (Fin N) (Fin N) ℂ) by rw [hB0def]; abel]
    exact NormedSpace.exp_add_of_commute ((Commute.one_right B0).smul_right θ)
  have hexpN : Complex.exp (N * θ) = 1 := by
    have h1 := congrArg Matrix.det hBe
    rw [hW.2, hsplit, Matrix.det_mul, ← YMFlow.Lib.SUChart.exp_scalar, YMFlow.Lib.SUChart.det_exp_scalar] at h1
    have h2 := det_exp_smul B0 hB0t 1
    rw [one_smul] at h2
    rw [h2, one_mul] at h1
    exact h1
  set i0 : Fin N := ⟨0, hN⟩
  set v : Fin N → ℂ := fun i => if i = i0 then θ - N * θ else θ with hvdef
  have hDs : star (Matrix.diagonal v) = -Matrix.diagonal v := by
    rw [show star (Matrix.diagonal v) = Matrix.diagonal (star v) from Matrix.diagonal_conjTranspose v,
      Matrix.diagonal_neg]
    congr 1
    funext i
    simp only [hvdef, Pi.star_apply]
    split_ifs
    · rw [star_sub, star_mul', hθ, Complex.star_def, Complex.conj_natCast]; ring
    · exact hθ
  have hDt : (Matrix.diagonal v).trace = 0 := by
    rw [Matrix.trace_diagonal]
    have : v = fun i => θ - (if i = i0 then (N : ℂ) * θ else 0) := by
      funext i; simp only [hvdef]; split_ifs <;> ring
    rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i0, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
  have hDe : NormedSpace.exp (Matrix.diagonal v) = Complex.exp θ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Matrix.exp_diagonal, Pi.exp_def, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp only [hvdef, Pi.smul_apply, smul_eq_mul, mul_one, ← Complex.exp_eq_exp_ℂ]
    split_ifs
    · rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, hexpN, inv_one, mul_one]
    · rfl
  refine ⟨⟨B0, hB0s, hB0t⟩, ⟨Matrix.diagonal v, hDs, hDt⟩, Subtype.ext ?_⟩
  change (W : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp B0 * NormedSpace.exp (Matrix.diagonal v)
  rw [hDe, ← hsplit, hBe]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A smooth function with vanishing derivatives is constant. -/
theorem const_of_vD_zero {w : (ι → SU N) → ℝ} (hw : HS.IsSmooth w)
    (h : ∀ a U, vD w a U = 0) (U V : ι → SU N) : w U = w V := by
  have hflow : ∀ (v : ι → Lie N) (U : ι → SU N), w (HS.expMul v U) = w U := by
    intro v U
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w (HS.expMul (t • v) U)) 0 t := by
      intro t
      have := hasDerivAt_curve hw U v t
      rwa [vDeriv_eq_sum hw, Finset.sum_eq_zero fun a _ => by
        rw [show HS.vDeriv w _ (HS.basisAt a) = vD w a _ from rfl, h, mul_zero]] at this
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
      1 0
    simpa [YMFlow.Lib.SUChart.expMul_zero] using this
  choose B₁ B₂ hB using fun e => su_decomp (V e * (U e)⁻¹)
  have hV : V = HS.expMul B₁ (HS.expMul B₂ U) := by
    funext e
    simp only [HS.expMul]
    rw [← mul_assoc, ← hB e, inv_mul_cancel_right]
  rw [hV, hflow, hflow]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ι : Type}

theorem contDiff_cf_expMul [Fintype ι] (U : ι → SU N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun a : ι → Lie N => YMFlow.Lib.SUChart.cf (HS.expMul a U)) := by
  rw [show (fun a : ι → Lie N => YMFlow.Lib.SUChart.cf (HS.expMul a U)) =
      fun a e => NormedSpace.exp (YMFlow.Lib.SUChart.iota N (a e)) * (U e : YMFlow.Lib.SUChart.Mat N) from rfl]
  refine contDiff_pi.2 fun e => ?_
  exact ((YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_apply ℝ (Lie N) e))).mul
    contDiff_const)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_expMul (U : ι → SU N) [Fintype ι] :
    Continuous (fun a : ι → Lie N => HS.expMul a U) :=
  continuous_pi fun e =>
    continuous_induced_rng.2 ((continuous_apply e).comp (contDiff_cf_expMul U (n := 0)).continuous)

omit [DecidableEq ι] in
theorem tendsto_expMul (U : ι → SU N) :
    Tendsto (fun a : ι → Lie N => HS.expMul a U) (𝓝 0) (𝓝 U) := by
  have := (continuous_expMul U).tendsto 0
  rwa [YMFlow.Lib.SUChart.expMul_zero] at this

omit [DecidableEq ι] in
theorem tendsto_cf_curve (v : ι → Lie N) (U : ι → SU N) :
    Tendsto (fun t : ℝ => HS.expMul (t • v) U) (𝓝 0) (𝓝 U) := by
  have h : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) := tendsto_id.smul_const v
    rwa [zero_smul] at this
  exact (tendsto_expMul U).comp h

omit [DecidableEq ι] in
theorem contDiff_cfA_expMul (U : ι → SU N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun a : ι → Lie N => cfA (HS.expMul a U)) :=
  (toAmb ι N).contDiff.comp (contDiff_cf_expMul U)

omit [DecidableEq ι] in
/-- The second derivative `R_v R_w F(U)` in the chart. -/
theorem vDeriv_vDeriv_chart {F : (ι → SU N) → ℝ} (U : ι → SU N)
    {G : Amb ι N → ℝ} (hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (cfA U))
    (h4 : ∀ᶠ V in 𝓝 U, ∀ v, HasDerivAt (fun t : ℝ => F (HS.expMul (t • v) V))
        (fderiv ℝ G (cfA V) (dirA v V)) 0) (v w : ι → Lie N) :
    HS.vDeriv (fun V => HS.vDeriv F V w) U v =
      fderiv ℝ (fderiv ℝ G) (cfA U) (dirA v U) (dirA w U) +
        fderiv ℝ G (cfA U) (toAmb ι N (lmulL w (dir v U))) := by
  have hdG : DifferentiableAt ℝ (fderiv ℝ G) (cfA U) :=
    (hG.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)
  have hc := hasDerivAt_cfA_curve v U
  have hL : HasDerivAt (fun t : ℝ => fderiv ℝ G (cfA (HS.expMul (t • v) U)))
      (fderiv ℝ (fderiv ℝ G) (cfA U) (dirA v U)) 0 :=
    hdG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by rw [zero_smul, YMFlow.Lib.SUChart.expMul_zero])
  have hu : HasDerivAt (fun t : ℝ => dirA w (HS.expMul (t • v) U))
      (toAmb ι N (lmulL w (dir v U))) 0 :=
    ((toAmb ι N).comp (lmulL w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_cf_curve v U)
  have hD := hL.clm_apply hu
  simp only [zero_smul, YMFlow.Lib.SUChart.expMul_zero] at hD
  rw [← hD.deriv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(tendsto_cf_curve v U).eventually h4] with t ht
  exact (ht w).deriv

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology Pointwise
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem isSmooth_coordC (k : Cd ι N) : HS.IsSmooth (coordC k : (ι → SU N) → ℝ) := fun U =>
  ((coordL k).contDiff.comp (contDiff_cfA_expMul U)).contDiffAt

omit [DecidableEq ι] in
theorem isSmooth_mono (l : List (Cd ι N)) : HS.IsSmooth (mono l : (ι → SU N) → ℝ) := by
  induction l with
  | nil =>
    simp only [mono, List.map_nil, List.prod_nil, ContinuousMap.coe_one]
    exact isSmooth_const 1
  | cons k l ih =>
    rw [mono_cons, ContinuousMap.coe_mul]
    exact isSmooth_mul (isSmooth_coordC k) ih

omit [DecidableEq ι] in
theorem isSmooth_of_mem_Vm {m : ℕ} {f : C(ι → SU N, ℝ)} (hf : f ∈ Vm ι N m) :
    HS.IsSmooth (f : (ι → SU N) → ℝ) :=
  isSmooth_of_mem_span (by rintro _ ⟨l, -, rfl⟩; exact isSmooth_mono l) hf

/-- `R_a` maps the span of the monomials of `n` coordinates into itself. -/
theorem vD_mono (a : HS.VecIdx ι N) (l : List (Cd ι N)) :
    ∃ g ∈ SL ι N l.length, (g : (ι → SU N) → ℝ) = vD (mono l : (ι → SU N) → ℝ) a := by
  induction l with
  | nil =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    funext U
    simp only [mono, List.map_nil, List.prod_nil, ContinuousMap.coe_zero, Pi.zero_apply,
      ContinuousMap.coe_one]
    exact (vDeriv_const 1 U _).symm
  | cons k l ih =>
    obtain ⟨g, hg, hge⟩ := ih
    refine ⟨dcoord k a * mono l + coordC k * g, ?_, ?_⟩
    · rw [List.length_cons, add_comm]
      exact Submodule.add_mem _ (SL_mul (dcoord_mem k a) (Submodule.subset_span ⟨l, rfl, rfl⟩))
        (SL_mul (coordC_mem k) hg)
    · funext U
      rw [mono_cons]
      simp only [ContinuousMap.coe_add, ContinuousMap.coe_mul, Pi.add_apply, Pi.mul_apply, hge]
      unfold vD
      rw [show (⇑(coordC k) * ⇑(mono l) : (ι → SU N) → ℝ) = fun V => coordC k V * mono l V from rfl,
        vDeriv_mul (isSmooth_coordC k) (isSmooth_mono l),
        show HS.vDeriv (⇑(coordC k)) U (HS.basisAt a) = dcoord k a U from vD_coordC k a U]

/-- `R_a V_m ⊆ V_m`. -/
theorem vD_mem_Vm (a : HS.VecIdx ι N) {m : ℕ} {f : C(ι → SU N, ℝ)} (hf : f ∈ Vm ι N m) :
    ∃ g ∈ Vm ι N m, (g : (ι → SU N) → ℝ) = vD (f : (ι → SU N) → ℝ) a := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨g, hg, hge⟩ := vD_mono a l
    exact ⟨g, SL_le hl hg, hge⟩
  | zero =>
    refine ⟨0, Submodule.zero_mem _, funext fun U => ?_⟩
    simp only [ContinuousMap.coe_zero, Pi.zero_apply]
    exact (vDeriv_const 0 U _).symm
  | add x y hx hy ihx ihy =>
    obtain ⟨g₁, hg₁, e₁⟩ := ihx
    obtain ⟨g₂, hg₂, e₂⟩ := ihy
    refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, funext fun U => ?_⟩
    simp only [ContinuousMap.coe_add, Pi.add_apply, e₁, e₂]
    exact (vDeriv_add (isSmooth_of_mem_Vm hx) (isSmooth_of_mem_Vm hy) U _).symm
  | smul c x hx ih =>
    obtain ⟨g, hg, e⟩ := ih
    refine ⟨c • g, Submodule.smul_mem _ _ hg, funext fun U => ?_⟩
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, e]
    exact (vDeriv_const_mul (isSmooth_of_mem_Vm hx) c U _).symm

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A square integrable function orthogonal to the smooth functions vanishes. -/
theorem ae_zero_of_smooth (ν : Measure (ι → SU N)) [IsFiniteMeasure ν] {h : (ι → SU N) → ℝ}
    (hh : MemLp h 2 ν) (H : ∀ F, HS.IsSmooth F → ∫ U, F U * h U ∂ν = 0) : h =ᵐ[ν] 0 := by
  have hW : ∀ m, Wm ν m ≤ (ℝ ∙ hh.toLp h)ᗮ := by
    intro m x hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, MeasureTheory.L2.inner_def,
      ← H p (isSmooth_of_mem_Vm hp)]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := ν) p]
      with U h1 h2
    simp only [h1, RCLike.inner_apply, conj_trivial]
    exact congrArg (· * h U) h2
  have hclosed : (⨆ m, Wm ν m).topologicalClosure ≤ (ℝ ∙ hh.toLp h)ᗮ :=
    Submodule.topologicalClosure_minimal _ (iSup_le hW) (Submodule.isClosed_orthogonal _)
  have hmem : hh.toLp h ∈ (ℝ ∙ hh.toLp h)ᗮ := hclosed (dense_Wm ν trivial)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hmem
  filter_upwards [hh.coeFn_toLp, Lp.coeFn_zero ℝ 2 ν] with U h1 h2
  rw [← h1, hmem, h2]

end YMFlow.Lib.Haar
