module

public import YMFlow.M2.Proofs.HSSquare.Ext
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.Haar05

/-!
# The space `H¹₀(μ)` and the Lax–Milgram solution (x.hssquare, step 3)

Pairs `(v, 𝖸)` are embedded, through the components of `𝖸` in the frame, into `L²(μ; ℝ ⊕ ℝ^{VecIdx})`.
`T` is the intersection of the kernels of the continuous functionals
`x ↦ ∫ (x_{some a} φ + x_none R_aφ) dhaar` (`φ` smooth) and of `x ↦ ∫ x_none dμ`: the pairs with
`𝖸` the weak gradient of `v` and `E v = 0`. The form `B(x, y) = E⟨x_some, y_some⟩` is coercive on `T`
(`poincare_law`); Lax–Milgram gives `x ∈ T` with `B(x, y) = E[f y_none]` for all `y ∈ T`.
The pattern of `exists_inverse` of the proof of x.hsform (`Inv.lean`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSSquare

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The fibre -/

/-- The fibre `ℝ ⊕ ℝ^{VecIdx}` of the pairs. -/
abbrev Pv (ι : Type) [Fintype ι] (N : ℕ) : Type := EuclideanSpace ℝ (Option (HS.VecIdx ι N))

/-- The pointwise embedding of a pair `(v, 𝖸)`. -/
def pemb (v : (ι → SU N) → ℝ) (Y : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) : Pv ι N :=
  WithLp.toLp 2 (fun j => Option.elim j (v U) (fun c => Lib.Haar.cmp (Y U) c))

/-- The function of a pair. -/
def rv (x : (ι → SU N) → Pv ι N) (U : ι → SU N) : ℝ := x U none

/-- The vector field of a pair. -/
def rY (x : (ι → SU N) → Pv ι N) (U : ι → SU N) : ι → Lie N := ∑ c, x U (some c) • HS.basisAt c

omit [DecidableEq ι] in
theorem pemb_none (v : (ι → SU N) → ℝ) (Y : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) :
    pemb v Y U none = v U := rfl

omit [DecidableEq ι] in
theorem pemb_some (v : (ι → SU N) → ℝ) (Y : (ι → SU N) → (ι → Lie N)) (U : ι → SU N)
    (c : HS.VecIdx ι N) : pemb v Y U (some c) = Lib.Haar.cmp (Y U) c := rfl

theorem xc_rY (x : (ι → SU N) → Pv ι N) (c : HS.VecIdx ι N) (U : ι → SU N) :
    Lib.Haar.xc (rY x) c U = x U (some c) := Lib.Haar.cmp_sum_smul _ c

omit [DecidableEq ι] in
theorem inner_pv (p q : Pv ι N) :
    ⟪p, q⟫ = p none * q none + ∑ c, p (some c) * q (some c) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun c _ => by ring

omit [DecidableEq ι] in
theorem memLp_pemb {ν : Measure (ι → SU N)} {v : (ι → SU N) → ℝ} {Y : (ι → SU N) → (ι → Lie N)}
    (hv : MemLp v 2 ν) (hY : MemLp Y 2 ν) : MemLp (pemb v Y) 2 ν := by
  refine memLp_piLp_iff.2 fun j => ?_
  rcases j with _ | c
  · exact hv
  · exact Lib.Haar.memLp_xc hY c

omit [DecidableEq ι] in
theorem memLp_rv {ν : Measure (ι → SU N)} {x : (ι → SU N) → Pv ι N} (hx : MemLp x 2 ν) :
    MemLp (rv x) 2 ν :=
  memLp_piLp_iff.1 hx none

private theorem continuous_rYv :
    Continuous (fun p : Pv ι N => ∑ c, p (some c) • (HS.basisAt c : ι → Lie N)) :=
  continuous_finsetSum _ fun c _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (some c)).continuous.smul continuous_const

theorem memLp_rY {ν : Measure (ι → SU N)} {x : (ι → SU N) → Pv ι N} (hx : MemLp x 2 ν) :
    MemLp (rY x) 2 ν := by
  refine hx.of_le_mul (c := ∑ c : HS.VecIdx ι N, ‖(HS.basisAt c : ι → Lie N)‖)
    (continuous_rYv.comp_aestronglyMeasurable hx.1) (Eventually.of_forall fun U => ?_)
  calc ‖rY x U‖ ≤ ∑ c, ‖x U (some c) • (HS.basisAt c : ι → Lie N)‖ := norm_sum_le _ _
    _ ≤ ∑ c, ‖(HS.basisAt c : ι → Lie N)‖ * ‖x U‖ := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)
    _ = (∑ c, ‖(HS.basisAt c : ι → Lie N)‖) * ‖x U‖ := by rw [Finset.sum_mul]

theorem measurable_rY {μ : Measure (ι → SU N)} (x : Lp (Pv ι N) 2 μ) :
    Measurable (rY (x : (ι → SU N) → Pv ι N)) :=
  (continuous_rYv.comp_stronglyMeasurable (Lp.stronglyMeasurable x)).measurable

/-! ## The test functionals -/

variable {μ : Measure (ι → SU N)}

/-- The representative `(R_aφ/w, φ/w e_a)` of the test functional of `(φ, a)`. -/
def psi (d : Lib.Haar.LawData μ) (φ : (ι → SU N) → ℝ) (a : HS.VecIdx ι N) (U : ι → SU N) : Pv ι N :=
  WithLp.toLp 2 (fun j => Option.elim j (Lib.Haar.vD φ a U / d.w U)
    (fun c => if c = a then φ U / d.w U else 0))

omit [DecidableEq ι] in
private theorem memLp_div_w [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) {q : (ι → SU N) → ℝ}
    (hq : Continuous q) : MemLp (fun U => q U / d.w U) 2 μ := by
  obtain ⟨C, hC⟩ := Lib.Haar.exists_bound hq
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 1))
  refine MemLp.of_bound (hq.measurable.div d.hw).aestronglyMeasurable (C / d.a)
    (Eventually.of_forall fun U => ?_)
  have hw := (d.hb U).1
  have ha := d.ha
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (ha.trans_le hw)]
  calc |q U| / d.w U ≤ C / d.w U := div_le_div_of_nonneg_right (hC U) (ha.trans_le hw).le
    _ ≤ C / d.a := div_le_div_of_nonneg_left hC0 ha hw

theorem memLp_psi [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ)
    (a : HS.VecIdx ι N) : MemLp (psi d φ a) 2 μ := by
  refine memLp_piLp_iff.2 fun j => ?_
  rcases j with _ | c
  · exact memLp_div_w d (Lib.Haar.continuous_vD hφ a)
  · by_cases h : c = a
    · convert memLp_div_w d (Lib.Haar.IsSmooth.continuous hφ) using 2 with U
      simp [psi, h]
    · convert (MemLp.zero : MemLp (0 : (ι → SU N) → ℝ) 2 μ) using 1
      funext U
      simp [psi, h]

/-- The test functional of `(φ, a)`, as an element of `L²`. -/
def Psi [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ)
    (a : HS.VecIdx ι N) : Lp (Pv ι N) 2 μ :=
  (memLp_psi d hφ a).toLp _

/-- The vector `e_none`. -/
def eNone (ι : Type) [Fintype ι] (N : ℕ) : Pv ι N :=
  WithLp.toLp 2 (fun j => Option.elim j 1 (fun _ => 0))

/-- The mean functional, as an element of `L²`. -/
def Psi0 (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] : Lp (Pv ι N) 2 μ :=
  (memLp_const (eNone ι N)).toLp _

theorem inner_Psi [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ)
    (a : HS.VecIdx ι N) (x : Lp (Pv ι N) 2 μ) :
    ⟪Psi d hφ a, x⟫ = ∫ U, (x U (some a) * φ U + x U none * Lib.Haar.vD φ a U) ∂HS.haar ι N := by
  rw [L2.inner_def]
  have h1 : ∫ U, ⟪(Psi d hφ a : (ι → SU N) → Pv ι N) U, x U⟫ ∂μ =
      ∫ U, (Lib.Haar.vD φ a U / d.w U * x U none + φ U / d.w U * x U (some a)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_psi d hφ a).coeFn_toLp] with U h
    rw [show (Psi d hφ a : (ι → SU N) → Pv ι N) U = psi d φ a U from h, inner_pv]
    simp only [psi, PiLp.toLp_apply, Option.elim, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [h1, d.integral_eq]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have hw : d.w U ≠ 0 := (d.ha.trans_le (d.hb U).1).ne'
  simp only
  field_simp
  ring

omit [DecidableEq ι] in
theorem inner_Psi0 [IsFiniteMeasure μ] (x : Lp (Pv ι N) 2 μ) :
    ⟪Psi0 μ, x⟫ = ∫ U, x U none ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (μ := μ) (p := 2) (eNone ι N)).coeFn_toLp] with U h
  rw [show (Psi0 μ : (ι → SU N) → Pv ι N) U = eNone ι N from h, inner_pv]
  simp only [eNone, PiLp.toLp_apply, Option.elim, one_mul, zero_mul, Finset.sum_const_zero,
    add_zero]

/-! ## The subspace `T` -/

/-- The pairs `(v, 𝖸)` with `𝖸` the weak gradient of `v` and `E v = 0`. -/
def T [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) : Submodule ℝ (Lp (Pv ι N) 2 μ) where
  carrier := {x | (∀ (φ : (ι → SU N) → ℝ) (hφ : HS.IsSmooth φ) (a : HS.VecIdx ι N),
    ⟪Psi d hφ a, x⟫ = 0) ∧ ⟪Psi0 μ, x⟫ = 0}
  add_mem' := by
    rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
    exact ⟨fun φ hφ a => by rw [inner_add_right, hx, hy, add_zero],
      by rw [inner_add_right, hx0, hy0, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ => inner_zero_right _, inner_zero_right _⟩
  smul_mem' := by
    rintro r x ⟨hx, hx0⟩
    exact ⟨fun φ hφ a => by rw [inner_smul_right, hx, mul_zero],
      by rw [inner_smul_right, hx0, mul_zero]⟩

theorem isClosed_T [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) :
    IsClosed (T d : Set (Lp (Pv ι N) 2 μ)) := by
  have e : (T d : Set (Lp (Pv ι N) 2 μ)) =
      (⋂ (φ : (ι → SU N) → ℝ) (hφ : HS.IsSmooth φ) (a : HS.VecIdx ι N),
        {x | ⟪Psi d hφ a, x⟫ = 0}) ∩ {x | ⟪Psi0 μ, x⟫ = 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [e]
  exact (isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun a =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

/-- An element of `T` is a pair `(v, 𝖸)` with `𝖸` the weak gradient of `v` and `E v = 0`. -/
theorem of_mem_T [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) {x : Lp (Pv ι N) 2 μ} (hx : x ∈ T d) :
    HS.IsWeakGrad (rv (x : (ι → SU N) → Pv ι N)) (rY (x : (ι → SU N) → Pv ι N)) ∧
      ∫ U, rv (x : (ι → SU N) → Pv ι N) U ∂μ = 0 := by
  obtain ⟨hx1, hx0⟩ := hx
  have hm := d.memLp_haar (Lp.memLp x)
  have hc : ∀ j, MemLp (fun U => (x : (ι → SU N) → Pv ι N) U j) 2 (HS.haar ι N) :=
    memLp_piLp_iff.1 hm
  refine ⟨⟨(memLp_rv hm).integrable one_le_two, (memLp_rY hm).integrable one_le_two,
    fun φ hφ a => ?_⟩, by
      show ∫ U, (x : (ι → SU N) → Pv ι N) U none ∂μ = 0
      rw [← inner_Psi0]; exact hx0⟩
  have h := hx1 φ hφ a
  rw [inner_Psi, integral_add (Lib.Haar.integrable_mul_L2 (hc (some a))
    (Lib.Haar.memLp_of_continuous (Lib.Haar.IsSmooth.continuous hφ) _ 2))
    (Lib.Haar.integrable_mul_L2 (hc none) (Lib.Haar.memLp_of_continuous (Lib.Haar.continuous_vD hφ a) _ 2))] at h
  change ∫ U, Lib.Haar.xc (rY (x : (ι → SU N) → Pv ι N)) a U * φ U ∂HS.haar ι N =
    -∫ U, x U none * Lib.Haar.vD φ a U ∂HS.haar ι N
  simp only [xc_rY]
  linarith

/-- A pair `(v, 𝖸)` with `𝖸` the weak gradient of `v` and `E v = 0` lies in `T`. -/
theorem mem_T [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) {v : (ι → SU N) → ℝ}
    {Y : (ι → SU N) → (ι → Lie N)} (hv : MemLp v 2 μ) (hY : MemLp Y 2 μ) (hw : HS.IsWeakGrad v Y)
    (hm : ∫ U, v U ∂μ = 0) : (memLp_pemb hv hY).toLp (pemb v Y) ∈ T d := by
  have hae := (memLp_pemb hv hY).coeFn_toLp
  refine ⟨fun φ hφ a => ?_, ?_⟩
  · rw [inner_Psi]
    have hYc := Lib.Haar.memLp_xc (d.memLp_haar hY)
    have e : ∫ U, (((memLp_pemb hv hY).toLp (pemb v Y) : (ι → SU N) → Pv ι N) U (some a) * φ U +
        ((memLp_pemb hv hY).toLp (pemb v Y) : (ι → SU N) → Pv ι N) U none * Lib.Haar.vD φ a U)
          ∂HS.haar ι N = ∫ U, (Lib.Haar.xc Y a U * φ U + v U * Lib.Haar.vD φ a U) ∂HS.haar ι N := by
      refine integral_congr_ae ?_
      filter_upwards [d.ae_iff.1 hae] with U h
      rw [h, pemb_none, pemb_some]
      rfl
    rw [e, integral_add (Lib.Haar.integrable_mul_L2 (hYc a)
      (Lib.Haar.memLp_of_continuous (Lib.Haar.IsSmooth.continuous hφ) _ 2))
      (Lib.Haar.integrable_mul_L2 (d.memLp_haar hv) (Lib.Haar.memLp_of_continuous (Lib.Haar.continuous_vD hφ a) _ 2))]
    have := hw.2.2 φ hφ a
    change ∫ U, Lib.Haar.xc Y a U * φ U ∂HS.haar ι N = -∫ U, v U * Lib.Haar.vD φ a U ∂HS.haar ι N at this
    linarith
  · rw [inner_Psi0, ← hm]
    refine integral_congr_ae ?_
    filter_upwards [hae] with U h
    rw [h, pemb_none]

/-! ## The form and Lax–Milgram -/

/-- The projection on the vector components. -/
def Pk : Pv ι N →L[ℝ] Pv ι N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (fun j => Option.elim j 0 (fun c => p (some c)))
      map_add' := fun p q => PiLp.ext fun j => by cases j <;> simp
      map_smul' := fun r p => PiLp.ext fun j => by cases j <;> simp }

/-- The form `B(x, y) = E⟨x_some, y_some⟩` on `L²(μ; Pv)`. -/
def Bfull (μ : Measure (ι → SU N)) : Lp (Pv ι N) 2 μ →L[ℝ] Lp (Pv ι N) 2 μ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (Pk.compLpL 2 μ)

omit [DecidableEq ι] in
theorem Bfull_apply (x y : Lp (Pv ι N) 2 μ) :
    Bfull μ x y = ∫ U, ∑ c, x U (some c) * y U (some c) ∂μ := by
  change ⟪Pk.compLpL 2 μ x, y⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Pk.coeFn_compLpL x] with U h
  rw [h, inner_pv]
  simp [Pk]

/-- The form on `T`. -/
def BT [IsFiniteMeasure μ] (d : Lib.Haar.LawData μ) : T d →L[ℝ] T d →L[ℝ] ℝ :=
  (Bfull μ).bilinearComp (T d).subtypeL (T d).subtypeL

omit [DecidableEq ι] in
theorem norm_sq_Lp (x : Lp (Pv ι N) 2 μ) :
    ‖x‖ ^ 2 = ∫ U, (x U none ^ 2 + ∑ c, x U (some c) ^ 2) ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [inner_pv, sq]

theorem coercive_T [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ) : IsCoercive (BT d) := by
  obtain ⟨C, hC0, hP⟩ := poincare_law d
  refine ⟨1 / (1 + C), by positivity, fun u => ?_⟩
  set x : Lp (Pv ι N) 2 μ := u.1
  have hu := of_mem_T d u.2
  have hP' := hP (rv (x : (ι → SU N) → Pv ι N)) (rY (x : (ι → SU N) → Pv ι N))
    (memLp_rv (Lp.memLp x)) (memLp_rY (Lp.memLp x)) hu.1 hu.2
  simp only [xc_rY, rv] at hP'
  have hc : ∀ j, MemLp (fun U => (x : (ι → SU N) → Pv ι N) U j) 2 μ := memLp_piLp_iff.1 (Lp.memLp x)
  have I0 : Integrable (fun U => x U none ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hc none).1).1 (hc none)
  have IS : Integrable (fun U => ∑ c, x U (some c) ^ 2) μ :=
    integrable_finsetSum _ fun c _ => (memLp_two_iff_integrable_sq (hc (some c)).1).1 (hc (some c))
  have hB : BT d u u = ∫ U, ∑ c, x U (some c) ^ 2 ∂μ := by
    change Bfull μ x x = _
    rw [Bfull_apply]
    simp only [sq]
  have hn : ‖u‖ * ‖u‖ = ∫ U, x U none ^ 2 ∂μ + ∫ U, ∑ c, x U (some c) ^ 2 ∂μ := by
    change ‖x‖ * ‖x‖ = _
    rw [← sq, norm_sq_Lp, integral_add I0 IS]
  have P0 : 0 ≤ ∫ U, ∑ c, x U (some c) ^ 2 ∂μ :=
    integral_nonneg fun U => Finset.sum_nonneg fun c _ => sq_nonneg _
  rw [mul_assoc, hn, hB, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Lax–Milgram**: `x ∈ T` with `B(x, y) = E[f y_none]` for all `y ∈ T`. -/
theorem exists_sol [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ) {f : (ι → SU N) → ℝ}
    (hf : MemLp f 2 μ) : ∃ x : Lp (Pv ι N) 2 μ, x ∈ T d ∧
      ∀ y ∈ T d, Bfull μ x y = ∫ U, f U * y U none ∂μ := by
  haveI : CompleteSpace (T d) := (isClosed_T d).completeSpace_coe
  have hcoer := coercive_T d
  have h0 : MemLp (0 : (ι → SU N) → (ι → Lie N)) 2 μ := MemLp.zero
  set y0 : Lp (Pv ι N) 2 μ := (memLp_pemb hf h0).toLp (pemb f 0)
  set ℓ : StrongDual ℝ (T d) := (innerSL ℝ y0).comp (T d).subtypeL
  set y : T d := (InnerProductSpace.toDual ℝ (T d)).symm ℓ
  set x : T d := hcoer.continuousLinearEquivOfBilin.symm y
  have hx : ∀ w : T d, BT d x w = ⟪y0, (w : Lp (Pv ι N) 2 μ)⟫ := fun w => by
    rw [← hcoer.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨x, x.2, fun w hw => ?_⟩
  have h1 := hx ⟨w, hw⟩
  change Bfull μ x w = _ at h1
  rw [h1, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_pemb hf h0).coeFn_toLp] with U h
  rw [h, inner_pv, pemb_none]
  simp only [pemb_some, Pi.zero_apply, Lib.Haar.cmp_zero, zero_mul, Finset.sum_const_zero, add_zero]

end YMFlow.M2.Proofs.HSSquare
