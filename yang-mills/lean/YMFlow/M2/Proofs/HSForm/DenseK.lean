module

public import YMFlow.M2.Proofs.HSForm.Inv
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Haar.Haar05
import YMFlow.Lib.Haar.PB1
import YMFlow.Lib.Misc.Misc14

/-!
# Part (b) of x.hsform, first half: the closure `K` of the gradients

Vector fields are embedded, through their components in the frame, into `L²(μ; ℝ^{VecIdx})`.
`K` is the closure of the gradients of the smooth functions. A field orthogonal to `K` has divergence
`0`; a field in `K` has exterior derivative `0` (part (a), `d∂u = 0`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSForm

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The fibre `ℝ^{VecIdx}` of the vector fields. -/
abbrev Ev (ι : Type) [Fintype ι] (N : ℕ) : Type := EuclideanSpace ℝ (HS.VecIdx ι N)

/-- The components of a vector field. -/
def vemb (X : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) : Ev ι N :=
  WithLp.toLp 2 (fun c => Lib.Haar.cmp (X U) c)

omit [DecidableEq ι] in
theorem vemb_apply (X : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) (c : HS.VecIdx ι N) :
    vemb X U c = Lib.Haar.cmp (X U) c := rfl

/-- The vector field with given components. -/
def vrec (f : (ι → SU N) → Ev ι N) (U : ι → SU N) : ι → Lie N :=
  ∑ c, f U c • HS.basisAt c

theorem vemb_vrec (f : (ι → SU N) → Ev ι N) (U : ι → SU N) : vemb (vrec f) U = f U :=
  PiLp.ext fun c => Lib.Haar.cmp_sum_smul _ c

theorem vrec_vemb (X : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) : vrec (vemb X) U = X U :=
  (Lib.Haar.recon (X U)).symm

omit [DecidableEq ι] in
theorem inner_vemb (X Y : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) :
    ⟪vemb X U, vemb Y U⟫ = ∑ c, Lib.Haar.cmp (X U) c * Lib.Haar.cmp (Y U) c := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

omit [DecidableEq ι] in
theorem norm_le_vemb (X : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) : ‖X U‖ ≤ ‖vemb X U‖ := by
  have h1 : ‖vemb X U‖ ^ 2 = HS.vNormSq (X U) := by
    rw [← real_inner_self_eq_norm_sq, inner_vemb, Lib.Haar.vNormSq_eq]
    simp only [sq]
  have h2 := Lib.Misc.norm_sq_le_vNormSq (X U)
  rw [← h1] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

omit [DecidableEq ι] in
theorem vemb_sub (X Y : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) :
    vemb (X - Y) U = vemb X U - vemb Y U :=
  PiLp.ext fun c => by simp only [vemb_apply, PiLp.sub_apply, Pi.sub_apply, Lib.Haar.cmp_sub]

omit [DecidableEq ι] in
theorem vemb_add (X Y : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) :
    vemb (X + Y) U = vemb X U + vemb Y U :=
  PiLp.ext fun c => by simp only [vemb_apply, PiLp.add_apply, Pi.add_apply, Lib.Haar.cmp_add]

omit [DecidableEq ι] in
theorem vemb_smul (r : ℝ) (X : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) :
    vemb (r • X) U = r • vemb X U :=
  PiLp.ext fun c => by simp only [vemb_apply, PiLp.smul_apply, Pi.smul_apply, Lib.Haar.cmp_smul,
    smul_eq_mul]

omit [DecidableEq ι] in
theorem memLp_vemb {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)} (hX : MemLp X 2 μ) :
    MemLp (vemb X) 2 μ :=
  memLp_piLp_iff.2 fun c => Lib.Haar.memLp_xc hX c

theorem continuous_vrecv :
    Continuous (fun v : Ev ι N => ∑ c, v c • (HS.basisAt c : ι → Lie N)) :=
  continuous_finsetSum _ fun c _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.smul continuous_const

theorem memLp_vrec {μ : Measure (ι → SU N)} {f : (ι → SU N) → Ev ι N} (hf : MemLp f 2 μ) :
    MemLp (vrec f) 2 μ :=
  hf.of_le (continuous_vrecv.comp_aestronglyMeasurable hf.1) (Eventually.of_forall fun U => by
    have := norm_le_vemb (vrec f) U
    rwa [vemb_vrec] at this)

theorem measurable_vrec {μ : Measure (ι → SU N)} (f : Lp (Ev ι N) 2 μ) :
    Measurable (vrec (f : (ι → SU N) → Ev ι N)) :=
  (continuous_vrecv.comp_stronglyMeasurable (Lp.stronglyMeasurable f)).measurable

/-! ## The gradients and their closure -/

/-- The gradients of the smooth functions, as a subspace of `L²(μ; ℝ^{VecIdx})`. -/
def K0 (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] : Submodule ℝ (Lp (Ev ι N) 2 μ) where
  carrier := {f | ∃ u, HS.IsSmooth u ∧ (f : (ι → SU N) → Ev ι N) =ᵐ[μ] vemb (HS.grad u)}
  add_mem' := by
    rintro f f' ⟨u, hu, hf⟩ ⟨u', hu', hf'⟩
    refine ⟨fun U => u U + u' U, Lib.Haar.isSmooth_add hu hu', ?_⟩
    filter_upwards [Lp.coeFn_add f f', hf, hf'] with U h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    exact PiLp.ext fun c => by
      simp only [PiLp.add_apply, vemb_apply, Lib.Haar.cmp_grad hu, Lib.Haar.cmp_grad hu',
        Lib.Haar.cmp_grad (Lib.Haar.isSmooth_add hu hu'), Lib.Haar.vDeriv_add hu hu']
  zero_mem' := by
    refine ⟨fun _ => 0, Lib.Haar.isSmooth_const 0, ?_⟩
    filter_upwards [Lp.coeFn_zero (Ev ι N) 2 μ] with U h
    rw [h]
    exact PiLp.ext fun c => by
      simp only [Pi.zero_apply, PiLp.zero_apply, vemb_apply, Lib.Haar.cmp_grad (Lib.Haar.isSmooth_const 0),
        Lib.Haar.vDeriv_const]
  smul_mem' := by
    rintro r f ⟨u, hu, hf⟩
    have hs : HS.IsSmooth (fun U => r * u U) := Lib.Haar.isSmooth_mul (Lib.Haar.isSmooth_const r) hu
    refine ⟨fun U => r * u U, hs, ?_⟩
    filter_upwards [Lp.coeFn_smul r f, hf] with U h1 h2
    rw [h1, Pi.smul_apply, h2]
    exact PiLp.ext fun c => by
      simp only [PiLp.smul_apply, vemb_apply, Lib.Haar.cmp_grad hu, Lib.Haar.cmp_grad hs, Lib.Haar.vDeriv_const_mul hu,
        smul_eq_mul]

/-- The closure `K` of the gradients. -/
def K (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] : Submodule ℝ (Lp (Ev ι N) 2 μ) :=
  (K0 μ).topologicalClosure

instance K_complete (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] : CompleteSpace (K μ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The class of the gradient of a smooth function. -/
def gradLp (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] {F : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) : Lp (Ev ι N) 2 μ :=
  (memLp_vemb (Lib.Haar.memLp_of_continuous (Lib.Haar.continuous_grad hF) μ 2)).toLp _

theorem gradLp_mem {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {F : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) : gradLp μ hF ∈ K μ :=
  Submodule.le_topologicalClosure _ ⟨F, hF, MemLp.coeFn_toLp _⟩

theorem inner_gradLp {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {F : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) (y : Lp (Ev ι N) 2 μ) :
    ⟪gradLp μ hF, y⟫ = ∫ U, HS.gradPair F U (vrec (y : (ι → SU N) → Ev ι N) U) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_vemb (Lib.Haar.memLp_of_continuous (Lib.Haar.continuous_grad hF) μ 2))]
    with U h
  rw [Lib.Haar.gradPair_eq hF]
  unfold gradLp
  rw [h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [RCLike.inner_apply, conj_trivial, vemb_apply, Lib.Haar.cmp_grad hF,
    show Lib.Haar.cmp (vrec (y : (ι → SU N) → Ev ι N) U) c = y U c from Lib.Haar.cmp_sum_smul _ c, mul_comm]

/-- A field orthogonal to the gradients has divergence `0`. -/
theorem isDiv_orth {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {y : Lp (Ev ι N) 2 μ}
    (hy : y ∈ (K μ)ᗮ) : HS.IsDivergence μ (vrec (y : (ι → SU N) → Ev ι N)) 0 := by
  refine ⟨memLp_vrec (Lp.memLp y), MemLp.zero, fun F hF => ?_⟩
  rw [← inner_gradLp hF y, Submodule.inner_right_of_mem_orthogonal (gradLp_mem hF) hy]
  simp only [Pi.zero_apply, mul_zero, integral_zero]

/-- `d∂u = 0`. -/
theorem isExt_grad {u : (ι → SU N) → ℝ} (hu : HS.IsSmooth u) :
    HS.IsExtDeriv (HS.grad u) 0 := by
  have hs : ∀ a, HS.IsSmooth (Lib.Haar.xc (HS.grad u) a) := fun a => by
    have : Lib.Haar.xc (HS.grad u) a = Lib.Haar.vD u a := funext fun U => Lib.Haar.cmp_grad hu U a
    rw [this]
    exact Lib.Haar.isSmooth_vD hu a
  have h := Lib.Haar.isExtDeriv_dX hs
  have h0 : Lib.Haar.dX (HS.grad u) = 0 := funext fun U => funext fun a => funext fun b => Lib.Haar.dX_grad hu U a b
  rwa [h0] at h

/-- A field in the closure of the gradients has exterior derivative `0` (part (a)). -/
theorem isExt_K {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (hμ : HS.IsLaw μ)
    {k : Lp (Ev ι N) 2 μ} (hk : k ∈ K μ) :
    HS.IsExtDeriv (vrec (k : (ι → SU N) → Ev ι N)) 0 := by
  have hk' : k ∈ closure (K0 μ : Set (Lp (Ev ι N) 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hk
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hk'
  choose u hu hxu using hx
  have hconv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim
  have cX : Tendsto (fun n => eLpNorm (HS.grad (u n) - vrec (k : (ι → SU N) → Ev ι N)) 2 μ)
      atTop (𝓝 0) :=
    Lib.Haar.tendsto_of_le_eLpNorm (fun n => by
      filter_upwards [hxu n] with U h
      calc ‖(HS.grad (u n) - vrec (k : (ι → SU N) → Ev ι N)) U‖
          ≤ ‖vemb (HS.grad (u n) - vrec (k : (ι → SU N) → Ev ι N)) U‖ := norm_le_vemb _ U
        _ = ‖(⇑(x n) - ⇑k) U‖ := by rw [vemb_sub, vemb_vrec, Pi.sub_apply, h]) hconv
  have cG : Tendsto (fun _ : ℕ => eLpNorm ((0 : (ι → SU N) → HS.TwoForm ι N) - 0) 2 μ) atTop
      (𝓝 0) := by
    simp only [sub_zero, eLpNorm_zero, tendsto_const_nhds]
  exact (Lib.Haar.closed_part N ι μ hμ).2 (fun n => HS.grad (u n)) (fun _ => 0) _ 0
    (fun n => isExt_grad (hu n)) (fun _ => MemLp.zero) (memLp_vrec (Lp.memLp k)) MemLp.zero cX cG

end YMFlow.M2.Proofs.HSForm
