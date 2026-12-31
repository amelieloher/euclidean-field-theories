module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Real.Basic
public import YMFlow.Lib.Laplace.RQ5
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Haar.RZ1
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart06
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import YMFlow.Lib.Ward.Ward06
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import YMFlow.Lib.Laplace.RQ17
public import Mathlib.MeasureTheory.Function.Jacobian
public import YMFlow.Lib.Laplace.RQ8
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Critical.Critical07
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Taylor.PJ1
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Poly.PJ3
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import YMFlow.Lib.Laplace.RQ16

/-!
# YMFlow.Lib.Laplace.RY1

Library subject `Laplace`: shared declarations and the proof
declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.VacuumGraphs.DetAlg`
- `YMFlow.M3.Proofs.VacuumGraphs.Frozen`
- `YMFlow.M3.Proofs.VacuumGraphs.Gam`
- `YMFlow.M3.Proofs.VacuumGraphs.GamD`
- `YMFlow.M3.Proofs.VacuumGraphs.TreeSq`
- `YMFlow.M3.Proofs.VacuumGraphs.KGauge`
- `YMFlow.M3.Proofs.VacuumGraphs.KProj`
- `YMFlow.M3.Proofs.VacuumGraphs.Coords`
- `YMFlow.M3.Proofs.VacuumGraphs.Xi`
- `YMFlow.M3.Proofs.VacuumGraphs.ChiD`
- `YMFlow.M3.Proofs.VacuumGraphs.ChiA`
- `YMFlow.M3.Proofs.VacuumGraphs.Chart`
- `YMFlow.M3.Proofs.VacuumGraphs.VSmooth`
- `YMFlow.M3.Proofs.VacuumGraphs.WT`
- `YMFlow.M3.Proofs.VacuumGraphs.HessPhi`
- `YMFlow.M3.Proofs.VacuumGraphs.Abs`
- `YMFlow.M3.Proofs.VacuumGraphs.Transport`
- `YMFlow.M3.Proofs.VacuumGraphs.Ident`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.VacuumGraphs.DetAlg`
section

namespace YMFlow.Lib.Laplace
open Matrix

variable {E G F C : Type} [Fintype E] [Fintype G] [Fintype F] [Fintype C] [DecidableEq E] [DecidableEq G]
  [DecidableEq F] [DecidableEq C]

/-- The determinant of a matrix with the columns `G ⊕ F`, read through `e : E ≃ G ⊕ F`. -/
def dt (e : E ≃ G ⊕ F) (M : Matrix E (G ⊕ F) ℝ) : ℝ := (M.submatrix id e).det

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Frozen`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Laplace Metric Set Filter Topology

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem hasFDerivAt_frozen (B₀ : P) (x : E × P) :
    HasFDerivAt (fun x : E × P => (x.1, B₀)) ((ContinuousLinearMap.fst ℝ E P).prod 0) x :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk (hasFDerivAt_const B₀ x)

theorem pd1_frozen {φ : E × P → ℝ} (hφ : Differentiable ℝ φ) (B₀ : P) (x : E × P) :
    pd1 (fun x : E × P => φ (x.1, B₀)) x = pd1 φ (x.1, B₀) := by
  have h := ((hφ (x.1, B₀)).hasFDerivAt).comp x (hasFDerivAt_frozen B₀ x)
  unfold pd1
  rw [show (fun x : E × P => φ (x.1, B₀)) = φ ∘ fun x : E × P => (x.1, B₀) from rfl, h.fderiv]
  exact ContinuousLinearMap.ext fun v => by simp

variable {ι : Type} [Fintype ι] [FiniteDimensional ℝ P]
  {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι}
  {A : EuclideanSpace ℝ ι × P × ℝ → ℝ} {R Kc : Set (EuclideanSpace ℝ ι)} {r₀ r₁ ρ lam : ℝ}

omit [FiniteDimensional ℝ P] in
/-- **The critical point in `K` is `c(B)`** (convexity). -/
theorem lapSetup_crit_unique (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hB : B ∈ closedBall (0 : P) r₁)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ Kc) (hcrit : pd1 φ (y, B) = 0) : y = c B := by
  set v := c B - y
  have hcK : c B ∈ Kc := h.hRK (h.hball B hB (mem_closedBall_self h.hρ.le))
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, y + τ • v ∈ Kc := fun τ hτ => by
    have := h.hKcv hy hcK (sub_nonneg.2 hτ.2) hτ.1 (by ring : (1 - τ) + τ = 1)
    convert this using 1
    simp only [v, smul_sub]
    module
  set g : ℝ → ℝ := fun τ => pd1 φ (y + τ • v, B) v
  have hg : ∀ τ, HasDerivAt g (pd2 φ (y + τ • v, B) v v) τ := fun τ => by
    have h1 : HasDerivAt (fun τ : ℝ => y + τ • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add y
    have h2 := (hasFDerivAt_pd2 h.hφ B (y + τ • v)).comp_hasDerivAt τ h1
    have h3 := h2.clm_apply (hasDerivAt_const τ v)
    simpa using h3
  obtain ⟨τ, hτ, hτd⟩ := exists_hasDerivAt_eq_slope g (fun τ => pd2 φ (y + τ • v, B) v v) zero_lt_one
    (fun τ _ => (hg τ).continuousAt.continuousWithinAt) (fun τ _ => hg τ)
  have hg0 : g 0 = 0 := by simp [g, hcrit]
  have hg1 : g 1 = 0 := by
    simp only [g, one_smul, v, add_sub_cancel]
    rw [h.crit B hB]; rfl
  rw [hg0, hg1] at hτd
  simp only [sub_self, zero_div] at hτd
  have hc := h.conv B hB _ (hseg τ ⟨hτ.1.le, hτ.2.le⟩) v
  rw [hτd] at hc
  have hv : ‖v‖ ^ 2 ≤ 0 := by nlinarith [h.hlam, sq_nonneg ‖v‖]
  have : v = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg v])
  exact (sub_eq_zero.1 this).symm

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Gam`
section

namespace YMFlow.Lib.Laplace
open YMFlow

variable {N : ℕ} {L : ℕ+} (U : Field (Torus L) (SU N))

/-- The group element whose logarithm is `(Γ_g X)_e`. -/
def garg (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N)) (e : Link (Torus L)) : SU N :=
  gaugeAct g (expMul X U) e * (U e)⁻¹

/-- **`Γ_g(X)`**, the gauge action in the chart `X ↦ exp(X)U`. -/
def gam (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) :=
  fun e => logSU (garg U g X e)

/-- The gauge transformation `exp(-ψ)`. -/
def gexp (ψ : Pt (Torus L) → Lie N) : Gauge (Torus L) N := fun x => expSU (-ψ x)

theorem garg_eq (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    garg U g X e = g e.1 * expSU (X e) * U e * (g e.tgt)⁻¹ * (U e)⁻¹ := by
  simp only [garg, gaugeAct, expMul, mul_assoc]

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.GamD`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (Bg Og contDiffAt_lgam lgam)
open YMFlow Filter Topology Set
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

theorem one_mem_Og : (1 : SU N) ∈ Og N := by
  refine ⟨mem_interior_iff_mem_nhds.2 YMFlow.Lib.Ward.eventually_expSU_logSU', ?_⟩
  simp

theorem zero_mem_Bg : (0 : Lie N) ∈ Bg N := by
  refine ⟨mem_interior_iff_mem_nhds.2 YMFlow.Lib.SUChart.eventually_logSU_expSU, ?_⟩
  show expSU 0 ∈ Og N
  rw [YMFlow.Lib.SUChart.expSU_zero']
  exact one_mem_Og

variable {L : ℕ+} (U : Field (Torus L) (SU N))

theorem gam_apply (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    gam U g X e = lgam (g e.1) (U e * (g e.tgt)⁻¹ * (U e)⁻¹) (X e) := by
  simp only [gam, lgam, garg_eq, mul_assoc]

/-- **The derivative of `Γ_g` is block diagonal.** -/
theorem hasFDerivAt_gam (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N)) (h : ∀ e, garg U g X e ∈ Og N) :
    HasFDerivAt (gam U g) (ContinuousLinearMap.pi fun e =>
      (fderiv ℝ (lgam (g e.1) (U e * (g e.tgt)⁻¹ * (U e)⁻¹)) (X e)).comp (ContinuousLinearMap.proj e)) X := by
  refine hasFDerivAt_pi.2 fun e => ?_
  have h' : g e.1 * expSU (X e) * (U e * (g e.tgt)⁻¹ * (U e)⁻¹) ∈ Og N := by
    have := h e; rwa [garg_eq, mul_assoc (g e.1 * expSU (X e)), mul_assoc (g e.1 * expSU (X e))] at this
  have hd := ((contDiffAt_lgam h').differentiableAt (by simp)).hasFDerivAt
  have e1 : (fun X' : Field (Torus L) (Lie N) => gam U g X' e) =
      (lgam (g e.1) (U e * (g e.tgt)⁻¹ * (U e)⁻¹)) ∘ fun X' => X' e := by
    funext X'; simp only [Function.comp, gam_apply]
  rw [e1]
  exact hd.comp X (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e).hasFDerivAt

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.TreeSq`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (jMat)
open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+}

/-- The internal gauge labels (the point is not coarse). -/
abbrev IntLab (b : ℕ) (L : ℕ+) (N : ℕ) : Type := {φ : GLabT L N // ¬ InCoarseT b φ.1}

/-- The matrix of `𝒟_U(A)` from the internal gauge labels to the field labels. -/
def dMat (b : ℕ) (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) :
    Matrix (FLabT L N) (IntLab b L N) ℝ := fun i φ => gaugeDKer U A i φ.1

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.KGauge`
section

namespace YMFlow.Lib.Laplace
open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} {TT : Type}

/-- The components of the target. -/
abbrev Comp (tg : GaugeTarget (Torus L) N TT) : Type := {τ : TT // tg.comp τ}

/-- The matrix of `𝔨_U` on the components. -/
def kMat (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (U : Field (Torus L) (SU N)) :
    Matrix (Comp tg) (FLabT L N) ℝ := fun τ i => G.k U τ.1 i

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.KProj`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (jMat)
open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} {TT : Type}
variable {tg : GaugeTarget (Torus L) N TT} {G : GaugeKernels (Torus L) N TT} {U : Field (Torus L) (SU N)}

/-- The matrix of `Π_𝔨`. -/
def projMat (b : ℕ) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
    (U : Field (Torus L) (SU N)) : Matrix (FLabT L N) (FLabT L N) ℝ := fun i j => gaugeProjT tg G b U i j

/-- `L = Π_𝔨 j`. -/
def lMat (b : ℕ) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
    (U : Field (Torus L) (SU N)) : Matrix (FLabT L N) (FreeLinkT b L N) ℝ := projMat b tg G U * jMat b L N

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Coords`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (crdE jMat jfld)
open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

/-- The internal gauge function with the coordinates `a`. -/
def gfld (b : ℕ) (L : ℕ+) (N : ℕ) : (IntLab b L N → ℝ) →ₗ[ℝ] (Pt (Torus L) → Lie N) where
  toFun a x := if h : ¬ InCoarseT b x then ∑ α, a ⟨(x, α), h⟩ • lieBasis N α else 0
  map_add' a a' := by
    funext x; by_cases h : InCoarseT b x
    · simp [h]
    · simp [h, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    funext x; by_cases h : InCoarseT b x
    · simp [h]
    · simp [h, Finset.smul_sum, smul_smul]

/-- The field `Π_𝔨 j w`. -/
def lfld (b : ℕ) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (U : Field (Torus L) (SU N)) :
    (FreeLinkT b L N → ℝ) →ₗ[ℝ] Field (Torus L) (Lie N) :=
  crdE.symm.toLinearMap ∘ₗ Matrix.toLin' (lMat b tg G U)

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Xi`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (crdE jMat jfld)
open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} (U : Field (Torus L) (SU N))

theorem crdE_jfld (w : FreeLinkT b L N → ℝ) : crdE (jfld b L N w) = jMat b L N *ᵥ w := by
  simp [jfld, Matrix.toLin'_apply]

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.ChiD`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (jMat jfld)
open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

theorem jfld_tree (w : FreeLinkT b L N → ℝ) {e : Link (Torus L)} (he : inTreeT b e) : jfld b L N w e = 0 := by
  show ∑ α, (jMat b L N *ᵥ w) (e, α) • lieBasis N α = 0
  refine Finset.sum_eq_zero fun α _ => ?_
  have : (jMat b L N *ᵥ w) (e, α) = 0 := by
    simp only [mulVec, dotProduct, jMat]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [if_neg (fun h' => f.2 (by rw [← h']; exact he)), zero_mul]
  rw [this, zero_smul]

variable (U : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
  (Λ : Field (Torus L) (Lie N) → (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ))

/-- The gauge coordinates `φ(t)`. -/
def phT (t : FreeLinkT b L N → ℝ) : IntLab b L N → ℝ := (Λ (lfld b tg G U t)).1

/-- The free coordinates `w(t)` of the gauge-fixed field. -/
def wT (t : FreeLinkT b L N → ℝ) : FreeLinkT b L N → ℝ := (Λ (lfld b tg G U t)).2

/-- The gauge transformation `g(t) = exp(φ(t))`. -/
def gT (t : FreeLinkT b L N → ℝ) : Gauge (Torus L) N := gexp (-(gfld b L N (phT U tg G Λ t)))

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.ChiA`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (Aabs Bg J_Aabs J_lgam Og Om cFE cFE_apply contDiffAt_lgam expSU_logSU_of_Og jfld lgam pmap)
open YMFlow Filter Topology Set Metric Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} (U : Field (Torus L) (SU N))

theorem det_fderiv_gam (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N)) (h : ∀ e, garg U g X e ∈ Og N) :
    (fderiv ℝ (gam U g) X).det = ∏ e, (fderiv ℝ (lgam (g e.1) (U e * (g e.tgt)⁻¹ * (U e)⁻¹)) (X e)).det := by
  rw [(hasFDerivAt_gam U g X h).fderiv, ContinuousLinearMap.det_pi]

/-- **`Π_e J((Γ_g X)_e) |det DΓ_g(X)| = Π_e J(X_e)`.** -/
theorem J_gam (H : HaarChart N) (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N))
    (h : ∀ e, garg U g X e ∈ Og N) (hO : ∀ e, X e ∈ Om H (g e.1) (U e * (g e.tgt)⁻¹ * (U e)⁻¹)) :
    (∏ e, H.J (gam U g X e)) * |(fderiv ℝ (gam U g) X).det| = ∏ e, H.J (X e) := by
  rw [det_fderiv_gam U g X h, Finset.abs_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by rw [gam_apply]; exact J_lgam H _ _ (hO e)

theorem mem_Om_gam (H : HaarChart N) {g : Gauge (Torus L) N} {X : Field (Torus L) (Lie N)} {e : Link (Torus L)}
    (h1 : X e ∈ Bg N) (h2 : ‖X e‖ < H.r) (h3 : garg U g X e ∈ Og N) (h4 : ‖gam U g X e‖ < H.r) :
    X e ∈ Om H (g e.1) (U e * (g e.tgt)⁻¹ * (U e)⁻¹) := by
  refine ⟨h1, mem_ball_zero_iff.2 h2, ?_, ?_⟩
  · rw [garg_eq] at h3; simpa only [mul_assoc] using h3
  · rw [← gam_apply]; exact mem_ball_zero_iff.2 h4

theorem contDiffAt_pmap {Z : FreeT b L → Lie N} (h : ∀ f, 1 * expSU (Z f) * U f.1 ∈ Og N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pmap U) Z := by
  refine contDiffAt_pi.2 fun f => ?_
  exact (contDiffAt_lgam (h f)).comp Z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FreeT b L => Lie N) f).contDiff.contDiffAt

theorem contDiffAt_Aabs {w : FreeLinkT b L N → ℝ} (h : ∀ f : FreeT b L, 1 * expSU (jfld b L N w f.1) * U f.1 ∈ Og N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Aabs (b := b) U) w := by
  have h' : ∀ f, 1 * expSU (cFE b L N w f) * U f.1 ∈ Og N := fun f => by rw [cFE_apply]; exact h f
  set cC := LinearMap.toContinuousLinearMap (cFE b L N).toLinearMap
  set cS := LinearMap.toContinuousLinearMap ((cFE b L N).symm.toLinearMap)
  have e : Aabs (b := b) U = cS ∘ pmap U ∘ cC := by funext w; rfl
  rw [e]
  exact cS.contDiff.contDiffAt.comp w ((contDiffAt_pmap U h').comp w cC.contDiff.contDiffAt)

theorem jfld_Aabs (hU : ∀ e, inTreeT b e → U e = 1) (w : FreeLinkT b L N → ℝ) (e : Link (Torus L)) :
    jfld b L N (Aabs U w) e = lgam 1 (U e) (jfld b L N w e) := by
  by_cases he : inTreeT b e
  · rw [jfld_tree _ he, jfld_tree _ he, hU e he, lgam, YMFlow.Lib.SUChart.expSU_zero', mul_one, mul_one,
      YMFlow.Lib.SUChart.logSU_one]
  · rw [← cFE_apply (f := ⟨e, he⟩), Aabs, LinearEquiv.apply_symm_apply, pmap, cFE_apply]

theorem expField_jfld_Aabs (hU : ∀ e, inTreeT b e → U e = 1) (w : FreeLinkT b L N → ℝ)
    (h : ∀ e, 1 * expSU (jfld b L N w e) * U e ∈ Og N) :
    expField (jfld b L N (Aabs U w)) = expMul (jfld b L N w) U := by
  funext e
  rw [expField, jfld_Aabs U hU, lgam, expSU_logSU_of_Og (h e), one_mul]
  rfl

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Chart`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (Aabs Bg J_Aabs Og jMat jfld lgam)
open YMFlow Filter Topology Set Metric Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} {TT : Type}
variable {U : Field (Torus L) (SU N)} {tg : GaugeTarget (Torus L) N TT} {G : GaugeKernels (Torus L) N TT}
  {Λ : Field (Torus L) (Lie N) → (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)}

theorem prod_J_split (H : HaarChart N) (w : FreeLinkT b L N → ℝ) :
    ∏ e, H.J (jfld b L N w e) =
      H.J 0 ^ Fintype.card {e : Link (Torus L) // inTreeT b e} * ∏ f : FreeT b L, H.J (jfld b L N w f.1) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => inTreeT b e)]
  congr 1
  rw [Finset.prod_congr rfl fun (e : {e // inTreeT b e}) _ => by rw [jfld_tree w e.2], Finset.prod_const,
    Finset.card_univ]

/-- The Jacobian identity at a point. -/
theorem jac_point (H : HaarChart N) [Fintype (Comp tg)] (σ : IntLab b L N ≃ Comp tg)
    (e : FLabT L N ≃ IntLab b L N ⊕ FreeLinkT b L N) {c₁ : ℝ}
    (hc₁e : ∀ A : Field (Torus L) (Lie N),
      |dt e (fromCols (dMat b U A) (lMat b tg G U))| = c₁ * |((kMat tg G U * dMat b U A).submatrix σ id).det|)
    {t : FreeLinkT b L N → ℝ} (hw : DifferentiableAt ℝ (wT U tg G Λ) t)
    (hR1 : gam U (gT U tg G Λ t) (lfld b tg G U t) = jfld b L N (wT U tg G Λ t))
    (a6 : ∀ e, garg U (gT U tg G Λ t) (lfld b tg G U t) e ∈ Og N) (a3 : ∀ e, lfld b tg G U t e ∈ Bg N)
    (hdet : |(fderiv ℝ (gam U (gT U tg G Λ t)) (lfld b tg G U t)).det| *
          |dt e (fromCols (dMat b U (lfld b tg G U t)) (lMat b tg G U))| =
        |dt e (fromCols (dMat b U 0) (jMat b L N))| * |(fderiv ℝ (wT U tg G Λ) t).det|)
    (a4 : ∀ e, jfld b L N (wT U tg G Λ t) e ∈ Bg N) (E1 : ∀ e, ‖lfld b tg G U t e‖ < H.r)
    (E2 : ∀ e, ‖jfld b L N (wT U tg G Λ t) e‖ < H.r)
    (E4 : ∀ e, 1 * expSU (jfld b L N (wT U tg G Λ t) e) * U e ∈ Og N)
    (E5 : ∀ e, ‖lgam 1 (U e) (jfld b L N (wT U tg G Λ t) e)‖ < H.r) :
    H.J 0 ^ Fintype.card {e : Link (Torus L) // inTreeT b e} * |dt e (fromCols (dMat b U 0) (jMat b L N))| *
      ((∏ f : FreeT b L, H.J (jfld b L N (Aabs U (wT U tg G Λ t)) f.1)) *
        |(fderiv ℝ (Aabs (b := b) U ∘ wT U tg G Λ) t).det|) =
      c₁ * ((∏ e, H.J (lfld b tg G U t e)) *
        |((kMat tg G U * dMat b U (lfld b tg G U t)).submatrix σ id).det|) := by
  set w := wT U tg G Λ t
  set X₀ := lfld b tg G U t
  set g := gT U tg G Λ t
  have hJQ : (∏ e, H.J (jfld b L N w e)) * |(fderiv ℝ (gam U g) X₀).det| = ∏ e, H.J (X₀ e) := by
    rw [← hR1]
    exact J_gam U H g X₀ a6 fun e => mem_Om_gam U H (a3 e) (E1 e) (a6 e) (by rw [hR1]; exact E2 e)
  have hJA := J_Aabs U H (w := w) fun f => ⟨a4 f.1, mem_ball_zero_iff.2 (E2 f.1), E4 f.1,
    mem_ball_zero_iff.2 (E5 f.1)⟩
  have hA : DifferentiableAt ℝ (Aabs (b := b) U) w :=
    (contDiffAt_Aabs U fun f => E4 f.1).differentiableAt (by simp)
  have hY : (fderiv ℝ (Aabs (b := b) U ∘ wT U tg G Λ) t).det =
      (fderiv ℝ (Aabs (b := b) U) w).det * (fderiv ℝ (wT U tg G Λ) t).det := by
    rw [fderiv_comp t hA hw]
    exact LinearMap.det_comp _ _
  set T := Fintype.card {e : Link (Torus L) // inTreeT b e}
  set d₀ := |dt e (fromCols (dMat b U 0) (jMat b L N))|
  calc H.J 0 ^ T * d₀ * ((∏ f : FreeT b L, H.J (jfld b L N (Aabs U w) f.1)) *
        |(fderiv ℝ (Aabs (b := b) U ∘ wT U tg G Λ) t).det|)
      = H.J 0 ^ T * d₀ * ((∏ f : FreeT b L, H.J (jfld b L N (Aabs U w) f.1)) *
          |(fderiv ℝ (Aabs (b := b) U) w).det|) * |(fderiv ℝ (wT U tg G Λ) t).det| := by
        rw [hY, abs_mul]; ring
    _ = (H.J 0 ^ T * ∏ f : FreeT b L, H.J (jfld b L N w f.1)) * (d₀ * |(fderiv ℝ (wT U tg G Λ) t).det|) := by
        rw [hJA]; ring
    _ = (∏ e, H.J (jfld b L N w e)) * (|(fderiv ℝ (gam U g) X₀).det| *
          |dt e (fromCols (dMat b U X₀) (lMat b tg G U))|) := by
        rw [prod_J_split, hdet]
    _ = ((∏ e, H.J (jfld b L N w e)) * |(fderiv ℝ (gam U g) X₀).det|) *
          |dt e (fromCols (dMat b U X₀) (lMat b tg G U))| := by ring
    _ = _ := by rw [hJQ, hc₁e]; ring

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.VSmooth`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (Og continuous_mulExp isOpen_Og)
open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

theorem eventually_Og_mul (U : Field (Torus L) (SU N)) (hU : ∀ e, U e ∈ Og N) :
    ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)), ∀ e, 1 * expSU (A e) * U e ∈ Og N := by
  refine eventually_all.2 fun e => ?_
  have hc : Continuous fun A : Field (Torus L) (Lie N) => 1 * expSU (A e) * U e :=
    (continuous_mulExp 1 (U e)).comp (continuous_apply e)
  refine hc.continuousAt.eventually_mem (isOpen_Og.mem_nhds ?_)
  show 1 * expSU (0 : Lie N) * U e ∈ Og N
  rw [YMFlow.Lib.SUChart.expSU_zero', one_mul, one_mul]
  exact hU e

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.WT`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (crdE jMat jfld)
open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} {TT : Type}

theorem jfld_single (p : FreeLinkT b L N) :
    jfld b L N (Pi.single p 1) = atLink p.1.1 (lieBasis N p.1.2) := by
  apply crdE.injective
  rw [crdE_jfld]
  funext i
  rw [mulVec_single_one]
  simp only [jMat, Matrix.col_apply, crdE, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, atLink]
  by_cases h : i = p.1
  · subst h
    simp
  · rw [if_neg h]
    by_cases he : i.1 = p.1.1
    · rw [he, Pi.single_eq_same]
      have hα : i.2 ≠ p.1.2 := fun hα => h (Prod.ext he hα)
      exact ((lieBasis N).orthonormal.2 hα).symm
    · rw [Pi.single_eq_of_ne he, inner_zero_right]

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.HessPhi`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (jfld)
open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

theorem jfld_eq_sum (v : FreeLinkT b L N → ℝ) :
    jfld b L N v = ∑ p, v p • atLink p.1.1 (lieBasis N p.1.2) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : FreeLinkT b L N → ℝ) = v p • Pi.single p 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, jfld_single]

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Abs`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (Aabs J_Aabs Og Om jfld lgam)
open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ}

variable (U : Field (Torus L) (SU N))

theorem jfld_Aabs_zero (hU : ∀ e, inTreeT b e → U e = 1) :
    jfld b L N (Aabs (b := b) U 0) = fun e => logSU (U e) := by
  funext e
  rw [jfld_Aabs U hU, map_zero, Pi.zero_apply, lgam, YMFlow.Lib.SUChart.expSU_zero', mul_one, one_mul]

variable {U}

/-- **`det DÂ(0) ≠ 0`**. -/
theorem det_fderiv_Aabs_ne (H : HaarChart N) (hUO : ∀ e, U e ∈ Og N)
    (hUr : ∀ e, ‖logSU (U e)‖ < H.r) : (fderiv ℝ (Aabs (b := b) U) 0).det ≠ 0 := by
  have hO : ∀ f : FreeT b L, jfld b L N 0 f.1 ∈ Om H 1 (U f.1) := fun f => by
    rw [map_zero, Pi.zero_apply]
    refine ⟨zero_mem_Bg, Metric.mem_ball_self H.r_pos, ?_, ?_⟩
    · rw [YMFlow.Lib.SUChart.expSU_zero', one_mul, one_mul]; exact hUO f.1
    · rw [lgam, YMFlow.Lib.SUChart.expSU_zero', one_mul, one_mul, mem_ball_zero_iff]; exact hUr f.1
  have h := J_Aabs U H hO
  have hpos : 0 < ∏ f : FreeT b L, H.J (jfld b L N 0 f.1) := Finset.prod_pos fun f _ => by
    rw [map_zero, Pi.zero_apply]; exact H.J_pos 0 (Metric.mem_ball_self H.r_pos)
  intro h0
  rw [h0, abs_zero, mul_zero] at h
  exact hpos.ne h

theorem isUnit_fderiv_Aabs (H : HaarChart N) (hUO : ∀ e, U e ∈ Og N)
    (hUr : ∀ e, ‖logSU (U e)‖ < H.r) :
    IsUnit ((fderiv ℝ (Aabs (b := b) U) 0 : (FreeLinkT b L N → ℝ) →ₗ[ℝ] (FreeLinkT b L N → ℝ))) :=
  (LinearMap.isUnit_iff_isUnit_det _).2 (det_fderiv_Aabs_ne H hUO hUr).isUnit

theorem eventually_Aabs (hU : ∀ e, inTreeT b e → U e = 1) (hUO : ∀ e, U e ∈ Og N) :
    ∀ᶠ w in 𝓝 (0 : FreeLinkT b L N → ℝ), (∀ e, 1 * expSU (jfld b L N w e) * U e ∈ Og N) ∧
      expField (jfld b L N (Aabs U w)) = expMul (jfld b L N w) U := by
  have hj : Tendsto (jfld b L N) (𝓝 0) (𝓝 0) := by
    have := (LinearMap.toContinuousLinearMap (jfld b L N)).continuous.tendsto 0
    rwa [map_zero] at this
  filter_upwards [hj.eventually (eventually_Og_mul U hUO)] with w hw
  exact ⟨hw, expField_jfld_Aabs U hU w hw⟩

/-- **Criticality in the absolute chart.** For `F` on fine fields, `F(e^{j w}U)` critical at `0` gives
`F(exp(j ·))` critical at `Â(0)`. -/
theorem fderiv_abs_zero (H : HaarChart N) (hU : ∀ e, inTreeT b e → U e = 1) (hUO : ∀ e, U e ∈ Og N)
    (hUr : ∀ e, ‖logSU (U e)‖ < H.r) (F : Field (Torus L) (SU N) → ℝ)
    (hFa : DifferentiableAt ℝ (fun w => F (expField (jfld b L N w))) (Aabs U 0))
    (hcrit : fderiv ℝ (fun w => F (expMul (jfld b L N w) U)) 0 = 0) :
    fderiv ℝ (fun w => F (expField (jfld b L N w))) (Aabs U 0) = 0 := by
  have hA : DifferentiableAt ℝ (Aabs (b := b) U) 0 := by
    refine (contDiffAt_Aabs U fun f => ?_).differentiableAt (by simp)
    rw [map_zero, Pi.zero_apply, YMFlow.Lib.SUChart.expSU_zero', one_mul, one_mul]; exact hUO f.1
  have hev : ((fun w => F (expField (jfld b L N w))) ∘ Aabs U) =ᶠ[𝓝 0]
      fun w => F (expMul (jfld b L N w) U) :=
    (eventually_Aabs hU hUO).mono fun w hw => by simp only [Function.comp_apply, hw.2]
  have h1 := fderiv_comp (0 : FreeLinkT b L N → ℝ) hFa hA
  rw [hev.fderiv_eq, hcrit] at h1
  have hs := ((Module.End.isUnit_iff _).1 (isUnit_fderiv_Aabs (L := L) (b := b) H hUO hUr)).2
  ext v
  obtain ⟨u, rfl⟩ := hs v
  have := congrArg (fun T => T u) h1
  simp only [_root_.zero_apply, ContinuousLinearMap.comp_apply] at this
  rw [_root_.zero_apply]
  exact this.symm

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Transport`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (jfld)
open YMFlow MeasureTheory Filter Topology Set
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ}

/-- The transport as a measurable equivalence. -/
def Tme (b : ℕ) (L : ℕ+) (N : ℕ) :
    EuclideanSpace ℝ (FreeT b L × LieIdx N) ≃ᵐ (FreeLinkT b L N → ℝ) :=
  (MeasurableEquiv.toLp 2 (FreeT b L × LieIdx N → ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (YMFlow.Lib.Laplace.freeEquiv b L N).symm)

theorem Tme_apply (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (p : FreeLinkT b L N) :
    Tme b L N y p = y.ofLp (YMFlow.Lib.Laplace.freeEquiv b L N p) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
    (YMFlow.Lib.Laplace.freeEquiv b L N).symm y.ofLp (YMFlow.Lib.Laplace.freeEquiv b L N p)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- **`j (T y) = extL y`**. -/
theorem jfld_Tme (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    jfld b L N (Tme b L N y) = YMFlow.Lib.Laplace.extL b L y := by
  rw [jfld_eq_sum, YMFlow.Lib.Laplace.extL_eq_sum]
  rw [← (YMFlow.Lib.Laplace.freeEquiv b L N).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Tme_apply]
  rfl

end YMFlow.Lib.Laplace

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Ident`
section

namespace YMFlow.Lib.Laplace
open YMFlow.Lib.Haar (Aabs Og jfld)
open YMFlow YMFlow.Lib.Laplace Metric Set Filter Topology
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ}

/-- The transport as a continuous linear map. -/
def TmeL (b : ℕ) (L : ℕ+) (N : ℕ) : EuclideanSpace ℝ (FreeT b L × LieIdx N) →L[ℝ] (FreeLinkT b L N → ℝ) :=
  ContinuousLinearMap.pi fun p => EuclideanSpace.proj (freeEquiv b L N p)

theorem coe_TmeL : ⇑(TmeL b L N) = ⇑(Tme b L N) := funext fun y => funext fun p => by
  rw [Tme_apply]; rfl

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ+}

/-- **`y₀ = T⁻¹(Â(0))` is critical for `phiT(·, B)`.** -/
theorem pd1_phiT_eq_zero (H : HaarChart N) (θ : ContDiffBump (0 : Lie N))
    {U : Field (Torus (K.fineSide Lc)) (SU N)} (B : Field (Torus Lc) (Lie N))
    (hU : ∀ e, inTreeT K.b e → U e = 1) (hUO : ∀ e, U e ∈ YMFlow.Lib.Haar.Og N)
    (hUr : ∀ e, ‖logSU (U e)‖ < H.r) (hθ : ∀ e, ‖logSU (U e)‖ < θ.rIn)
    (hFa : DifferentiableAt ℝ (fun w => torusPhi K W0 (expField (jfld K.b (K.fineSide Lc) N w)) (expField B))
      (Aabs (b := K.b) U 0))
    (hcrit : fderiv ℝ (fun w => torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N w) U) (expField B)) 0 = 0)
    (hφ : Differentiable ℝ (phiT K W0 Lc θ)) :
    pd1 (phiT K W0 Lc θ) ((Tme K.b (K.fineSide Lc) N).symm (Aabs (b := K.b) U 0), B) = 0 := by
  set y₀ := (Tme K.b (K.fineSide Lc) N).symm (Aabs (b := K.b) U 0)
  have hy0 : Tme K.b (K.fineSide Lc) N y₀ = Aabs (b := K.b) U 0 := MeasurableEquiv.apply_symm_apply _ _
  have hext : extL K.b (K.fineSide Lc) y₀ = fun e => logSU (U e) := by
    rw [← jfld_Tme, hy0, jfld_Aabs_zero U hU]
  rw [← pd1_frozen hφ B (y₀, B)]
  set G : (FreeLinkT K.b (K.fineSide Lc) N → ℝ) → ℝ :=
    fun w => torusPhi K W0 (expField (jfld K.b (K.fineSide Lc) N w)) (expField B)
  have hcut := prodCut_eventually_one (b := K.b) (L := K.fineSide Lc) θ (y := y₀)
    (fun f => by rw [hext]; exact hθ f.1)
  have hev : (fun x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N) =>
      phiT K W0 Lc θ (x.1, B)) =ᶠ[𝓝 (y₀, B)] fun x => (G ∘ TmeL K.b (K.fineSide Lc) N) x.1 := by
    have hc := (continuous_fst.tendsto (y₀, B)).eventually hcut
    filter_upwards [hc] with x hx
    simp only [phiT, hx, one_mul, Function.comp_apply, G, coe_TmeL, jfld_Tme]
    rw [YMFlow.Lib.Taylor.torusPhi_eq_Fphi]
  have hG0 : fderiv ℝ G (TmeL K.b (K.fineSide Lc) N y₀) = 0 := by
    rw [coe_TmeL, hy0]
    exact fderiv_abs_zero H hU hUO hUr (fun U' => torusPhi K W0 U' (expField B)) hFa hcrit
  have hGd : DifferentiableAt ℝ G (TmeL K.b (K.fineSide Lc) N y₀) := by rw [coe_TmeL, hy0]; exact hFa
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N) =>
      (G ∘ TmeL K.b (K.fineSide Lc) N) x.1)
      ((0 : (FreeLinkT K.b (K.fineSide Lc) N → ℝ) →L[ℝ] ℝ).comp
        ((TmeL K.b (K.fineSide Lc) N).comp (ContinuousLinearMap.fst ℝ _ _))) (y₀, B) := by
    have h1 := hGd.hasFDerivAt
    rw [hG0] at h1
    exact h1.comp (y₀, B) ((TmeL K.b (K.fineSide Lc) N).hasFDerivAt.comp (y₀, B) hasFDerivAt_fst)
  unfold pd1
  rw [hev.fderiv_eq, hd.fderiv]
  simp

/-- **The centre is `T⁻¹(Â(0))`.** -/
theorem cc_eq (H : HaarChart N) (θ : ContDiffBump (0 : Lie N))
    {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    {A : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N) × ℝ → ℝ}
    {R : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))} {a r₀ r₁ ρ lam : ℝ}
    (h : LapSetup (phiT K W0 Lc θ) cc A R (kcSet K.b (K.fineSide Lc) N a) r₀ r₁ ρ lam)
    {U : Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
    (hB : B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r₁)
    (hU : ∀ e, inTreeT K.b e → U e = 1) (hUO : ∀ e, U e ∈ YMFlow.Lib.Haar.Og N)
    (hUr : ∀ e, ‖logSU (U e)‖ < H.r) (hθ : ∀ e, ‖logSU (U e)‖ < θ.rIn) (ha : ∀ e, ‖logSU (U e)‖ ≤ a)
    (hFa : DifferentiableAt ℝ (fun w => torusPhi K W0 (expField (jfld K.b (K.fineSide Lc) N w)) (expField B))
      (Aabs (b := K.b) U 0))
    (hcrit : fderiv ℝ (fun w => torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N w) U) (expField B)) 0 = 0) :
    cc B = (Tme K.b (K.fineSide Lc) N).symm (Aabs (b := K.b) U 0) := by
  have hy0 : Tme K.b (K.fineSide Lc) N ((Tme K.b (K.fineSide Lc) N).symm (Aabs (b := K.b) U 0)) =
      Aabs (b := K.b) U 0 := MeasurableEquiv.apply_symm_apply _ _
  have hext : extL K.b (K.fineSide Lc) ((Tme K.b (K.fineSide Lc) N).symm (Aabs (b := K.b) U 0)) =
      fun e => logSU (U e) := by
    rw [← jfld_Tme, hy0, jfld_Aabs_zero U hU]
  refine (lapSetup_crit_unique h hB (fun f => ?_) ?_).symm
  · rw [hext]; exact ha f.1
  · exact pd1_phiT_eq_zero K W0 H θ B hU hUO hUr hθ hFa hcrit (h.hφ.differentiable (by simp))

end YMFlow.Lib.Laplace

end
