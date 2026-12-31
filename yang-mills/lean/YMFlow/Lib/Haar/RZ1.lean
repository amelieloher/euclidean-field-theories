module

public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Ward.Ward06
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Real.Basic
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart06
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import YMFlow.Lib.Laplace.RQ17

/-!
# YMFlow.Lib.Haar.RZ1

Library subject `Haar`: shared declarations (`VacuumGraphs.J_lgam`, `VacuumGraphs.J_Aabs`)
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.VacuumGraphs.GamD`
- `YMFlow.M3.Proofs.VacuumGraphs.LinkJac`
- `YMFlow.M3.Proofs.VacuumGraphs.TreeSq`
- `YMFlow.M3.Proofs.VacuumGraphs.Coords`
- `YMFlow.M3.Proofs.VacuumGraphs.JacAlg`
- `YMFlow.M3.Proofs.VacuumGraphs.ChiA`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.VacuumGraphs.GamD`
section

namespace YMFlow.Lib.Haar

open YMFlow Filter Topology Set
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- The open neighbourhood of `1` where `exp ∘ log = id` and `log` is smooth. -/
def Og (N : ℕ) : Set (SU N) :=
  interior {V : SU N | expSU (logSU V) = V} ∩ {V | ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1}

/-- The open neighbourhood of `0` where `log ∘ exp = id` and `exp` lands in `Og`. -/
def Bg (N : ℕ) : Set (Lie N) := interior {A : Lie N | logSU (expSU A) = A} ∩ expSU ⁻¹' Og N

theorem isOpen_Og : IsOpen (Og N) :=
  isOpen_interior.inter (isOpen_lt (continuous_norm.comp (continuous_subtype_val.sub continuous_const))
    continuous_const)

theorem isOpen_Bg : IsOpen (Bg N) :=
  isOpen_interior.inter (isOpen_Og.preimage YMFlow.Lib.SUChart.continuous_expSU)

theorem expSU_logSU_of_Og {V : SU N} (h : V ∈ Og N) : expSU (logSU V) = V := by
  have h' := interior_subset h.1
  exact h'

theorem logSU_expSU_of_Bg {A : Lie N} (h : A ∈ Bg N) : logSU (expSU A) = A := by
  have h' := interior_subset h.1
  exact h'

/-- `log(a e^Z c)`. -/
def lgam (a c : SU N) (Z : Lie N) : Lie N := logSU (a * expSU Z * c)

variable {L : ℕ+} (U : Field (Torus L) (SU N))

theorem contDiffAt_lgam {a c : SU N} {Z : Lie N} (h : a * expSU Z * c ∈ Og N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lgam a c) Z := by
  have e : lgam a c = fun Z => YMFlow.Lib.Misc.logG N
      ((a : Matrix (Fin N) (Fin N) ℂ) * ((expSU Z : SU N) : Matrix (Fin N) (Fin N) ℂ) * (c : Matrix (Fin N) (Fin N) ℂ)) := by
    funext Z; rw [lgam, YMFlow.Lib.Misc.logSU_eq]; rfl
  rw [e]
  have hn : ‖(a : Matrix (Fin N) (Fin N) ℂ) * ((expSU Z : SU N) : Matrix (Fin N) (Fin N) ℂ) *
      (c : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := h.2
  refine ContDiffAt.comp (g := YMFlow.Lib.Misc.logG N) Z (YMFlow.Lib.Misc.contDiffAt_logG _ hn) ?_
  exact ((contDiffAt_const.mul ((YMFlow.Lib.SUChart.contDiff_expSU_mat (F := fun Z : Lie N => Z) contDiff_id).contDiffAt)).mul contDiffAt_const)

end YMFlow.Lib.Haar

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.LinkJac`
section

namespace YMFlow.Lib.Haar

open YMFlow Filter Topology Set Metric MeasureTheory

variable {N : ℕ}

/-- The open set of the transition `Z ↦ log(a e^Z c)`. -/
def Om (H : HaarChart N) (a c : SU N) : Set (Lie N) :=
  {Z | Z ∈ Bg N ∧ Z ∈ ball (0 : Lie N) H.r ∧ a * expSU Z * c ∈ Og N ∧ lgam a c Z ∈ ball (0 : Lie N) H.r}

theorem continuous_mulExp (a c : SU N) : Continuous fun Z : Lie N => a * expSU Z * c :=
  (continuous_const.mul YMFlow.Lib.SUChart.continuous_expSU).mul continuous_const

theorem continuousOn_lgam (a c : SU N) : ContinuousOn (lgam a c) {Z | a * expSU Z * c ∈ Og N} := fun _ hZ =>
  (contDiffAt_lgam hZ).continuousAt.continuousWithinAt

theorem isOpen_Om (H : HaarChart N) (a c : SU N) : IsOpen (Om H a c) := by
  have h1 : IsOpen {Z : Lie N | a * expSU Z * c ∈ Og N} := isOpen_Og.preimage (continuous_mulExp a c)
  have h2 : IsOpen ({Z : Lie N | a * expSU Z * c ∈ Og N} ∩ lgam a c ⁻¹' ball (0 : Lie N) H.r) :=
    (continuousOn_lgam a c).isOpen_inter_preimage h1 isOpen_ball
  have e : Om H a c = Bg N ∩ ball (0 : Lie N) H.r ∩
      ({Z : Lie N | a * expSU Z * c ∈ Og N} ∩ lgam a c ⁻¹' ball (0 : Lie N) H.r) := by
    ext Z; simp only [Om, mem_setOf_eq, mem_inter_iff, mem_preimage]; tauto
  rw [e]
  exact (isOpen_Bg.inter isOpen_ball).inter h2

theorem expSU_lgam {a c : SU N} {Z : Lie N} (h : a * expSU Z * c ∈ Og N) : expSU (lgam a c Z) = a * expSU Z * c :=
  expSU_logSU_of_Og h

/-- The inverse transition. -/
theorem lgam_inv {H : HaarChart N} {a c : SU N} {Z : Lie N} (hZ : Z ∈ Om H a c) :
    lgam a⁻¹ c⁻¹ (lgam a c Z) = Z := by
  rw [lgam, expSU_lgam hZ.2.2.1]
  have : a⁻¹ * (a * expSU Z * c) * c⁻¹ = expSU Z := by group
  rw [this]
  exact logSU_expSU_of_Bg hZ.1

theorem injOn_lgam (H : HaarChart N) (a c : SU N) : InjOn (lgam a c) (Om H a c) := fun Z hZ Z' hZ' h => by
  rw [← lgam_inv hZ, ← lgam_inv hZ', h]

theorem hasFDerivWithinAt_lgam {H : HaarChart N} {a c : SU N} {Z : Lie N} (hZ : Z ∈ Om H a c) :
    HasFDerivWithinAt (lgam a c) (fderiv ℝ (lgam a c) Z) (Om H a c) Z :=
  ((contDiffAt_lgam hZ.2.2.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt

theorem continuousOn_det_lgam (H : HaarChart N) (a c : SU N) :
    ContinuousOn (fun Z => |(fderiv ℝ (lgam a c) Z).det|) (Om H a c) := by
  have hcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lgam a c) (Om H a c) := fun Z hZ =>
    (contDiffAt_lgam hZ.2.2.1).contDiffWithinAt
  have hf := hcd.continuousOn_fderiv_of_isOpen (isOpen_Om H a c) (by simp)
  exact continuous_abs.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn hf)

/-- The pointwise identity behind the transport: `gF(a⁻¹ e^Y c⁻¹) J(Y)` is `G` on the image of `Om`, `0` elsewhere. -/
theorem gF_transport {H : HaarChart N} {a c : SU N} {g : Lie N → ℝ} (hg : tsupport g ⊆ Om H a c) {Y : Lie N}
    (hY : Y ∈ ball (0 : Lie N) H.r) :
    YMFlow.Lib.Ward.gF H g (a⁻¹ * expSU Y * c⁻¹) * H.J Y =
      (lgam a c '' Om H a c).indicator (fun Y => g (lgam a⁻¹ c⁻¹ Y) * H.J Y) Y := by
  by_cases hI : Y ∈ lgam a c '' Om H a c
  · obtain ⟨Z, hZ, rfl⟩ := hI
    rw [indicator_of_mem (mem_image_of_mem _ hZ), lgam_inv hZ, expSU_lgam hZ.2.2.1]
    have : a⁻¹ * (a * expSU Z * c) * c⁻¹ = expSU Z := by group
    rw [this, YMFlow.Lib.Ward.gF_exp H g hZ.2.1]
  · rw [indicator_of_notMem hI]
    by_cases hV : a⁻¹ * expSU Y * c⁻¹ ∈ expSU '' ball (0 : Lie N) H.r
    · obtain ⟨X, hX, hXe⟩ := hV
      rw [← hXe, YMFlow.Lib.Ward.gF_exp H g hX]
      by_cases hgX : g X = 0
      · rw [hgX, zero_mul]
      · exfalso
        have hXO : X ∈ Om H a c := hg (subset_tsupport g hgX)
        apply hI
        refine ⟨X, hXO, YMFlow.Lib.SUChart.expSU_injOn_ball H hXO.2.2.2 hY ?_⟩
        rw [expSU_lgam hXO.2.2.1, hXe]
        group
    · rw [YMFlow.Lib.Ward.gF_off H g hV, zero_mul]

/-- **`J(log(a e^Z c)) |det D log(a e^Z c)| = J(Z)`** on `Om H a c`. -/
theorem J_lgam (H : HaarChart N) (a c : SU N) {Z : Lie N} (hZ : Z ∈ Om H a c) :
    H.J (lgam a c Z) * |(fderiv ℝ (lgam a c) Z).det| = H.J Z := by
  set O := Om H a c with hO
  have hOo : IsOpen O := isOpen_Om H a c
  have hJO : ContinuousOn H.J O := (YMFlow.Lib.Ward.continuousOn_J H).mono fun Z hZ => hZ.2.1
  have hA : ContinuousOn (fun Z => H.J (lgam a c Z) * |(fderiv ℝ (lgam a c) Z).det|) O :=
    ((YMFlow.Lib.Ward.continuousOn_J H).comp ((continuousOn_lgam a c).mono fun Z hZ => hZ.2.2.1)
      fun Z hZ => hZ.2.2.2).mul (continuousOn_det_lgam H a c)
  refine sub_eq_zero.1 (YMFlow.Lib.Ward.zero_of_weak hOo (hA.sub hJO) (fun g hg hgs hsub => ?_) Z hZ)
  have c1 := YMFlow.Lib.Ward.continuous_mul_of_tsupport hOo hg.continuous hsub hA
  have c2 := YMFlow.Lib.Ward.continuous_mul_of_tsupport hOo hg.continuous hsub hJO
  have i1 := c1.integrable_of_hasCompactSupport (μ := volume) (hgs.mul_right)
  have i2 := c2.integrable_of_hasCompactSupport (μ := volume) (hgs.mul_right)
  show ∫ x, g x * (H.J (lgam a c x) * |(fderiv ℝ (lgam a c) x).det| - H.J x) = 0
  simp only [mul_sub]
  rw [integral_sub i1 i2, sub_eq_zero]
  have hz : ∀ (f : Lie N → ℝ) (S : Set (Lie N)), O ⊆ S → ∀ x ∉ S, g x * f x = 0 := fun f S hS x hx => by
    have : x ∉ tsupport g := fun h' => hx (hS (hsub h'))
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  -- the left side: change of variables
  have hderiv : ∀ x ∈ O, HasFDerivWithinAt (lgam a c) (fderiv ℝ (lgam a c) x) O x :=
    fun x hx => hasFDerivWithinAt_lgam hx
  have cov := integral_image_eq_integral_abs_det_fderiv_smul volume hOo.measurableSet hderiv
    (injOn_lgam H a c) (fun Y => g (lgam a⁻¹ c⁻¹ Y) * H.J Y)
  have eL : ∫ x, g x * (H.J (lgam a c x) * |(fderiv ℝ (lgam a c) x).det|) =
      ∫ Y in lgam a c '' O, g (lgam a⁻¹ c⁻¹ Y) * H.J Y := by
    rw [cov, ← setIntegral_eq_integral_of_forall_compl_eq_zero (hz _ O subset_rfl)]
    refine setIntegral_congr_fun hOo.measurableSet fun x hx => ?_
    simp only [smul_eq_mul, lgam_inv hx]
    ring
  -- the right side: transport by `V ↦ a⁻¹Vc⁻¹`
  have hOb : O ⊆ ball (0 : Lie N) H.r := fun Z hZ => hZ.2.1
  have hIb : lgam a c '' O ⊆ ball (0 : Lie N) H.r := by
    rintro _ ⟨Z, hZ, rfl⟩; exact hZ.2.2.2
  have hmI : MeasurableSet (lgam a c '' O) :=
    measurable_image_of_fderivWithin hOo.measurableSet hderiv (injOn_lgam H a c)
  have t := YMFlow.Lib.Ward.setIntegral_transport H hg.continuous hgs
    (YMFlow.Lib.Ward.measurePreserving_mulmul a⁻¹ c⁻¹) fun V hV => by
      by_cases hV' : a⁻¹ * V * c⁻¹ ∈ expSU '' ball (0 : Lie N) H.r
      · obtain ⟨X, hX, hXe⟩ := hV'
        rw [← hXe, YMFlow.Lib.Ward.gF_exp H g hX]
        by_contra hgX
        have hXO : X ∈ O := hsub (subset_tsupport g hgX)
        apply hV
        refine ⟨lgam a c X, hXO.2.2.2, ?_⟩
        rw [expSU_lgam hXO.2.2.1, hXe]
        group
      · exact YMFlow.Lib.Ward.gF_off H g hV'
  have eR : ∫ x, g x * H.J x = ∫ Y in lgam a c '' O, g (lgam a⁻¹ c⁻¹ Y) * H.J Y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hz _ (ball (0 : Lie N) H.r) hOb), ← t]
    calc _ = ∫ Y in ball (0 : Lie N) H.r,
          (lgam a c '' O).indicator (fun Y => g (lgam a⁻¹ c⁻¹ Y) * H.J Y) Y :=
          setIntegral_congr_fun measurableSet_ball fun Y hY => gF_transport hsub hY
      _ = _ := by rw [setIntegral_indicator hmI, inter_eq_right.2 hIb]
  rw [eL, eR]

end YMFlow.Lib.Haar

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.TreeSq`
section

namespace YMFlow.Lib.Haar

open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+}

/-- The inclusion of the free coordinates into the field labels. -/
def jMat (b : ℕ) (L : ℕ+) (N : ℕ) : Matrix (FLabT L N) (FreeLinkT b L N) ℝ := fun i f => if i = f.1 then 1 else 0

end YMFlow.Lib.Haar

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.Coords`
section

namespace YMFlow.Lib.Haar

open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

theorem sum_inner_basis (X : Lie N) : ∑ α, inner ℝ (lieBasis N α) X • lieBasis N α = X := by
  have := (lieBasis N).sum_repr X
  simpa [OrthonormalBasis.repr_apply_apply] using this

/-- The coordinates of a field. -/
def crdE : Field (Torus L) (Lie N) ≃ₗ[ℝ] (FLabT L N → ℝ) where
  toFun X i := inner ℝ (lieBasis N i.2) (X i.1)
  invFun v e := ∑ α, v (e, α) • lieBasis N α
  map_add' X Y := by funext i; simp [inner_add_right]
  map_smul' r X := by funext i; simp [inner_smul_right]
  left_inv X := by funext e; exact sum_inner_basis (X e)
  right_inv v := by funext i; exact YMFlow.Lib.SUChart.inner_lieBasis_sum (fun α => v (i.1, α)) i.2

/-- The field `X` with the free coordinates `w` (zero on the tree), `j w`. -/
def jfld (b : ℕ) (L : ℕ+) (N : ℕ) : (FreeLinkT b L N → ℝ) →ₗ[ℝ] Field (Torus L) (Lie N) :=
  crdE.symm.toLinearMap ∘ₗ Matrix.toLin' (jMat b L N)

end YMFlow.Lib.Haar

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.JacAlg`
section

namespace YMFlow.Lib.Haar

open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

/-- The coordinates of `Lie N`-valued functions. -/
def cE (S : Type) (N : ℕ) : (S → Lie N) ≃ₗ[ℝ] (S × LieIdx N → ℝ) where
  toFun X i := inner ℝ (lieBasis N i.2) (X i.1)
  invFun v s := ∑ α, v (s, α) • lieBasis N α
  map_add' X Y := by funext i; simp [inner_add_right]
  map_smul' r X := by funext i; simp [inner_smul_right]
  left_inv X := by funext s; exact sum_inner_basis (X s)
  right_inv v := by funext i; exact YMFlow.Lib.SUChart.inner_lieBasis_sum (fun α => v (i.1, α)) i.2

end YMFlow.Lib.Haar

end

-- from `YMFlow.M3.Proofs.VacuumGraphs.ChiA`
section

namespace YMFlow.Lib.Haar

open YMFlow Filter Topology Set Metric Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} (U : Field (Torus L) (SU N))

/-- The free coordinates as a `Lie N`-valued function of the free links. -/
def cFE (b : ℕ) (L : ℕ+) (N : ℕ) : (FreeLinkT b L N → ℝ) ≃ₗ[ℝ] (FreeT b L → Lie N) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (YMFlow.Lib.Laplace.freeEquiv b L N).symm).trans (cE (FreeT b L) N).symm

theorem cFE_apply (w : FreeLinkT b L N → ℝ) (f : FreeT b L) : cFE b L N w f = jfld b L N w f.1 := by
  show ∑ α, w ⟨(f.1, α), f.2⟩ • lieBasis N α = ∑ α, (jMat b L N *ᵥ w) (f.1, α) • lieBasis N α
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  simp only [mulVec, dotProduct, jMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨(f.1, α), f.2⟩ (fun p _ hp => if_neg fun h => hp (Subtype.ext h.symm)) (by simp),
    if_pos rfl]

/-- The chart transitions of the free links. -/
def pmap (Z : FreeT b L → Lie N) : FreeT b L → Lie N := fun f => lgam 1 (U f.1) (Z f)

/-- **The absolute coordinates** `A(w)_f = log(e^{w_f} U_f)` of the free links. -/
def Aabs (w : FreeLinkT b L N → ℝ) : FreeLinkT b L N → ℝ := (cFE b L N).symm (pmap U (cFE b L N w))

theorem hasFDerivAt_pmap {Z : FreeT b L → Lie N} (h : ∀ f, 1 * expSU (Z f) * U f.1 ∈ Og N) :
    HasFDerivAt (pmap U) (ContinuousLinearMap.pi fun f =>
      (fderiv ℝ (lgam 1 (U f.1)) (Z f)).comp (ContinuousLinearMap.proj f)) Z := by
  refine hasFDerivAt_pi.2 fun f => ?_
  have hd := ((contDiffAt_lgam (h f)).differentiableAt (by simp)).hasFDerivAt
  exact hd.comp Z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FreeT b L => Lie N) f).hasFDerivAt

/-- **`Π_f J(A(w)_f) |det DA(w)| = Π_f J(w_f)`.** -/
theorem J_Aabs (H : HaarChart N) {w : FreeLinkT b L N → ℝ}
    (hO : ∀ f : FreeT b L, jfld b L N w f.1 ∈ Om H 1 (U f.1)) :
    (∏ f : FreeT b L, H.J (jfld b L N (Aabs U w) f.1)) * |(fderiv ℝ (Aabs (b := b) U) w).det| =
      ∏ f : FreeT b L, H.J (jfld b L N w f.1) := by
  have h' : ∀ f, 1 * expSU (cFE b L N w f) * U f.1 ∈ Og N := fun f => by rw [cFE_apply]; exact (hO f).2.2.1
  set cC := LinearMap.toContinuousLinearMap (cFE b L N).toLinearMap
  set cS := LinearMap.toContinuousLinearMap ((cFE b L N).symm.toLinearMap)
  set P := ContinuousLinearMap.pi fun f : FreeT b L =>
    (fderiv ℝ (lgam 1 (U f.1)) (cFE b L N w f)).comp (ContinuousLinearMap.proj f)
  have hd : HasFDerivAt (Aabs (b := b) U) (cS.comp (P.comp cC)) w := by
    have e : Aabs (b := b) U = cS ∘ pmap U ∘ cC := by funext w; rfl
    rw [e]
    exact cS.hasFDerivAt.comp w ((hasFDerivAt_pmap U h').comp w cC.hasFDerivAt)
  have hdet : (cS.comp (P.comp cC)).det = P.det := by
    show LinearMap.det ((cFE b L N).symm.toLinearMap ∘ₗ (P : (FreeT b L → Lie N) →ₗ[ℝ] _) ∘ₗ
      (cFE b L N).symm.symm.toLinearMap) = _
    rw [LinearMap.det_conj]
  have hA : ∀ f : FreeT b L, jfld b L N (Aabs U w) f.1 = lgam 1 (U f.1) (jfld b L N w f.1) := fun f => by
    rw [← cFE_apply, Aabs, LinearEquiv.apply_symm_apply, pmap, cFE_apply]
  rw [hd.fderiv, hdet, ContinuousLinearMap.det_pi, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [hA, cFE_apply]
  exact J_lgam H _ _ (hO f)

end YMFlow.Lib.Haar

end
