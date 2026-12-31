module

public import SigmaModel.Statements.Bg.Forms.Links
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# Smooth scalar and exterior tests for `Bg.LinkGradient`

Identification of the derivative on smooth extensions, with the tangent projection
at L213–L215 and the degree-zero exterior differential at L224–L231.
-/

public section

namespace SigmaModel.Bg.Penalty

open FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ}

private def restrictSites (F : LocalFun ι n) : (ι → Amb n) →L[ℝ] (F.sites → Amb n) :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (y : ι)

/-- The ambient extension of a local test to all sites. -/
def extendLocal (F : LocalFun ι n) (u : ι → Amb n) : ℂ := F.toFun (restrictSites F u)

theorem extendLocal_smooth (F : LocalFun ι n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (extendLocal F) := F.smooth.comp (restrictSites F).contDiff

omit [Fintype ι] in
theorem extendLocal_val (F : LocalFun ι n) (q : Config ι n) :
    extendLocal F (ambient q) = F.val q := by
  rfl

open Classical in
private theorem extendLocal_ambGrad (F : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) :
    fderiv ℝ (extendLocal F) (ambient q) (Pi.single x (basisVec i)) = F.ambGrad q x i := by
  classical
  have hd := (F.smooth.differentiable (by simp) (restrictSites F (ambient q))).hasFDerivAt
  have he := (hd.comp (ambient q) (restrictSites F).hasFDerivAt).fderiv
  change fderiv ℝ (extendLocal F) (ambient q) = _ at he
  rw [he, ContinuousLinearMap.comp_apply, LocalFun.ambGrad]
  split_ifs with hx
  · congr 1
    funext y
    by_cases hy : y = ⟨x, hx⟩
    · subst y
      simp [restrictSites, basisVec]
    · have hxy : (y : ι) ≠ x := fun h => hy (Subtype.ext h)
      simp [restrictSites, hy, hxy]
  · have hz : restrictSites F (Pi.single x (basisVec i)) = 0 := by
      funext y
      have hxy : (y : ι) ≠ x := fun h => hx (h ▸ y.2)
      simp [restrictSites, hxy]
    rw [hz, map_zero]

theorem extendLocal_grad (F : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) :
    fderiv ℝ (extendLocal F) (ambient q) (frame q (x, i)) = F.grad q x i := by
  classical
  let L := (fderiv ℝ (extendLocal F) (ambient q)).comp
    (ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x)
  have hL (j : Fin n) : L (basisVec j) = F.ambGrad q x j := extendLocal_ambGrad F q x j
  have hsum (v : Amb n) : L v = ∑ j, (v j : ℂ) * F.ambGrad q x j := by
    conv_lhs => rw [← FormClasses.sum_smul_basisVec v]
    simp only [map_sum, map_smul, hL, Complex.real_smul]
  change L (tang (q x : Amb n) (basisVec i)) = _
  rw [tang, map_sub, map_smul, hL, hsum, FormClasses.inner_basisVec,
    Complex.real_smul]
  rfl

private noncomputable def zeroEquiv :
    ℂ ≃L[ℝ] ((ι → Amb n) [⋀^Fin 0]→L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℂ (Fin 0)).toContinuousLinearEquiv

/-- The ambient scalar function of a degree-zero smooth form. -/
noncomputable def smoothScalar (a : Smooth ℂ ι n 0) (u : ι → Amb n) : ℂ :=
  zeroEquiv.symm (a.toFun u)

theorem smoothScalar_smooth (a : Smooth ℂ ι n 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (smoothScalar a) := by
  let L : ((ι → Amb n) [⋀^Fin 0]→L[ℝ] ℂ) →L[ℝ] ℂ := zeroEquiv.symm.toContinuousLinearMap
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (L ∘ a.toFun)
  exact L.contDiff.comp a.smooth

theorem smoothScalar_val (a : Smooth ℂ ι n 0) (q : Config ι n) (I : Idx ι n 0) :
    arr (a.val q) I = smoothScalar a (ambient q) := by
  have h := congrArg (fun b : (ι → Amb n) [⋀^Fin 0]→L[ℝ] ℂ => b (fun k => frame q (I k)))
    (zeroEquiv.apply_symm_apply (a.toFun (ambient q)))
  simpa [arr, Smooth.val, Smooth.coeff, frame, zeroEquiv, smoothScalar] using h.symm

theorem smoothScalar_ext (a : Smooth ℂ ι n 0) (q : Config ι n) (J : Idx ι n 1) :
    arr (a.ext (fun _ => 1) q) J = fderiv ℝ (smoothScalar a) (ambient q) (frame q (J 0)) := by
  have hd := (zeroEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp (ambient q)
    (a.smooth.differentiable (by simp) _).hasFDerivAt).fderiv
  change fderiv ℝ (smoothScalar a) (ambient q) = _ at hd
  rw [hd]
  unfold arr
  change _ * (∑ k : Fin 1, (-1 : ℂ) ^ (k : ℕ) * (↑(1 : ℝ) : ℂ) *
    (fderiv ℝ a.toFun (ambient q) (frame q (J k))) (fun l => frame q (J (k.succAbove l)))) = _
  rw [Fin.sum_univ_one]
  change (↑((Real.sqrt (Nat.factorial 1 : ℝ))⁻¹) : ℂ) *
      ((-1 : ℂ) ^ 0 * (↑(1 : ℝ) : ℂ) *
        (fderiv ℝ a.toFun (ambient q) (frame q (J 0))) _) = _
  simp only [Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one,
    pow_zero, one_mul]
  let b := fderiv ℝ a.toFun (ambient q) (frame q (J 0))
  let v : Fin 0 → ι → Amb n := fun l => frame q (J ((0 : Fin 1).succAbove l))
  have hb := congrArg (fun B : (ι → Amb n) [⋀^Fin 0]→L[ℝ] ℂ => B v)
    (zeroEquiv.apply_symm_apply b)
  exact hb.symm

/-- A local smooth test viewed as a degree-zero smooth form. -/
noncomputable def localSmooth (F : LocalFun ι n) : Smooth ℂ ι n 0 :=
  let L : ℂ →L[ℝ] ((ι → Amb n) [⋀^Fin 0]→L[ℝ] ℂ) := zeroEquiv.toContinuousLinearMap
  ⟨L ∘ extendLocal F, L.contDiff.comp (extendLocal_smooth F)⟩

theorem localSmooth_scalar (F : LocalFun ι n) :
    smoothScalar (localSmooth F) = extendLocal F := by
  funext u
  let e : ℂ ≃L[ℝ] ((ι → Amb n) [⋀^Fin 0]→L[ℝ] ℂ) := zeroEquiv
  change e.symm (e (extendLocal F u)) = _
  exact e.symm_apply_apply _

/-- Regard a degree-zero test as a local test with all sites allowed. -/
noncomputable def fullLocal (a : Smooth ℂ ι n 0) : LocalFun ι n where
  sites := Finset.univ
  toFun u := smoothScalar a (fun x => u ⟨x, Finset.mem_univ x⟩)
  smooth := (smoothScalar_smooth a).comp (contDiff_pi.mpr fun x =>
    contDiff_apply ℝ (Amb n) (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset ι)))

theorem fullLocal_scalar (a : Smooth ℂ ι n 0) :
    extendLocal (fullLocal a) = smoothScalar a := by
  rfl

end SigmaModel.Bg.Penalty
