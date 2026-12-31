module

public import SigmaModel.Proofs.Bg.Sphere.Parts.IntegrationByParts
public import SigmaModel.Defs.Gradient
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Rotation derivatives for ModelClosable

The projected coordinate derivatives of L213–L215 are sums of one-site
rotation derivatives. The same derivatives act on the conditional energy
of L203–L209 and L239–L241 in the integration by parts at L7400.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.ModelClosable

open Bg

variable {ι κ E : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- Differentiate an ambient cylinder by moving just one spin. -/
noncomputable def localDir (I : Finset ι) (F : (I → Amb n) → E)
    (q : Config ι n) (x : ι) (v : Amb n) : E :=
  fderiv ℝ F (fun y : I => (q y : Amb n)) (fun y : I => if (y : ι) = x then v else 0)

/-- The rotation derivative of an ambient-smooth cylinder. -/
@[expose] noncomputable def localRot (F : LocalFun ι n) (q : Config ι n) (x : ι)
    (A : Amb n →L[ℝ] Amb n) : ℂ :=
  localDir F.sites F.toFun q x (A (q x))

theorem continuous_localRot (F : LocalFun ι n) (x : ι) (A : Amb n →L[ℝ] Amb n) :
    Continuous (fun q => localRot F q x A) := by
  classical
  refine ((F.smooth.continuous_fderiv (by simp)).comp (continuous_pi fun y =>
    continuous_subtype_val.comp (continuous_apply (y : ι)))).clm_apply (continuous_pi fun y => ?_)
  by_cases hy : (y : ι) = x
  · simp only [hy, ite_true]
    exact A.continuous.comp (continuous_subtype_val.comp (continuous_apply x))
  · simpa only [hy, ite_false] using
      (continuous_const : Continuous fun _ : Config ι n => (0 : Amb n))

/-- The standard generators, with orientation from axis j to axis i. -/
noncomputable abbrev axisRot (j i : Fin n) : Amb n →L[ℝ] Amb n :=
  spinGenerator (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

theorem axisRot_skew (j i : Fin n) : SpinSkew (axisRot j i) := by
  intro u v
  simp only [axisRot, spinGenerator, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  ring

private theorem axisRot_apply (j i : Fin n) (v : Amb n) :
    axisRot j i v = v j • EuclideanSpace.single i 1 - v i • EuclideanSpace.single j 1 := by
  simp [axisRot, spinGenerator, EuclideanSpace.inner_single_left]

private theorem spin_sq_sum (q : Sph n) : (∑ j, (q.val j) ^ 2) = 1 := by
  have hq := congrArg (· ^ 2) (norm_eq_of_mem_sphere q)
  rw [EuclideanSpace.norm_sq_eq] at hq
  simpa only [Real.norm_eq_abs, sq_abs, one_pow] using hq

private theorem ambGrad_dir (F : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) :
    F.ambGrad q x i = localDir F.sites F.toFun q x (EuclideanSpace.single i 1) := by
  classical
  by_cases hx : x ∈ F.sites
  · simp only [LocalFun.ambGrad, hx, dite_true, localDir]
    congr 1
    funext y
    by_cases hy : (y : ι) = x
    · have h : y = (⟨x, hx⟩ : F.sites) := Subtype.ext hy
      subst y
      simp
    · have h : y ≠ (⟨x, hx⟩ : F.sites) := fun he => hy (congrArg Subtype.val he)
      simp [Pi.single_eq_of_ne h, hy]
  · simp only [LocalFun.ambGrad, hx, dite_false, localDir]
    have hz : (fun y : F.sites => if (y : ι) = x then EuclideanSpace.single i (1 : ℝ) else 0) =
        0 := by
      funext y
      have hy : (y : ι) ≠ x := fun h => hx (h ▸ y.2)
      simp [hy]
    rw [hz, map_zero]

private theorem localDir_linear (I : Finset ι) (F : (I → Amb n) → E)
    (q : Config ι n) (x : ι) :
    ∃ L : Amb n →L[ℝ] E, ∀ v, L v = localDir I F q x v := by
  classical
  let M : Amb n →L[ℝ] (I → Amb n) :=
    ContinuousLinearMap.pi fun y => if (y : ι) = x then ContinuousLinearMap.id ℝ _ else 0
  refine ⟨(fderiv ℝ F (fun y : I => (q y : Amb n))).comp M, fun v => ?_⟩
  unfold localDir
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  funext y
  by_cases hy : (y : ι) = x <;> simp [M, hy]

/-- The projected coordinate is a sum of rotation derivatives with spin coefficients. -/
theorem grad_eq_sum_rot (F : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) :
    F.grad q x i = ∑ j, ((q x : Amb n) j : ℂ) * localRot F q x (axisRot j i) := by
  obtain ⟨L, hL⟩ := localDir_linear F.sites F.toFun q x
  simp only [LocalFun.grad, WithLp.ofLp_toLp, ambGrad_dir, ← hL, localRot, axisRot_apply,
    map_sub, map_smul, Complex.real_smul, mul_sub, Finset.sum_sub_distrib]
  have hs : (∑ j, (((q x : Amb n) j : ℂ) * ((q x : Amb n) j : ℂ))) = 1 := by
    exact_mod_cast (by simpa only [pow_two] using spin_sq_sum (q x))
  have ha : ∑ j, ((q x : Amb n) j : ℂ) * (((q x : Amb n) j : ℂ) *
      L (EuclideanSpace.single i 1)) = L (EuclideanSpace.single i 1) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, hs, one_mul]
  rw [ha, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Insert interior spins into a fixed exterior configuration. -/
@[expose] def insert (r : ι → Option κ) (η : Config ι n) (q : Config κ n) : Config ι n :=
  fun z => (r z).elim (η z) q

/-- The corresponding coordinate insertion in ambient space. -/
def insertAmb (r : ι → Option κ) (η : Config ι n) (p : κ → Amb n) (z : ι) : Amb n :=
  (r z).elim (η z : Amb n) p

theorem insertAmb_config (r : ι → Option κ) (η : Config ι n) (q : Config κ n) (z : ι) :
    insertAmb r η (ambientConfig q) z = (insert r η q z : Amb n) := by
  unfold insertAmb insert
  cases r z <;> rfl

variable [Fintype κ]

theorem contDiff_insertAmb (r : ι → Option κ) (η : Config ι n) (z : ι) :
    ContDiff ℝ ⊤ (fun p => insertAmb r η p z) := by
  cases hr : r z with
  | none => simpa [insertAmb, hr] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : κ → Amb n => (η z : Amb n)))
  | some k =>
    simp only [insertAmb, hr, Option.elim_some]
    exact (show (κ → Amb n) →L[ℝ] Amb n from ContinuousLinearMap.proj k).contDiff

variable [DecidableEq κ]

theorem hasDerivAt_insertAmb (r : ι → Option κ) (η : Config ι n)
    (q : Config κ n) (k : κ) (A : Amb n →L[ℝ] Amb n) (z : ι) :
    HasDerivAt (fun s : ℝ => insertAmb r η
      (ambientConfig q + s • siteGenerator k A (ambientConfig q)) z)
      (if r z = some k then A (q k) else 0) 0 := by
  cases hr : r z with
  | none => simpa [insertAmb, hr] using hasDerivAt_const (0 : ℝ) (η z : Amb n)
  | some l =>
    let v := if l = k then A (q k : Amb n) else 0
    have hv : siteGenerator k A (ambientConfig q) l = v := by
      simp [siteGenerator, Pi.single_apply, v, ambientConfig]
    have heq : (fun s : ℝ => insertAmb r η
        (ambientConfig q + s • siteGenerator k A (ambientConfig q)) z) =
        (fun _ : ℝ => (q l : Amb n)) + fun s : ℝ => id s • v := by
      funext s
      simp only [insertAmb, hr, Option.elim_some, Pi.add_apply, Pi.smul_apply, hv]
      rfl
    rw [heq]
    simpa only [hr, Option.some.injEq, zero_add, one_smul, v] using
      (hasDerivAt_const (0 : ℝ) (q l : Amb n)).add ((hasDerivAt_id (0 : ℝ)).smul_const v)

theorem rotDeriv_inserted {r : ι → Option κ} (η : Config ι n) {x : ι} {k : κ}
    (hr : ∀ z, r z = some k ↔ z = x) (q : Config κ n)
    (A : Amb n →L[ℝ] Amb n) (I : Finset ι) {F : (I → Amb n) → E}
    (hF : Differentiable ℝ F) :
    rotDeriv k A (fun p => F (fun y : I => insertAmb r η p y)) (ambientConfig q) =
      localDir I F (insert r η q) x (A (insert r η q x)) := by
  classical
  have hx := (hr x).2 rfl
  have hdir : HasDerivAt (fun s : ℝ => fun y : I => insertAmb r η
      (ambientConfig q + s • siteGenerator k A (ambientConfig q)) y)
      (fun y : I => if (y : ι) = x then A (q k) else 0) 0 :=
    hasDerivAt_pi.mpr fun y => by
      simpa only [hr] using hasDerivAt_insertAmb r η q k A y
  have hc := (hF _).hasFDerivAt.comp_hasDerivAt 0 hdir
  have hplug : ContDiff ℝ ⊤ (fun p : κ → Amb n => fun y : I => insertAmb r η p y) :=
    contDiff_pi.mpr fun y => contDiff_insertAmb r η y
  have hdiff : Differentiable ℝ (fun p : κ → Amb n => F (fun y : I => insertAmb r η p y)) :=
    hF.comp (hplug.differentiable (by simp))
  have hline := (hasDerivAt_const (0 : ℝ) (ambientConfig (ι := κ) q)).add
    ((hasDerivAt_id (0 : ℝ)).smul_const (siteGenerator k A (ambientConfig q)))
  have h := (hdiff _).hasFDerivAt.comp_hasDerivAt 0 hline
  have hq : insert r η q x = q k := by simp [insert, hx]
  unfold rotDeriv localDir
  rw [hq]
  simpa only [id_eq, Pi.add_apply, zero_smul, add_zero, zero_add, one_smul,
    insertAmb_config, Function.comp_apply] using
    h.unique hc

end SigmaModel.ModelClosable
