module

public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Bg.Sphere.Rotations.LinearWords
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Mixed
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Repeated directions for RotWordSymmetric

When the generators agree, the mixed derivative in L1074–L1078 is the word
of repeated differentiations along the same rotation field.
-/

public section

namespace SigmaModel.Bg.RotationWords

open ContinuousLinearMap NormedSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private noncomputable def familyCurve (B : ι → Amb n →L[ℝ] Amb n) (q : ι → Amb n)
    (t : ℝ) (x : ι) : Amb n :=
  exp (t • B x) (q x)

omit [Fintype ι] in
private theorem hasDerivAt_familyCurve (B : ι → Amb n →L[ℝ] Amb n) (q : ι → Amb n) (t : ℝ) :
    HasDerivAt (familyCurve B q) (familyGenerator B (familyCurve B q t)) t :=
  hasDerivAt_pi.mpr fun x => by
    rw [familyGenerator_apply]
    exact hasDerivAt_rotationExp_apply (B x) t (q x)

private theorem contDiff_familyCurve (B : ι → Amb n →L[ℝ] Amb n) (q : ι → Amb n) (r : ℕ) :
    ContDiff ℝ r (familyCurve B q) := by
  apply contDiff_pi.mpr
  intro x
  have he : ContDiff ℝ r (exp : (Amb n →L[ℝ] Amb n) → Amb n →L[ℝ] Amb n) :=
    contDiff_iff_contDiffAt.mpr fun A => (exp_analytic (𝕂 := ℝ) A).contDiffAt
  exact (he.comp (contDiff_id.smul contDiff_const)).clm_apply contDiff_const

private theorem directionWord_familyCurve (B : ι → Amb n →L[ℝ] Amb n) (q : ι → Amb n)
    (r : ℕ) (F : (ι → Amb n) → E) (hF : ContDiff ℝ r F) (t : ℝ) :
    directionWord (List.replicate r (1 : ℝ)) (F ∘ familyCurve B q) t =
      linearWord (List.replicate r (familyGenerator B)) F (familyCurve B q t) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    have he : directionWord (List.replicate r (1 : ℝ)) (F ∘ familyCurve B q) =
        fun s => linearWord (List.replicate r (familyGenerator B)) F (familyCurve B q s) :=
      funext fun s => ih (hF.of_le (by simp)) s
    simp only [List.replicate_succ, directionWord, linearWord, he]
    have h : ContDiff ℝ 1 (linearWord (List.replicate r (familyGenerator B)) F) :=
      contDiff_linearWord _ F 1 (by
        simpa only [List.length_replicate, Nat.add_comm 1 r] using hF)
    have hd := ((h.differentiable (by simp)) (familyCurve B q t)).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_familyCurve B q t)
    simpa only [fderiv_apply_one_eq_deriv, Function.comp_def] using hd.deriv

private noncomputable def sumTimes (r : ℕ) : (Fin r → ℝ) →L[ℝ] ℝ :=
  ∑ j, proj j

private theorem sumTimes_apply (r : ℕ) (z : Fin r → ℝ) : sumTimes r z = ∑ j, z j := by
  simp [sumTimes]

private theorem sumTimes_single (r : ℕ) (j : Fin r) : sumTimes r (Pi.single j 1) = 1 := by
  rw [sumTimes_apply]
  simp

theorem linearWord_diagonal (B : ι → Amb n →L[ℝ] Amb n) (q : ι → Amb n)
    (r : ℕ) (F : (ι → Amb n) → E) (hF : ContDiff ℝ r F) :
    linearWord (List.replicate r (familyGenerator B)) F q =
      iteratedFDeriv ℝ r
        (fun z : Fin r → ℝ => F (fun x => exp (∑ j, z j • B x) (q x))) 0
        (fun j => Pi.single j 1) := by
  let G := F ∘ familyCurve B q
  let l := List.ofFn (fun j : Fin r => Pi.single j (1 : ℝ))
  have hG : ContDiff ℝ r G := hF.comp (contDiff_familyCurve B q r)
  have hC : ContDiff ℝ r (fun z => G (sumTimes r z)) := hG.comp (sumTimes r).contDiff
  have he := directionWord_affine (sumTimes r) 0 l G (by simpa [l] using hG)
  have hl : l.map (sumTimes r) = List.replicate r (1 : ℝ) := by
    simp only [l, List.map_ofFn, sumTimes_single, Function.comp_def, List.ofFn_const]
  rw [hl] at he
  have h := congrFun he 0
  simp only [add_zero, map_zero] at h
  have hq : familyCurve B q 0 = q := by
    funext x
    exact DFunLike.congr_fun (rotationExp_zero (B x)) (q x)
  rw [directionWord_familyCurve B q r F hF, hq] at h
  rw [← h, directionWord_ofFn r _ _ 0 hC]
  congr 2
  funext z
  apply congrArg F
  funext x
  change exp ((sumTimes r z) • B x) (q x) = _
  rw [sumTimes_apply]
  exact congrArg (fun A : Amb n →L[ℝ] Amb n => exp A (q x))
    (Finset.sum_smul (f := z) (s := Finset.univ) (x := B x))

end SigmaModel.Bg.RotationWords
