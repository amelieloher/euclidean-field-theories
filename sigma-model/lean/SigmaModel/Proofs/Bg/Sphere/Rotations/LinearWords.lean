module

public import SigmaModel.Proofs.Bg.Sphere.Rotations.Words

/-!
# Multilinearity for RotWordSymmetric

Rotation differentiation along a family of endomorphisms, used for the
simultaneous rotations at L1074–L1078.
-/

public section

namespace SigmaModel.Bg.RotationWords

open ContinuousLinearMap

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] noncomputable def linearWord : List (V →L[ℝ] V) → (V → E) → V → E
  | [], F => F
  | B :: w, F => fun q => fderiv ℝ (linearWord w F) q (B q)

theorem contDiff_linearWord (w : List (V →L[ℝ] V)) (F : V → E) (k : ℕ)
    (hF : ContDiff ℝ (k + w.length : ℕ) F) : ContDiff ℝ k (linearWord w F) := by
  induction w generalizing k with
  | nil => simpa only [List.length_nil, Nat.add_zero, linearWord] using hF
  | cons B w ih =>
    have h : ContDiff ℝ (k + 1 : ℕ) (linearWord w F) :=
      ih (k + 1) (by
        rw [show k + 1 + w.length = k + (B :: w).length by simp; omega]
        exact hF)
    exact (h.fderiv_right (m := k) (by simp)).clm_apply B.contDiff

private theorem differentiable_linearWord_ofFn {r : ℕ} (B : Fin r → V →L[ℝ] V) (F : V → E)
    (hF : ContDiff ℝ (r + 1 : ℕ) F) : Differentiable ℝ (linearWord (List.ofFn B) F) :=
  (contDiff_linearWord (List.ofFn B) F 1 (by
    simpa only [List.length_ofFn, Nat.add_comm 1 r] using hF)).differentiable (by simp)

private theorem linearWord_update_add (r : ℕ) (F : V → E) (hF : ContDiff ℝ r F)
    (B : Fin r → V →L[ℝ] V) (i : Fin r) (A C : V →L[ℝ] V) :
    linearWord (List.ofFn (Function.update B i (A + C))) F =
      linearWord (List.ofFn (Function.update B i A)) F +
        linearWord (List.ofFn (Function.update B i C)) F := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero =>
      funext q
      simp only [List.ofFn_succ, Function.update_self, ← Fin.tail_def, Fin.tail_update_zero,
        linearWord, Pi.add_apply, add_apply, map_add]
    | succ i =>
      have hadd := ih (hF.of_le (by simp)) (Fin.tail B) i
      funext q
      simp only [List.ofFn_succ, ← Fin.tail_def, Fin.tail_update_succ, linearWord, Pi.add_apply]
      rw [hadd, fderiv_add]
      · rfl
      all_goals exact (differentiable_linearWord_ofFn _ _ hF) q

private theorem linearWord_update_smul (r : ℕ) (F : V → E) (hF : ContDiff ℝ r F)
    (B : Fin r → V →L[ℝ] V) (i : Fin r) (s : ℝ) (A : V →L[ℝ] V) :
    linearWord (List.ofFn (Function.update B i (s • A))) F =
      s • linearWord (List.ofFn (Function.update B i A)) F := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero =>
      funext q
      simp only [List.ofFn_succ, Function.update_self, ← Fin.tail_def, Fin.tail_update_zero,
        linearWord, Pi.smul_apply, smul_apply, map_smul]
    | succ i =>
      have hsmul := ih (hF.of_le (by simp)) (Fin.tail B) i
      funext q
      simp only [List.ofFn_succ, ← Fin.tail_def, Fin.tail_update_succ, linearWord, Pi.smul_apply]
      rw [hsmul, fderiv_const_smul]
      · rfl
      · exact (differentiable_linearWord_ofFn _ _ hF) q

noncomputable def linearWordMultilinear (r : ℕ) (F : V → E) (hF : ContDiff ℝ r F)
    (q : V) : MultilinearMap ℝ (fun _ : Fin r => V →L[ℝ] V) E :=
  MultilinearMap.mk' (fun B => linearWord (List.ofFn B) F q)
    (fun B i A C => congrFun (linearWord_update_add r F hF B i A C) q)
    (fun B i s A => congrFun (linearWord_update_smul r F hF B i s A) q)

theorem linearWordMultilinear_apply (r : ℕ) (F : V → E) (hF : ContDiff ℝ r F)
    (q : V) (B : Fin r → V →L[ℝ] V) :
    linearWordMultilinear r F hF q B = linearWord (List.ofFn B) F q := by
  unfold linearWordMultilinear
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem rotWord_eq_linearWord (l : List (Letter ι n)) (F : (ι → Amb n) → E) :
    rotWord l F = linearWord (l.map (fun c => siteGenerator c.1 c.2)) F := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c with
    | mk x A =>
      simp only [rotWord, linearWord, List.map_cons, ih]
      rfl

noncomputable def familyGenerator :
    (ι → Amb n →L[ℝ] Amb n) →ₗ[ℝ] ((ι → Amb n) →L[ℝ] (ι → Amb n)) where
  toFun B := pi fun x => (B x).comp (proj x)
  map_add' A B := by ext1 q; funext x; rfl
  map_smul' t A := by ext1 q; funext x; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem familyGenerator_apply (B : ι → Amb n →L[ℝ] Amb n) (q : ι → Amb n) (x : ι) :
    familyGenerator B q x = B x (q x) := by
  unfold familyGenerator
  rfl

theorem familyGenerator_single (c : Letter ι n) :
    familyGenerator (Pi.single c.1 c.2) = siteGenerator c.1 c.2 := by
  ext1 q
  funext x
  by_cases h : x = c.1
  · subst x
    simp [siteGenerator, familyGenerator_apply]
  · simp [siteGenerator, familyGenerator_apply, Pi.single_eq_of_ne h]

end SigmaModel.Bg.RotationWords
