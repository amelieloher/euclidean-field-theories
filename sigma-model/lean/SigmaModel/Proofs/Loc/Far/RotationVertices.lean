module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
import Mathlib.Analysis.Calculus.MeanValue

/-! Locality and displacement of the rotation-cube vertices (LocDerivativeFar, L3010). -/

public section

open Classical NormedSpace

namespace SigmaModel.LocFar

variable {G : Type*} {n : ℕ}

private noncomputable def spinMove (c : G × (Amb n →L[ℝ] Amb n)) (t : ℝ)
    (q : Config G n) : Config G n :=
  if h : Bg.SpinSkew c.2 then
    Function.update q c.1 (rotSpin (Bg.rotationExpIso c.2 h t) (q c.1))
  else q

private theorem ambientMove (c : G × (Amb n →L[ℝ] Amb n)) (hc : Bg.SpinSkew c.2)
    (t : ℝ) (q : Config G n) :
    Bg.ambientConfig (spinMove c t q) =
      Function.update (Bg.ambientConfig q) c.1 (exp (t • c.2) (q c.1)) := by
  funext x
  unfold spinMove
  rw [dite_eq_left hc]
  by_cases hx : x = c.1
  · subst x
    simp [Bg.ambientConfig, rotSpin, Bg.rotationExpIso_apply]
  · simp [Bg.ambientConfig, Function.update_of_ne hx]

private theorem flowCoe (w : LocWord G n) (hw : ∀ c ∈ w, Bg.SpinSkew c.2)
    (a : Fin w.length → ℝ) (q : Config G n) (x : G) :
    (locSpinFlow w a q x : Amb n) = Bg.rotFlow w a (Bg.ambientConfig q) x := by
  induction w generalizing q with
  | nil =>
    unfold locSpinFlow
    rw [show Bg.rotFlow [] a (Bg.ambientConfig q) x = (q x : Amb n) from rfl, dite_eq_left (q x).2]
  | cons c w ih =>
    have hc : Bg.SpinSkew c.2 := hw c (by simp)
    have htail : ∀ d ∈ w, Bg.SpinSkew d.2 := fun d hd => hw d (List.mem_cons_of_mem _ hd)
    have h := ih htail (Fin.tail a) (spinMove c (a 0) q)
    rw [ambientMove c hc] at h
    have hnorm : Bg.rotFlow (c :: w) a (Bg.ambientConfig q) x ∈ Metric.sphere 0 1 := by
      change Bg.rotFlow w (Fin.tail a) (Function.update (Bg.ambientConfig q) c.1
        (exp (a 0 • c.2) (q c.1))) x ∈ Metric.sphere 0 1
      rw [← h]
      exact (locSpinFlow w (Fin.tail a) (spinMove c (a 0) q) x).2
    unfold locSpinFlow
    rw [dite_eq_left hnorm]

private theorem flowCons (c : G × (Amb n →L[ℝ] Amb n)) (w : LocWord G n)
    (hw : ∀ d ∈ c :: w, Bg.SpinSkew d.2) (a : Fin (c :: w).length → ℝ) (q : Config G n) :
    locSpinFlow (c :: w) a q = locSpinFlow w (Fin.tail a) (spinMove c (a 0) q) := by
  ext x
  rw [flowCoe _ hw, flowCoe _ (fun d hd => hw d (List.mem_cons_of_mem _ hd)), ambientMove c
    (hw c (by simp))]
  rfl

private theorem spinMove_site (c : G × (Amb n →L[ℝ] Amb n)) (t : ℝ)
    (q q' : Config G n) (x : G) (h : q x = q' x) : spinMove c t q x = spinMove c t q' x := by
  unfold spinMove
  split
  · by_cases hx : x = c.1
    · subst x
      simp [h]
    · simp [Function.update_of_ne hx, h]
  · exact h

/-- Time coordinates attached to other sites leave the indicated output coordinate unchanged. -/
theorem flow_site (w : LocWord G n) (hw : ∀ c ∈ w, Bg.SpinSkew c.2)
    (a b : Fin w.length → ℝ) (q q' : Config G n) (x : G)
    (hq : q x = q' x) (hab : ∀ j, (w.get j).1 = x → a j = b j) :
    locSpinFlow w a q x = locSpinFlow w b q' x := by
  induction w generalizing q q' with
  | nil =>
    apply Subtype.ext
    rw [flowCoe _ hw, flowCoe _ hw]
    exact congrArg Subtype.val hq
  | cons c w ih =>
    rw [flowCons _ _ hw, flowCons _ _ hw]
    refine ih (fun d hd => hw d (List.mem_cons_of_mem _ hd)) _ _ _ _ ?_
      (fun j hj => hab j.succ hj)
    by_cases hc : c.1 = x
    · rw [hab 0 hc]
      exact spinMove_site _ _ _ _ _ hq
    · by_cases hsk : Bg.SpinSkew c.2
      · simp [spinMove, hsk, Function.update_of_ne (Ne.symm hc), hq]
      · simp [spinMove, hsk, hq]

private theorem moveDisplacement (c : G × (Amb n →L[ℝ] Amb n))
    (hc : Bg.SpinSkew c.2 ∧ ‖c.2‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (q : Config G n) (x : G) :
    ‖(spinMove c t q x : Amb n) - q x‖ ≤ t := by
  by_cases hx : x = c.1
  · subst x
    let v := (q c.1 : Amb n)
    have hv : ‖v‖ = 1 := by
      simp [v]
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s : ℝ => exp (s • c.2) v) (a := 0) (b := t) (C := 1)
      (fun s _ => (Bg.hasDerivAt_rotationExp_apply c.2 s v).hasDerivWithinAt)
      (fun s _ => (c.2.le_opNorm _).trans (by
        rw [Bg.rotationExp_norm c.2 hc.1, hv, mul_one]
        exact hc.2))
      t ⟨ht, le_rfl⟩
    simpa [spinMove, hc.1, rotSpin, Bg.rotationExpIso_apply, Bg.rotationExp_zero, v] using h
  · simp [spinMove, hc.1, Function.update_of_ne hx, ht]

/-- All vertices of a time cube of side t move each initial spin by at most the word length
times t. -/
theorem flowDisplacement (w : LocWord G n) (hw : w.IsUnit) {t : ℝ}
    (a : Fin w.length → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ t) (q : Config G n) (x : G) :
    ‖(locSpinFlow w a q x : Amb n) - q x‖ ≤ w.length * t := by
  have hsk : ∀ c ∈ w, Bg.SpinSkew c.2 := fun c hc => (hw c hc).1
  induction w generalizing q with
  | nil =>
    rw [flowCoe _ hsk]
    simp [Bg.rotFlow, Bg.ambientConfig]
  | cons c w ih =>
    rw [flowCons _ _ hsk]
    have htail : LocWord.IsUnit w := fun d hd => hw d (List.mem_cons_of_mem _ hd)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (spinMove c (a 0) q x : Amb n) _).trans
      (by
        have H : ((c :: w).length : ℝ) * t = w.length * t + t := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        rw [H]
        exact add_le_add
          (ih htail (Fin.tail a) (fun j => ha j.succ) (spinMove c (a 0) q)
            (fun d hd => (htail d hd).1))
          ((moveDisplacement c (hw c (by simp)) (ha 0).1 q x).trans (ha 0).2))

/-- Updating one time coordinate changes at most the site of that rotation. -/
theorem flow_update (w : LocWord G n) (hw : w.IsUnit) (a : Fin w.length → ℝ)
    (i : Fin w.length) (t : ℝ) (q : Config G n) :
    let x := (w.get i).1
    locSpinFlow w (Function.update a i t) q =
      Function.update (locSpinFlow w a q) x (locSpinFlow w (Function.update a i t) q x) := by
  dsimp only
  funext x
  by_cases hx : x = (w.get i).1
  · simp [hx]
  · rw [Function.update_of_ne hx]
    apply flow_site w (fun c hc => (hw c hc).1) _ _ q q x rfl
    intro j hj
    exact Function.update_of_ne (a := j) (a' := i)
      (fun h => hx (hj.symm.trans (congrArg (fun k => (w.get k).1) h))) _ _

end SigmaModel.LocFar


