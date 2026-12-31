module

public import SigmaModel.Statements.Bg.Forms.Fibred

/-!
# `Bg.SmoothFormFix`

Freezing exterior spins commutes with the exterior derivative on the retained sites
(L228–L241, L4753–L4756).
-/

public section

open SigmaModel.FormCalc ContinuousAlternatingMap

namespace SigmaModel.Bg

noncomputable section

variable {ι κ : Type*} {n : ℕ}

open Classical in
private def extendDirection (s : κ → ι) : (κ → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun x =>
    if h : x ∈ Set.range s then ContinuousLinearMap.proj h.choose else 0

private theorem extendDirection_at (s : κ → ι) (hs : Function.Injective s)
    (v : κ → Amb n) (k : κ) : extendDirection s v (s k) = v k := by
  classical
  have h : s k ∈ Set.range s := Set.mem_range_self k
  rw [extendDirection, ContinuousLinearMap.pi_apply, dite_eq_left h, ContinuousLinearMap.proj_apply,
    hs h.choose_spec]

private theorem extendDirection_off (s : κ → ι) (v : κ → Amb n) {x : ι}
    (hx : x ∉ Set.range s) : extendDirection s v x = 0 := by
  classical
  rw [extendDirection, ContinuousLinearMap.pi_apply, dite_eq_right hx, zero_apply]

open Classical in
private def exteriorValue (s : κ → ι) (ζ : Config ι n) (x : ι) : Amb n :=
  if x ∈ Set.range s then 0 else ζ x

private def extendPoint (s : κ → ι) (ζ : Config ι n) (u : κ → Amb n) : ι → Amb n :=
  extendDirection s u + exteriorValue s ζ

private theorem extendPoint_ambient (s : κ → ι) (hs : Function.Injective s)
    (ζ : Config ι n) (e : Config κ n → Config ι n)
    (hat : ∀ r k, e r (s k) = r k) (hoff : ∀ r x, x ∉ Set.range s → e r x = ζ x)
    (r : Config κ n) : extendPoint s ζ (ambient r) = ambient (e r) := by
  classical
  funext x
  change extendDirection s (ambient r) x + exteriorValue s ζ x = (e r x : Amb n)
  by_cases hx : x ∈ Set.range s
  · obtain ⟨k, rfl⟩ := hx
    rw [extendDirection_at s hs, exteriorValue, ite_eq_left (Set.mem_range_self k), add_zero, hat]
    rfl
  · rw [extendDirection_off s _ hx, exteriorValue, ite_eq_right hx, zero_add, hoff r x hx]

private theorem extendDirection_frame (s : κ → ι) (hs : Function.Injective s)
    (e : Config κ n → Config ι n) (hat : ∀ r k, e r (s k) = r k)
    (r : Config κ n) (k : κ) (i : Fin n) :
    extendDirection s (frame r (k, i)) = frame (e r) (s k, i) := by
  classical
  funext x
  by_cases hx : x ∈ Set.range s
  · obtain ⟨l, rfl⟩ := hx
    rw [extendDirection_at s hs]
    by_cases hl : l = k
    · subst l
      simp [frame, ambFrame, ambient, hat]
    · simp [frame, ambFrame, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne (hs.ne hl)]
  · rw [extendDirection_off s _ hx]
    exact (Pi.single_eq_of_ne (M := fun _ : ι => Amb n) (fun h => hx ⟨k, h.symm⟩) _).symm


variable {𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] {p : ℕ}

private def pull (s : κ → ι) (ζ : Config ι n) (a : Smooth 𝕜 ι n p) : Smooth 𝕜 κ n p where
  toFun u := (a.toFun (extendPoint s ζ u)).compContinuousLinearMap (extendDirection s)
  smooth :=
    (compContinuousLinearMapCLM (F := 𝕜) (ι := Fin p) (extendDirection s)).contDiff.comp
      (a.smooth.comp ((extendDirection s).contDiff.add contDiff_const))

private theorem pull_fderiv (s : κ → ι) (ζ : Config ι n) (a : Smooth 𝕜 ι n p)
    (u v : κ → Amb n) (vs : Fin p → κ → Amb n) :
    fderiv ℝ (pull s ζ a).toFun u v vs =
      fderiv ℝ a.toFun (extendPoint s ζ u) (extendDirection s v)
        (fun k => extendDirection s (vs k)) := by
  let L := extendDirection (n := n) s
  let C := compContinuousLinearMapCLM (F := 𝕜) (ι := Fin p) L
  have hu : HasFDerivAt (extendPoint s ζ) L u := L.hasFDerivAt.add_const _
  have ha := a.smooth.differentiable (by simp) (extendPoint s ζ u)
  have h := (C.hasFDerivAt.comp u (ha.hasFDerivAt.comp u hu)).fderiv
  exact congrArg (fun D => D v vs) h

theorem SmoothFormFix.proof : SmoothFormFix.Stmt := by
  intro 𝕜 _ ι κ _ _ n p s hs ζ e hat hoff a
  have he := extendPoint_ambient s hs ζ e hat hoff
  have hf := extendDirection_frame s hs e hat
  refine ⟨pull s ζ a, fun r I => ?_, fun w r J => ?_⟩
  · change a.toFun (extendPoint s ζ (ambient r))
      (fun k => extendDirection s (frame r (I k))) = _
    rw [he]
    apply congrArg (a.toFun (ambient (e r)))
    funext k
    exact hf r (I k).1 (I k).2
  · unfold Smooth.ext
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pull_fderiv, he]
    simp only [hf, Function.comp_apply]

end

end SigmaModel.Bg

