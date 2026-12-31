module

public import SigmaModel.Proofs.Pin.Identity.Pullback

/-! Exterior multipliers on microscopic smooth tests, L4710. -/

public section

open ContinuousAlternatingMap
namespace SigmaModel.PinIdentity

open FormCalc

variable {G H E : Type*} [Fintype G] [Fintype H] [Fintype E] {n p : ℕ}

/-- A smooth scalar multiple of a smooth form. -/
noncomputable def mulTest (f : (H → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (a : Smooth ℝ H n p) : Smooth ℝ H n p :=
  ⟨fun u => f u • a.toFun u, hf.smul a.smooth⟩

theorem mulTest_val (f : (H → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (a : Smooth ℝ H n p) (q : Config H n) (I : Idx H n p) :
    (mulTest f hf a).val q I = f (ambient q) * a.val q I := by
  unfold mulTest Smooth.val Smooth.coeff
  rfl

private theorem mulTest_deriv (f : (H → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (a : Smooth ℝ H n p) (u v : H → Amb n) :
    fderiv ℝ (mulTest f hf a).toFun u v =
      f u • fderiv ℝ a.toFun u v + fderiv ℝ f u v • a.toFun u := by
  change fderiv ℝ (f • a.toFun) u v = _
  rw [fderiv_smul (hf.differentiable (by simp) u) (a.smooth.differentiable (by simp) u)]
  simp [add_comm]

/-- The multiplier term in the exterior product rule vanishes when its derivative
vanishes in the tested labels. -/
theorem mulTest_ext_of_zero (f : (H → Amb n) → ℝ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (a : Smooth ℝ H n p)
    (q : Config H n) (I : Idx H n (p + 1))
    (hz : ∀ j, fderiv ℝ f (ambient q) (frame q (I j)) = 0) :
    (mulTest f hf a).ext (fun _ => 1) q I =
      f (ambient q) * a.ext (fun _ => 1) q I := by
  unfold Smooth.ext
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mulTest_deriv, hz j]
  simp [mul_left_comm]

/-- A multiplier depending on disjoint sites has zero derivative in the interior. -/
theorem exterior_deriv_zero (s : E → H) (f : (E → Amb n) → ℝ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (q : Config H n) (x : H × Fin n)
    (hx : x.1 ∉ Set.range s) :
    fderiv ℝ (fun u => f (readSites s u)) (ambient q) (frame q x) = 0 := by
  have hd := (hf.differentiable (by simp) (readSites s (ambient q))).hasFDerivAt.comp
    (ambient q) (readSites s).hasFDerivAt
  change fderiv ℝ (f ∘ readSites s) (ambient q) (frame q x) = 0
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have he : readSites s (frame q x) = 0 := by
    classical
    funext y
    have hn : s y ≠ x.1 := fun h => hx ⟨y, h⟩
    simp [readSites_apply, frame, ambFrame, hn]
  rw [he, _root_.map_zero]

end SigmaModel.PinIdentity
