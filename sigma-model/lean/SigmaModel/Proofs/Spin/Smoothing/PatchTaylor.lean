module

public import SigmaModel.Proofs.Spin.Smoothing.ActiveWeight
public import SigmaModel.Proofs.Spin.Smoothing.Dilations
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Words

/-!
# Taylor error for the true score in SpinActionSmoothing

Freeze the exterior of the score window before the Taylor estimate at
L3282–L3285. A patch rotation is the same rotation in the full field.
-/

public section

namespace SigmaModel.SpinSmoothing

open Bg

theorem score_dilation_taylor (n m : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (b J : ℝ)
        (t c : Fin (m + 1) → ℝ) (U : (ι → Amb n) → ℝ)
        (x : ι) (A : Amb n →L[ℝ] Amb n),
        2 ≤ b → (S.card : ℝ) ≤ b → 0 ≤ J →
        (∀ a, 0 < t a ∧ t a ≤ 1) →
        (∀ k ≤ m, (∑ a, c a * t a ^ k) = if k = 0 then 1 else 0) →
        ContDiff ℝ (⊤ : ENat) U → SpinSkew A → ‖A‖ ≤ 1 →
        (∀ q : Config ι n, ∀ w : LocWord ι n, 1 ≤ w.length → w.length ≤ m + 2 →
          w.IsUnit → ‖rotWord w U (ambientConfig q)‖ ≤ J * b ^ (m + 2)) →
        let f := rotDeriv x A U ∘ (ambientConfig : Config ι n → ι → Amb n)
        ∀ q, |f q - ∑ a, c a • activeAverage S ((b ^ 4)⁻¹ * t a) f q| ≤
          C * (∑ a, |c a|) * J / b ^ (2 * m + 1) := by
  obtain ⟨C, hC, hTaylor⟩ := dilation_taylor n m hn
  refine ⟨C, hC, ?_⟩
  intro ι _ _ S b J t c U x A hb hS hJ ht hc hU hA hAn hjet f q
  let Uₓ := rotDeriv x A U
  let V := Uₓ ∘ fillAmbient S (ambientConfig q)
  let qS : Config S n := fun x => q x.1
  have hUₓ : ContDiff ℝ (⊤ : ENat) Uₓ :=
    (hU.fderiv_right (by simp)).clm_apply (siteGenerator x A).contDiff
  have hV : ContDiff ℝ (⊤ : ENat) V := hUₓ.comp (fillAmbient_contDiff S _)
  have hscore (p : Config S n) :
      (V ∘ ambientConfig) p = f (fillConfig S q p) := by
    simp only [V, Function.comp_apply, ← fillConfig_ambient, f, Uₓ]
  have htest (v : Config S n) (w : LocWord S n) (hl : w.length ≤ m + 1) (hw : w.IsUnit) :
      ‖rotWord w V (ambientConfig v)‖ ≤ J * b ^ (m + 2) := by
    rw [show V = Uₓ ∘ fillAmbient S (ambientConfig q) by rfl,
      rotWord_fill S _ Uₓ hUₓ w (ambientConfig v), ← fillConfig_ambient]
    let w' : LocWord ι n := (w.map fun a => (a.1.1, a.2)) ++ [(x, A)]
    have hw' : w'.IsUnit := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        exact hw j hj
      · obtain rfl : a = (x, A) := List.mem_singleton.mp ha
        exact ⟨hA, hAn⟩
    have hwlen : w'.length = w.length + 1 := by simp [w']
    have hb' := hjet (fillConfig S q v) w' (by omega) (by omega) hw'
    exact (by simpa only [w', RotationWords.rotWord_append, rotWord, Uₓ] using hb')
  have h := hTaylor b J t c V qS hb (by simpa using hS) hJ ht hc hV
    (fun v _ w hl hw => htest v w hl hw)
  have he : V (ambientConfig qS) = f q := by
    rw [← Function.comp_apply (f := V) (g := ambientConfig), hscore]
    exact congrArg f (fillConfig_restrict S q)
  rw [he, funext hscore, Real.norm_eq_abs, abs_sub_comm] at h
  simpa only [activeAverage, qS] using h

end SigmaModel.SpinSmoothing
