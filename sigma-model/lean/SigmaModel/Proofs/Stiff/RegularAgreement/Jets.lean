module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# RegularAgreementEstimate: general facts on jets of the normalized extension

Homogeneity of the jets in each site, the jet of a multiple, and the one-variable
difference quotient used at order eight (P2:L2701–2705). Nothing here depends on the
hypotheses of the estimate.
-/

public section

open SigmaModel.Compact
open scoped Topology

namespace SigmaModel.RegularAgreement

variable {X : Type*} {n : ℕ}

/-- Positive factors at the sites do not change the normalized extension. -/
theorem normalizedExtension_smul {E : Type*} [Zero E] (U : Config X n → E)
    {c : X → ℝ} (hc : ∀ x, 0 < c x) (v : X → Amb n) :
    normalizedExtension U (fun x => c x • v x) = normalizedExtension U v := by
  classical
  have hiff : (∀ x, c x • v x ≠ 0) ↔ ∀ x, v x ≠ 0 :=
    forall_congr' fun x => by simp [(hc x).ne']
  unfold normalizedExtension
  by_cases h : ∀ x, v x ≠ 0
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
    congr 1
    funext x
    apply Subtype.ext
    change hat (c x • v x) = hat (v x)
    unfold hat
    rw [norm_smul, Real.norm_of_nonneg (hc x).le, mul_inv, smul_smul]
    congr 1
    field_simp [(hc x).ne']
  · rw [dite_eq_right (fun h' => h (hiff.mp h')), dite_eq_right h]

/-- Homogeneity of degree zero in every site, for jets of any order. -/
theorem iteratedFDeriv_normalizedExtension_smul [Fintype X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Config X n → E)
    {c : X → ℝ} (hc : ∀ x, 0 < c x) (w : X → Amb n) {m : ℕ} (u : Fin m → X → Amb n) :
    iteratedFDeriv ℝ m (normalizedExtension U) w u =
      iteratedFDeriv ℝ m (normalizedExtension U) (fun x => c x • w x)
        (fun k x => c x • u k x) := by
  let S : (X → Amb n) ≃L[ℝ] (X → Amb n) :=
    ContinuousLinearEquiv.piCongrRight fun x =>
      ContinuousLinearEquiv.smulLeft (Units.mk0 (c x) (hc x).ne')
  have hS : normalizedExtension U ∘ S = normalizedExtension U := by
    funext v
    exact normalizedExtension_smul U hc v
  have h := S.iteratedFDerivWithin_comp_right (normalizedExtension U) uniqueDiffOn_univ
    (x := w) (Set.mem_univ _) m
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hS] at h
  rw [h]
  rfl

/-- The jet of a constant multiple of a function which is smooth at the unit field. -/
theorem jet_const_mul [Fintype X] [DecidableEq X] (a : ℝ) (U : Config X n → ℝ)
    (q : Config X n) {m : ℕ} (I : Fin m → X) (v : Fin m → Amb n)
    (hU : ContDiffAt ℝ m (normalizedExtension U) (fun x => (q x : Amb n))) :
    jet (fun p => a * U p) q I v = a * jet U q I v := by
  have he : normalizedExtension (fun p => a * U p) = a • normalizedExtension U := by
    funext w
    simp only [normalizedExtension, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  unfold jet
  rw [he, iteratedFDeriv_const_smul_apply hU]
  rfl

/-- The derivative of a jet along a line is the jet of one order more. -/
theorem hasDerivAt_iteratedFDeriv_line {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {k : ℕ}
    (q e : E) (t : Fin k → E) (s : ℝ) (hf : ContDiffAt ℝ (k+1 : ℕ) f (q + s • e)) :
    HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ k f (q + r • e) t)
      (iteratedFDeriv ℝ (k+1) f (q + s • e) (Fin.cons e t)) s := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (q + s • e) :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hl : HasDerivAt (fun r : ℝ => q + r • e) e s := by
    simpa using ((hasDerivAt_id s).smul_const e).const_add q
  have h := (hd.hasFDerivAt.comp_hasDerivAt s hl)
  have h' := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F t).hasFDerivAt
    |>.comp_hasDerivAt s h
  refine h'.congr_deriv ?_
  rw [iteratedFDeriv_succ_apply_left]
  simp

/-- The first two arguments of a jet of a smooth function can be exchanged. -/
theorem iteratedFDeriv_swap_head {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {k : ℕ}
    {x : E} (hf : ContDiffAt ℝ (k+2 : ℕ) f x) (a b : E) (t : Fin k → E) :
    iteratedFDeriv ℝ (k+2) f x (Fin.cons a (Fin.cons b t)) =
      iteratedFDeriv ℝ (k+2) f x (Fin.cons b (Fin.cons a t)) := by
  set h : E → F := fun y => iteratedFDeriv ℝ k f y t with hh
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F t
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k+2 : ℕ) f y :=
    hf.eventually (by
      intro h
      have h' : ((k+2 : ℕ) : ℕ∞) = ⊤ := WithTop.coe_injective h
      exact ENat.natCast_ne_top (k+2) h')
  have h1 : ∀ c : E, (fun y => iteratedFDeriv ℝ (k+1) f y (Fin.cons c t)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ h y c := by
    intro c
    filter_upwards [hev] with y hy
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y :=
      hy.differentiableAt_iteratedFDeriv (by exact_mod_cast (by omega : k < k+2))
    have hfd : fderiv ℝ h y = L.comp (fderiv ℝ (iteratedFDeriv ℝ k f) y) :=
      (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    rw [iteratedFDeriv_succ_apply_left, hfd]
    simp [L]
  have hh2 : ContDiffAt ℝ 2 h x := by
    have hi : ContDiffAt ℝ 2 (iteratedFDeriv ℝ k f) x :=
      hf.iteratedFDeriv_right (by exact_mod_cast (by omega : 2 + k ≤ k+2))
    exact L.contDiff.contDiffAt.comp x hi
  have h2 : ∀ a c : E, iteratedFDeriv ℝ (k+2) f x (Fin.cons a (Fin.cons c t)) =
      fderiv ℝ (fderiv ℝ h) x a c := by
    intro a c
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (k+1) f) x :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast (by omega : k+1 < k+2))
    have hd' : DifferentiableAt ℝ (fderiv ℝ h) x :=
      (hh2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let M := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k+1) => E) F (Fin.cons c t)
    have hM : fderiv ℝ (fun y => iteratedFDeriv ℝ (k+1) f y (Fin.cons c t)) x =
        M.comp (fderiv ℝ (iteratedFDeriv ℝ (k+1) f) x) :=
      (M.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [iteratedFDeriv_succ_apply_left]
    simp only [Fin.cons_zero, Fin.tail_cons]
    have h3 : fderiv ℝ (iteratedFDeriv ℝ (k+1) f) x a (Fin.cons c t) =
        fderiv ℝ (fun y => fderiv ℝ h y c) x a := by
      rw [← (h1 c).fderiv_eq, hM]
      rfl
    rw [h3, fderiv_clm_apply hd' (differentiableAt_const c)]
    simp
  rw [h2, h2]
  exact (hh2.isSymmSndFDerivAt (by simp)).eq a b

/-- A first derivative from two values and a bound of the second derivative. -/
theorem abs_deriv_le_of_two_values {g g₁ g₂ : ℝ → ℝ} {h A ε : ℝ} (hh : 0 < h)
    (hg : ∀ s ∈ Set.Icc 0 h, HasDerivAt g (g₁ s) s)
    (hg₁ : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₁ (g₂ s) s)
    (hA : ∀ s ∈ Set.Icc 0 h, |g₂ s| ≤ A) (h0 : |g 0| ≤ ε) (h1 : |g h| ≤ ε) :
    |g₁ 0| ≤ 2*ε/h + A*h := by
  have h00 : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 h00)
  have hfirst : ∀ s ∈ Set.Icc 0 h, ‖g₁ s - g₁ 0‖ ≤ A * h := by
    intro s hs
    have hm := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg₁ x hx).hasDerivWithinAt) (fun x hx => hA x hx) h00 hs
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ hA0)
    rw [sub_zero, Real.norm_of_nonneg hs.1]
    exact hs.2
  have hsecond : ‖(g h - g₁ 0 * h) - (g 0 - g₁ 0 * 0)‖ ≤ (A*h) * ‖h - 0‖ := by
    refine (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => g s - g₁ 0 * s) (f' := fun s => g₁ s - g₁ 0)
      (fun x hx => ?_) hfirst h00 ⟨hh.le, le_rfl⟩
    have hx' : HasDerivAt (fun s => g s - g₁ 0 * s) (g₁ x - g₁ 0) x := by
      have h := (hg x hx).sub ((hasDerivAt_id x).const_mul (g₁ 0))
      rw [mul_one] at h
      exact h
    exact hx'.hasDerivWithinAt
  rw [sub_zero, mul_zero, sub_zero, Real.norm_of_nonneg hh.le, Real.norm_eq_abs] at hsecond
  have hmul : |g₁ 0| * h ≤ 2*ε + (A*h)*h := by
    calc |g₁ 0| * h = |g₁ 0 * h| := by rw [abs_mul, abs_of_pos hh]
      _ = |(g h - g 0) - (g h - g₁ 0 * h - g 0)| := by congr 1; ring
      _ ≤ |g h - g 0| + |g h - g₁ 0 * h - g 0| := abs_sub _ _
      _ ≤ (ε + ε) + (A*h)*h := add_le_add ((abs_sub _ _).trans (add_le_add h1 h0)) hsecond
      _ = 2*ε + (A*h)*h := by ring
  have heq : 2*ε/h + A*h = (2*ε + (A*h)*h)/h := by field_simp
  rw [heq, le_div_iff₀ hh]
  exact hmul

end SigmaModel.RegularAgreement
