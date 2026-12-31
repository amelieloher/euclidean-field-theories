module

public import SigmaModel.Proofs.Loc.Near.ExponentAmbient
public import SigmaModel.Proofs.Loc.Near.PolygonControl
import Mathlib.Tactic.Linarith

/-! Crude frozen derivatives and the restoration error in `LocDerivativeNear`
(L3002 and L3008). -/

public section

namespace SigmaModel.LocNear

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

omit [Fintype G] [AddCommGroup G] in
private theorem exponent_word_linear (w : LocWord G n) (q : Config G n)
    (b : ℝ) (K P F : Config G n → ℝ)
    (hK : ContDiffAt ℝ w.length (fun t => K (locSpinFlow w t q)) 0)
    (hP : ContDiffAt ℝ w.length (fun t => P (locSpinFlow w t q)) 0)
    (hF : ContDiffAt ℝ w.length (fun t => F (locSpinFlow w t q)) 0) :
    locWordDeriv w (fun p => -b * K p - P p - F p) q =
      -b * locWordDeriv w K q - locWordDeriv w P q - locWordDeriv w F q := by
  rw [word_sub w q _ F ((contDiffAt_const.mul hK).sub hP) hF,
    word_sub w q _ P (contDiffAt_const.mul hK) hP, word_smul w q _ K hK]

private theorem smooth_word_time {M : ℕ} {u δ : ℝ} (F : TermFamily ℝ n G)
    (hF : F.IsRegular T 8 M u 64 δ) (hu : 0 < u) (hu' : u ≤ 1) (keep : Finset G → Prop)
    (base q : Config G n) (hq : ∀ Y, T.Short u Y base → ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u)
    (w : LocWord G n) (hw : w.IsUnit) (hl : w.length ≤ 8) :
    ContDiffAt ℝ w.length (fun t => frozenSmooth T F u keep base (locSpinFlow w t q)) 0 := by
  obtain ⟨f, hf, he⟩ := frozen_smooth_ambient T F hF hu hu' keep base q hq
  simp only [← he]
  let g := fun t => Bg.ambientConfig (locSpinFlow w t q)
  have hg : ContDiff ℝ w.length g := by
    simp only [g, spin_flow_ambient w hw]
    exact (smooth_ambient_flow w w.length).comp (contDiff_id.prodMk contDiff_const)
  have hq' : g 0 = Bg.ambientConfig q := zero_ambient_flow w hw q
  have h := hf.of_le (show (w.length : WithTop ℕ∞) ≤ 8 by exact_mod_cast hl)
  rw [← hq'] at h
  exact h.comp 0 hg.contDiffAt

theorem exponent_bounds (n k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8)
    {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {CL : ℝ} (K : StepRules)
    (hv : K.geom.IsValid φ L CL) (hc₀ : K.geom.c₀ ≤ 1) (σ : ℕ → ℕ → ℝ)
    (hpoly : ∀ i, CoefBound (K.poly i) σ CL) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G]
      (T : Periods G) (i M : ℕ) (b u δ rad d : ℝ) (F : TermFamily ℝ n G)
      (_hF : F.IsRegular T 8 M u 64 δ) (_hb : 1 ≤ b) (_hu : 0 < u) (_hu' : u ≤ 1)
      (_hinv : b⁻¹ ≤ u) (_hδ : (M : ℝ) ^ 2 * δ ≤ 4) (_hrad : 8 ≤ rad) (_hd : 0 ≤ d)
      (S : Finset G) (base q : Config G n)
      (_hshort : ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff base e‖ ≤ u)
      (_hmask : ∀ e : EdgeOf G, T.mask K.geom.rStar u base e ≠ 1 →
        ∀ x ∈ S, d ≤ (T.graphDist e.1 x : ℝ))
      (_hq : ∀ Y, T.Short u Y base → ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u)
      (w : LocWord G n), w.length = k → w.IsUnit → S.card ≤ k → (∀ d ∈ w, d.1 ∈ S) →
      |locWordDeriv w (locExponent T K i b u F false 0 base) q| ≤ C * b ^ k ∧
      |locWordDeriv w (locExponent T K i b u F true rad base) q -
        locWordDeriv w (locExponent T K i b u F false 0 base) q| ≤
        C * b ^ k * (Real.exp (-d / K.geom.rStar) + Real.exp (-c * rad) +
          Real.exp (-32 * (rad / (3 * M : ℝ)))) := by
  classical
  obtain ⟨B, hB, hkin⟩ := kinetic_bounds k hk hv hc₀
  obtain ⟨A, c, hA, hc, hpol⟩ := polygon_tail_control n k hk σ (fun p hp => (hpoly 0 p hp).1)
  obtain ⟨C, hC, hS⟩ := frozen_smooth_bound k hk hk8
  have hCL : 0 ≤ CL := by simpa using (hpoly 0 (1, 2) (by simp [polyOrders])).2 ∅
  let D := B + A * CL + 4 * C
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, c, hD, hc, ?_⟩
  intro G _ _ T i M b u δ rad d F hF hb hu hu' hinv hδ hrad hd S base q hshort hmask hq
    w hl hw hSc hs
  have hM : 1 ≤ M := hF.scale_pos
  have hδ0 : 0 ≤ δ := by
    obtain ⟨N, _, hN⟩ := hF.bound
    simpa using hN 0 ∅
  have hlen : 1 ≤ w.length := by rwa [hl]
  have hlen8 : w.length ≤ 8 := by rwa [hl]
  let a := fun restore => kineticPart T K.geom i u restore base
  let p (restore : Bool) : Config G n → ℝ := polynomialPart T (K.poly i) b K.sym
    (fun p o d => polyShort T K u base p o d ∧ (restore = true → polyWithin T K rad p o d))
  let f := fun restore => frozenSmooth T F u (fun P => restore = true → LocWithin T rad P) base
  let g := frozenSmooth T F u (fun P => ¬ LocWithin T rad P) base
  let J := locWordDeriv w
  have hfb (x : Config G n) : f false x = f true x + g x := by
    simp only [f, g, eq_self, Bool.false_eq_true, true_implies, false_implies]
    exact smooth_partition T F u (LocWithin T rad) base x
  have hpb : p false = polynomialPart T (K.poly i) b K.sym (polyShort T K u base) := by
    simp only [p, Bool.false_eq_true, false_implies, and_true]
  have hpt : p true = polynomialPart T (K.poly i) b K.sym
      (fun p o d => polyShort T K u base p o d ∧ polyWithin T K rad p o d) := by
    simp only [p, eq_self, true_implies]
  have hJ (restore : Bool) :
      J (locExponent T K i b u F restore rad base) q =
        -b * J (a restore) q - J (p restore) q - J (f restore) q := by
    have hf := smooth_word_time T F hF hu hu' (fun P => restore = true → LocWithin T rad P)
      base q hq w hw hlen8
    obtain ⟨_, _, _, _, hp⟩ := polynomial_local n k σ (fun p hp => (hpoly i p hp).1)
    obtain ⟨P', c', hP', hEq, _⟩ := hp T (K.poly i) CL (hpoly i) b hb K.sym
      (fun p o d => polyShort T K u base p o d ∧ (restore = true → polyWithin T K rad p o d))
      0 le_rfl (fun p _ o d _ => by unfold polyLength; positivity) S q
    have hp' : ContDiffAt ℝ w.length (fun t => p restore (locSpinFlow w t q)) 0 := by
      have he t : p restore (locSpinFlow w t q) =
          P' (Bg.ambientConfig (locSpinFlow w t q)) + c' :=
        hEq _ (fun x hx => flow_fixed_outside w q hw S hs t x hx)
      simp only [he, spin_flow_ambient w hw]
      have hpw : ContDiff ℝ w.length P' := by simpa only [hl] using hP'
      exact ((hpw.comp ((smooth_ambient_flow w w.length).comp
        (contDiff_id.prodMk contDiff_const))).add contDiff_const).contDiffAt
    have ha' : ContDiffAt ℝ w.length (fun t => a restore (locSpinFlow w t q)) 0 := by
      obtain ⟨ha, he⟩ := kinetic_pullback T hv i u restore base q w hw S hs hshort
      simp only [a, he, spin_flow_ambient w hw]
      exact (((ha.of_le (by simp)).comp ((smooth_ambient_flow w w.length).comp
        (contDiff_id.prodMk contDiff_const))).add contDiff_const).contDiffAt
    have he : locExponent T K i b u F restore rad base =
        fun v => -b * a restore v - p restore v - f restore v :=
      funext fun v => locExponent_parts T K i b u F restore rad base v
    rw [he]
    exact exponent_word_linear w q b (a restore) (p restore) (f restore) ha' hp' hf
  have hS0 := hS T F hF hu hu' (fun _ => True) base q hq 0 (by intros; positivity) w hl hw
  have hS1 := hS T F hF hu hu' (fun P => ¬ LocWithin T rad P) base q hq
    (rad / (3 * M : ℝ)) (fun _ hp => dropped_smooth_load T hM hp) w hl hw
  simp only [mul_zero, Real.exp_zero, mul_one] at hS0
  have hS0' : |J (f false) q| ≤ C * (M : ℝ) ^ 2 * δ * u⁻¹ ^ k := by
    simpa only [f, Bool.false_eq_true, false_implies] using hS0
  have hS1' : |J (f true) q - J (f false) q| ≤
      C * (M : ℝ) ^ 2 * δ * u⁻¹ ^ k * Real.exp (-32 * (rad / (3 * M : ℝ))) := by
    have he : J (f false) q = J (f true) q + J g q := by
      have h₁ := smooth_word_time T F hF hu hu' (LocWithin T rad) base q hq w hw hlen8
      have h₂ := smooth_word_time T F hF hu hu' (fun P => ¬ LocWithin T rad P)
        base q hq w hw hlen8
      have h₁' : ContDiffAt ℝ w.length (fun t => f true (locSpinFlow w t q)) 0 := by
        simpa only [f, eq_self, true_implies] using h₁
      refine Eq.trans ?_ (word_add w q (f true) g h₁' h₂)
      simp only [J, locWordDeriv, hfb]
    rw [he, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
    exact hS1
  obtain ⟨ha0, ha1⟩ := hkin T i u d S base q w hw hl hs hSc hshort hmask
  obtain ⟨hp0, hp1⟩ := hpol T K i CL (hpoly i) b u rad hb hrad base q S w hl hw hs hSc
  rw [← hpb, ← hpt] at hp1
  rw [← hpb] at hp0
  have hU' : u⁻¹ ≤ b := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le hb)) hinv
  have hU : u⁻¹ ^ k ≤ b ^ k := pow_le_pow_left₀ (inv_nonneg.mpr hu.le) hU' _
  have hbk : b ≤ b ^ k := by simpa using pow_le_pow_right₀ hb hk
  have hSmoothBudget : C * (M : ℝ) ^ 2 * δ * u⁻¹ ^ k ≤ (4 * C) * b ^ k := by
    have ht := mul_le_mul hδ hU (pow_nonneg (inv_nonneg.mpr hu.le) k) (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left ht hC]
  have hzero : locExponent T K i b u F false 0 base =
      locExponent T K i b u F false rad base := funext fun p =>
    (locExponent_false_rad T K i b u F rad base p).symm
  change |J (locExponent T K i b u F false 0 base) q| ≤ _ ∧
    |J (locExponent T K i b u F true rad base) q -
      J (locExponent T K i b u F false 0 base) q| ≤ _
  rw [hzero, hJ false, hJ true]
  constructor
  · calc
      _ ≤ b * |J (a false) q| + |J (p false) q| + |J (f false) q| := by
        refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl |>.trans_eq ?_)
        rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ b by linarith)]
      _ ≤ b ^ k * B + (A * CL) * b ^ k + (4 * C) * b ^ k := by
        have h₁ := mul_le_mul hbk ha0 (abs_nonneg _) (show 0 ≤ b ^ k by positivity)
        have h₂ := hp0.trans (mul_le_mul_of_nonneg_left hbk (by positivity))
        have h₃ := hS0'.trans hSmoothBudget
        exact add_le_add (add_le_add h₁ h₂) h₃
      _ = _ := by dsimp [D]; ring
  · rw [show (-b * J (a true) q - J (p true) q - J (f true) q) -
        (-b * J (a false) q - J (p false) q - J (f false) q) =
        (-b) * (J (a true) q - J (a false) q) -
          (J (p true) q - J (p false) q) - (J (f true) q - J (f false) q) by ring]
    calc
      _ ≤ b * |J (a true) q - J (a false) q| + |J (p true) q - J (p false) q| +
          |J (f true) q - J (f false) q| := by
        refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl |>.trans_eq ?_)
        rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ b by linarith)]
      _ ≤ D * b ^ k * Real.exp (-d / K.geom.rStar) + D * b ^ k * Real.exp (-c * rad) +
          D * b ^ k * Real.exp (-32 * (rad / (3 * M : ℝ))) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · have hBD : B ≤ D := by dsimp [D]; linarith [mul_nonneg hA.le hCL]
          refine (mul_le_mul hbk ha1 (abs_nonneg _) (by positivity)).trans ?_
          calc
            _ = (B * b ^ k) * Real.exp (-d / K.geom.rStar) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBD (by positivity)) (Real.exp_pos _).le
        · have hAD : A * CL ≤ D := by dsimp [D]; linarith
          refine hp1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          exact mul_le_mul hAD hbk (by positivity) hD.le
        · refine hS1'.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          have hD' : 4 * C ≤ D := by dsimp [D]; linarith [mul_nonneg hA.le hCL]
          exact hSmoothBudget.trans (mul_le_mul_of_nonneg_right hD' (by positivity))
      _ = _ := by ring

end SigmaModel.LocNear
