module

public import YMFlow.M3.Proofs.Slow.Calc2
public import YMFlow.Lib.Graphs.Graphs02
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Misc.Misc15

/-!
# l.slow, helper: exponential decay gives the class `RB`

The four kinds of sites (fine and coarse links and points, positions in coarse units) are counted by
`Lib.Graphs.count_of_inj`; a kernel at most `C e^{-c‖x - y‖}` is `RB`; a kernel of finite range with bounded
entries decays exponentially; `TKer.ExpDecay` bounds the coefficient of `t⁰`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {S S' : Type}

/-- The positions of a kind of sites are uniformly summable with exponential weights. -/
def Count (p : S → Dir → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ x : Dir → ℝ,
    Summable (fun s => Real.exp (-(c * ‖x - p s‖))) ∧ ∑' s, Real.exp (-(c * ‖x - p s‖)) ≤ K

theorem count_pt {r : ℝ} (hr : 0 < r) : Count (fun x : Pt ℤ => r • ptR x) := fun _ hc =>
  YMFlow.Lib.Graphs.count_of_inj _ id Function.injective_id hr (fun _ => rfl) hc

theorem count_link {r : ℝ} (hr : 0 < r) : Count (fun e : Link ℤ => r • midpt e) := fun _ hc =>
  YMFlow.Lib.Graphs.count_of_inj _ YMFlow.Lib.Graphs.linkInj YMFlow.Lib.Graphs.linkInj_injective
    (by positivity : (0 : ℝ) < r * (1 / 2)) (fun e => by rw [YMFlow.Lib.Graphs.midpt_eq, smul_smul]) hc

/-- Exponential decay gives `RB`. -/
theorem RB_of_exp {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} (hp' : Count p') {F : S → S' → LieEnd N} {C c : ℝ}
    (hc : 0 < c) (hF : ∀ s s', ‖F s s'‖ ≤ C * Real.exp (-(c * ‖p s - p' s'‖))) : Lib.Resolvent.RB p p' F := by
  intro M
  obtain ⟨CM, hCM0, hCM⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) M
  obtain ⟨K, hK⟩ := hp' (c / 2) (half_pos hc)
  set C' := max C 0
  have hle : ∀ s s', ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M ≤ C' * CM * Real.exp (-(c / 2 * ‖p s - p' s'‖)) := by
    intro s s'
    have h1 := (hF s s').trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg _))
    have h2 := hCM _ (norm_nonneg (p s - p' s'))
    calc ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M ≤ (C' * Real.exp (-(c * ‖p s - p' s'‖))) *
        (CM * Real.exp (c / 2 * ‖p s - p' s'‖)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C' * CM * (Real.exp (-(c * ‖p s - p' s'‖)) * Real.exp (c / 2 * ‖p s - p' s'‖)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  refine ⟨C' * CM * K, fun s => ?_⟩
  have hs := ((hK (p s)).1).mul_left (C' * CM)
  have hs' := Summable.of_nonneg_of_le (fun _ => by positivity) (hle s) hs
  refine ⟨hs', (hs'.tsum_le_tsum (hle s) hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hK (p s)).2 (by positivity)

/-- Finite range with bounded entries gives exponential decay. -/
theorem exp_of_range {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} {C r : ℝ}
    (hb : ∀ s s', ‖F s s'‖ ≤ C) (hr : ∀ s s', r < ‖p s - p' s'‖ → F s s' = 0) :
    ∀ s s', ‖F s s'‖ ≤ (max C 0 * Real.exp r) * Real.exp (-(1 * ‖p s - p' s'‖)) := by
  intro s s'
  by_cases h : r < ‖p s - p' s'‖
  · rw [hr s s' h, norm_zero]; positivity
  · replace h := not_lt.mp h
    calc ‖F s s'‖ ≤ max C 0 * 1 := by rw [mul_one]; exact (hb s s').trans (le_max_left _ _)
      _ ≤ max C 0 * (Real.exp r * Real.exp (-(1 * ‖p s - p' s'‖))) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      _ = _ := by ring

theorem RB_of_range {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} (hp' : Count p') {F : S → S' → LieEnd N} {C r : ℝ}
    (hb : ∀ s s', ‖F s s'‖ ≤ C) (hr : ∀ s s', r < ‖p s - p' s'‖ → F s s' = 0) : Lib.Resolvent.RB p p' F :=
  RB_of_exp hp' one_pos (exp_of_range hb hr)

/-- The value at `t = 0` in transport frames is the coefficient of `t⁰`. -/
theorem frame_zero {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S')
    (s : S) (s' : S') : F.frame X dS dS' 0 s s' = F 0 s s' := by
  simp [TKer.frame, TKer.eval, Fin.sum_univ_three, YMFlow.Lib.Misc.Upsilon_zero]

theorem tc_frame_zero {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S')
    (s : S) (s' : S') (α β : LieIdx N) :
    taylorCoeff 0 (fun t => F.frame X dS dS' t s s' α β) = F 0 s s' α β := by
  rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq, frame_zero]

/-- `TKer.ExpDecay` bounds the coefficient of `t⁰`. -/
theorem exp_of_expDecay {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.ExpDecay X dS dS') : ∃ C c : ℝ, 0 < c ∧ ∀ s s', ‖F 0 s s'‖ ≤ C * Real.exp (-(c * ‖dS.pos s - dS'.pos s'‖)) := by
  obtain ⟨C, c, hc, hC⟩ := h
  refine ⟨max C 0, c, hc, fun s s' => ?_⟩
  refine (Matrix.norm_le_iff (by positivity)).2 fun α β => ?_
  have := hC 0 s s' α β
  simp only [Fin.val_zero] at this
  rw [tc_frame_zero] at this
  exact this.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left (YMFlow.Lib.Poly.norm_le_enorm4 _) hc.le))) (Real.exp_nonneg _) (le_max_right _ _))

theorem RB_of_expDecay {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.ExpDecay X dS dS') (hc : Count dS'.pos) : Lib.Resolvent.RB dS.pos dS'.pos (F 0) := by
  obtain ⟨C, c, hc0, hC⟩ := exp_of_expDecay h
  exact RB_of_exp hc hc0 hC

end YMFlow.M3.Proofs.Slow
