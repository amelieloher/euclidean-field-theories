module

public import SigmaModel.Proofs.Excess.Slope.ShiftedBounds
public import SigmaModel.Proofs.Excess.Slope.MovingLimit
public import SigmaModel.Proofs.Excess.Continuation.Continuation
public import SigmaModel.Statements.Count.Rotation

/-! Verification of the slit hypotheses for CountSlope (L7163–L7191).
-/

public section

open Filter MeasureTheory
open scoped Topology Matrix

namespace SigmaModel.CountSlopeAux

/-- The common data of the limit argument at one choice of parameters. -/
structure SlopeInput (n : ℕ) (h : ℝ → ℕ) (D : CountFamily n) (p : ℝ → ℝ) (C : ℝ) : Prop where
  tendsto : Tendsto h atTop atTop
  press : ∀ β, 0 < β → IsPressure n β (p β)
  mesh : ∀ᶠ β in atTop, CountMesh (D.g p β)
  bound : ∀ᶠ β in atTop, ∀ (t : ℝ) (w : ℕ), 2 ≤ t → 3 ≤ w →
      (1 : ℝ) * h β ≤ t → (1 : ℝ) * h β ≤ (w : ℝ) →
      0 ≤ D.g p β t w ∧ D.g p β t w ≤ C * t * w / (h β : ℝ) ^ 2

theorem slitData_of_named (hreal : CountRealTime.Stmt) {n : ℕ} (hn : 3 ≤ n)
    {h : ℝ → ℕ} {D : CountFamily n}
    {p : ℝ → ℝ} {C : ℝ} (I : SlopeInput n h D p C) {k₀ : ℕ}
    (hrot : ∀ (k : ℕ), k₀ + 1 ≤ k → ∀ (m : ℕ), 0 < m → ∀ ε > (0 : ℝ), ∀ᶠ β in atTop,
      ∀ (hb : 0 < k * h β) (hm : 0 < m), |countShiftLogDiff n β (k * h β) m hb hm| < ε)
    (U : Ultrafilter ℝ) (hU : (U : Filter ℝ) ≤ atTop) (G : ℝ → ℝ → ℝ)
    (hlim : CountLimit U h (D.g p) 1 C G) (hshape : CountLimitShape 1 C G)
    (hnorm : CountNormLimits U h 1 G (D.a p) D.s) (k : ℕ) (hk : k₀ + 9 ≤ k) :
    CountSlitData (countSlope 1 G) k := by
  have hkR : (9 : ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
  have hkpos : 0 < k := by omega
  have hbig : ∀ᶠ β in atTop, 0 < β ∧ 1 ≤ h β :=
    (eventually_gt_atTop 0).and (I.tendsto.eventually_ge_atTop 1)
  refine CountContinuation.proof U hU h (D.g p) D.s (D.a p) 1 C G k one_pos (by linarith)
    I.tendsto hlim hshape hnorm ?_ ?_
  · filter_upwards [hU hbig] with β hβ w hw
    have : NeZero w := ⟨by omega⟩
    have hh := (hreal n hn β (p β) hβ.1 (I.press β hβ.1) w hw (D β hβ.1 w hw)).2.2.1
    intro s hs t ht hst
    change D.s β t w ≤ D.s β s w
    rw [famS D hβ.1 hw, famS D hβ.1 hw]
    exact hh hs ht hst
  intro m hm
  dsimp only
  have hW (β : ℝ) : 4375 * m * k * h β = 625 * m * (7 * k * h β) := by ring
  -- choose the twisted trace at every temperature
  have hex : ∀ β : ℝ, ∃ F : ℂ → ℂ, ∀ (hβ : 0 < β) (hh : 1 ≤ h β),
      DifferentiableOn ℂ F {z | 2 < z.re} ∧
      (∀ z : ℂ, 2 < z.re → ‖F z‖ ≤ 1 + D.s β z.re (4375 * m * k * h β)) ∧
      (∀ t : ℕ, 3 ≤ t → ‖F t‖ ≤ Real.exp (D.g p β (7 * k * h β : ℕ) (625 * m * t) -
        t * D.a p β (4375 * m * k * h β))) ∧
      ‖F ((24 * k * h β : ℕ) : ℂ)‖ = Real.exp (
        countShiftLogDiff n β (k * h β) m (Nat.mul_pos hkpos hh) hm +
        D.g p β ((25 * (k * h β) : ℕ) : ℝ) (4200 * m * (k * h β)) -
        24 * k * (h β * D.a p β (4375 * m * k * h β))) := by
    intro β
    by_cases hc : 0 < β ∧ 1 ≤ h β
    swap
    · exact ⟨0, fun a b => (hc ⟨a, b⟩).elim⟩
    obtain ⟨hβ, hh⟩ := hc
    have hkh : 9 ≤ k * h β := by nlinarith
    obtain ⟨F, h1, h2, h3, h4⟩ := shifted_bounds hreal hn D p hβ (I.press β hβ)
      (7 * k * h β) m (by nlinarith) hm
    refine ⟨F, fun _ _ => ⟨h1, by simpa only [hW] using h2, by simpa only [hW] using h3, ?_⟩⟩
    have hq : Finite (Bg.Lattice ⧸ Bg.periodLattice !![((24 * k * h β : ℕ) : ℤ), 0;
        (7 * k * h β : ℕ), (625 * m * (7 * k * h β) : ℕ)]) :=
      countPeriodFinite _ (shiftDet _ _ _ (by nlinarith) (by positivity))
    rw [h4 (24 * k * h β) (by nlinarith) hq, hW]
    have : NeZero (25 * (k * h β)) := ⟨by omega⟩
    have hwide : 9 ≤ 4200 * m * (k * h β) := by nlinarith
    have : NeZero (4200 * m * (k * h β)) := ⟨by omega⟩
    have hexc := (hreal n hn β (p β) hβ (I.press β hβ) _
      (show 3 ≤ 4200 * m * (k * h β) by omega)
      (D β hβ _ (by omega))).2.2.2.2.2.2 (25 * (k * h β)) (by omega)
    rw [famG D p hβ (by omega), hexc]
    have hmat : countShiftMatrix (k * h β) m = !![((24 * k * h β : ℕ) : ℤ), 0;
        (7 * k * h β : ℕ), (625 * m * (7 * k * h β) : ℕ)] := by
      unfold countShiftMatrix
      push_cast
      congr! 1
      ring_nf
    have hpart : countShiftPartition n β (k * h β) m (Nat.mul_pos hkpos hh) hm =
        quotientPartition (Bg.periodLattice !![((24 * k * h β : ℕ) : ℤ), 0;
        (7 * k * h β : ℕ), (625 * m * (7 * k * h β) : ℕ)]) n β := by
      let _ := countPeriodFinite _ (countShiftMatrix_det (k * h β) m (Nat.mul_pos hkpos hh) hm)
      exact quotientPartition_eq (congrArg Bg.periodLattice hmat) n β
    unfold countShiftLogDiff excess
    rw [hpart]
    congr 1
    push_cast
    ring
  choose f hf using hex
  refine ⟨f, ?_, ?_⟩
  · filter_upwards [hU hbig] with β hβ
    obtain ⟨h1, h2, h3, -⟩ := hf β hβ.1 hβ.2
    exact ⟨h1, h2, h3⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmk : (9 : ℝ) ≤ m * k := by nlinarith
  have hdiff : Tendsto (fun β => if hc : 0 < k * h β ∧ 0 < m then
      countShiftLogDiff n β (k * h β) m hc.1 hc.2 else 0) (U : Filter ℝ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hU (hrot k (by omega) m hm ε hε)] with β hβ
    split_ifs with hc
    · simpa using hβ hc.1 hc.2
    · simpa using hε
  have hgl := (hlim.1 (25 * k) (by linarith) (4200 * m * k) (by nlinarith)).1.tendsto
    (fun β => ((25 * (k * h β) : ℕ) : ℝ)) (fun β => 4200 * m * (k * h β))
    (by filter_upwards [hU hbig] with β hβ
        have : 9 ≤ k * h β := by nlinarith [hβ.2]
        exact_mod_cast (show 2 ≤ 25 * (k * h β) by omega))
    (by filter_upwards [hU hbig] with β hβ
        have : 9 ≤ k * h β := by nlinarith [hβ.2]
        nlinarith)
    (by filter_upwards [hU hbig] with β hβ
        have : (h β : ℝ) ≠ 0 := by exact_mod_cast (show h β ≠ 0 by omega)
        push_cast; field_simp)
    (by filter_upwards [hU hbig] with β hβ
        have : (h β : ℝ) ≠ 0 := by exact_mod_cast (show h β ≠ 0 by omega)
        push_cast; field_simp)
  have hal := (hnorm (25 * k) (by linarith) (4375 * m * k) (by nlinarith)).1.tendsto
    (fun β => ((25 * (k * h β) : ℕ) : ℝ)) (fun β => 4375 * m * k * h β)
    (by filter_upwards [hU hbig] with β hβ
        have : 9 ≤ k * h β := by nlinarith [hβ.2]
        exact_mod_cast (show 2 ≤ 25 * (k * h β) by omega))
    (by filter_upwards [hU hbig] with β hβ
        have : 9 ≤ k * h β := by nlinarith [hβ.2]
        nlinarith)
    (by filter_upwards [hU hbig] with β hβ
        have : (h β : ℝ) ≠ 0 := by exact_mod_cast (show h β ≠ 0 by omega)
        push_cast; field_simp)
    (by filter_upwards [hU hbig] with β hβ
        have : (h β : ℝ) ≠ 0 := by exact_mod_cast (show h β ≠ 0 by omega)
        push_cast; field_simp)
  have htot := (hdiff.add hgl).sub (hal.const_mul (24 * (k : ℝ)))
  have hval : 0 + G (25 * k) (4200 * m * k) - 24 * (k : ℝ) *
      (countArea 1 G * (4375 * m * k) + countSlope 1 G (4375 * m * k)) =
      countResidual 1 G (25 * k) (24 * ((4375 * m * k : ℕ) : ℝ) / 25) -
        24 * k * countSlope 1 G ((4375 * m * k : ℕ) : ℝ) := by
    unfold countResidual
    push_cast
    rw [show (24 : ℝ) * (4375 * m * k) / 25 = 4200 * m * k by ring]
    ring
  rw [hval] at htot
  refine ((Real.continuous_exp.tendsto _).comp htot).congr' ?_
  filter_upwards [hU hbig] with β hβ
  obtain ⟨-, -, -, h4⟩ := hf β hβ.1 hβ.2
  rw [h4]
  have hc : 0 < k * h β ∧ 0 < m := ⟨Nat.mul_pos hkpos hβ.2, hm⟩
  simp only [Function.comp, dite_eq_left hc]

end SigmaModel.CountSlopeAux
