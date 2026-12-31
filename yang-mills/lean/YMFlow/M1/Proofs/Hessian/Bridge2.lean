module

public import YMFlow.M1.Proofs.Hessian.Bridge
public import YMFlow.Lib.Haar.PJ2

/-!
# Hessian, helper: `h = c - log Λ` and the `condLaw` average

For `V' = V(B + slice t)`: `exp(-H_{m+1}(V')) = κ Λ(t)` (Statement 6.7(a)), and
`∫ f d condLaw(V(B)) = Eng.avg f`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

section Slice

variable (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
  (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N)

theorem lintegral_condDensity_slice (hE : YMFlow.Facts.Calc.ExpBoundsStmt N) (hα : 0 < F.βs m)
    (hX : ∀ i, ‖X i‖ ≤ 1) (hcube : ∀ i, LinkOfCubeT S.o S.RY (e i)) (t : Fin 2 → ℝ) :
    ∫⁻ p, F.condDensity m hm1 (S.Vof (sliceB S V e X t) V) p ∂(Lib.Haar.muM F m) =
      ENNReal.ofReal (Eng.Lam (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) t) := by
  have h := eng_slice S V e X hE hα hX
  simp_rw [condDensity_slice S V e X hcube t]
  unfold Eng.Lam
  rw [ofReal_integral_eq_lintegral_ofReal (h.psi_int t)
    (Filter.Eventually.of_forall fun p => h.psi_nonneg t p)]

theorem exp_hOf (hA : YMFlow.CondLaw.PartA N ε K) (hE : YMFlow.Facts.Calc.ExpBoundsStmt N)
    (hα : 0 < F.βs m) (hX : ∀ i, ‖X i‖ ≤ 1) (hcube : ∀ i, LinkOfCubeT S.o S.RY (e i)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t, Real.exp (-S.hOf (sliceB S V e X t) V) =
      κ * Eng.Lam (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) t := by
  have hp := fun t => Lam_pos S V e X hE hα hX t
  have key : ∀ t, ENNReal.ofReal (Real.exp (-S.hOf (sliceB S V e X t) V)) =
      YMFlow.CondLaw.normFactor F m *
        ENNReal.ofReal (Eng.Lam (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) t) := by
    intro t
    rw [← lintegral_condDensity_slice S V e X hE hα hX hcube t]
    exact ((hA F m hm1).2.1 (S.Vof (sliceB S V e X t) V)).2
  have hne0 : YMFlow.CondLaw.normFactor F m ≠ 0 := by
    intro h0
    have := key 0
    rw [h0, zero_mul] at this
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' this
  have hnetop : YMFlow.CondLaw.normFactor F m ≠ ∞ := by
    intro h0
    have := key 0
    rw [h0, ENNReal.top_mul (ENNReal.ofReal_pos.2 (hp 0)).ne'] at this
    exact ENNReal.ofReal_ne_top this
  refine ⟨(YMFlow.CondLaw.normFactor F m).toReal, ENNReal.toReal_pos hne0 hnetop, fun t => ?_⟩
  have := congrArg ENNReal.toReal (key t)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hp t).le] at this
  exact this

theorem sliceB_zero : sliceB S V e X 0 = S.Bfld V := by
  simp [sliceB]

/-- `∫ f d condLaw(V(B)) = Eng.avg f`. -/
theorem integral_condLaw_eq_avg (hE : YMFlow.Facts.Calc.ExpBoundsStmt N) (hα : 0 < F.βs m)
    (hX : ∀ i, ‖X i‖ ≤ 1) (hcube : ∀ i, LinkOfCubeT S.o S.RY (e i))
    (f : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) → ℝ) :
    ∫ p, f p ∂(F.condLaw m hm1 (S.Vof (S.Bfld V) V)) =
      Eng.avg (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) f := by
  have h := eng_slice S V e X hE hα hX
  have hd : F.condDensity m hm1 (S.Vof (S.Bfld V) V) =
      fun p => ENNReal.ofReal (psi (wt S V) (F.βs m) (Rt S V e X) 0 p) := by
    funext p
    rw [← sliceB_zero S V e X, condDensity_slice S V e X hcube]
  have hmass : (Lib.Haar.muM F m).withDensity (F.condDensity m hm1 (S.Vof (S.Bfld V) V)) Set.univ =
      ENNReal.ofReal (Eng.Lam (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) 0) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := lintegral_condDensity_slice S V e X hE hα hX hcube 0
    rw [sliceB_zero] at this
    exact this
  unfold Flow.condLaw
  rw [hmass, integral_smul_measure, hd]
  have hmeas : Measurable fun p => ENNReal.ofReal (psi (wt S V) (F.βs m) (Rt S V e X) 0 p) :=
    ENNReal.measurable_ofReal.comp (h.psi_meas 0)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.psi_nonneg 0 _)]
  have hp := Lam_pos S V e X hE hα hX 0
  unfold Eng.avg
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, smul_eq_mul, div_eq_inv_mul]
  simp only [smul_eq_mul]
/-- The average of `f` over `P̃_{V(B)}`. -/
def Ec (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (f : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) → ℝ) : ℝ :=
  ∫ p, f p ∂(F.condLaw m hm1 (S.Vof (S.Bfld V) V))

theorem hess_bridge (hA : YMFlow.CondLaw.PartA N ε K) (hE : YMFlow.Facts.Calc.ExpBoundsStmt N)
    (hα : 0 < F.βs m) (hX : ∀ i, ‖X i‖ ≤ 1) (hcube : ∀ i, LinkOfCubeT S.o S.RY (e i)) :
    ContDiff ℝ 2 (fun t => S.hOf (sliceB S V e X t) V) ∧
    fderiv ℝ (fderiv ℝ (fun t => S.hOf (sliceB S V e X t) V)) 0 (Pi.single 0 1) (Pi.single 1 1) =
      Ec S V (fun p => Phi2 (F.βs m) S.s (S.Bfld V) e X 0 1 (Qp F hm1 p)) -
        Ec S V (fun p => Phi1 (F.βs m) S.s (S.Bfld V) e X 0 (Qp F hm1 p) *
          Phi1 (F.βs m) S.s (S.Bfld V) e X 1 (Qp F hm1 p)) +
        Ec S V (fun p => Phi1 (F.βs m) S.s (S.Bfld V) e X 0 (Qp F hm1 p)) *
          Ec S V (fun p => Phi1 (F.βs m) S.s (S.Bfld V) e X 1 (Qp F hm1 p)) := by
  obtain ⟨κ, hκ, hexp⟩ := exp_hOf S V e X hA hE hα hX hcube
  have hp := Lam_pos S V e X hE hα hX
  have hfun : (fun t => S.hOf (sliceB S V e X t) V) = fun t =>
      -Real.log κ - Real.log (Eng.Lam (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) t) := by
    funext t
    have h1 := hexp t
    have h2 : -S.hOf (sliceB S V e X t) V = Real.log (κ * Eng.Lam (Lib.Haar.muM F m) (wt S V) (F.βs m) (Rt S V e X) t) := by
      rw [← h1, Real.log_exp]
    rw [Real.log_mul hκ.ne' (hp t).ne'] at h2
    linarith
  have h := eng_slice S V e X hE hα hX
  obtain ⟨hcd, hform⟩ := h.hess_formula hp (-Real.log κ) 0 1
  rw [hfun]
  refine ⟨hcd, ?_⟩
  rw [hform]
  have hs := tBounds_of hE (s_pos S hα)
  have e1 : ∀ a, Eng.phi1 (F.βs m) (Rt S V e X) a = fun p =>
      Phi1 (F.βs m) S.s (S.Bfld V) e X a (Qp F hm1 p) := by
    intro a; funext p
    unfold Eng.phi1 Phi1 Rt
    rw [DR_Gs hs (Qp F hm1) (S.Bfld V) e X 0 p]
  have e2 : Eng.phi2 (F.βs m) (Rt S V e X) 0 1 = fun p =>
      Phi2 (F.βs m) S.s (S.Bfld V) e X 0 1 (Qp F hm1 p) := by
    funext p
    unfold Eng.phi2 Phi2 Rt
    rw [D2c_Gs hs (Qp F hm1) (S.Bfld V) e X 1 0 p]
  have e3 : (fun x => Eng.phi1 (F.βs m) (Rt S V e X) 0 x * Eng.phi1 (F.βs m) (Rt S V e X) 1 x) =
      fun p => Phi1 (F.βs m) S.s (S.Bfld V) e X 0 (Qp F hm1 p) *
        Phi1 (F.βs m) S.s (S.Bfld V) e X 1 (Qp F hm1 p) := by
    funext p; rw [e1, e1]
  unfold Ec
  simp_rw [integral_condLaw_eq_avg S V e X hE hα hX hcube]
  rw [e2, e3, e1, e1]

end Slice

end YMFlow.M1.Hessian
