module
public import YMFlow.M2.Proofs.Polynomials.Avg
public import YMFlow.Paper.Defs.S9
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import YMFlow.Lib.OneStep.PJ2

/-!
# Polynomials, helper: (e.onerecursion), l.hsequation with `G = 1`

For `G = 1` (`FunHyp S 1 1`), `𝓜_1 f = 0` and l.hsequation reads
`‖⟨f⟩ - ⟨1⟩ E[f(JB+Z,B)] + ⟨𝓜_{Σ s^jY_j + 𝓡} f⟩‖_{p,𝒰} ≤ C β_m^{-w-(n+1)/2+ε}` (09:287-289 and (e.onerecursion)).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem coordGrad_const {R : Type} [CommRing R] [DecidableEq R] (c : ℝ) (A : Field R (Lie N)) (e : Link R) :
    coordGrad (fun _ : Field R (Lie N) => c) A e = 0 := by
  unfold coordGrad
  simp

theorem MG_const {Lc Lf : ℕ+} (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (c : ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : MG Γ J (fun _ _ => c) f A B = 0 := by
  unfold MG
  simp [coordGrad_const]

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem funHyp_one (S : EventSetting F m hm1 c₁ χ₀ D) : _root_.YMFlow.Byparts.FunHyp S (fun _ _ => 1) 1 :=
  ⟨measurable_const, fun _ => contDiff_const, zero_le_one, fun A B _ _ _ =>
    ⟨by simp, fun e' _ => by rw [coordGrad_const, norm_zero]; exact zero_le_one⟩⟩

/-- **(e.onerecursion)**: l.hsequation with `G = 1`. -/
theorem onerec (hHS : M2.HSEquation.Stmt N ε K) (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ)
    (H : HaarChart N) (c₁ : ℝ) (hc : LogRadius N c₁) (χ₀ : ℝ → ℝ) (hχ : CutoffSpec χ₀) (D : ℝ) (hD : 6 ≤ D)
    (n : ℕ) (w : ℝ) (hw : 0 ≤ w) (p : ℝ) (hp : 1 ≤ p) (ε₁ : ℝ) (hε₁ : 0 < ε₁) (Cf Cfar : ℝ → ℝ) :
    ∃ A₀ C : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D), A₀ ≤ F.βs m →
      ∀ f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ,
        Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
          f x.1 x.2) → InterpHyp F m f →
        (∀ ε' : ℝ, 0 < ε' → ∑ e : FreeT K.b (F.side m),
          FeSup K.b (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) f
            (2 * Real.log (F.βs m) ^ (2 * D + 7)) e.1 ≤
          ENNReal.ofReal (Cf ε' * F.βs m ^ (-w + ε'))) →
        (∀ v : ℝ, ∑ e ∈ Finset.univ.filter (fun e : FreeT K.b (F.side m) =>
            Real.log (F.βs m) ^ 5 < (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ)),
            FeSup K.b (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
              (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) f
              (2 * Real.log (F.βs m) ^ (2 * D + 7)) e.1 ≤ ENNReal.ofReal (Cfar v * F.βs m ^ (-v))) →
        let Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
        let J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
        let G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
          fun A' B => ∑ j ∈ Finset.Icc 1 n, S.s ^ j * torusYj K (W F m hm1.prev) H j A' B +
            remainderR F m hm1.prev (W F m hm1.prev) A'
        let Ψ : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
          S.avg f V - S.avg (fun _ _ => (1 : ℝ)) V * gaussExpT Γ (fun Z => f (applyJT J (S.Bfld V) + Z) (S.Bfld V)) +
            S.avg (MG Γ J G f) V
        (CovPSDT N Γ ∧ ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
            Integrable (fun x => f (applyJT J B + fieldOfCoord x) B)
              (multivariateGaussian 0 (covMatT (N := N) Γ))) ∧
        (∀ V ∈ S.𝒰, M2.AvgIntegrable S f V ∧ M2.AvgIntegrable S (MG Γ J G f) V) ∧
        AEMeasurable Ψ ((F.law (m + 1) hm1).restrict S.𝒰) ∧
        normPU (F.law (m + 1) hm1) S.𝒰 p Ψ ≤
          ENNReal.ofReal (C * F.βs m ^ (-w - ((n : ℝ) + 1) / 2 + ε₁)) := by
  obtain ⟨A₀, C, hAC⟩ := hHS c Cj q u CW CR H c₁ hc χ₀ hχ D hD n w hw p hp ε₁ hε₁ Cf Cfar
  refine ⟨A₀, C, fun W hW F m hm1 S hA₀ f hfm hfI hCf hCfar => ?_⟩
  have h := hAC W hW F m hm1 S hA₀ f hfm hfI hCf hCfar (fun _ _ => 1) 1 (funHyp_one S)
  simp only [one_mul, mul_one] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro Γ J G Ψ
  have hone : ∀ V, M2.AvgIntegrable S (fun _ _ => (1 : ℝ)) V := fun V => by
    unfold M2.AvgIntegrable
    simpa using integrable_chi S hc hχ V
  have hf : ∀ V ∈ S.𝒰, M2.AvgIntegrable S f V := fun V hV => by
    have := Lib.OneStep.avgIntegrable_add S V (h2 V hV).1
      (Lib.OneStep.avgIntegrable_const_mul S V (gaussExpT Γ (fun Z => f (applyJT J (S.Bfld V) + Z) (S.Bfld V)))
        (hone V))
    refine Lib.OneStep.avgIntegrable_congr S V (fun U => ?_) this
    simp only [mul_one]
    ring
  have hG : ∀ V ∈ S.𝒰, M2.AvgIntegrable S (MG Γ J G f) V := fun V hV => (h2 V hV).2.2
  have hΨ : ∀ V ∈ S.𝒰, S.avg (fun A B => f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B)) V -
      S.avg (MG Γ J (fun _ _ => 1) f) V +
      S.avg (fun A B => MG Γ J (fun A' _ => ∑ j ∈ Finset.Icc 1 n, S.s ^ j *
        torusYj K (W F m hm1.prev) H j A' B + remainderR F m hm1.prev (W F m hm1.prev) A') f A B) V = Ψ V := by
    intro V hV
    have e1 : S.avg (fun A B => f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B)) V =
        S.avg f V - S.avg (fun _ _ => (1 : ℝ)) V *
          gaussExpT Γ (fun Z => f (applyJT J (S.Bfld V) + Z) (S.Bfld V)) := by
      set E := gaussExpT Γ (fun Z => f (applyJT J (S.Bfld V) + Z) (S.Bfld V))
      calc S.avg (fun A B => f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B)) V
          = S.avg (fun A B => f A B - E * 1) V := Lib.OneStep.avg_congr S V fun U => by simp [E]
        _ = S.avg f V - S.avg (fun _ _ => E * 1) V :=
            Lib.OneStep.avg_sub S V (hf V hV) (Lib.OneStep.avgIntegrable_const_mul S V E (hone V))
        _ = S.avg f V - S.avg (fun _ _ => (1 : ℝ)) V * E := by
            rw [Lib.OneStep.avg_const_mul S V E (fun _ _ => (1 : ℝ))]
            ring
    have e2 : S.avg (MG Γ J (fun _ _ => 1) f) V = 0 := by
      unfold EventSetting.avg
      simp [MG_const]
    rw [e1, e2, sub_zero]
    rfl
  refine ⟨h1, fun V hV => ⟨hf V hV, hG V hV⟩, ?_, ?_⟩
  · refine h3.congr ?_
    filter_upwards [ae_restrict_mem S.𝒰_meas] with V hV
    exact hΨ V hV
  · rw [← Lib.OneStep.normPU_congr S.𝒰_meas hΨ]
    exact h4

end YMFlow.M2.Proofs.Polynomials
