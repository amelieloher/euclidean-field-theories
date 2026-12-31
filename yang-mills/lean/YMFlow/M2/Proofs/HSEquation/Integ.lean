module

public import YMFlow.M2.Proofs.HSEquation.Decomp
public import YMFlow.M2.Proofs.HSEquation.Rows
import YMFlow.Lib.Misc.Misc20
import YMFlow.Lib.Poly.PC2

/-!
# HSEquation, helper: the hypotheses at one setting, the averages are genuine, `Φ` is measurable

`Hyp` collects what l.hsequation uses at one setting: `Γ`, `J` vanish on the tree, (e.interpolation) and the
regularity of `f_{[e]}` (x.gaussequation), `F_e < ∞`, the row sums of `Γ` and `J`, `FunHyp S G G₀`, and the
a-priori bound `|∂_{e'}P| ≤ M_P` of `P = Σ_j s^jY_j + 𝓡` on the ball. From it: `FunHyp` for
`h_{e,a} = G⟨t_a, f_{[e]}⟩` with `2G₀F_e`, the integrability of the three averages, the measurability of `Φ`,
and the bound of `Σ_{e ∈ T} w_e` on the ball.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The hypotheses of the proof at one setting. -/
structure Hyp (S : EventSetting F m hm1 c₁ χ₀ D) (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ)
    (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ) (f G P : FF N (F.side m) (F.side (m + 1)) ℝ)
    (Ef : Field (Torus (F.side (m + 1))) (Lie N) → ℝ) (G₀ CΓ CJ MP : ℝ) : Prop where
  tree : ∀ e e', inTreeT K.b e → Γ e e' = 0
  tree' : ∀ e e', inTreeT K.b e' → Γ e e' = 0
  fmeas : Measurable fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) => f x.1 x.2
  fbm : ∀ e : FreeT K.b (F.side m), Measurable fun x : Field (Torus (F.side m)) (Lie N) ×
    Field (Torus (F.side (m + 1))) (Lie N) => fBracket Γ J f e.1 (zeroTree K.b x.1) x.2
  fbc : ∀ (e : FreeT K.b (F.side m)) B, ContDiff ℝ 1 fun A => fBracket Γ J f e.1 (zeroTree K.b A) B
  Em : Measurable Ef
  ident : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) → f A B - Ef B =
      (∑ e : FreeT K.b (F.side m), inner ℝ ((A - applyJT J B) e.1) (fBracket Γ J f e.1 A B)) -
        ∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 *
          ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))
  fin : ∀ e : FreeT K.b (F.side m), FeSup K.b Γ J f (2 * Real.log (F.βs m) ^ (2 * D + 7)) e.1 ≠ ⊤
  Γs : ∀ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m), |Γ e.1 e'.1| ≤ CΓ
  Js : ∀ e, ∑ f, |J e f| ≤ CJ
  funG : _root_.YMFlow.Byparts.FunHyp S G G₀
  Pm : ∀ e' : FreeT K.b (F.side m), Measurable fun x : Field (Torus (F.side m)) (Lie N) ×
    Field (Torus (F.side (m + 1))) (Lie N) => coordGrad (fun A' => P A' x.2) x.1 e'.1
  MP0 : 0 ≤ MP
  Pb : ∀ A B, InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B →
    ∀ e' : FreeT K.b (F.side m), ‖coordGrad (fun A' => P A' B) A e'.1‖ ≤ MP

variable {S : EventSetting F m hm1 c₁ χ₀ D} {Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ}
  {J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ} {f G P : FF N (F.side m) (F.side (m + 1)) ℝ}
  {Ef : Field (Torus (F.side (m + 1))) (Lie N) → ℝ} {G₀ CΓ CJ MP : ℝ}

namespace Hyp

/-- `F_e` as a real number. -/
abbrev Fe (_h : Hyp S Γ J f G P Ef G₀ CΓ CJ MP) (e : Link (Torus (F.side m))) : ℝ :=
  (FeSup K.b Γ J f (2 * Real.log (F.βs m) ^ (2 * D + 7)) e).toReal

variable (h : Hyp S Γ J f G P Ef G₀ CΓ CJ MP)
include h

theorem fe0 {A B} (hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B) (e : FreeT K.b (F.side m)) :
    ‖fBracket Γ J f e.1 A B‖ ≤ h.Fe e.1 :=
  (fe_le (h.fin e) e.2 hb.1 hb.2.1 hb.2.2).1

theorem fe1 {A B} (hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B) (e e' : FreeT K.b (F.side m)) :
    ‖fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0‖ ≤ h.Fe e.1 :=
  (fe_le (h.fin e) e'.2 hb.1 hb.2.1 hb.2.2).2

theorem Fe_nonneg (e : Link (Torus (F.side m))) : 0 ≤ h.Fe e := ENNReal.toReal_nonneg

theorem G0 {A B} (hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B) : |G A B| ≤ G₀ :=
  (h.funG.2.2.2 A B hb.1 hb.2.1 hb.2.2).1

theorem G1 {A B} (hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B) (e' : FreeT K.b (F.side m)) :
    ‖coordGrad (fun A' => G A' B) A e'.1‖ ≤ G₀ :=
  (h.funG.2.2.2 A B hb.1 hb.2.1 hb.2.2).2 e'.1 e'.2

theorem G₀_nonneg : 0 ≤ G₀ := h.funG.2.2.1

/-- **`FunHyp` for `h_{e,a}`** with `2G₀F_e`. -/
theorem funHyp_hfun (e : FreeT K.b (F.side m)) (a : LieIdx N) :
    _root_.YMFlow.Byparts.FunHyp S (hfun K.b Γ J f G e.1 a) (2 * G₀ * h.Fe e.1) := by
  obtain ⟨hGm, hGc, hG0, -⟩ := h.funG
  refine ⟨?_, fun B => ?_, by have := h.Fe_nonneg e.1; positivity, fun A B hA hAr hBr => ?_⟩
  · exact hGm.mul (Measurable.inner measurable_const (h.fbm e))
  · have e1 : (fun A => hfun K.b Γ J f G e.1 a (zeroTree K.b A) B) = fun A =>
        G (zeroTree K.b A) B * inner ℝ (lieBasis N a) (fBracket Γ J f e.1 (zeroTree K.b A) B) := by
      funext A; simp only [hfun, zeroTree_idem]
    rw [e1]
    exact (hGc B).mul (contDiff_const.inner ℝ (h.fbc e B))
  have hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B := ⟨hA, hAr, hBr⟩
  have hh := abs_hfun_le (f := f) hA e.1 a (h.G0 hb) (h.fe0 hb e)
  have hFe := h.Fe_nonneg e.1
  refine ⟨hh.trans (by nlinarith), fun e' he' => ?_⟩
  exact norm_coordGrad_hfun_le B hA he' a (hGc B) (h.fbc e B) (h.G0 hb)
    (h.G1 hb ⟨e', he'⟩) (h.fe0 hb e) (h.fe1 hb e ⟨e', he'⟩)

/-! ## The three integrands through jointly measurable functions -/

theorem meas_g1 : Measurable fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
    G x.1 x.2 * (f x.1 x.2 - Ef x.2) :=
  h.funG.1.mul (h.fmeas.sub (h.Em.comp measurable_snd))

/-- `𝓜_G f` through `G ∘ zeroTree`. -/
def MGG (_h : Hyp S Γ J f G P Ef G₀ CΓ CJ MP) : FF N (F.side m) (F.side (m + 1)) ℝ :=
  MGz K.b Γ J (fun A B => G (zeroTree K.b A) B) f

theorem MG_eq_MGG {A} (B) (hA : ∀ e, inTreeT K.b e → A e = 0) : MG Γ J G f A B = h.MGG A B :=
  MG_eq_MGz h.tree h.tree' G _ B hA fun e' => coordGrad_zt _ hA e'.2

theorem meas_MGG : Measurable fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
    h.MGG x.1 x.2 :=
  measurable_MGz _ h.fbm fun e' => measurable_coordGrad_zt G h.funG.1 h.funG.2.1 e'.1

/-- `G 𝓜_P f` through measurable pieces. -/
def g3z (_h : Hyp S Γ J f G P Ef G₀ CΓ CJ MP) : FF N (F.side m) (F.side (m + 1)) ℝ :=
  fun A B => G A B * MGz K.b Γ J (fun A' _ => P A' B) f A B

theorem g3_eq {A} (B) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    G A B * MG Γ J (fun A' _ => P A' B) f A B = h.g3z A B := by
  rw [g3z, MG_eq_MGz h.tree h.tree' _ _ B hA fun _ => rfl]

theorem meas_g3z : Measurable fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
    h.g3z x.1 x.2 := by
  refine h.funG.1.mul ?_
  unfold MGz
  exact Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun e' _ =>
    measurable_const.mul (Measurable.inner (h.fbm e) (h.Pm e'))

/-! ## Bounds on the ball -/

theorem bd_g1 {A B} (hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B) :
    |G A B * (f A B - Ef B)| ≤ G₀ * ((∑ e : FreeT K.b (F.side m), h.Fe e.1) *
      (2 * Real.log (F.βs m) ^ (2 * D + 7) * (1 + CJ) + CΓ * Fintype.card (LieIdx N))) := by
  have hρ : 0 ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := (norm_nonneg _).trans (hb.2.2 (Classical.arbitrary _))
  rw [abs_mul, h.ident A B hb.1]
  exact mul_le_mul (h.G0 hb) (abs_interp_le B hρ hb.2.1 hb.2.2 (fun e => h.fe0 hb e) (fun e e' => h.fe1 hb e e')
    h.Γs h.Js) (abs_nonneg _) h.G₀_nonneg

theorem bd_MG {A B} (hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B) :
    |MG Γ J G f A B| ≤ (∑ e : FreeT K.b (F.side m), h.Fe e.1) * (CΓ * G₀) :=
  Lib.Poly.abs_MG_le h.tree h.tree' G A B h.G₀_nonneg (fun e => h.fe0 hb e) (fun e' => h.G1 hb e') h.Γs

theorem bd_g3 {A B} (hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B) :
    |G A B * MG Γ J (fun A' _ => P A' B) f A B| ≤ G₀ * ((∑ e : FreeT K.b (F.side m), h.Fe e.1) * (CΓ * MP)) := by
  rw [abs_mul]
  exact mul_le_mul (h.G0 hb) (Lib.Poly.abs_MG_le h.tree h.tree' _ A B h.MP0 (fun e => h.fe0 hb e)
    (fun e' => h.Pb A B hb e') h.Γs) (abs_nonneg _) h.G₀_nonneg

/-- **The bound of `Σ_{e ∈ T} w_e` on the ball.** -/
theorem bd_far (T : Finset (FreeT K.b (F.side m))) {A B}
    (hb : InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B) :
    |∑ e ∈ T, wfun K.b Γ J f G P e.1 A B| ≤ ∑ e ∈ T, Fintype.card (LieIdx N) *
      (G₀ * h.Fe e.1 * (2 * Real.log (F.βs m) ^ (2 * D + 7) * (1 + CJ) + CΓ * (2 + MP))) := by
  have hρ : 0 ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := (norm_nonneg _).trans (hb.2.2 (Classical.arbitrary _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  exact abs_wfun_le B hb.1 e.1 (h.funG.2.1 B) (h.fbc e B) hρ h.MP0 hb.2.1 hb.2.2 (h.G0 hb) (h.G1 hb)
    (h.fe0 hb e) (h.fe1 hb e) (h.Pb A B hb) (h.Γs e) (h.Js e.1)

/-! ## The averages -/

variable (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL1 : 1 ≤ Real.log (F.βs m))
include hN hc hχ hL1

omit h hN hc hχ hL1 in
theorem meas_slice {g : FF N (F.side m) (F.side (m + 1)) ℝ}
    (hg : Measurable fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      g x.1 x.2) (B : Field (Torus (F.side (m + 1))) (Lie N)) : Measurable fun A => g A B :=
  hg.comp (measurable_id.prodMk measurable_const)

theorem avgInt1 (V) : M2.AvgIntegrable S (fun A B => G A B * (f A B - Ef B)) V :=
  avgIntegrable_of_bound hN hc hχ S hL1 _ (fun _ _ hb => h.bd_g1 hb) V
    (meas_slice (g := fun A B => G A B * (f A B - Ef B)) h.meas_g1 _)

theorem avgInt2 (V) : M2.AvgIntegrable S (MG Γ J G f) V := by
  refine (avgIntegrable_congr hN hc S _ h.MGG (fun A B hA => h.MG_eq_MGG B hA) V).2 ?_
  refine avgIntegrable_of_bound hN hc hχ S hL1 h.MGG
    (M := (∑ e : FreeT K.b (F.side m), h.Fe e.1) * (CΓ * G₀)) (fun A B hb => ?_) V (meas_slice h.meas_MGG _)
  rw [← h.MG_eq_MGG B hb.1]
  exact h.bd_MG hb

theorem avgInt3 (V) : M2.AvgIntegrable S (fun A B => G A B * MG Γ J (fun A' _ => P A' B) f A B) V := by
  refine (avgIntegrable_congr hN hc S _ h.g3z (fun A B hA => h.g3_eq B hA) V).2 ?_
  refine avgIntegrable_of_bound hN hc hχ S hL1 h.g3z
    (M := G₀ * ((∑ e : FreeT K.b (F.side m), h.Fe e.1) * (CΓ * MP))) (fun A B hb => ?_) V
    (meas_slice h.meas_g3z _)
  rw [← h.g3_eq B hb.1]
  exact h.bd_g3 hb

omit hχ hL1 in
theorem measurable_Phi (hχc : Continuous χ₀) :
    Measurable fun V => S.avg (fun A B => G A B * (f A B - Ef B)) V - S.avg (MG Γ J G f) V +
      S.avg (fun A B => G A B * MG Γ J (fun A' _ => P A' B) f A B) V := by
  have e2 : (fun V => S.avg (MG Γ J G f) V) = fun V => S.avg h.MGG V :=
    funext fun V => avg_congr hN hc S _ _ (fun A B hA => h.MG_eq_MGG B hA) V
  have e3 : (fun V => S.avg (fun A B => G A B * MG Γ J (fun A' _ => P A' B) f A B) V) =
      fun V => S.avg h.g3z V :=
    funext fun V => avg_congr hN hc S _ _ (fun A B hA => h.g3_eq B hA) V
  have m1 := Lib.Misc.measurable_avg hc hχc S (fun A B => G A B * (f A B - Ef B)) h.meas_g1
  have m2 := Lib.Misc.measurable_avg hc hχc S h.MGG h.meas_MGG
  have m3 := Lib.Misc.measurable_avg hc hχc S h.g3z h.meas_g3z
  rw [← e2] at m2
  rw [← e3] at m3
  exact (m1.sub m2).add m3

end Hyp

end YMFlow.M2.Proofs.HSEquation
