module

public import YMFlow.M2.Proofs.GraphsTorus.Step
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Taylor.Taylor27

/-!
# GraphsTorus: the error of one step of the periodised recursion

`wNew - U_{j,k+1,d}` is a sum of traces of old errors, the trace error of `U` and joins with one old error
in part (iv); its norm at the rate `r` is bounded by the old errors.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
variable {c₀ C₀ r g gE m : ℝ} {Γ J : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}

theorem ofReal_add_le {a b : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ ENNReal.ofReal x)
    (hb : b ≤ ENNReal.ofReal y) : a + b ≤ ENNReal.ofReal (x + y) := by
  rw [ENNReal.ofReal_add hx hy]; exact add_le_add ha hb

theorem trace_le (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {Γ' : FineZ b → FineZ b → ℝ} {g' : ℝ}
    (hg0 : 0 ≤ g') (hg' : ∀ x y, |Γ' x y| ≤ g') {d : ℕ} (F : MKern (FineZ b) (Link ℤ) N (d + 2)) {R : ℝ}
    (hR : kernANorm (posZ b) r F ≤ ENNReal.ofReal R) :
    kernANorm (posZ b) r (MKern.trace Γ' F) ≤ ENNReal.ofReal (g' * R) := by
  refine (X.hO.1 _ _ _ (posZ b) r g' Γ' d F X.hr hg').1.trans ?_
  rw [ENNReal.ofReal_mul hg0]; exact mul_le_mul' le_rfl hR

theorem err_lap (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {d : ℕ} (hd : 1 ≤ d)
    {F G : MKern (FineZ b) (Link ℤ) N (d + 2)} (hF : kernANorm (posZ b) r F ≠ ⊤)
    (hG : kernANorm (posZ b) r G ≠ ⊤) {R E : ℝ} (hR0 : 0 ≤ R) (hE0 : 0 ≤ E)
    (hR : kernANorm (posZ b) r (fun u => F u - G u) ≤ ENNReal.ofReal R)
    (hE : kernANorm (posZ b) r (MKern.trace (perErr b Lf Γ) G) ≤ ENNReal.ofReal E) :
    kernANorm (posZ b) r (fun u => MKern.lap (gamF b Γ) F u + MKern.lap (perErr b Lf Γ) F u -
      MKern.lap (gamF b Γ) G u) ≤ ENNReal.ofReal ((((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) * (g * R + gE * R + E)) := by
  have sZ := fun H (hH : kernANorm (posZ b) r H ≠ ⊤) =>
    (X.hO.1 _ _ _ (posZ b) r g (gamF b Γ) d H X.hr X.hg).2 hd hH
  have sE := fun H (hH : kernANorm (posZ b) r H ≠ ⊤) =>
    (X.hO.1 _ _ _ (posZ b) r gE (perErr b Lf Γ) d H X.hr X.hgE).2 hd hH
  have e : (fun u => MKern.lap (gamF b Γ) F u + MKern.lap (perErr b Lf Γ) F u - MKern.lap (gamF b Γ) G u) =
      fun u => (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) * ((MKern.trace (gamF b Γ) (fun u => F u - G u) u +
        MKern.trace (perErr b Lf Γ) (fun u => F u - G u) u) + MKern.trace (perErr b Lf Γ) G u) := by
    funext u
    simp only [MKern.lap]
    rw [Lib.SUChart.trace_sub _ u (sZ F hF u) (sZ G hG u), Lib.SUChart.trace_sub _ u (sE F hF u) (sE G hG u)]
    ring
  have hc : 0 ≤ ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 := by positivity
  rw [e]
  refine (Lib.Resolvent.kernANorm_smul_le _ r _ _).trans ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  refine mul_le_mul' le_rfl ((Lib.Taylor.kernANorm_add_le _ r _ _).trans (ofReal_add_le (add_nonneg (mul_nonneg X.hg0 hR0) (mul_nonneg X.hgE0 hR0)) hE0
    ((Lib.Taylor.kernANorm_add_le _ r _ _).trans (ofReal_add_le (mul_nonneg X.hg0 hR0) (mul_nonneg X.hgE0 hR0)
      (trace_le X X.hg0 X.hg _ hR) (trace_le X X.hgE0 X.hgE _ hR))) hE))

theorem bilin_le2 (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {p p' d : ℕ} (h : p + p' = d)
    (F : MKern (FineZ b) (Link ℤ) N (p + 1)) (G : MKern (FineZ b) (Link ℤ) N (p' + 1)) {B₁ B₂ : ℝ}
    (hB1 : 0 ≤ B₁) (hF : kernANorm (posZ b) r F ≤ ENNReal.ofReal B₁)
    (hG : kernANorm (posZ b) r G ≤ ENNReal.ofReal B₂) :
    kernANorm (posZ b) r (MKern.bilin (gamF b Γ) h F G) ≤
      ENNReal.ofReal (((p : ℝ) + 1) * ((p' : ℝ) + 1) * (m * (B₁ * B₂))) := by
  refine (Lib.Resolvent.kernANorm_smul_le _ r _ _).trans ?_
  have hc : 0 ≤ ((p : ℝ) + 1) * ((p' : ℝ) + 1) := by positivity
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  refine mul_le_mul' le_rfl ?_
  refine (X.hO.2.2.2.1 _ _ _ (posZ b) r d _).trans
    ((X.hO.2.1 _ _ _ (posZ b) r (gamF b Γ) p p' d h F G X.hr).1.trans ?_)
  rw [← mul_assoc]
  exact Lib.Misc.ofReal_mul_le (mul_nonneg X.hm0 hB1) (Lib.Misc.ofReal_mul_le X.hm0 X.hm hF) hG

theorem bilin_sub (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {p p' d : ℕ} (h : p + p' = d) (hd : 1 ≤ d)
    {W₁ U₁ : MKern (FineZ b) (Link ℤ) N (p + 1)} {W₂ U₂ : MKern (FineZ b) (Link ℤ) N (p' + 1)}
    (hW1 : kernANorm (posZ b) r W₁ ≠ ⊤) (hU1 : kernANorm (posZ b) r U₁ ≠ ⊤)
    (hW2 : kernANorm (posZ b) r W₂ ≠ ⊤) (hU2 : kernANorm (posZ b) r U₂ ≠ ⊤) :
    (fun u => MKern.bilin (gamF b Γ) h W₁ W₂ u - MKern.bilin (gamF b Γ) h U₁ U₂ u) =
      fun u => MKern.bilin (gamF b Γ) h (fun v => W₁ v - U₁ v) W₂ u +
        MKern.bilin (gamF b Γ) h U₁ (fun v => W₂ v - U₂ v) u := by
  have hm : lineNorm (posZ b ∘ Sum.inl) (posZ b ∘ Sum.inl) r (gamF b Γ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top X.hm
  have sJ := fun (F : MKern (FineZ b) (Link ℤ) N (p + 1)) (G : MKern (FineZ b) (Link ℤ) N (p' + 1))
    (hF : kernANorm (posZ b) r F ≠ ⊤) (hG : kernANorm (posZ b) r G ≠ ⊤) =>
    (X.hO.2.1 _ _ _ (posZ b) r (gamF b Γ) p p' d h F G X.hr).2 hd hm hF hG
  funext u
  simp only [MKern.bilin, MKern.sym]
  rw [← mul_sub, ← mul_add, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Lib.Misc.join_sub_left _ h W₂ _ (sJ W₁ W₂ hW1 hW2 _) (sJ U₁ W₂ hU1 hW2 _),
    Lib.Misc.join_sub_right _ h U₁ _ (sJ U₁ W₂ hU1 hW2 _) (sJ U₁ U₂ hU1 hU2 _)]
  ring

theorem kernANorm_le_of_sub {X' R : Type} [CommRing R] [CoordAbs R] (pos : X' → Pt R) (r : ℝ) {d : ℕ}
    (W U : (Fin d → X' × LieIdx N) → ℝ) :
    kernANorm pos r W ≤ kernANorm pos r U + kernANorm pos r (fun u => W u - U u) := by
  have := Lib.Taylor.kernANorm_add_le pos r U (fun u => W u - U u)
  simpa using this

end YMFlow.M2.Proofs.GraphsTorus
