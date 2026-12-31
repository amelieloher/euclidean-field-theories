module

public import SigmaModel.Proofs.Spin.Divergence.ActualScore
public import SigmaModel.Proofs.Spin.Divergence.InteriorScore
public import SigmaModel.Proofs.Spin.Divergence.ScoreContraction
public import SigmaModel.Proofs.Spin.Divergence.ResidualAssembly

/-!
# Localized score comparison
L3364–L3367. The observation score cancels on full lifted blocks, while the
folded action score cancels in the interior. The far-zone bound uses the
exponential weight of the returned field.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace SigmaModel.SpinDivergence

open Bg
noncomputable section

variable {L r n : ℕ} [NeZero L] {G H : Type} [Fintype G] [Fintype H]
  [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
variable {D : SpinAuxiliary L r n} {g : StepGrid}
variable (T : Periods G) (T' : Periods H) (o : Lattice) (V : Config H n)

omit [Fintype G] [Fintype H] [AddCommGroup G] [DecidableEq G] in
theorem AuxiliaryTransfer.action_trace
    (B : AuxiliaryTransfer (G := G) D g (SpinAuxiliary.pullOutput T' (g.index o) V))
    (Ag : ℕ → ℝ) (hn : 2 ≤ n) (hg : g.IsRegular Ag)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (U : ((spinAux L r).Grp 0 → Amb n) → ℝ)
    (he : ∀ q, U (ambientConfig q) = D.action q) :
    B.action = fun z => (U + observationAction g D.b ((spinAux L r).per 0)
      ((spinAux L r).per 1) hg.lawful hc (SpinAuxiliary.pullOutput T' (g.index o) V))
      (ambientConfig (spinChartReadAmbient B.chart.pole B.chart.noise B.chart.σ z)) := by
  let X := spinAux L r
  let read := fun z : X.Grp 0 × Fin n → ℝ =>
    spinChartReadAmbient B.chart.pole B.chart.noise B.chart.σ z
  funext z
  unfold AuxiliaryTransfer.action
  change D.action (read z) - Real.log (X.locTransition (fun _ => g) (fun _ => D.b)
    0 (read z) (SpinAuxiliary.pullOutput T' (g.index o) V)) = _
  rw [sub_eq_add_neg,← he,← observation_trace X 0 g D.b Ag (by omega) hg hc]
  rfl

/-- The action mismatch is a weighted sum of the marginal score error and
the difference of the same folded patches. -/
theorem localized_score_bound
    (B : AuxiliaryTransfer (G := G) D g (SpinAuxiliary.pullOutput T' (g.index o) V))
    (Ag : ℕ → ℝ) (hn : 2 ≤ n) (hg : g.IsRegular Ag) (hb : 0 < D.b)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (hTU : T.IsCoarse g T')
    (hlabel : ∀ x, B.chart.label x = T.proj (SpinAuxiliary.inputLift g (g.index o) x))
    (hwin : ∀ x : (spinAux L r).Grp 0,
      SpinAuxiliary.inputLift g (g.index o) x ∈ spinWindow o (6*r))
    (hmargin : ∀ y ∈ spinWindow o r, ∀ v : Lattice,
      v ∉ Set.range (SpinAuxiliary.inputLift (L := L) (r := r) g (g.index o)) →
        2*r ≤ max (v 0-y 0).natAbs (v 1-y 1).natAbs)
    (R : ℕ) (hr : 0 < r) (hR : 8*R ≤ r)
    (hT : T.Long (4*(R : ℝ)+1)) (hX : ((spinAux L r).per 0).Long (4*(R : ℝ)+1))
    (F : (spinWindow 0 R → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (P : ℝ) (hP : 0 ≤ P)
    (hpatch : ∀ q : Config (spinWindow 0 R) n, ∀ x W, SpinSkew W → ‖W‖ ≤ 1 →
      |rotDeriv x W F (ambientConfig q)| ≤ P)
    (U : (G → Amb n) → ℝ) (hU : Differentiable ℝ U) (c : ℝ)
    (hD : ∀ q, foldedPatchAction ((spinAux L r).per 0) R hX F (ambientConfig q) = D.action q)
    (u : ((spinAux L r).Grp 0 × Fin n → ℝ) → (spinAux L r).Grp 0 × Fin n → ℝ)
    (q : Config G n)
    (hχ : B.chart.cutoff (B.chart.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (B.chart.pole : Amb n) (q (B.chart.label x) : Amb n))
    (m t : ℝ) (_hm : 0 ≤ m) (ht : 0 ≤ t)
    (hfield : ∀ x, ‖B.chart.field u (ambientConfig q) (B.chart.label x)‖ ≤ m)
    (hfar : ∀ x, (∀ y : spinWindow o r, (r : ℝ)/28 <
        ((spinAux L r).per 0).dist x
          (((spinAux L r).per 0).proj (y.1-g.mat *ᵥ g.index o))) →
        ‖B.chart.field u (ambientConfig q) (B.chart.label x)‖ ≤ t) :
    let A := fun w => U w + observationAction g D.b T T' hg.lawful hTU V w-c
    let z := B.chart.coords (ambientConfig q)
    let v := B.chart.cutoff z • projectedCoords B.chart.pole (u z)
    |fderiv ℝ A (ambientConfig q) (B.chart.field u (ambientConfig q)) -
      fderiv ℝ B.action z v| ≤
      m * (∑ x : (spinAux L r).Grp 0, ∑ a : RotPlane n,
        |rotDeriv (B.chart.label x) (planeGenerator a) U (ambientConfig q) -
          rotDeriv (B.chart.label x) (planeGenerator a) (foldedPatchAction T R hT F)
            (ambientConfig q)|) +
      (Fintype.card ((spinAux L r).Grp 0) : ℝ)*Fintype.card (RotPlane n) *
        (t * (2*((2*(R : ℝ)+1)^2*P))) := by
  classical
  intro A z v
  let X := spinAux L r
  let q₀ : Config (X.Grp 0) n := fun x => q (B.chart.label x)
  let F₀ := foldedPatchAction (X.per 0) R hX F
  let F₁ := foldedPatchAction T R hT F
  let O := observationAction g D.b T T' hg.lawful hTU V
  let O₀ := observationAction g D.b (X.per 0) (X.per 1) hg.lawful hc
    (SpinAuxiliary.pullOutput T' (g.index o) V)
  have hO := (observation_smooth g D.b T T' Ag hn hg hb hTU V).differentiable (by simp)
  have hO₀ := (observation_smooth g D.b (X.per 0) (X.per 1) Ag hn hg hb hc
    (SpinAuxiliary.pullOutput T' (g.index o) V)).differentiable (by simp)
  have hF₀ := (folded_patch_smooth (X.per 0) R hX F hF).differentiable (by simp)
  have hF₁ := (folded_patch_smooth T R hT F hF).differentiable (by simp)
  have hact := B.action_trace T' o V Ag hn hg hc F₀ hD
  rw [hact, B.chart.score_difference A (F₀+O₀) (hF₀.add hO₀) u q hχ hpos]
  let w := fun x : X.Grp 0 => fun a : RotPlane n =>
    inner ℝ (planeGenerator a (q (B.chart.label x)))
      (B.chart.field u (ambientConfig q) (B.chart.label x))
  let e := fun x : X.Grp 0 => fun a : RotPlane n =>
    rotDeriv (B.chart.label x) (planeGenerator a) U (ambientConfig q) -
    rotDeriv (B.chart.label x) (planeGenerator a) F₁ (ambientConfig q)
  let d := fun x : X.Grp 0 => fun a : RotPlane n =>
    rotDeriv (B.chart.label x) (planeGenerator a) F₁ (ambientConfig q) -
    rotDeriv x (planeGenerator a) F₀ (ambientConfig q₀)
  have hsum (x : X.Grp 0) (a : RotPlane n) :
      rotDeriv (B.chart.label x) (planeGenerator a) A (ambientConfig q) -
        rotDeriv x (planeGenerator a) (F₀+O₀) (ambientConfig q₀) = e x a + d x a := by
    have hobs := observation_scores_agree g Ag hn hg D.b hb T T' hTU hc
      (g.index o) q V x (planeGenerator a)
    have hq₀ : q₀ = fun y => q (T.proj (SpinAuxiliary.inputLift g (g.index o) y)) :=
      funext fun y => congrArg q (hlabel y)
    dsimp only at hobs
    rw [← hq₀,← hlabel] at hobs
    change rotDeriv (B.chart.label x) (planeGenerator a) O (ambientConfig q) =
      rotDeriv x (planeGenerator a) O₀ (ambientConfig q₀) at hobs
    change rotDeriv (B.chart.label x) (planeGenerator a) (fun w => U w + O w - c)
      (ambientConfig q) - _ = _
    have hadd : Differentiable ℝ (fun w => U w + O w) := hU.add hO
    rw [rotDeriv_sub _ _ _ (fun _ => c) hadd (differentiable_const _),
      rotDeriv_add _ _ U O hU hO]
    change _ - rotDeriv x (planeGenerator a) (fun v => F₀ v + O₀ v) _ = _
    rw [rotDeriv_add _ _ F₀ O₀ hF₀ hO₀,hobs]
    simp only [rotDeriv, fderiv_const_apply, zero_apply, sub_zero, e,d]
    ring
  rw [show (fun a b : X.Grp 0 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (X.Grp 0)) from Subsingleton.elim _ _]
  change |∑ x : X.Grp 0, ∑ a : RotPlane n, w x a *
    (rotDeriv (B.chart.label x) (planeGenerator a) A (ambientConfig q) -
      rotDeriv x (planeGenerator a) (F₀+O₀) (ambientConfig q₀))| ≤ _
  simp_rw [hsum]
  change |∑ x : X.Grp 0, ∑ a : RotPlane n, w x a * (e x a + d x a)| ≤ _
  have hw (x : X.Grp 0) (a : RotPlane n) :
      |w x a| ≤ ‖B.chart.field u (ambientConfig q) (B.chart.label x)‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h := ((planeGenerator a).le_opNorm (q (B.chart.label x))).trans
      (by simpa using (LiftGrowth.plane_unit a).2)
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have hd (x : X.Grp 0) (a : RotPlane n) :
      |w x a*d x a| ≤ t*(2*((2*(R : ℝ)+1)^2*P)) := by
    by_cases hnear : ∃ y : spinWindow o r, ((X.per 0).dist x
        ((X.per 0).proj (y.1-g.mat *ᵥ g.index o))) ≤ (r : ℝ)/28
    · obtain ⟨y,hy⟩ := hnear
      have he := folded_score_agrees T (X.per 0) R hT hX F (hF.differentiable (by simp))
        (ambientConfig q) (ambientConfig q₀) (B.chart.label x) x (planeGenerator a)
      have he' : d x a = 0 := sub_eq_zero.mpr (he (fun j k => by
        change (q (B.chart.label x + T.proj (k.1-j.1)) : Amb n) =
          q (B.chart.label (x+(X.per 0).proj (k.1-j.1)))
        rw [hlabel,hlabel,label_shift_near_source g o R hr hR hc hwin hmargin y x hy,map_add]))
      rw [he',mul_zero,abs_zero]
      positivity
    · have hfar' := hfar x (fun y => lt_of_not_ge (fun hy => hnear ⟨y,hy⟩))
      have h₁ := folded_score_bound T R hT F (hF.differentiable (by simp)) P hpatch
        q (B.chart.label x) (planeGenerator a) (LiftGrowth.plane_unit a).1
        (LiftGrowth.plane_unit a).2
      have h₀ := folded_score_bound (X.per 0) R hX F (hF.differentiable (by simp)) P
        hpatch q₀ x (planeGenerator a) (LiftGrowth.plane_unit a).1
        (LiftGrowth.plane_unit a).2
      have he : |d x a| ≤ 2*((2*(R : ℝ)+1)^2*P) :=
        (abs_sub _ _).trans (by linarith)
      rw [abs_mul]
      exact mul_le_mul ((hw x a).trans hfar') he (abs_nonneg _) ht
  calc
    _ ≤ ∑ x : X.Grp 0, ∑ a : RotPlane n, |w x a * (e x a + d x a)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x : X.Grp 0, ∑ a : RotPlane n,
        (m*|e x a| + t*(2*((2*(R : ℝ)+1)^2*P))) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro a _
      rw [mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hd x a))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hw x a).trans (hfield x)) (abs_nonneg _)
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      ring

end

end SigmaModel.SpinDivergence
