module

public import SigmaModel.Proofs.Stiff.Inverse.HessianDifference
public import SigmaModel.Proofs.Stiff.Interpolation.Core
public import SigmaModel.Proofs.Stiff.Interpolation.Forms
public import SigmaModel.Proofs.Stiff.Taylor.Quartic

/-!
# ConditionalInverse: a summable bound for the third regular derivative
P2:L2532–2536 and P2:L2574–2576.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff ConditionalInterpolation

noncomputable section

private theorem coordinateQuadratic_third {I : Type} [Fintype I] [DecidableEq I]
    (b : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ) (hb : ∀ u v, b u v = b v u)
    {f : (I → ℝ) → ℝ} (hf : ContDiff ℝ 3 f) (i j k : I) (z : I → ℝ) :
    Bg.coordDeriv k (Bg.coordDeriv j (Bg.coordDeriv i (fun z => f z + b z z / 2))) z =
      Bg.coordDeriv k (Bg.coordDeriv j (Bg.coordDeriv i f)) z := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf₁ : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : Bg.coordDeriv i (fun z => f z + b z z / 2) =
      fun z => Bg.coordDeriv i f z + b z (Pi.single i 1) := by
    funext z
    have hd : Differentiable ℝ (fun z => b z z / 2) :=
      (half_form_smooth b).differentiable (by simp)
    unfold Bg.coordDeriv
    rw [fderiv_fun_add (hf₁ z) (hd z), half_form_fderiv hb]
    rfl
  have hd : Differentiable ℝ (Bg.coordDeriv i f) := by
    have h := (hf₂.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    exact h.clm_apply (differentiable_const _)
  let b' : (I → ℝ) →L[ℝ] ℝ := b.flip (Pi.single i 1)
  have h2 : Bg.coordDeriv j (Bg.coordDeriv i (fun z => f z + b z z / 2)) =
      fun z => Bg.coordDeriv j (Bg.coordDeriv i f) z + b (Pi.single j 1) (Pi.single i 1) := by
    rw [h1]
    funext z
    change fderiv ℝ (fun z => Bg.coordDeriv i f z + b' z) z (Pi.single j 1) = _
    rw [fderiv_fun_add (hd z) b'.differentiableAt, b'.fderiv]
    rfl
  rw [h2]
  change fderiv ℝ (fun z => Bg.coordDeriv j (Bg.coordDeriv i f) z + _) z _ = _
  rw [fderiv_add_const]
  rfl

private theorem coarse_factor_three {g : Grid} {r : ℝ} (hr : 0 ≤ r) (w y x : g.X) :
    Real.exp (-r * diameter (blockLabel g ∘ ![Sum.inl w, Sum.inl y, Sum.inl x])) ≤
      Real.exp (-(r/2) * siteDist (g.index x) (g.index y)) *
        Real.exp (-(r/2) * siteDist (g.index x) (g.index w)) := by
  let I : Fin 3 → g.X ⊕ g.Y := ![Sum.inl w, Sum.inl y, Sum.inl x]
  have hxy : siteDist (g.index x) (g.index y) ≤ diameter (blockLabel g ∘ I) :=
    ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I) 2 1
  have hxw : siteDist (g.index x) (g.index w) ≤ diameter (blockLabel g ∘ I) :=
    ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I) 2 0
  have hsum : (siteDist (g.index x) (g.index y) : ℝ) +
      siteDist (g.index x) (g.index w) ≤ 2 * (diameter (blockLabel g ∘ I) : ℝ) := by
    exact_mod_cast (show siteDist (g.index x) (g.index y) + siteDist (g.index x) (g.index w) ≤
      2 * diameter (blockLabel g ∘ I) by omega)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -r * (diameter (blockLabel g ∘ I) : ℝ) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hsum hr]

/-- The third derivative of the regular potential carries two summable coarse distances. -/
theorem regular_third_bound {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X}
    (hF : FieldData D V E)
    (hA : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hT : ∀ z (I : Fin 3 → g.X ⊕ g.Y) (v : Fin 3 → Amb d × Amb (d+1)),
      (∃ i, (I i).isLeft) → (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      |conditionalJet (conditionalRemainder D V E) V z I v| ≤
        C * D.tests.τ * Real.exp (-r * diameter (blockLabel g ∘ I)))
    (z : EuclidCoords g.X d) (x y w : g.X) (i j k : Fin d) :
    |Bg.coordDeriv (w,k) (fun z => euclidHess (D.W V E) z (x,i) (y,j)) z| ≤
      C * Real.exp (-(r/2) * siteDist (g.index x) (g.index y)) *
        Real.exp (-(r/2) * siteDist (g.index x) (g.index w)) := by
  choose e he using fun x => (hF.frame x).2.1
  let b := precForm (g.A D.φ D.incoming.K) e
  have hw : D.W V E = fun z => coreRem D V E z + b z z / 2 := by
    funext z
    have h : D.quad E (euclidSite z) = b z z / 2 := by
      unfold ConditionalData.quad b
      simp only [he, precForm_apply]
    rw [coreRem, ← h, sub_add_cancel]
  have hs : ContDiff ℝ 3 (coreRem D V E) :=
    (core_smooth hF).of_le (WithTop.coe_le_coe.mpr le_top)
  have hj := pure_fine_jet_three (conditionalRemainder D V E) V z x y w i j k
    ((core_smoothAt hF z).of_le (WithTop.coe_le_coe.mpr le_top))
  have hcore : conditionalRemainder D V E V = coreRem D V E :=
    funext (conditionalRemainder_self hF.frame)
  have hstep := hT z ![Sum.inl w, Sum.inl y, Sum.inl x]
    ![(WithLp.toLp 2 (Pi.single k 1), 0), (WithLp.toLp 2 (Pi.single j 1), 0),
      (WithLp.toLp 2 (Pi.single i 1), 0)] (by exact ⟨0, rfl⟩)
    (by intro t; fin_cases t <;> simp)
  rw [hj, hcore] at hstep
  rw [hw]
  change |Bg.coordDeriv (w,k) (Bg.coordDeriv (y,j) (Bg.coordDeriv (x,i)
    (fun z => coreRem D V E z + b z z / 2))) z| ≤ _
  rw [coordinateQuadratic_third b (precForm_symm hA e) hs]
  refine hstep.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hF.tau_lt.le)
    (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (coarse_factor_three hr w y x) hC

end

end SigmaModel.ConditionalInverse
