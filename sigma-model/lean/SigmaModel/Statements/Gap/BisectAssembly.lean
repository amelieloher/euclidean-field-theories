module

public import SigmaModel.Statements.Gap.BisectParts

/-! # u.gap.bisect from the step and the base, P2:L6137–6162 -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

theorem Gap.VertexLaw.freeVariance_mono {X : Type*} [MeasurableSpace X] {v : VertexLaw X}
    {A : v.Sites} {K K' : ℝ} (h : v.freeVariance A K) (hK : K ≤ K') : v.freeVariance A K' := by
  intro q f hf
  refine (h q f hf).trans (mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg fun z _ => ?_))
  exact integral_nonneg_of_ae
    (condExp_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _))

/-- Bisection of all allowed rectangles, by induction on the half perimeter. -/
theorem gapBisect_of (step : GapBisectStep.Stmt) (base : GapBaseVariance.Stmt) :
    GapBisect.Stmt := by
  intro X _ _ F hF hsel
  obtain ⟨C,N₀,hC,hN₀,step⟩ := step X F hF hsel
  obtain ⟨Ci,ci,hCi,hci,hreg⟩ := hF
  let A := 10*C
  let K₀ := Real.exp (2*Ci*(N₀*N₀:ℕ)+2*A)
  have key : ∀ n : ℕ, ∀ j, ∀ D : Rectangle (F j).w, D.allowed → D.width+D.height ≤ n →
      (F j).freeVariance D.sites
        (K₀*Real.exp (-(A/Real.sqrt D.width)-A/Real.sqrt D.height)) := by
    intro n
    induction n with
    | zero => intro j D hD h; have := hD.1.1; omega
    | succ n ih =>
      intro j D hD hn
      have hw : 1 ≤ D.width := hD.1.1
      have hh : 1 ≤ D.height := hD.1.2.1
      have inv1 : ∀ x : ℕ, 1 ≤ x → A/Real.sqrt x ≤ A := fun x hx => by
        have : (1:ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by exact_mod_cast hx)
        exact div_le_self (by positivity) this
      by_cases hN : N₀ ≤ D.longest
      · -- the longest side
        obtain ⟨axis,hax⟩ : ∃ axis, D.axisLength axis = D.longest := by
          rcases le_total D.height D.width with h | h
          · exact ⟨true,by simp [Rectangle.axisLength,Rectangle.longest,h]⟩
          · exact ⟨false,by simp [Rectangle.axisLength,Rectangle.longest,h]⟩
        have hsum : ∀ D' : Rectangle (F j).w, A/Real.sqrt D'.width+A/Real.sqrt D'.height =
            A/Real.sqrt (D'.axisLength axis)+A/Real.sqrt (D'.axisLength (!axis)) := by
          intro D'; cases axis
          · simp only [Rectangle.axisLength,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
            ring
          · simp only [Rectangle.axisLength,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
        have hsize : ∀ D' : Rectangle (F j).w, D'.width+D'.height =
            D'.axisLength axis+D'.axisLength (!axis) := by
          intro D'; cases axis
          · simp only [Rectangle.axisLength,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
            omega
          · simp only [Rectangle.axisLength,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
        have hN1 : 1 ≤ D.longest := hN₀.trans hN
        have hNr : (0:ℝ) < D.longest := by exact_mod_cast hN1
        have hs := step j D axis hD hax hN
          (K₀*Real.exp (-(11/10*(A/Real.sqrt D.longest))-A/Real.sqrt (D.axisLength (!axis))))
          (by positivity) (fun D' hD' h5 hoth => by
            have hpos : 1 ≤ D'.axisLength axis := by
              cases axis
              · exact hD'.1.2.1
              · exact hD'.1.1
            refine Gap.VertexLaw.freeVariance_mono (ih j D' hD' ?_) ?_
            · rw [hsize] at hn ⊢; rw [hoth]; omega
            · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have h1 := hsum D'
              rw [hoth] at h1
              have h2 : 11/10*(A/Real.sqrt D.longest) ≤ A/Real.sqrt (D'.axisLength axis) := by
                have hp : (0:ℝ) < D'.axisLength axis := by exact_mod_cast hpos
                have h5' : (5:ℝ)*D'.axisLength axis ≤ 4*D.longest := by exact_mod_cast h5
                have h3 : 11/10*Real.sqrt (D'.axisLength axis) ≤ Real.sqrt D.longest := by
                  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 11/10 by norm_num),
                    ← Real.sqrt_mul (by positivity)]
                  exact Real.sqrt_le_sqrt (by nlinarith)
                have h4 : 0 < Real.sqrt (D'.axisLength axis) := Real.sqrt_pos.mpr hp
                have h6 : 0 < Real.sqrt D.longest := Real.sqrt_pos.mpr hNr
                rw [← mul_div_assoc,div_le_div_iff₀ h6 h4]
                have hA : 0 ≤ A := by positivity
                nlinarith [mul_le_mul_of_nonneg_left h3 hA]
              linarith)
        have he : Real.exp (C/Real.sqrt D.longest)*
            (K₀*Real.exp (-(11/10*(A/Real.sqrt D.longest))-A/Real.sqrt (D.axisLength (!axis)))) =
            K₀*Real.exp (-(A/Real.sqrt D.width)-A/Real.sqrt D.height) := by
          rw [mul_left_comm,← Real.exp_add]
          congr 2
          have h1 := hsum D
          rw [hax] at h1
          have h2 : C/Real.sqrt D.longest = 1/10*(A/Real.sqrt D.longest) := by
            simp only [A]; ring
          rw [h2]; linarith
        rwa [he] at hs
      · -- a bounded rectangle
        have hN' : D.longest ≤ N₀ := by omega
        have hw' : D.width ≤ N₀ := (le_max_left _ _).trans hN'
        have hh' : D.height ≤ N₀ := (le_max_right _ _).trans hN'
        have hcard : D.sites.card ≤ N₀*N₀ := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_product,Finset.card_range,Finset.card_range]
          exact Nat.mul_le_mul hw' hh'
        refine Gap.VertexLaw.freeVariance_mono (base X (F j) Ci ci hCi hci (hreg j).2.1 D.sites) ?_
        simp only [K₀]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := inv1 _ hw
        have h2 := inv1 _ hh
        have h3 : 2*Ci*(D.sites.card:ℝ) ≤ 2*Ci*((N₀*N₀:ℕ):ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
        linarith
  refine ⟨K₀,Real.exp_pos _,?_⟩
  intro j v D hD q μ f hf
  refine Gap.VertexLaw.freeVariance_mono (key _ j D hD le_rfl) ?_ q f hf
  refine mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  have h1 : 0 ≤ A/Real.sqrt D.width := by positivity
  have h2 : 0 ≤ A/Real.sqrt D.height := by positivity
  linarith

/-- u.gap.bisect from its five parts and the overlap estimate. -/
theorem assembleGapBisect (overlap : GapOverlap.Stmt) (split : GapSplitVariance.Stmt)
    (tower : GapSiteTower.Stmt) (base : GapBaseVariance.Stmt) (place : GapPlacements.Stmt) :
    GapBisect.Stmt :=
  gapBisect_of (gapBisectStep_of overlap split tower place) base

end SigmaModel
