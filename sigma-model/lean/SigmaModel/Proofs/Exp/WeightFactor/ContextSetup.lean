module

public import SigmaModel.Proofs.Exp.WeightFactor.StepHelpers

/-! # Instantiating the comparison context from the regular-step estimates (L7073–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory ExpRegion IntegralBase

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {𝕜 : Type} [RCLike 𝕜]

theorem shortGraph_of_noOutput (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (hV : X.GoodOutput C V) (hno : ¬hasOutput (StepOn.patternOf C)) :
    ∀ e ∈ X.selections.graph X.T' C, ‖X.T'.diff V e‖ < 4*X.u' := by
  intro e he
  obtain ⟨l,hl,he⟩ := Finset.mem_biUnion.mp he
  exact hV l hl e he (fun h => hno ⟨e,h⟩)

/-- The read-scale hypothesis for output locality follows from the stronger angle scale. -/
theorem output_read_scale (X : StepOn 𝕜 n G G') {Cl : StepClass} {L k : ℕ}
    {σ : ℕ → ℕ → ℝ} {U W Kc P H J : ℝ} {s : ℕ}
    (hCl : Cl.IsValid) (h : X.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (hLarge : X.toStepData.IsLarge s J) (hJ : 40*(L:ℝ)*Cl.R ≤ J) (hJ' : 0 ≤ J) :
    (X.g.side:ℝ)*(X.S.rStar*Real.log (2/X.u')) ≤ X.M/8 := by
  obtain ⟨_,_,_,hS,_,_⟩ := h.kernels
  have hRad : X.S.rStar = Cl.R := congrArg StepGeometry.rStar hS
  have hR : 0 < Cl.R := pos_of_mul_pos_right ((by positivity : 0 < 2*√(2:ℝ)).trans_le
    hCl.radius) hCl.c_pos.le
  have hs : (X.g.side:ℝ) ≤ 5*L := by
    rcases h.side with h|h <;> rw [h] <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) L]
  have hJ₀ : 8*(X.g.side:ℝ)*Cl.R ≤ J := by
    nlinarith [mul_le_mul_of_nonneg_right hs hR.le]
  have hu := hLarge.ratioU.1.trans_le hLarge.ratioU.2.1
  have hlog : Real.log (2/X.u') ≤ Real.log (2/X.u) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num)
      hLarge.ratioU.1 hLarge.ratioU.2.1)
  rw [hRad]
  by_cases hl : 0 ≤ Real.log (2/X.u')
  · have H := (mul_le_mul_of_nonneg_right hJ₀ hl).trans
      ((mul_le_mul_of_nonneg_left hlog hJ').trans hLarge.mask)
    nlinarith only [H]
  · have H := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) X.g.side)
      (mul_nonpos_of_nonneg_of_nonpos hR.le (le_of_not_ge hl))
    exact H.trans (by positivity)

/-- The density transfer moment for the fixed finite read set. -/
theorem moment_bound_of_failure (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (md mf : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (B : Finset G') (μ : Finset (Mark G G'))
        (V : Config G' n) (η : Config (X.fixed B μ) n) (I : Finset G) (J : Finset (StepLabel G G')),
      (∀ l ∈ J, X.supp l ⊆ B ∧ X.IsGood ⟨B, μ, V, fun x => X.parent V x⟩ (X.supp l)) →
        let Y := fun Z : X.free B μ × Fin n → ℝ => ∑ x : X.free B μ, if x.1 ∈ I then
          ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))‖ ^ 2 else 0
        MeasurableSet {Z | ∀ l ∈ J, X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ l} ∧
        ∫⁻ Z in {Z | ∀ l ∈ J, X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ l},
            ENNReal.ofReal ((1+Y Z)^md) ∂X.noise n B μ ≤
          ENNReal.ofReal (K*(1+I.card)^mf*Real.exp (-X.p^2/K*J.card))) :
    Integrable (fun Z => (1+noiseSize X C V Z)^md) (X.noise n (X.selections.support C)
      (StepOn.patternOf C)) ∧
    ∫ Z, (1+noiseSize X C V Z)^md ∂X.noise n (X.selections.support C) (StepOn.patternOf C) ≤
      K*(1+(readSites X (X.selections.support C) C).card)^mf := by
  have H := h (X.selections.support C) (StepOn.patternOf C) V (fun x => X.parent V x)
    (readSites X (X.selections.support C) C) ∅ (by simp)
  apply moment_from_empty X C V md (by positivity)
  simpa only [Finset.notMem_empty, false_implies, implies_true,Set.ofPred_true,
    Measure.restrict_univ,
    Finset.card_empty,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,noiseSize] using H.2

end SigmaModel.WeightFactor

