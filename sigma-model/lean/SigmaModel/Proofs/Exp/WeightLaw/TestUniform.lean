module

public import SigmaModel.Proofs.Exp.WeightLaw.MarkedUniform
public import SigmaModel.Proofs.Exp.WeightLaw.LawScales
public import SigmaModel.Proofs.Exp.WeightLaw.InnerLaw
public import SigmaModel.Proofs.Exp.WeightLaw.TestIngredients

/-! Uniform common physical tests for the nearby-law comparison (L7080–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical IntegralBase ExpRegion

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The compulsory rotation estimate from MarkedJet, at the parameters of a single step. -/
@[expose] def MarkedEstimate {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G') (K : ℝ) : Prop :=
  ∀ (s : StepState n G G') (act : Finset (EdgeOf G)) (A : G' → Option Lattice),
    (∀ Y k, A Y = some k → k ∈ X.g.block) → X.IsPlaced s → X.IsGoodAtMarks s →
    (hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k))) →
    ¬ hasOutput s.m → JetAt 8 X.u' (fun V => X.marked {s with V := V} act A) s.V
      (Real.exp (-X.p^2/K*s.m.card))

/-- The test budget depends on the region and the fixed step parameters only. -/
theorem test_uniform [NeZero n] (X₀ : StepOn ℝ n G G') (C : Finset (StepLabel G G'))
    (K Kp Ddist bmax W Kc Km : ℝ) (hK : 1 ≤ K) (hKp : 1 ≤ Kp) (hbmax : 1 ≤ bmax)
    (hW : 0 < W) (hKc : 0 < Kc) (hKm : 1 ≤ Km) (hn : 1 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G'),
      SameGeometry X X₀ → ∀ r₀, LawScales X.toStepData r₀ →
      RegionalEntries X K → (∃ A₀, X.g.IsRegular A₀) →
      0 ≤ X.S.c₀ → 0 ≤ X.S.dStar → 2*X.S.dStar ≤ X.S.c₀ →
      X.W = W → X.Kc = Kc → X.b ≤ bmax →
      (X.sym = Finset.univ ∨ X.sym = turnCodes) →
      IsSiteDist X.T.dist Ddist → IsSiteDist Periods.plane.dist Ddist →
      IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range →
      IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram Periods.plane.step
        X.S.c₀) Periods.plane.dist Kp⁻¹ Kp Kp⁻¹ X.range →
      ∀ m Kl δ κ Kreg, X.IsRegular 8 Kreg δ κ true → 1 ≤ Kl →
      Kl*X.big^m*X.eps ≤ 1 → X.HasKinds 0 1 m Kl 8 δ →
      MarkedEstimate X Km → TestPackage X C M := by
  let B := X₀.selections.support C
  let m := StepOn.patternOf C
  obtain ⟨U,hU,hmarked⟩ := marked_uniform X₀ B m K Kp Ddist bmax hK hKp hbmax hn
  obtain ⟨D,hD,hcut⟩ := cutoff_jets n W Kc hW hKc
  obtain ⟨C₀,hC₀,hpow⟩ := power_part_uniform
  let Z := jetScale X₀ C D
  let M := max (U*C₀^C.card) (C₀^C.card*max 1 Z^8)
  have hM : 0 ≤ M := (by positivity : 0 ≤ U*C₀^C.card).trans (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro 𝕜 _ X hgeo r₀ hsc hEntry hGrid hc hd hc' hXW hXK hb hsym hdist hdist' hP hP'
    ms Kl δ κ Kreg hReg hKl hsmall hKinds hmarkedJet
  obtain ⟨A₀,hg⟩ := hGrid
  have hB : X.selections.support C = B := by
    exact selection_support_eq_of_scales X X₀ hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks C
  have hsets := sampling_sets_eq_of_scales X X₀ hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks B m
  have hZ : jetScale X C D = Z := by
    simp only [jetScale,hB,hsets.2.2.2.1,Z,B,m]
  have hu := hsc.read.threshold
  have hu₁ : X.u ≤ 1 := hsc.comparison.trans (hsc.rot.trans (by norm_num))
  have hmarked' (V : Config G' n) (q : Config G n) (act : Finset (EdgeOf G))
      (A : G' → Option Lattice) (hA : ∀ y k, A y = some k → k ∈ X.g.block) :
      |X.marked ⟨X.selections.support C,m,V,q⟩ act A| ≤ U := by
    rw [hB]
    exact hmarked 𝕜 X hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks hEntry hc hd hc' hu.le
      hsc.output.le (mul_pos (hXK.symm ▸ hKc) hu) (by linarith [hsc.small])
      hsc.normal.strength hb hdist hdist' hP hP' ⟨A₀,hg⟩ V q act A hA
  obtain ⟨w,hw,hw'⟩ := kind_weights_one X hKl hsc.normal.strength hsc.normal.big
    hReg.small.2 hsmall hKinds
  apply test_package X C hg hReg.coarse hsc.read hsc.output hsc.maskOutput hsc.cut
    hsc.maskInput hsym hReg.smooth hReg.cover (hXK.symm ▸ hKc) (hXW.symm ▸ hW)
    D C₀ U M hC₀ hU.le (le_max_left _ _) (by rw [hZ]; exact le_max_right _ _)
    (fun f x p w d h₁ h₂ h₃ hf hb => hpow 8 le_rfl f x p w d h₁ h₂ h₃ hf hb)
    (fun s => hcut X s hXW hXK hu hu₁ hsc.ratio) w hw hw'
    (old_weight_one X hReg (zero_le_one.trans hsc.p)) hmarked'
  intro hno A hA V hGood q
  let s : StepState n G G' := ⟨X.selections.support C,m,V,q⟩
  obtain ⟨hplace,hgood,_⟩ := selection_state_good X C V q hGood
  have hno' := selection_no_output C hno
  have hh := hmarkedJet s (fixedAct X C) A hA hplace hgood
    (fun ho => (hno' ho).elim) hno'
  refine ⟨hh.1,fun j hj A hA' => (hh.2 j hj A hA').trans ?_⟩
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (zero_le_one.trans hKm)) (Nat.cast_nonneg _)

end SigmaModel.WeightLaw

