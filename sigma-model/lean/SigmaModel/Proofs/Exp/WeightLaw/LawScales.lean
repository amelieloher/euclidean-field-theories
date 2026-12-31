module

public import SigmaModel.Proofs.Exp.Region.Scales
public import SigmaModel.Proofs.Exp.IntegralBase.Scales
public import SigmaModel.Proofs.Exp.FarResidual.ScaleBounds
public import SigmaModel.Statements.Exp.AssemblyWeights

/-! Scale and geometry hypotheses for the uniform continuity calculation (L7073–7092). -/

public section

namespace SigmaModel.WeightLaw

open IntegralBase ExpRegion

/-- The read geometry and the cap on rotations follow from the large-step inequalities. -/
structure LawScales (X : StepData) (r₀ : ℝ) : Prop where
  read : ReadScales X
  output : 0 < X.u'
  maskOutput : (X.g.side : ℝ)*(X.S.rStar*Real.log (2/X.u')) ≤ X.M/8
  cut : 2*(cutRange X.M:ℝ)+X.g.side+1 ≤ X.M
  maskInput : X.S.rStar*Real.log (2/X.u)+1 ≤ X.M
  small : 3*X.Kc*X.u ≤ 1/8
  rot : X.u' ≤ 1/8
  normal : X.IsNormal
  p : 1 ≤ X.p
  comparison : X.u ≤ X.u'
  ratio : X.u' ≤ 2*X.u
  window : r₀ ≤ X.range

theorem law_scales {X : StepData} {Cl : StepClass} {n L k s : ℕ}
    {σ : ℕ → ℕ → ℝ} {U W Kc P H r₀ S : ℝ}
    (hCl : Cl.IsValid) (hX : X.IsRegular Cl n L σ U W Kc P H k)
    (hKc : 1 ≤ Kc) (hs : 1 ≤ s) (hLarge : X.IsLarge s S)
    (hS₀ : 1 ≤ S) (hS₁ : 500*(L:ℝ)+4 ≤ S)
    (hS₂ : 8*Cl.R ≤ S) (hS₃ : 40*(L:ℝ)*Cl.R ≤ S)
    (hS₄ : 96*Kc ≤ S) (hS₅ : 100000*(max r₀ 0+1) ≤ S) :
    LawScales X r₀ := by
  obtain ⟨ε,κ,C,hS,hO,_⟩ := hX.kernels
  have hRad : X.S.rStar = Cl.R := by rw [hS]; rfl
  have hRp : 0 < Cl.R :=
    pos_of_mul_pos_right ((show 0 < 2*√(2:ℝ) by positivity).trans_le hCl.radius) hCl.c_pos.le
  have hside : (X.g.side:ℝ) ≤ 5*L := by
    rcases hX.side with h|h <;> rw [h] <;> push_cast <;> linarith
  have hsmall : S*X.big*X.eps ≤ 1 := by
    have hb : X.big ≤ X.big^s := by
      simpa only [pow_one] using pow_le_pow_right₀ hLarge.normal.big hs
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (zero_le_one.trans hS₀)) (by unfold StepData.eps; positivity)).trans hLarge.small
  have hε : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α:=ℝ) X.M]
  have hp' : S*(X.eps*X.p) ≤ 1 := by
    calc
      _ ≤ S*X.big*X.eps := by rw [mul_comm X.eps,← mul_assoc]; gcongr
      _ ≤ 1 := hsmall
  have hu : S*X.u ≤ 2 := by
    linarith only [hp',mul_le_mul_of_nonneg_left hLarge.window.2 (zero_le_one.trans hS₀)]
  have hu' := hLarge.ratioU.1.trans_le hLarge.ratioU.2.1
  have hsmall₁ : 3*X.Kc*X.u ≤ 1/8 := by
    rw [hX.scaleK]
    linarith [mul_le_mul_of_nonneg_right hS₄ hLarge.ratioU.1.le]
  have hsmall₂ : X.u' ≤ 1/8 := by
    have hh : 96 ≤ S := by linarith
    linarith [mul_le_mul_of_nonneg_right hh hLarge.ratioU.1.le,hLarge.ratioU.2.2]
  have hlog : 0 ≤ Real.log (2/X.u) := Real.log_nonneg ((le_div_iff₀ hLarge.ratioU.1).mpr
    (by linarith [hLarge.ratioU.2.1]))
  have hlog' : 0 ≤ Real.log (2/X.u') := Real.log_nonneg ((le_div_iff₀ hu').mpr (by linarith))
  have hlelog : Real.log (2/X.u') ≤ Real.log (2/X.u) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num)
      hLarge.ratioU.1 hLarge.ratioU.2.1)
  have hM : (4:ℝ) ≤ X.M := by linarith [hLarge.range.1,Nat.cast_nonneg (α:=ℝ) L]
  have hread : ReadScales X :=
    ⟨hO.grid.lawful,hO.step.2.2.1,by linarith [hLarge.range.1],hLarge.ratioU.1,
      by rw [hRad]; exact hRp,by
        rw [hRad]
        linarith [mul_le_mul_of_nonneg_right hS₂ hlog,hLarge.mask]⟩
  have hmask' : (X.g.side:ℝ)*(X.S.rStar*Real.log (2/X.u')) ≤ X.M/8 := by
    rw [hRad]
    have hh : 8*(X.g.side:ℝ)*Cl.R ≤ S := by
      calc
        _ ≤ 40*(L:ℝ)*Cl.R := by
          have hh := mul_le_mul_of_nonneg_right hside hRp.le
          linarith
        _ ≤ S := hS₃
    have hh' := (mul_le_mul_of_nonneg_right hh hlog').trans
      ((mul_le_mul_of_nonneg_left hlelog (zero_le_one.trans hS₀)).trans hLarge.mask)
    linarith [show 8*(X.g.side:ℝ)*(Cl.R*Real.log (2/X.u')) =
      8*(X.g.side:ℝ)*Cl.R*Real.log (2/X.u') by ring]
  have hcut : 4*(cutRange X.M:ℝ) ≤ X.M := by
    exact_mod_cast (show 4*cutRange X.M ≤ X.M from by unfold cutRange; omega)
  refine ⟨hread,hu',hmask',by linarith [hLarge.range.1],?_,hsmall₁,hsmall₂,
    hLarge.normal,hLarge.one_le_p,hLarge.ratioU.2.1,hLarge.ratioU.2.2,?_⟩
  · linarith [hread.mask]
  · exact FarResidual.window_threshold X (hS₅.trans hLarge.range.1)

end SigmaModel.WeightLaw
