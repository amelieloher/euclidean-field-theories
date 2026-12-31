module

public import SigmaModel.Proofs.Exp.IntegralBase.MarginalMoment
public import SigmaModel.Proofs.Exp.IntegralBase.DrawBudget
public import SigmaModel.Proofs.Exp.IntegralBase.PolynomialBudget
public import SigmaModel.Proofs.Exp.IntegralBase.SizeBounds

/-! The anchored integrated estimate in SelectionIntegralBase, L1664–L1675. -/

public section

namespace SigmaModel.IntegralBase

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G'))

local notation "B" => X.selections.support C
local notation "m" => StepOn.patternOf C
local notation "I" => readSites X B C
local notation "h" => (∑ l ∈ C, (X.T'.load X.M' (X.supp l) : ℝ))

@[expose] noncomputable def unanchoredAmplitude (md mf : ℕ) (D C₀ Cd Cm Cf : ℝ)
    (w : TermKind → G' → Finset G' → ℝ) (N : Finset G → Finset (EdgeOf G) → ℝ) : ℝ :=
  Cd*(X.big+(I).card)^md *
    (momentAmplitude X C D Cm C₀ w N *
      (Cf*(1+((I).card:ℝ))^mf * Real.exp (-X.p^2/Cf * (failures C).card))) *
    (Fintype.card (X.drawn B m → Option X.g.block) : ℝ)

theorem unanchoredAmplitude_nonneg (md mf : ℕ) (D C₀ Cd Cm Cf : ℝ)
    (hbig : 1 ≤ X.big) (hD : 1 ≤ D) (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ Cd) (hCf : 0 ≤ Cf)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J) :
    0 ≤ unanchoredAmplitude X C md mf D C₀ Cd Cm Cf w N := by
  have hp : 0 ≤ ∏ l ∈ C, bareEnvelope C₀ w N l :=
    Finset.prod_nonneg fun l _ => bareEnvelope_nonneg hC₀ hw hN l
  dsimp [unanchoredAmplitude,momentAmplitude,jetScale,markedAmplitude]
  positivity

private theorem amplitude_budget (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : X.g.side ≤ X.M) (hbase : X.selections.IsBase C)
    (md mf : ℕ) (D C₀ Cd Cm Cf Cg Kb K S : ℝ)
    (hD : 1 ≤ D) (hC₀ : 0 ≤ C₀) (hCd : 1 ≤ Cd) (hCm : 1 ≤ Cm) (hCf : 1 ≤ Cf)
    (hCg : 1 ≤ Cg) (hKb : 1 ≤ Kb) (hKb' : (X.g.block.card:ℝ) ≤ Kb)
    (hK : 1 ≤ K) (hS : 1 ≤ S) (hCmK : 2*Cm ≤ K) (hCfK : Cf ≤ K)
    (hC₀K : C₀ ≤ K) (hSK : 4*Cm*67^2*(Kb+1) ≤ S)
    (hKpoly : 9*(max Cd Cf)^2*(1+Cg*Kb)^(md+mf)*
      (9+(D+4)*9*(1+Cg*Kb))^8*(1+Cg)^64 ≤ K)
    (hlarge : X.toStepData.IsLarge 1 S)
    (hcard : (C.card : ℝ) ≤ h)
    (hBcard : ((B).card : ℝ) ≤ Cg * X.M'^2 * h)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J)
    : 9 * unanchoredAmplitude X C md mf D C₀ Cd Cm Cf w N * ((1+Cg*(X.M':ℝ)*h)^8)^8 ≤
      K * (X.big+h)^(160+3*(md+mf)) * ∏ l ∈ C, labelBound K X.p w N l := by
  let T := X.big + h
  let N₀ := unanchoredAmplitude X C md mf D C₀ Cd Cm Cf w N
  let anchor := (1+Cg*(X.M':ℝ)*h)^8
  let Kd' := max Cd Cf
  let Kpoly := 9*Kd'^2*(1+Cg*Kb)^(md+mf)*(9+(D+4)*9*(1+Cg*Kb))^8*(1+Cg)^64
  have hbig := hlarge.normal.big
  have hh : 0 ≤ h := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hT : 1 ≤ T := le_add_of_le_of_nonneg hbig hh
  have hMpT : (X.M':ℝ) ≤ T := by
    have hMp : (X.M':ℝ) ≤ X.M := by exact_mod_cast hlarge.ratioM.1
    dsimp [T,StepData.big]
    linarith only [hMp, hh, hlarge.one_le_p]
  have hI : ((I).card : ℝ) ≤ ((B).card : ℝ)*Kb := by
    have hh := read_card_bound X B C
    refine (show ((I).card:ℝ) ≤ ((B).card:ℝ)*X.g.block.card from by exact_mod_cast hh).trans ?_
    gcongr
  have hF : ((X.free B m).card:ℝ) ≤ ((B).card:ℝ)*Kb := by
    have hh := free_card_bound X B m
    refine (show ((X.free B m).card:ℝ) ≤ ((B).card:ℝ)*X.g.block.card from
      by exact_mod_cast hh).trans ?_
    gcongr
  have hdec := draw_absorb X hg hc hM C hbase.2.1 C₀ Cm Cf K S Kb hC₀ hCm hCf hK
    hC₀K hCmK hCfK hS hKb' hSK hlarge w hw N hN
  have hpol := polynomial_budget Cg D Kb Kd' hCg hD hKb (hCd.trans (le_max_left _ _))
    md mf T h X.M' (B).card (I).card (X.free B m).card C.card hT hh
    (by dsimp [T]; linarith only [hbig, hh]) (Nat.cast_nonneg _) hMpT
    (Nat.cast_nonneg _) hBcard (Nat.cast_nonneg _) hI (Nat.cast_nonneg _) hF
    (Nat.cast_nonneg _) hcard X.big hlarge.normal.big (by dsimp [T]; linarith only [hbig, hh])
  let decay := (Fintype.card (X.drawn B m → Option X.g.block) : ℝ) *
    Real.exp (-X.p^2/Cm * (m).card) * Real.exp (-X.p^2/Cf * (failures C).card) *
      ∏ l ∈ C, bareEnvelope C₀ w N l
  have hdec0 : 0 ≤ decay := by
    dsimp [decay]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ =>
      bareEnvelope_nonneg hC₀ hw hN l)
  calc
    _ = 9*Cd*Cf*(X.big+(I).card)^md*(1+((I).card:ℝ))^mf*
        (jetScale X C D)^8*anchor^8*decay := by
      dsimp [N₀,unanchoredAmplitude,momentAmplitude,markedAmplitude,decay,anchor]
      ac_rfl
    _ ≤ 9*Kd'^2*(X.big+(I).card)^md*(1+((I).card:ℝ))^mf*
        (jetScale X C D)^8*anchor^8*decay := by
      have hdC : Cd*Cf ≤ Kd'^2 := by
        rw [pow_two]
        exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity) (by positivity)
      rw [mul_assoc 9 Cd Cf]
      gcongr
    _ ≤ Kpoly * T^(160+3*(md+mf)) * ∏ l ∈ C, labelBound K X.p w N l := by
      exact mul_le_mul hpol hdec hdec0 (by dsimp [Kpoly]; positivity)
    _ ≤ _ := by
      have hprod : 0 ≤ ∏ l ∈ C, labelBound K X.p w N l := by
        apply Finset.prod_nonneg
        intro l hl
        cases l with
        | old P J => exact mul_nonneg (zero_le_one.trans hK) (hN P J)
        | term κ o P p => exact mul_nonneg (zero_le_one.trans hK) (pow_nonneg (hw κ o P) _)
        | fineMark | blockMark | outMark | chart | prof => exact (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKpoly
        (pow_nonneg (zero_le_one.trans hT) _)) hprod

theorem anchored_integral_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : X.g.side ≤ X.M) (hbase : X.selections.IsBase C) {r : ℕ} (hr : r ≤ 8)
    (md mf : ℕ) (D C₀ Cd Cm Cf Cg Kb K S : ℝ)
    (hD : 1 ≤ D) (hC₀ : 0 ≤ C₀) (hCd : 1 ≤ Cd) (hCm : 1 ≤ Cm) (hCf : 1 ≤ Cf)
    (hCg : 1 ≤ Cg) (hKb : 1 ≤ Kb) (hKb' : (X.g.block.card:ℝ) ≤ Kb)
    (hK : 1 ≤ K) (hS : 1 ≤ S) (hCmK : 2*Cm ≤ K) (hCfK : Cf ≤ K)
    (hC₀K : C₀ ≤ K) (hSK : 4*Cm*67^2*(Kb+1) ≤ S)
    (hKpoly : 9*(max Cd Cf)^2*(1+Cg*Kb)^(md+mf)*
      (9+(D+4)*9*(1+Cg*Kb))^8*(1+Cg)^64 ≤ K)
    (hlarge : X.toStepData.IsLarge 1 S)
    (hcard : (C.card : ℝ) ≤ h)
    (hBcard : ((B).card : ℝ) ≤ Cg * X.M'^2 * h)
    (hdist : ∀ x ∈ B, ∀ y ∈ B, (X.T'.graphDist x y : ℝ) ≤ Cg*X.M'*h)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J)
    (hLocal : DependsOn (X.selections.weight C) (B : Set G'))
    (hJet : ∀ V, (∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff V f‖ < 4*X.u') →
      JetAt r X.u' (X.selections.weight C) V (unanchoredAmplitude X C md mf D C₀ Cd Cm Cf w N))
    (o : G') (ho : o ∈ B) :
    X.T'.JetLe r X.u' o (X.selections.graph X.T' C) (X.selections.weight C)
      (K * (X.big+h)^(160+3*(md+mf)) * ∏ l ∈ C, labelBound K X.p w N l) := by
  let T := X.big + h
  let N₀ := unanchoredAmplitude X C md mf D C₀ Cd Cm Cf w N
  let anchor := (1+Cg*(X.M':ℝ)*h)^8
  have hh : 0 ≤ h := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hAn : 1 ≤ anchor := by
    dsimp [anchor]
    exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hDist : ∀ x ∈ B, (1+(X.T'.graphDist x o:ℝ))^8 ≤ anchor := by
    intro x hx
    dsimp [anchor]
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl (hdist x hx o ho)
  have hN₀ : 0 ≤ N₀ := unanchoredAmplitude_nonneg X C md mf D C₀ Cd Cm Cf
    hlarge.normal.big hD hC₀ (zero_le_one.trans hCd) (zero_le_one.trans hCf) w hw N hN
  have hu' : 0 ≤ X.u' := hlarge.ratioU.1.le.trans hlarge.ratioU.2.1
  obtain ⟨seq,hseq,hjet⟩ := anchored_bound X.T' X.u' o B (X.selections.graph X.T' C)
    (X.selections.weight C) N₀ anchor hu' hN₀ hAn hLocal hDist hJet
  refine ⟨seq,hseq.trans ?_,hjet⟩
  push_cast
  refine (show (r+1:ℝ)*N₀*anchor^r ≤ 9*N₀*anchor^8 from by
    have hr' : (r:ℝ)+1 ≤ 9 := by exact_mod_cast Nat.succ_le_succ hr
    gcongr).trans ?_
  exact amplitude_budget X C hg hc hM hbase md mf D C₀ Cd Cm Cf Cg Kb K S hD hC₀ hCd hCm hCf
    hCg hKb hKb' hK hS hCmK hCfK hC₀K hSK hKpoly hlarge hcard hBcard w hw N hN

end SigmaModel.IntegralBase
