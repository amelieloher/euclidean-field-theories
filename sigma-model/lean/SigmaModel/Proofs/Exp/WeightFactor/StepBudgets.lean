module

public import SigmaModel.Proofs.Exp.WeightFactor.FactorBounds
public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Proofs.Exp.Region.Scales
import SigmaModel.Proofs.Exp.Tests.SelectionTests

/-! # Large-step absolute budgets for the optional factors (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical IntegralBase ExpRegion

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem large_angle {X : StepData} {s : ℕ} {K : ℝ}
    (h : X.IsLarge s K) (hs : 1 ≤ s) (hK : 32 ≤ K) (hKc : 8*X.Kc ≤ K)
    (hc : 0 ≤ X.Kc) : 8*X.u' ≤ 1 ∧ X.Kc*X.u ≤ 1/4 := by
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hpow : X.big^1 ≤ X.big^s := pow_le_pow_right₀ h.normal.big hs
  have hp' : X.p ≤ X.big^s := hp.trans (by simpa only [pow_one] using hpow)
  have hp0 : 0 ≤ X.p := zero_le_one.trans h.one_le_p
  have hb0 : 0 ≤ X.big := zero_le_one.trans h.normal.big
  have h₁ : 32*X.eps*X.p ≤ 1 := calc
    _ = 32*X.p*X.eps := by ring
    _ ≤ K*X.big^s*X.eps := by gcongr
    _ ≤ _ := h.small
  have h₂ : 8*X.Kc*X.eps*X.p ≤ 1 := calc
    _ = (8*X.Kc)*X.p*X.eps := by ring
    _ ≤ K*X.big^s*X.eps := by gcongr
    _ ≤ _ := h.small
  refine ⟨by nlinarith [h.ratioU.2.2,h.window.2],?_⟩
  have H := mul_le_mul_of_nonneg_left h.window.2 hc
  nlinarith

theorem kind_size_one {X : StepOn 𝕜 n G G'} {s m : ℕ} {K J δ : ℝ}
    (h : X.toStepData.IsLarge s J) (hm : m ≤ s) (hK : 1 ≤ K) (hKJ : K ≤ J)
    (hδ : 0 ≤ δ ∧ δ ≤ (X.b^2)⁻¹) (k : TermKind) :
    kindSize K (X.big^m) X.eps δ 1 k ≤ 1 := by
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have he1 : X.eps ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h.normal.strength)
  have he2 : X.eps^2 = X.b⁻¹ := by unfold StepData.eps; rw [inv_pow,Real.sq_sqrt (by
    linarith [h.normal.strength])]
  have hd : δ ≤ X.eps^4 := by
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,he2,inv_pow]
    exact hδ.2
  have hb : 1 ≤ X.big^m := one_le_pow₀ h.normal.big
  have hsmall : K*X.big^m*X.eps ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hKJ (pow_le_pow_right₀ h.normal.big hm)
      (by positivity) (zero_le_one.trans (hK.trans hKJ))) he).trans h.small
  refine le_trans ?_ hsmall
  have hp (j : ℕ) (hj : j ≠ 0) := pow_le_of_le_one he he1 hj
  have hB : 0 ≤ K*X.big^m := by positivity
  cases k with
  | res | tail =>
    simp only [kindSize,pow_one]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hK) hb) he
  | smooth => exact mul_le_mul_of_nonneg_left (hd.trans (hp 4 (by decide))) hB
  | loc => exact mul_le_mul_of_nonneg_left (hp 2 (by decide)) hB
  | mat j => exact mul_le_mul_of_nonneg_left (hp _ (by omega)) hB
  | poly j => exact mul_le_mul_of_nonneg_left (hp _ (by omega)) hB

/-- Bounds of both the optional energy terms and the common signed families are at most one. -/
theorem factorBounds_of_regular (X : StepOn 𝕜 n G G') {D J K K' δ κ : ℝ} {s mt mo : ℕ}
    (hReg : X.IsRegular 8 J δ κ true) (hRead : ReadScales X.toStepData)
    (hLarge : X.toStepData.IsLarge s J)
    (hK : 1 ≤ K) (hK' : 1 ≤ K') (hKJ : K ≤ J) (hKJ' : K' ≤ J)
    (hmt : mt ≤ s) (hmo : mo ≤ s)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes) (hW : 0 < X.W) (hKc : 0 < X.Kc)
    (hcut : ∀ s, CutoffJets X s D)
    (hKind : X.HasKinds 0 1 mt K 8 δ)
    (hOld : ∃ N : Finset G → Finset (EdgeOf G) → ℝ,
      (∀ P J, 0 ≤ N P J) ∧ (∀ P J q, ‖X.K P J q‖ ≤ N P J) ∧
      (∀ P J, N P J ≠ 0 → X.T'.Connected (X.supp (.old P J))) ∧
      SiteLe X.T' X.M' 0 (fun α : Finset G × Finset (EdgeOf G) => X.supp (.old α.1 α.2))
        (fun α => N α.1 α.2) (K'*X.big^mo*κ)) :
    Nonempty (FactorBounds X D) := by
  choose w hw hsite using hKind
  obtain ⟨N,hN,hN',_,hNS⟩ := hOld
  have hTests := SelectionTests.proof 𝕜 n G G' X
  have hw' (k : TermKind) (o : G') (P : Finset G') : w k o P ≤ 1 :=
    (SiteLe.apply_le (hsite k) le_rfl (fun z => (hw k).nonneg z.1 z.2) (o,P)
      (hTests.1 _)).trans (kind_size_one hLarge hmt hK hKJ hReg.small k)
  have hOldSmall : K'*X.big^mo*κ ≤ 1 := by
    have hK₀ : 0 ≤ K' := zero_le_one.trans hK'
    have hb₀ : 0 ≤ X.big := zero_le_one.trans hLarge.normal.big
    have hJ₀ : 0 ≤ J := hK₀.trans hKJ'
    refine le_trans ?_ hLarge.weight
    have hκ : κ ≤ Real.exp (-X.p^(1/4:ℝ)/2) := hReg.small'.2
    calc
      _ ≤ K'*X.big^mo*Real.exp (-X.p^(1/4:ℝ)/2) := by gcongr
      _ ≤ J*X.big^s*X.b^s*Real.exp (-X.p^(1/4:ℝ)/2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_le_mul hKJ' (pow_le_pow_right₀ hLarge.normal.big hmo)
          (by positivity) hJ₀).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLarge.normal.strength))
  have hN₁ (P : Finset G) (J : Finset (EdgeOf G)) : N P J ≤ 1 :=
    (SiteLe.apply_le hNS le_rfl (fun x => hN x.1 x.2) (P,J) (hTests.1 _)).trans hOldSmall
  have hside : (1:ℝ) ≤ X.g.side := by exact_mod_cast hRead.grid.side_pos
  have hMbig : 100 ≤ (X.M:ℝ) := by linarith [hRead.side]
  have hcutRange : 4*(cutRange X.M:ℝ) ≤ X.M := by
    exact_mod_cast (show 4*cutRange X.M ≤ X.M from by unfold cutRange; omega)
  refine ⟨{
    grid := hRead.grid
    coarse := hReg.coarse
    avg := hRead.avg
    size := by linarith [hRead.side]
    radius := hRead.radius
    angle := hRead.threshold
    mask := by linarith [hRead.mask]
    sym := hsym
    δ := δ
    κ := κ
    smooth := hReg.smooth
    cover := hReg.cover
    cut := hcut
    Kc := hKc
    W := hW
    w := w
    kind := hw
    one := hw'
    N := N
    Nnonneg := hN
    Nbound := hN'
    None := hN₁ }⟩

end SigmaModel.WeightFactor
