module

public import SigmaModel.Proofs.Pin.Identity.RawFields
public import SigmaModel.Proofs.Pin.Identity.WeakAverage

/-! Matching the literal sums of forward hats in PinConditionalIdentity, L4696–L4710. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PinIdentity

open FormCalc

variable {X : TorusChain} {n L J : ℕ} [NeZero L]
variable (R : PinRun n L) (k : Fin (J + 1))
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

local notation "μ" => R.law X J
local notation "ν" => X.locMarginal (n := n) R.grid R.strength R.beta 0

@[expose] noncomputable def averagedTwo (q : Config (X.Grp 0) n) :
    Idx (X.Grp 0) n 2 → ℝ :=
  ∑ i : Fin J, if i.val < k.val then
    X.pinHatTwo R.lift R.grid R.strength i (R.tensor X k A i) q else 0

@[expose] noncomputable def averagedError (q : Config (X.Grp 0) n) :
    Idx (X.Grp 0) n 1 → ℝ :=
  ∑ i : Fin J, if i.val < k.val then
    X.pinHatOne R.lift R.grid R.strength i (R.error X k A i) q else 0

theorem hat_twoTerm (i : Fin J) (q : Config (X.Grp 0) n) :
    hatField R.grid R.strength (twoTerm R k A i) q =
      if i.val < k.val then X.pinHatTwo R.lift R.grid R.strength i (R.tensor X k A i) q
      else 0 := by
  funext I
  by_cases hi : i.val < k.val
  · simp only [hatField, twoTerm, hi, ite_true, TorusChain.pinHatTwo]
  · simp [hatField, twoTerm, hi, TorusChain.liftHat]

theorem hat_errorTerm (i : Fin J) (q : Config (X.Grp 0) n) :
    hatField R.grid R.strength (errorTerm R k A i) q =
      if i.val < k.val then X.pinHatOne R.lift R.grid R.strength i (R.error X k A i) q
      else 0 := by
  funext I
  by_cases hi : i.val < k.val
  · simp only [hatField, errorTerm, hi, ite_true, TorusChain.pinHatOne]
  · simp [hatField, errorTerm, hi, TorusChain.liftHat]

theorem averagedTwo_eq (K : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ i < J, (R.grid i).IsRegular K ∧ 0 < R.strength i)
    (hV : ∀ i I, Integrable (fun q => twoTerm R k A i q I) μ) :
    hatField R.grid R.strength (rawTwo R k A) =ᵐ[ν] averagedTwo R k A := by
  have h := hatField_sum_ae R.grid R.strength R.beta K hn hr Finset.univ (twoTerm R k A)
    (fun i _ => hV i)
  exact h.trans (.of_forall fun q => by simp only [averagedTwo, hat_twoTerm])

theorem averagedError_eq (K : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ i < J, (R.grid i).IsRegular K ∧ 0 < R.strength i)
    (hE : ∀ i I, Integrable (fun q => errorTerm R k A i q I) μ) :
    hatField R.grid R.strength (rawError R k A) =ᵐ[ν] averagedError R k A := by
  have h := hatField_sum_ae R.grid R.strength R.beta K hn hr Finset.univ (errorTerm R k A)
    (fun i _ => hE i)
  exact h.trans (.of_forall fun q => by simp only [averagedError, hat_errorTerm])

omit [NeZero L] in
private theorem hatField_zero (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (W : X.LocHistory J n → Idx (X.Grp 0) n 2 → ℝ)
    (I : Idx (X.Grp 0) n 2) (h : ∀ r, W r I = 0) (q : Config (X.Grp 0) n) :
    hatField g b W q I = 0 := by
  unfold hatField TorusChain.liftHat
  apply integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall fun V => h (Fin.cases q V)

private theorem hat_twoTerm_support (Q : Set (X.Grp 0)) (h : PinFits R X k A Q)
    (i : Fin J) (q : Config (X.Grp 0) n) (I : Idx (X.Grp 0) n 2)
    (hI : ∃ j, (I j).1 ∉ Q) :
    hatField R.grid R.strength (twoTerm R k A i) q I = 0 :=
  hatField_zero R.grid R.strength (twoTerm R k A i) I
    (fun r => twoTerm_support R k A Q h i r I hI) q

/-- The wedge support before averaging implies the same support for the literal sum of hats. -/
theorem averagedTwo_support (Q : Set (X.Grp 0)) (h : PinFits R X k A Q)
    (q : Config (X.Grp 0) n) (I : Idx (X.Grp 0) n 2) (hI : ∃ j, (I j).1 ∉ Q) :
    averagedTwo R k A q I = 0 := by
  unfold averagedTwo
  simp only [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact (congrFun (hat_twoTerm R k A i q) I).symm.trans
    (hat_twoTerm_support R k A Q h i q I hI)

omit [NeZero L] in
/-- Transport of the weak pairing from fields to their almost-everywhere equal versions. -/
theorem weak_congr {F E F' E' : Config (X.Grp 0) n → Idx (X.Grp 0) n 1 → ℝ}
    {V V' : Config (X.Grp 0) n → Idx (X.Grp 0) n 2 → ℝ}
    (hF : F =ᵐ[ν] F') (hE : E =ᵐ[ν] E') (hV : V =ᵐ[ν] V')
    (a : Smooth ℝ (X.Grp 0) n 1)
    (h : let L q := (∑ I, V q I * a.ext (fun _ => 1) q I) / 2
         let U q := ∑ I, (F q I - E q I) * a.val q I
         Integrable L ν ∧ Integrable U ν ∧ (∫ q, L q ∂ν) = ∫ q, U q ∂ν) :
    let L q := (∑ I, V' q I * a.ext (fun _ => 1) q I) / 2
    let U q := ∑ I, (F' q I - E' q I) * a.val q I
    Integrable L ν ∧ Integrable U ν ∧ (∫ q, L q ∂ν) = ∫ q, U q ∂ν := by
  dsimp only at h ⊢
  have hl : (fun q => (∑ I, V q I * a.ext (fun _ => 1) q I) / 2) =ᵐ[ν]
      fun q => (∑ I, V' q I * a.ext (fun _ => 1) q I) / 2 :=
    hV.mono fun q hq => by
      change (∑ I, V q I * a.ext (fun _ => 1) q I) / 2 = _
      rw [hq]
  have hu : (fun q => ∑ I, (F q I - E q I) * a.val q I) =ᵐ[ν]
      fun q => ∑ I, (F' q I - E' q I) * a.val q I := by
    filter_upwards [hF, hE] with q hf he
    rw [hf, he]
  exact ⟨h.1.congr hl, h.2.1.congr hu,
    (integral_congr_ae hl).symm.trans (h.2.2.trans (integral_congr_ae hu))⟩

end SigmaModel.PinIdentity
