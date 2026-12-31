module

public import SigmaModel.Proofs.Pin.Identity.HatFields
public import SigmaModel.Proofs.Pin.Identity.Conditional
public import SigmaModel.Proofs.Pin.WedgeDivergence.WedgeDivergence
public import SigmaModel.Proofs.Loc.Reflection.Density

/-! PinPrimitiveIdentity, L4694–L4697 and L4710.
The microscopic weak identity yields the conditional adjoint graph via the common smooth core. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel

open PinIdentity FormCalc

private theorem identity_main (hPrimitive : PinHistoryPrimitive.Stmt) :
    PinPrimitiveIdentity.Stmt := by
  intro n L J _ t w _ _ R k A S hA hReady
  let X := rectChain t w
  obtain ⟨hn, _, _, hcompat, ⟨K, hr⟩, hact, hstep, hc⟩ := hReady
  have hn' : 2 ≤ n := by omega
  let μ := R.law X J
  let ν := X.locMarginal (n := n) R.grid R.strength R.beta 0
  let : IsProbabilityMeasure (X.locHistoryLaw (n := n) R.grid R.strength R.beta J) :=
    (LocHistoryMarginals.proof n hn R.grid K R.strength R.beta J X hcompat hr).1
  let : IsProbabilityMeasure μ := this
  have hν : ν = torusLaw R.beta (t 0) (w 0) n :=
    LocReflectionProof.rectangular_marginal_zero t w R.grid R.strength R.beta (by omega)
  obtain ⟨hF, hVi, hEi⟩ := raw_component_moments R k A hstep hA.2.1
    (fun i hi => (hc i hi).2.2.1) (fun i hi => (hc i hi).2.2.2)
  have hV := rawTwo_sum_moments R k A hVi
  have hE := rawError_sum_moments R k A hEi
  let F := X.pinHatOne R.lift R.grid R.strength k A
  let V := averagedTwo R k A
  let E := averagedError R k A
  have hFV : hatField R.grid R.strength (rawOne R k A) = F := rfl
  have hVV := averagedTwo_eq R k A K hn' hr
    (fun i I => (hVi i I).integrable (by norm_num))
  have hEV := averagedError_eq R k A K hn' hr
    (fun i I => (hEi i I).integrable (by norm_num))
  have hFm (I : Idx (X.Grp 0) n 1) : MemLp (fun q => F q I) 2 ν :=
    hatField_memLp R.grid R.strength R.beta K hn' hr (rawOne R k A) hF I
  have hVm (I : Idx (X.Grp 0) n 2) : MemLp (fun q => V q I) 2 ν :=
    (memLp_congr_ae (hVV.mono fun q hq => congrFun hq I)).mp
      (hatField_memLp R.grid R.strength R.beta K hn' hr (rawTwo R k A) hV I)
  have hEm (I : Idx (X.Grp 0) n 1) : MemLp (fun q => E q I) 2 ν :=
    (memLp_congr_ae (hEV.mono fun q hq => congrFun hq I)).mp
      (hatField_memLp R.grid R.strength R.beta K hn' hr (rawError R k A) hE I)
  have hfF : ∀ᵐ q ∂ν, arr (F q) ∈ fibre ℝ q 1 :=
    hatField_fibre R.grid R.strength R.beta K hn' hr (rawOne R k A)
      (fun I => (hF I).integrable (by norm_num)) (rawOne_fibre R k A)
  have hfV : ∀ᵐ q ∂ν, arr (V q) ∈ fibre ℝ q 2 := by
    filter_upwards [hVV, hatField_fibre R.grid R.strength R.beta K hn' hr (rawTwo R k A)
      (fun I => (hV I).integrable (by norm_num)) (rawTwo_fibre R k A)] with q hq hf
    change arr (averagedTwo R k A q) ∈ fibre ℝ q 2
    exact hq ▸ hf
  have hfE : ∀ᵐ q ∂ν, arr (E q) ∈ fibre ℝ q 1 := by
    filter_upwards [hEV, hatField_fibre R.grid R.strength R.beta K hn' hr (rawError R k A)
      (fun I => (hE I).integrable (by norm_num)) (rawError_fibre R k A)] with q hq hf
    change arr (averagedError R k A q) ∈ fibre ℝ q 1
    exact hq ▸ hf
  have hweak (a : Smooth ℝ (X.Grp 0) n 1) :
      let L q := (∑ I, V q I * a.ext (fun _ => 1) q I) / 2
      let U q := ∑ I, (F q I - E q I) * a.val q I
      Integrable L ν ∧ Integrable U ν ∧ (∫ q, L q ∂ν) = ∫ q, U q ∂ν := by
    have hh := history_weak R k A hPrimitive PinWedgeDivergence.proof S hA hn hcompat
      K hr hact hstep (fun i hi => ⟨(hc i hi).1, (hc i hi).2.1, (hc i hi).2.2.1⟩) a
    have hh' := average_weak R.grid R.strength R.beta K hn' hr
      (rawOne R k A) (rawError R k A) (rawTwo R k A) hF hE hV a hh.2.2
    exact weak_congr R (Filter.EventuallyEq.of_eq hFV) hEV hVV a hh'
  rw [hν] at hFm hEm hVm hfF hfE hfV hweak
  unfold PinConditionalIdentity
  dsimp only
  intro Q hQ
  exact conditional_adjoint R.beta Q (by omega) F E V hFm hEm hVm hfF hfE hfV
    (fun q I hI => averagedTwo_support R k A Q hQ q I hI) hweak

/-- The fibre identity, conditional on the algebraic history primitive. -/
theorem PinPrimitiveIdentity.proof_of (h : PinHistoryPrimitive.Stmt) :
    PinPrimitiveIdentity.Stmt := identity_main h

end SigmaModel
