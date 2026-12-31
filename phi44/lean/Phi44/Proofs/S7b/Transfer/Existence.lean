module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsInv.Coercivity
import Phi44.Proofs.S7b.Transfer.Classical
import Phi44.Proofs.S7b.Transfer.Regularity

/-! The smooth transfer matrix `𝒥 = ℋ⁻¹T*` in paper line 1283. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

/-- Apply the weak inverse to each column and select its smooth representative. -/
public theorem transferMatrixExistsUnique_of (h1 : Phi44.HSInverse.ExistsUnique.Stmt)
    (h2 : Phi44.HSInverse.OfClassical.Stmt) (_h3 : Phi44.GibbsLaw.ExpMoments.Stmt) :
    Phi44.TransferMatrix.ExistsUnique.Stmt := by
  classical
  intro X Y _ _ W c hc hW hH Tadj
  obtain ⟨hD, hInverse⟩ := h1 X W c hc hW hH
  let := hD.isProbabilityMeasure
  let F (y : Y) (I : Fin 1 → X) := Tadj (I 0) y
  have hF (y : Y) (I : Fin 1 → X) :
      MemLp (fun _ => F y I) 2 (gibbsLaw W) := memLp_const _
  have hcol (y : Y) : ∃ U : (X → ℝ) → (Fin 1 → X) → ℝ,
      ContDiff ℝ ∞ U ∧ IsHSInverse W (fun _ => F y) U ∧
        (∀ z I, hsOperator W U z I = F y I) ∧
        ∀ U', IsHSInverse W (fun _ => F y) U' →
          ∀ I, (fun z => U' z I) =ᵐ[gibbsLaw W] fun z => U z I := by
    obtain ⟨u, hu, huniq, _⟩ := hInverse 1 (by decide) (fun _ => F y) (hF y)
    obtain ⟨U, hU, hAE⟩ := TransferRegularity.hs_constant_forcing_smooth
      hD hW.contDiff hu.memLp hu.weak
    have hUL (I : Fin 1 → X) := (hu.memLp I).ae_eq (hAE I)
    have hweak (v : (X → ℝ) → (Fin 1 → X) → ℝ) (hv : ContDiff ℝ ∞ v)
        (hvC : HasCompactSupport v) :
        ∫ z, ∑ I, U z I * hsOperator W v z I ∂gibbsLaw W =
          ∫ z, ∑ I, F y I * v z I ∂gibbsLaw W := by
      refine (integral_congr_ae ?_).trans (hu.weak v hv hvC)
      filter_upwards [ae_all_iff.2 hAE] with z hz
      exact Finset.sum_congr rfl fun I _ => congrArg (· * hsOperator W v z I) (hz I).symm
    exact ⟨U, hU, ⟨hF y, hUL, hweak⟩,
      TransferRegularity.classical_of_constant_weak hD hW.contDiff hU hweak,
      fun U' hU' I => (huniq U' hU' I).trans (hAE I)⟩
  choose U hU hWeak hEquation hUnique using hcol
  let J (z : X → ℝ) (x : X) (y : Y) := U y z (fun _ => x)
  have he (y : Y) : (fun z I => J z (I 0) y) = U y := by
    funext z I
    have hI : (fun _ : Fin 1 => I 0) = I := funext fun i =>
      congrArg I (Subsingleton.elim 0 i)
    exact congrArg (U y z) hI
  refine ⟨hD, J, ⟨fun x y => smooth_component (hU y) (fun _ => x),
    fun x y => (hWeak y).memLp (fun _ => x), ?_⟩, ?_⟩
  · intro y z I
    rw [he y]
    exact hEquation y z I
  · intro J' hJ'
    funext z x y
    let U' (z : X → ℝ) (I : Fin 1 → X) := J' z (I 0) y
    have hUW : IsHSInverse W (fun _ => F y) U' :=
      (h2 X W c hc hW hH).2 1 (fun _ => F y) U'
        (fun I => (hJ'.contDiff (I 0) y).of_le (by simp))
        (fun I => hJ'.memLp (I 0) y) (hF y) (hJ'.equation y)
    exact congrFun (TransferRegularity.gibbs_continuous_eq hD
      (hJ'.contDiff x y).continuous (smooth_component (hU y) (fun _ => x)).continuous
      (hUnique y U' hUW (fun _ => x))) z

end Phi44.Proofs
