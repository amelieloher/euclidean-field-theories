module

public import Phi44.Proofs.S1011.Cum.ScheduledWick
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.S1011.Chains.Step
import Phi44.Proofs.S1011.Cum.WickRecursion

/-!
# Recursion for the two scheduled chains

The tower property for the two Gibbs chains and the reference Wick
regression give the exact recursion at paper lines 3710–3715.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.Cum

theorem scheduled_wick_recursion (hQuad : GibbsLaw.quadratic.Stmt)
    (hRefChain : ReferenceChain.Stmt) (hComp : ReferenceChain.compose.Stmt)
    (hPosterior : ObservationPosterior.Stmt)
    {b Q M k n : ℕ} [NeZero b] [NeZero Q] (ho : Odd b)
    {HA HB : (j : ℕ) → TorusField (levelSide Q b M j) → ℝ}
    (hA : IsChain b Q M k n HA) (hB : IsChain b Q M k n HB)
    {i : ℕ} (hki : k ≤ i) (hin : i < n)
    (ν θ : ℝ) (hν : 0 < ν) (hθ : 0 < θ)
    (hC : (refCov b i (b * levelSide Q b M (i + 1)) ν (schedAt b M θ i)).PosDef)
    (hD : (refCov b (i + 1) (levelSide Q b M (i + 1)) ν (schedAt b M θ (i + 1))).PosDef)
    (y : Fin 4 → TorusSite (levelSide Q b M i))
    (hHA : Measurable (HA i)) (hHB : Measurable (HB i)) :
    let hi := hin.trans_le hA.le_depth
    let W := fun (j : ℕ) (u : Fin 4 → TorusSite (levelSide Q b M j)) =>
      wickProduct (refCov b j (levelSide Q b M j) ν (schedAt b M θ j)) 4 u
    let V := refQuad b i (levelSide Q b M i) ν (schedAt b M θ i)
    let PA := condExp b (toStep hi (HA i)) (toStep hi (W i y))
    let PB := condExp b (toStep hi (HB i)) (toStep hi (W i y))
    let P := condExp b (toStep hi V) (toStep hi (W i y))
    let d := fun (j : ℕ) (u : Fin 4 → TorusSite (levelSide Q b M j)) =>
      (∫ x, W j u x ∂gibbsLaw (HA j)) - ∫ x, W j u x ∂gibbsLaw (HB j)
    let J := scheduledMean b Q M i (i + 1) (Nat.le_succ _) hi ν θ
    Measurable (W i y) →
    Integrable (W i y) (gibbsLaw (HA i)) →
    Integrable (W i y) (gibbsLaw (HB i)) →
    (∀ u, Integrable (W (i + 1) u) (gibbsLaw (HA (i + 1)))) →
    (∀ u, Integrable (W (i + 1) u) (gibbsLaw (HB (i + 1)))) →
    Measurable PA → Measurable PB →
    Integrable PA (gibbsLaw (HA (i + 1))) →
    Integrable PB (gibbsLaw (HA (i + 1))) →
    Integrable PB (gibbsLaw (HB (i + 1))) →
    d i y = contract (fun _ => Jᵀ) (d (i + 1)) y +
      ((∫ z, PA z - PB z ∂gibbsLaw (HA (i + 1))) +
        ((∫ z, PB z - P z ∂gibbsLaw (HA (i + 1))) -
          ∫ z, PB z - P z ∂gibbsLaw (HB (i + 1)))) := by
  intro hi W V PA PB P d J hW hWA hWB hWA' hWB' hPAm hPBm hPA hPB hPB'
  have hTowerA := chains_tower hPosterior hA hki hin (W i y) hHA hW hWA hPAm
  have hTowerB := chains_tower hPosterior hB hki hin (W i y) hHB hW hWB hPBm
  let e := levelSide_succ Q b M i hi
  let N := levelSide Q b M (i + 1)
  have hEq : ∀ z, P z = contract (fun _ => Jᵀ) (fun u => W (i + 1) u z) y :=
    scheduled_wick_condExp hQuad hRefChain hComp b Q M i ho hi ν θ hν hθ hC hD y
  have hRec {L : ℕ} [NeZero L] (e' : L = b * N)
      (μA μB : Measure (TorusField L)) (μA' μB' : Measure (TorusField N))
      (F : TorusField L → ℝ) (y' : Fin 4 → TorusSite L)
      (J' : Matrix (TorusSite L) (TorusSite N) ℝ)
      (ha : (∫ x, F x ∂μA) = ∫ z, PA z ∂μA')
      (hb : (∫ x, F x ∂μB) = ∫ z, PB z ∂μB')
      (hp : ∀ z, P z = contract (fun _ => J'ᵀ) (fun u => W (i + 1) u z) y')
      (hfa : ∀ u, Integrable (W (i + 1) u) μA')
      (hfb : ∀ u, Integrable (W (i + 1) u) μB')
      (hpa : Integrable PA μA') (hpb : Integrable PB μA') (hpb' : Integrable PB μB') :
      (∫ x, F x ∂μA) - (∫ x, F x ∂μB) =
        contract (fun _ => J'ᵀ)
          (fun u => (∫ z, W (i + 1) u z ∂μA') - ∫ z, W (i + 1) u z ∂μB') y' +
        ((∫ z, PA z - PB z ∂μA') + ((∫ z, PB z - P z ∂μA') - ∫ z, PB z - P z ∂μB')) := by
    subst L
    exact wick_recursion_link μA μB μA' μB' PA PB P F (W (i + 1)) J' y'
      ha hb hp hfa hfb hpa hpb hpb'
  exact hRec e _ _ _ _ (W i y) y J hTowerA hTowerB hEq hWA' hWB' hPA hPB hPB'

end Phi44.Proofs.Cum
