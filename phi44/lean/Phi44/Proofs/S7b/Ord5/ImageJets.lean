module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord5.Increments

/-!
# Fifth derivatives of the image increments on the shifted path

Paper lines 1417–1434. The mode-shift identities reduce the fifth
derivatives to endpoint combinations of conditional cumulants.
-/

open Filter MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- The order-five entries before expanding the cumulants in `s`. -/
public theorem ordFive_image_increment_cumulants
    (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    {K : AdmConstants} {m : ℕ} {ε : ℝ} {H : TorusField (b * N) → ℝ}
    (hH : IsStepAdmissible K b m (b * N) ε H) (p : TorusField N)
    (φ : TorusField (b * N)) (hφ : IsMode b H p φ)
    {c : ℝ} (hc : 0 < c)
    (hs : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasBoundedHigherDerivs (shiftedEnergy H φ s 1) ∧
      ∀ z', HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) z'))
    (hbase : HasBoundedHigherDerivs H) (hco : ∀ z', HessianGE c (conditionalPotential b H z'))
    (z' : TorusField N) (ys : Fin 5 → TorusSite N) :
    let Ω := fun i z => (blockAvg b N *ᵥ z) (ys i)
    let f := fun s => -jointCumulant (conditionalLaw b (shiftedEnergy H φ s 1) z') Ω
    let a := -jointCumulant (conditionalLaw b H z') Ω
    StepDomain b N H ∧
      derivEntry 5 (oddIncrement (rgStep b N H) p) z' ys = (f 1 - f (-1)) / 2 ∧
      derivEntry 5 (evenIncrement (rgStep b N H) p) z' ys = (f 1 + f (-1)) / 2 - a := by
  let V := fun s => shiftedEnergy H φ s 1
  let Ω := fun i z => (blockAvg b N *ᵥ z) (ys i)
  let f := fun s => -jointCumulant (conditionalLaw b (V s) z') Ω
  have Himg := himage b N H c hc hbase hco
  have hp := hs 1 (by constructor <;> norm_num)
  have hn := hs (-1) (by constructor <;> norm_num)
  have Pimg := himage b N (V 1) c hc hp.1 hp.2
  have Nimg := himage b N (V (-1)) c hc hn.1 hn.2
  obtain ⟨a, ha⟩ := (hmode K b N m ε H hH Himg.1 p φ hφ).2.2.2.1
  let d := blockAvg b N *ᵥ φ - p
  let L : TorusField N →L[ℝ] ℝ := ∑ x, d x • ContinuousLinearMap.proj x
  have hL (x : TorusField N) : L x = d ⬝ᵥ x := by simp [L, dotProduct]
  have hid :=
    ordFive_mode_increment_entries (Himg.2.1.of_le (by simp)) (Pimg.2.1.of_le (by simp))
      (Nimg.2.1.of_le (by simp)) p L a
      (fun z => by simpa only [hL, d, V] using ha z) z' ys
  have hbase' := (Himg.2.2.2 5 (by norm_num) z' ys).2
  have hp' := (Pimg.2.2.2 5 (by norm_num) z' ys).2
  have hn' := (Nimg.2.2.2 5 (by norm_num) z' ys).2
  refine ⟨Himg.1, ?_⟩
  simpa only [hp', hn', hbase', show ¬ (5 : ℕ) = 2 by norm_num, false_and, ite_false,
    zero_sub] using hid

end Phi44.Proofs
