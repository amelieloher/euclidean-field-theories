module

public import SigmaModel.Proofs.Pin.Identity.Averaged

/-! Forward averaging of the weak identity (L4694–L4697). -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PinIdentity

open FormCalc

variable {X : TorusChain} {n J : ℕ}
variable (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (K : ℕ → ℝ) (hn : 2 ≤ n)
variable (hr : ∀ i < J, (g i).IsRegular K ∧ 0 < b i)

local notation "μ" => X.locHistoryLaw (n := n) g b β J
local notation "ν" => X.locMarginal (n := n) g b β 0

include K hn hr in
/-- The weak exterior-derivative pairing is preserved by conditioning on the bottom level. -/
theorem average_weak [IsProbabilityMeasure μ]
    (F E : X.LocHistory J n → Idx (X.Grp 0) n 1 → ℝ)
    (V : X.LocHistory J n → Idx (X.Grp 0) n 2 → ℝ)
    (hF : ∀ I, MemLp (fun q => F q I) 2 μ)
    (hE : ∀ I, MemLp (fun q => E q I) 2 μ)
    (hV : ∀ I, MemLp (fun q => V q I) 2 μ)
    (a : Smooth ℝ (X.Grp 0) n 1)
    (h : (∫ q, (∑ I, V q I * a.ext (fun _ => 1) (q 0) I) / 2 ∂μ) =
      ∫ q, ∑ I, (F q I - E q I) * a.val (q 0) I ∂μ) :
    let F' := hatField g b F
    let E' := hatField g b E
    let V' := hatField g b V
    let L (q : Config (X.Grp 0) n) := (∑ I, V' q I * a.ext (fun _ => 1) q I) / 2
    let U (q : Config (X.Grp 0) n) := ∑ I, (F' q I - E' q I) * a.val q I
    Integrable L ν ∧ Integrable U ν ∧ (∫ q, L q ∂ν) = ∫ q, U q ∂ν := by
  dsimp only
  have hc (I : Idx (X.Grp 0) n 1) : Continuous (fun q => a.val q I) :=
    (continuous_apply I).comp (Bg.SmoothFormClass.proof ℝ (X.Grp 0) n 1 a (fun _ => 1)).2.1
  have hd (I : Idx (X.Grp 0) n 2) : Continuous (fun q => a.ext (fun _ => 1) q I) := by
    rw [← Smooth.val_d]
    exact (continuous_apply I).comp
      (Bg.SmoothFormClass.proof ℝ (X.Grp 0) n 2 (a.d (fun _ => 1)) (fun _ => 1)).2.1
  obtain ⟨hf, hf', hfeq⟩ := hatField_pair g b β K hn hr F hF a.val hc
  obtain ⟨he, he', heeq⟩ := hatField_pair g b β K hn hr E hE a.val hc
  obtain ⟨hv, _, hveq⟩ := hatField_pair g b β K hn hr V hV (a.ext (fun _ => 1)) hd
  simp only [sub_mul, Finset.sum_sub_distrib] at h ⊢
  refine ⟨hv.div_const 2, hf.sub he, ?_⟩
  rw [integral_div, integral_sub hf he, hveq, hfeq, heeq]
  exact (integral_div _ _).symm.trans (h.trans (integral_sub hf' he'))

end SigmaModel.PinIdentity
