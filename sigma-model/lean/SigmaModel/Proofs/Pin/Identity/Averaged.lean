module

public import SigmaModel.Proofs.Pin.Identity.Forward
public import SigmaModel.Proofs.Pin.Identity.Tangency

/-! L² and weak-pairing properties of the averaged fields, L4694–L4697 and L4710. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PinIdentity

open FormCalc

variable {X : TorusChain} {n J p : ℕ}

@[expose] noncomputable def hatField (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (W : X.LocHistory J n → Idx (X.Grp 0) n p → ℝ) (q : Config (X.Grp 0) n) :
    Idx (X.Grp 0) n p → ℝ := fun I => X.liftHat g b (fun r => W r I) q

variable (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (K : ℕ → ℝ) (hn : 2 ≤ n)
variable (hr : ∀ i < J, (g i).IsRegular K ∧ 0 < b i)

local notation "μ" => X.locHistoryLaw (n := n) g b β J
local notation "ν" => X.locMarginal (n := n) g b β 0

include K hn hr in
/-- Forward averaging preserves square integrability. -/
theorem hatField_memLp (W : X.LocHistory J n → Idx (X.Grp 0) n p → ℝ)
    (hW : ∀ I, MemLp (fun q => W q I) 2 μ) (I : Idx (X.Grp 0) n p) :
    MemLp (fun q => hatField g b W q I) 2 ν := by
  have h := Tools.liftHat_memLp X g b K hn β hr 2 (by norm_num)
    (fun q => W q I) (by simpa using hW I)
  simpa only [hatField, ENNReal.ofReal_ofNat] using h.1

private theorem fibre_cases (W : X.LocHistory J n → Idx (X.Grp 0) n p → ℝ)
    (hf : ∀ q, arr (W q) ∈ fibre ℝ (q 0) p)
    (q : Config (X.Grp 0) n)
    (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) :
    arr (W (Fin.cases q V)) ∈ fibre ℝ q p := by
  let r : X.LocHistory J n := Fin.cases q V
  have h := hf r
  exact h

include K hn hr in
/-- Forward averaging preserves the form constraints. -/
theorem hatField_fibre (W : X.LocHistory J n → Idx (X.Grp 0) n p → ℝ)
    (hW : ∀ I, Integrable (fun q => W q I) μ)
    (hf : ∀ q, arr (W q) ∈ fibre ℝ (q 0) p) :
    ∀ᵐ q ∂ν, arr (hatField g b W q) ∈ fibre ℝ q p := by
  have h (I : Idx (X.Grp 0) n p) := (Tools.liftHat_integrable X g b K hn β hr
    (fun q => W q I) (hW I)).1
  filter_upwards [ae_all_iff.mpr h] with q hq
  let νq := X.liftFutureLaw (n := n) (J := J) g b q
  let : IsProbabilityMeasure νq := Tools.liftFutureLaw_probability X g b K hn hr q
  let Wq (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) := W (Fin.cases q V)
  have hWq : ∀ I, Integrable (fun V => Wq V I) νq := hq
  have hFq : ∀ᵐ V ∂νq, arr (Wq V) ∈ fibre ℝ q p :=
    Filter.Eventually.of_forall (fibre_cases W hf q)
  exact integral_fibre (G := X.Grp 0) (n := n) (p := p) νq q Wq hWq hFq

include K hn hr in
/-- Testing the forward average against a continuous microscopic array is equivalent
to testing the original history field. -/
theorem hatField_pair [IsProbabilityMeasure μ]
    (W : X.LocHistory J n → Idx (X.Grp 0) n p → ℝ)
    (hW : ∀ I, MemLp (fun q => W q I) 2 μ)
    (a : Config (X.Grp 0) n → Idx (X.Grp 0) n p → ℝ)
    (ha : ∀ I, Continuous (fun q => a q I)) :
    Integrable (fun q => ∑ I, hatField g b W q I * a q I) ν ∧
      Integrable (fun q => ∑ I, W q I * a (q 0) I) μ ∧
      (∫ q, ∑ I, hatField g b W q I * a q I ∂ν) = ∫ q, ∑ I, W q I * a (q 0) I ∂μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h (I : Idx (X.Grp 0) n p) := hat_mul_integral g b β K hn hr
    (fun q => W q I) ((hW I).integrable (by norm_num)) (fun q => a q I) (ha I)
  have hi (I : Idx (X.Grp 0) n p) : Integrable (fun q => W q I * a (q 0) I) μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (ha I).continuousOn
    exact ((hW I).integrable (by norm_num)).mul_bdd
      ((ha I).measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable
      (.of_forall fun q => hC _ trivial)
  refine ⟨integrable_finsetSum _ (fun I _ => (h I).1),
    integrable_finsetSum _ (fun I _ => hi I), ?_⟩
  calc
    _ = ∑ I, ∫ q, X.liftHat g b (fun r => W r I) q * a q I ∂ν :=
      integral_finsetSum _ (fun I _ => (h I).1)
    _ = ∑ I, ∫ q, W q I * a (q 0) I ∂μ := Finset.sum_congr rfl fun I _ => (h I).2
    _ = _ := (integral_finsetSum _ (fun I _ => hi I)).symm

include K hn hr in
/-- Forward averaging commutes almost surely with a finite sum of array fields. -/
theorem hatField_sum_ae {I : Type*} (s : Finset I)
    (W : I → X.LocHistory J n → Idx (X.Grp 0) n p → ℝ)
    (hW : ∀ i ∈ s, ∀ I', Integrable (fun q => W i q I') μ) :
    hatField g b (fun q => ∑ i ∈ s, W i q) =ᵐ[ν]
      fun q => ∑ i ∈ s, hatField g b (W i) q := by
  have h (I' : Idx (X.Grp 0) n p) :=
    hat_sum_ae g b β K hn hr s (fun i q => W i q I') (fun i hi => hW i hi I')
  filter_upwards [ae_all_iff.mpr h] with q hq
  funext I'
  simpa only [hatField, Finset.sum_apply] using hq I'

end SigmaModel.PinIdentity
