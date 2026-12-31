module

import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Proofs.Sec05.Interval.Insertion
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# Spatial bounds for the remainder

The terminal insertion uses the energy. The preceding insertions use the
difference of the multipliers, as in Steps 2 to 4 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

variable {η : Mollifier} {d v D : ℝ} {l : ℝ≥0∞}
variable {n : ℕ} {F : ℕ → (Fin n → Plane) → ℝ} {B : ℝ}
variable (A : Measure Plane) [IsProbabilityMeasure A]

/-- Integrability of bounded insertion tests against the product maximiser law. -/
public theorem integrable_insertion {W : Plane → ℝ} (hW : Measurable W)
    {L : ℝ} (hL : ∀ X, |W X| ≤ L) (hF : ∀ c, Measurable (F c)) (hB : ∀ c X, |F c X| ≤ B)
    (c : ℕ) :
    Integrable (insertion W F c) (Measure.pi fun _ => A) := by
  have hm := Trial.measurable_insertion_param (A := Unit) hW (F := fun _ => F)
    (fun c => (hF c).comp measurable_snd) c
  have hmeas := hm.comp (f := fun X : Fin (n+2) → Plane => ((), X)) measurable_prodMk_left
  exact Trial.integrable_bounded (f := insertion W F c) hmeas
    (Trial.insertion_sup ((abs_nonneg _).trans (hB c 0)) ((abs_nonneg _).trans (hL 0)) hB hL)

public theorem integrable_insertionJet {W : Plane → ℝ} (hW : Measurable W)
    {L : ℝ} (hL : ∀ X, |W X| ≤ L) {g : (Fin n → Plane) → ℝ} (hg : Measurable g)
    (hB : ∀ X, |g X| ≤ B) (a b c : ℝ) :
    Integrable (insertionJet W (fun X => a*g X) (fun X => b*g X) (fun X => c*g X))
      (Measure.pi fun _ => A) := by
  let z (j : ℕ) := if j = 0 then c else if j = 1 then b else a
  let H (j : ℕ) (X : Fin n → Plane) := z j * g X
  have hz (j : ℕ) : |z j| ≤ max |a| (max |b| |c|) := by
    unfold z
    split
    · exact (le_max_right |b| |c|).trans (le_max_right ..)
    · split
      · exact (le_max_left |b| |c|).trans (le_max_right ..)
      · exact le_max_left ..
  have hH (j : ℕ) (X : Fin n → Plane) : |H j X| ≤ max |a| (max |b| |c|) * B := by
    change |z j * g X| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hz _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hz 2))
  have hi := integrable_insertion A hW hL (fun j => hg.const_mul (z j)) hH 2
  simpa only [insertion, H, z, show ¬ (2 : ℕ) = 0 by decide,
    show ¬ (2 : ℕ) = 1 by decide, show (1 : ℕ) ≤ 2 by decide, le_refl,
    show (2 : ℕ) - 1 = 1 by decide, Nat.sub_self, one_ne_zero, ite_false, ite_true] using hi

public theorem insertion_sub_multiplier (W V : Plane → ℝ) (c : ℕ) (X : Fin (n+2) → Plane) :
    insertion (fun x => W x - V x) F c X = insertion W F c X - insertion V F c X := by
  unfold insertion insertionJet
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Finset.sum_sub_distrib]
  ring

private def pick (σ : Equiv.Perm (Fin (n+2))) : Fin n ↪ Fin (n+2) :=
  ⟨fun i => σ (Fin.castAdd 2 i), σ.injective.comp (Fin.castAdd_injective n 2)⟩

public theorem energy_insertion (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hdl : ENNReal.ofReal d ≤ l) (hF : ∀ r, Measurable (F r))
    (hB : ∀ r X, |F r X| ≤ B) (c : ℕ) :
    ‖∫ X, insertion (torusPotential η d v l) F c X ∂Measure.pi (fun _ => A)‖ₑ ≤
      ENNReal.ofReal (Trial.insertionConstant n) * ENNReal.ofReal (B * pairing η d v l A A) := by
  have hm := (moments_continuous_periodized_pairPotential (v := v) η hd hl).measurable
  have hb (x : Plane) : |torusPotential η d v l x| ≤ v * rescale d η.autocorr 0 := by
    obtain ⟨hp, ht⟩ := moments_periodized_pairPotential_bounds η hd hv hl hdl x
    exact (abs_of_nonneg hp).trans_le ht
  apply insertion_integral_bound A hm hb hF hB c
  intro σ a b hab r
  exact pair_energy_bound A hd hv hl hdl hab
    ((hF r).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (pick σ i)))
    (fun X => hB r (firstPositions (X ∘ σ)))

public theorem comparison_insertion (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hD : 0 < D)
    (hF : ∀ r, ContDiff ℝ 1 (F r)) (hp : ∀ r, IsPeriodicTest l (F r))
    {K : ℝ} (hK : 0 < K) (hB : ∀ r X, |F r X| ≤ B)
    (hstar : ∀ r, starNorm l (F r) ≤ ENNReal.ofReal K) (c : ℕ) :
    ‖∫ X, (insertion (torusPotential η d v l) F c X -
        insertion (periodize l (referenceMultiplier η d v D)) F c X)
          ∂Measure.pi (fun _ => A)‖ₑ ≤
      ENNReal.ofReal (Trial.insertionConstant n) *
        (ENNReal.ofReal K * comparisonDefect η d v l D n A) := by
  let W := torusPotential η d v l
  let V := periodize l (referenceMultiplier η d v D)
  obtain ⟨L, hL⟩ := Trial.bounded_multiplier (v := v) η hd hD hl hlt
  have hm : Measurable W := (moments_continuous_periodized_pairPotential η hd hl).measurable
  have hv' : Measurable V := (Trial.continuous_multiplier η hd hD hl hlt).measurable
  have hb (x : Plane) : |W x - V x| ≤ v * rescale d η.autocorr 0 + L := by
    obtain ⟨hp', ht⟩ := moments_periodized_pairPotential_bounds η hd hv hl hdl x
    exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hp').trans_le ht) (hL x))
  simp_rw [← insertion_sub_multiplier]
  apply insertion_integral_bound A (hm.sub hv') hb (fun r => (hF r).continuous.measurable) hB c
  intro σ a b hab r
  exact pair_comparison_bound A hab (contDiff_select (pick σ) (hF r))
    (periodic_select (pick σ) (hp r)) hK ((starNorm_select (pick σ) (hF r)).trans (hstar r))

end KPZ.Interval
