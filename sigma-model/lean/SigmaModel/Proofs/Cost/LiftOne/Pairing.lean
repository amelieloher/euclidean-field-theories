module

public import SigmaModel.Proofs.Cost.LiftOne.Fields

/-! Addition of the copied one-label estimates at L4915. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLiftOne

open FormCalc CostLabelOne

variable {n L J k : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "G" => Site (t 0) (t 0)
variable {g : ℕ → StepGrid} {b Ag : ℕ → ℝ} {β r m p : ℝ}
local notation "μ" => TorusChain.locHistoryLaw (n := n) (rectChain t t) g b β J

theorem sum_pair (D : ℕ → LiftStepData n L)
    (F : LiftLabel ((X).Grp k) n → Ξ → ℝ) (hn : 3 ≤ n)
    (hk : k ≤ J) (hc : (X).IsCompatible g J)
    (hg : ∀ i < k, (g i).IsLawful)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hp : 2 ≤ p)
    (hF : ∀ a, (X).IsLocFuture k (F a) ∧ MemLp (F a) (ENNReal.ofReal p) μ)
    (hD : ∀ i < k, ∀ a, (X).IsLocFuture i (delta D g k F i a) ∧
      MemLp (delta D g k F i a) (ENNReal.ofReal p) μ)
    {Q : Finset G} (S : OneTest n (t 0) β r m Q) (a₀ : ℝ) (a : Fin k → ℝ)
    (h₀ : |costBoxPairing β Q S.v (copyHat g b k F) S.V| ≤ a₀)
    (ha : ∀ i : Fin k, |costBoxPairing β Q S.v (copyHat g b i (delta D g k F i)) S.V| ≤ a i) :
    |costBoxPairing β Q S.v ((X).pinHatOne D g b k (fun q a => F a q)) S.V| ≤
      a₀ + ∑ i, a i := by
  let _ := (LocHistoryMarginals.proof n hn g Ag b β J (X) hc hr).1
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hF₂ a := (hF a).2.mono_exponent hp'
  have hD₂ i hi a := (hD i hi a).2.mono_exponent hp'
  have hLp (i : Option (Fin k)) :
      MemLp (fun η => arr (partHat g b D k F i η)) 2 (torusLaw β (t 0) (t 0) n) := by
    cases i with
    | none => exact copyHat_memLp g b hn hr F hF₂
    | some i => exact copyHat_memLp g b hn hr _ (hD₂ i i.isLt)
  have hM (i : Option (Fin k)) : Measurable (partHat g b D k F i) := by
    cases i with
    | none => exact copyHat_measurable g b hn hr F (fun a => (hF a).1.1)
    | some i => exact copyHat_measurable g b hn hr _ (fun a => (hD i i.isLt a).1.1)
  have he := partHat_sum g b D F hg hc hk hn hr hF₂ hD₂
  rw [costBoxPairing_congr (by omega : 0 < n) Q S.v _ _ S.V he]
  apply (S.sum_pair (by omega) (partHat g b D k F) hM hLp).trans
  rw [Fintype.sum_option]
  exact add_le_add h₀ (Finset.sum_le_sum fun i _ => ha i)

end SigmaModel.CostLiftOne
