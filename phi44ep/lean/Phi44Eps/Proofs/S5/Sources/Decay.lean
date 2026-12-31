module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Pair

/-!
# The two-point function of the free state: translations and (e.ferro.cut)

Paper `paper/phi44eps.tex`, lines 983 and 999–1005. The free laws increase to the free state, so a translation of both sites does not change the two-point function, and the inequality
(e.ferro.cut) passes to `ℤ³`. It is stated in `[0,∞]`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Sources

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem spinMoment_pair (μ : Measure Field) (x y : Site) : spinMoment μ univ ![x, y] = pairMoment μ x y := by
  simp [spinMoment, pairMoment, Fin.prod_univ_two]

/-- The two-point functions of the free laws are at most that of the free state. -/
theorem pairMoment_boxLaw_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (x y : Site) :
    pairMoment (boxLaw g b J Λ 0) x y ≤ pairMoment (freeState g b J 0) x y := by
  have h := ((freeStateLimit g b J hgb hJ).2.2.2.1 2 ![x, y]).2 Λ
  rwa [spinMoment_pair, spinMoment_pair] at h

theorem pairMoment_boxLaw_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (x y : Site) :
    0 ≤ pairMoment (boxLaw g b J Λ 0) x y := by
  have h := ((freeStateLimit g b J hgb hJ).2.2.2.1 2 ![x, y]).1 (empty_subset Λ)
  simp only [spinMoment_pair] at h
  rwa [pairMoment_boxLaw_of_notMem g b J (Or.inl (notMem_empty x))] at h

theorem pairMoment_freeState_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x y : Site) : 0 ≤ pairMoment (freeState g b J 0) x y :=
  (pairMoment_boxLaw_nonneg hgb hJ ∅ x y).trans (pairMoment_boxLaw_le hgb hJ ∅ x y)

private theorem tendsto_pairMoment (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x y : Site) :
    Tendsto (fun Λ : Finset Site => pairMoment (boxLaw g b J Λ 0) x y) atTop (𝓝 (pairMoment (freeState g b J 0) x y)) := by
  have h := (FreeState.freeState_limit hgb hJ (h := 0) (H := 0) (fun _ => le_rfl) fun _ => le_rfl).2.2.2 2 ![x, y]
  simpa only [spinMoment_pair] using h

private theorem pairMoment_translate_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x y a : Site) :
    pairMoment (freeState g b J 0) x y ≤ pairMoment (freeState g b J 0) (x + a) (y + a) := by
  refine le_of_tendsto' (tendsto_pairMoment hgb hJ x y) fun Λ => ?_
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [pairMoment_boxLaw_translate hgb.1 b J Λ a h.1 h.2]
    exact pairMoment_boxLaw_le hgb hJ _ _ _
  · rw [pairMoment_boxLaw_of_notMem g b J (not_and_or.1 h)]
    exact pairMoment_freeState_nonneg hgb hJ _ _

/-- The free state is translation invariant: its two-point function is `G(y - x)`. -/
theorem pairMoment_freeState_eq (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x y : Site) :
    pairMoment (freeState g b J 0) x y = twoPoint (freeState g b J 0) (y - x) := by
  have h1 := pairMoment_translate_le hgb hJ x y (-x)
  have h2 := pairMoment_translate_le hgb hJ (x + -x) (y + -x) x
  rw [neg_add_cancel_right, neg_add_cancel_right] at h2
  have h3 := le_antisymm h1 h2
  rwa [add_neg_cancel, ← sub_eq_add_neg] at h3

/-- **The inequality (e.ferro.cut)** on `ℤ³`, in `[0,∞]`. -/
theorem twoPoint_le_cut (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {Λ : Finset Site} (h0 : 0 ∈ Λ) (y : Site) :
    ENNReal.ofReal (twoPoint (freeState g b J 0) y) ≤ ENNReal.ofReal (twoPoint (boxLaw g b J Λ 0) y) +
      ∑ u ∈ Λ, ENNReal.ofReal (twoPoint (boxLaw g b J Λ 0) u) *
        ∑' v : Site, open Classical in if v ∈ Λ then 0 else ENNReal.ofReal (J (u - v)) * ENNReal.ofReal (twoPoint (freeState g b J 0) (y - v)) := by
  classical
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_pairMoment hgb hJ 0 y)) ?_
  filter_upwards [eventually_ge_atTop Λ] with Λ' hΛ
  refine (ENNReal.ofReal_le_ofReal (pairMoment_boxLaw_le_cut hgb hJ hΛ h0 y)).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
  have hnn := pairMoment_boxLaw_nonneg hgb hJ
  have hJ0 {u v : Site} (hu : u ∈ Λ) (hv : v ∉ Λ) : 0 ≤ J (u - v) := hJ.2.1 _ (sub_ne_zero.2 fun h => hv (by rwa [← h]))
  have hterm : ∀ u ∈ Λ, ∀ v ∈ Λ', 0 ≤ if v ∈ Λ then 0 else pairMoment (boxLaw g b J Λ 0) 0 u * J (u - v) * pairMoment (boxLaw g b J Λ' 0) v y := fun u hu v _ => by
    split_ifs with hv
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (hnn _ _ _) (hJ0 hu hv)) (hnn _ _ _)
  rw [ENNReal.ofReal_sum_of_nonneg fun u hu => sum_nonneg (hterm u hu)]
  refine sum_le_sum fun u hu => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (hterm u hu), ← ENNReal.tsum_mul_left]
  refine (sum_le_sum fun v _ => ?_).trans (ENNReal.sum_le_tsum Λ')
  split_ifs with hv
  · simp
  · rw [ENNReal.ofReal_mul (mul_nonneg (hnn _ _ _) (hJ0 hu hv)), ENNReal.ofReal_mul (hnn _ _ _), mul_assoc]
    have h1 := pairMoment_boxLaw_le hgb hJ Λ' v y
    rw [pairMoment_freeState_eq hgb hJ] at h1
    gcongr
    exact le_rfl

end Phi44Eps.Proofs.Sources
