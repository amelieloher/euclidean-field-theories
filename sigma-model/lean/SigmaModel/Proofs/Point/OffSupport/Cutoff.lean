module

public import SigmaModel.Proofs.Point.Dissipation.WeightedHeat

/-! The shifted cutoff in the Hodge generator energy inequality, L7470–L7486. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.RangeOffSupport

open FormCalc Bg RangeDissipationTools

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- The generator energy with an arbitrary label cutoff is controlled by the IMS error.
This uses the localisation identity as in Dissipation/WeightedHeat.lean. -/
theorem generator_cutoff_bound (hn : 2 ≤ n) (β : ℝ) (c : ι → ι → ℝ)
    (g : ι → Amb n) (a : ℝ) (hc : ∀ x y, c x y = c y x)
    (w : ι → ℝ) :
    let μ := expLaw (fun u => pairPotential β c g u + a)
    ∀ (V h : FormSp ℂ μ 1),
      Spectrum.IsGenerator (hodgeGraph ℂ μ (fun _ => 1) 0) V h →
      -(⟪weightMap w V, weightMap w h⟫_ℂ).re ≤
        cutoffError β c (fun _ => 1) (fun l => w (l 0)) V := by
  intro μ V h hg
  obtain ⟨D, hD, hAdj⟩ := hg
  change GraphAdjoint (extGraph ℂ μ (fun _ => 1) 0) V D.fst ∧
    WithLp.toLp 2 (V, D.snd) ∈ extGraph ℂ μ (fun _ => 1) 1 at hD
  obtain ⟨f₁, f₂, T₁, T₂, _, _, hf₂, hT₂, he⟩ :=
    LocalisationPair.proof ℂ ι n 0 hn β c g (fun _ => a) ∅ hc
      contDiff_const (fun _ _ _ => rfl) (fun _ => 1) (fun _ => one_ne_zero)
      (fun l => w (l 0)) (fun σ l => by
        change w (l (σ 0)) = w (l 0)
        have hσ : (σ 0 : Fin 1) = 0 := Fin.eq_zero _
        rw [hσ])
      (by simp)
      V (weightMap w V) (weightMap (fun x => w x ^ 2) V) D.fst D.snd
      hD.1 hD.2 (weightMap_ae w V) (weightMap_ae (fun x => w x ^ 2) V)
  let Q := WithLp.toLp 2 (weightMap (fun x => w x ^ 2) V, WithLp.toLp 2 (f₂, T₂))
  have hQ : Q ∈ hodgeGraph ℂ μ (fun _ => 1) 0 := ⟨hf₂, hT₂⟩
  have hp := hAdj Q hQ
  change ⟪h, weightMap (fun x => w x ^ 2) V⟫_ℂ =
    ⟪D, WithLp.toLp 2 (f₂, T₂)⟫_ℂ at hp
  rw [WithLp.prod_inner_apply] at hp
  have hr := congrArg Complex.re hp
  change RCLike.re ⟪h, weightMap (fun x => w x ^ 2) V⟫_ℂ =
    RCLike.re ⟪D.fst, f₂⟫_ℂ + RCLike.re ⟪D.snd, T₂⟫_ℂ at hr
  rw [inner_re_symm h, weightMap_inner,
    inner_re_symm D.fst, inner_re_symm D.snd] at hr
  change -RCLike.re ⟪weightMap w V, weightMap w h⟫_ℂ ≤ _
  linarith only [hr, he, sq_nonneg ‖f₁‖, sq_nonneg ‖T₁‖]

/-- Removing the constant from a cutoff leaves the IMS error unchanged. -/
theorem cutoffError_sub_one (β : ℝ) (c : ι → ι → ℝ) (w : ι → ℝ)
    {μ : Measure (Config ι n)} (V : FormSp ℂ μ 1) :
    cutoffError β c (fun _ => 1) (fun l => w (l 0) - 1) V =
      cutoffError β c (fun _ => 1) (fun l => w (l 0)) V := by
  simp only [cutoffError, cutoffDiff, sub_sub_sub_cancel_right]

/-- The weight squared is bounded by twice the shifted weight squared plus twice
the unweighted energy. -/
theorem weightMap_sq_shift (w : ι → ℝ) {μ : Measure (Config ι n)}
    (V : FormSp ℂ μ 1) :
    ‖weightMap w V‖ ^ 2 ≤ 2 * (‖weightMap (fun x => w x - 1) V‖ ^ 2 + ‖V‖ ^ 2) := by
  have h := SitePairBounds.proof ℂ ι n 0 μ V V
  have hw := SitePairBounds.proof ℂ ι n 0 μ (weightMap w V) (weightMap w V)
  have hshift := SitePairBounds.proof ℂ ι n 0 μ
    (weightMap (fun x => w x - 1) V) (weightMap (fun x => w x - 1) V)
  rw [← hw.1, ← hshift.1, ← h.1, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  simp only [weightMap_siteEnergy]
  have hscalar : w x ^ 2 ≤ 2 * ((w x - 1) ^ 2 + 1) := by nlinarith [sq_nonneg (w x - 2)]
  have hp := mul_le_mul_of_nonneg_right hscalar (h.2.1 x).1
  linarith only [hp]

/-- The generator estimate for a shifted weight, with relative increments of the
original weight. -/
theorem shifted_generator_bound (hn : 2 ≤ n) (β k : ℝ) (hβ : 0 ≤ β)
    (c : ι → ι → ℝ) (g : ι → Amb n) (a : ℝ) (w : ι → ℝ)
    (hc : ∀ x y, c x y = c y x) (hc0 : ∀ x y, 0 ≤ c x y)
    (hrow : ∀ x, ∑ y, c x y ≤ 4)
    (hw : ∀ x y, c x y ≠ 0 → (w x - w y) ^ 2 ≤ k ^ 2 * w x ^ 2) :
    let μ := expLaw (fun u => pairPotential β c g u + a)
    ∀ (V h : FormSp ℂ μ 1),
      Spectrum.IsGenerator (hodgeGraph ℂ μ (fun _ => 1) 0) V h →
      -RCLike.re ⟪weightMap (fun x => w x - 1) V, weightMap (fun x => w x - 1) h⟫_ℂ ≤
        (8 * β * k ^ 2) / 2 * (‖weightMap (fun x => w x - 1) V‖ ^ 2 + ‖V‖ ^ 2) := by
  intro μ V h hg
  have hcut := generator_cutoff_bound hn β c g a hc (fun x => w x - 1) V h hg
  rw [cutoffError_sub_one] at hcut
  have hb := weighted_cutoffError β k hβ c w hc hc0 hrow hw V
  have hs := mul_le_mul_of_nonneg_left (weightMap_sq_shift w V)
    (show 0 ≤ 2 * β * k ^ 2 by positivity)
  change -Complex.re _ ≤ _
  exact hcut.trans (hb.trans (hs.trans_eq (by ring)))

end SigmaModel.RangeOffSupport
