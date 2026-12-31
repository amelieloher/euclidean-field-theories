module

public import SigmaModel.Proofs.Stiff.Inverse.MixedMoments
public import SigmaModel.Proofs.Stiff.Interpolation.Core

/-!
# ConditionalInverse: bounds on the source from the canonical regular remainder
P2:L2532–2536 and P2:L2574–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory ConditionalInterpolation
open scoped ENNReal NNReal

noncomputable section

/-- A continuous scalar with a uniform bound has that moment under a probability measure. -/
theorem bounded_real_moment {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {p : ℝ≥0} {f : Z → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ B := by
  have hm := hf.measurable.aestronglyMeasurable (μ := μ)
  have hn : ∀ᵐ z ∂μ, ‖f z‖ ≤ B := Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact hb z
  refine ⟨MemLp.of_bound hm B hn, ENNReal.toReal_le_of_le_ofReal hB ?_⟩
  have hh := eLpNorm_le_of_ae_bound (p := (p : ℝ≥0∞)) hm hn
  simpa only [measure_univ, ENNReal.one_rpow, mul_one, one_mul] using hh

variable {g : Grid} {d : ℕ}
  {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ} {V : Config g.Y (d+1)}

private theorem coarse_insert_smul (Y : g.Y) (v : Amb (d+1)) (s : ℝ) :
    ((Pi.single Y (s • v),0) : VariationDomain g d) = s • (Pi.single Y v,0) := by
  apply Prod.ext
  · funext X
    by_cases h : X = Y
    · subst X
      simp [Pi.smul_apply]
    · simp [Pi.smul_apply, Pi.single_eq_of_ne h]
  · simp

/-- Rescale the coarse slot of a fine–fine–coarse jet. -/
theorem threeJet_coarse_smul (z : EuclidCoords g.X d) (x y : g.X) (Y : g.Y)
    (u v : Amb d) (w : Amb (d+1)) (s : ℝ) :
    conditionalJet F V z ![Sum.inl y, Sum.inl x, Sum.inr Y] ![(v,0), (u,0), (0,s • w)] =
      s * conditionalJet F V z ![Sum.inl y, Sum.inl x, Sum.inr Y] ![(v,0), (u,0), (0,w)] := by
  let J := iteratedFDeriv ℝ 3 (fun p : VariationDomain g d =>
    normalizedExtension (fun V' => F V' p.2) p.1) ((fun Y => (V Y : Amb (d+1))), z)
  let a : VariationDomain g d := (0, fun c => if c.1 = y then v c.2 else 0)
  let b : VariationDomain g d := (0, fun c => if c.1 = x then u c.2 else 0)
  have he (t : Amb (d+1)) :
      conditionalJet F V z ![Sum.inl y, Sum.inl x, Sum.inr Y] ![(v,0), (u,0), (0,t)] =
        J (Fin.snoc ![a,b] (Pi.single Y t,0)) := by
    unfold conditionalJet
    change J _ = J _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [he, coarse_insert_smul]
  exact map_smul (J.toMultilinearMap.curryRight ![a,b]) s (Pi.single Y w,0)

private theorem unit_direction {n : ℕ} (w : Amb n) :
    ∃ u : Amb n, ‖u‖ ≤ 1 ∧ w = ‖w‖ • u := by
  obtain rfl | hw := eq_or_ne w 0
  · exact ⟨0, by simp, by simp⟩
  have hn := norm_ne_zero_iff.mpr hw
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, hn],
    by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

/-- Split the diameter of the three labels between the fine pair and the coarse source. -/
theorem mixed_diameter_factor {g : Grid} {r : ℝ} (hr : 0 ≤ r) (x y : g.X) (Y : g.Y) :
    Real.exp (-r * diameter (blockLabel g ∘ ![Sum.inl y, Sum.inl x, Sum.inr Y])) ≤
      Real.exp (-(r/2) * siteDist (g.index x) (g.index y)) *
        Real.exp (-(r/2) * siteDist (g.index x) Y) := by
  let I : Fin 3 → g.X ⊕ g.Y := ![Sum.inl y, Sum.inl x, Sum.inr Y]
  have hxy : siteDist (g.index x) (g.index y) ≤ diameter (blockLabel g ∘ I) :=
    ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I) 1 0
  have hxY : siteDist (g.index x) Y ≤ diameter (blockLabel g ∘ I) :=
    ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I) 1 2
  have hsum : (siteDist (g.index x) (g.index y) : ℝ) + siteDist (g.index x) Y ≤
      2 * (diameter (blockLabel g ∘ I) : ℝ) := by
    exact_mod_cast (show siteDist (g.index x) (g.index y) + siteDist (g.index x) Y ≤
      2 * diameter (blockLabel g ∘ I) by omega)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -r * (diameter (blockLabel g ∘ I) : ℝ) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hsum hr]

/-- The canonical source has a pointwise local derivative bound from the mixed three-jets. -/
theorem canonical_source_deriv_bound (D : ConditionalData g d)
    (w : g.Y → Amb (d+1)) {C a r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hra : r ≤ a/2)
    (hs : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z))
    (hjet : ∀ z x y Y (u v : Amb d) (w : Amb (d+1)), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |conditionalJet F V z ![Sum.inl y, Sum.inl x, Sum.inr Y] ![(v,0), (u,0), (0,w)]| ≤
        C * Real.exp (-a * diameter (blockLabel g ∘ ![Sum.inl y, Sum.inl x, Sum.inr Y])))
    (z : EuclidCoords g.X d) (x y : g.X) (i j : Fin d) :
    |Bg.coordDeriv (y,j) (fun z => euclidGrad (coarseVariation F V w) z (x,i)) z| ≤
      C * D.H r w x * Real.exp (-r * siteDist (g.index x) (g.index y)) := by
  rw [coarseVariation_gradient_deriv_sum w z x y i j hs]
  let u : Amb d := WithLp.toLp 2 (Pi.single i 1)
  let v : Amb d := WithLp.toLp 2 (Pi.single j 1)
  have hmono (n : ℕ) : Real.exp (-(a/2)*(n : ℝ)) ≤ Real.exp (-r*n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hra) (Nat.cast_nonneg n))
  have ha : 0 ≤ a := by linarith
  calc
    _ ≤ ∑ Y, |conditionalJet F V z ![Sum.inl y, Sum.inl x, Sum.inr Y]
              ![(v,0), (u,0), (0,w Y)]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Y, (C * Real.exp (-r * siteDist (g.index x) (g.index y))) *
              (Real.exp (-r * siteDist (g.index x) Y) * ‖w Y‖) := by
      apply Finset.sum_le_sum
      intro Y _
      obtain ⟨e, he, hwe⟩ := unit_direction (w Y)
      conv_lhs => rw [hwe, threeJet_coarse_smul, abs_mul, abs_of_nonneg (norm_nonneg _)]
      have hj := hjet z x y Y u v e (norm_direction i).le (norm_direction j).le he
      have hE := (mixed_diameter_factor ha x y Y).trans
        (mul_le_mul (hmono _) (hmono _) (Real.exp_nonneg _) (Real.exp_nonneg _))
      exact (mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left hE hC))
        (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [← Finset.mul_sum, ConditionalData.H]; ring

end

end SigmaModel.ConditionalInverse
