module

public import SigmaModel.Proofs.Stiff.ModifiedPairMoments.Endpoint
import SigmaModel.Proofs.Stiff.RegularSize.CoordinateMoments
import SigmaModel.Proofs.Compact.MinimumMatch.Prediction

/-! # Integration of the spatial jet envelopes for ModifiedPairMoments, P2:L2684–2693. -/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

namespace SigmaModel.ModifiedPairMoments

noncomputable section

variable {g : Grid} {d : ℕ}

local notation "P" => (PairLabel g d → ℝ)
local notation "Z" => EuclidCoords g.X d
local notation "A" => (PairLabel g d ⊕ EuclidCoord g.X d)

theorem change_nonneg (V V' : Config g.Y (d+1)) (Y : g.Y) : 0 ≤ changedDist V V' Y :=
  Real.iInf_nonneg fun _ => Nat.cast_nonneg _

theorem weight_ge_one (r : ℝ) (z : Z) (Y : g.Y) : 1 ≤ siteWeight r z Y :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem weight_anti {r s : ℝ} (hrs : r ≤ s) (z : Z) (Y : g.Y) :
    siteWeight s z Y ≤ siteWeight r z Y := by
  unfold siteWeight
  refine add_le_add_right (Finset.sum_le_sum fun x _ => ?_) 1
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by gcongr)) (sq_nonneg _)

/-- Every block sees a uniformly summable exponential weight on the fine sites. -/
theorem uniform_weight_mass {r : ℝ} (hr : 0 < r) (L : ℕ) :
    ∃ S : ℝ, 0 < S ∧ ∀ g : Grid, g.L = L → g.Legal → ∀ Y : g.Y,
      ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤ S := by
  obtain ⟨B, hB, hm⟩ := CompactMinimumComparison.graph_exp_mass hr
  refine ⟨((L+1 : ℕ) : ℝ)^2 * B, by positivity, fun g hg hl Y => ?_⟩
  have h := CompactMinimumComparison.block_sum_le g hl
    (fun W => Real.exp (-r * siteDist Y W)) (fun _ => Real.exp_nonneg _)
  rw [hg] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hm g.coarse Y) (sq_nonneg _))

/-- Second coordinate moments bound the moment of the entire weighted site sum. -/
theorem weight_moment {μ : Measure Z} [IsProbabilityMeasure μ] {p : ℝ≥0}
    (hp : 1 ≤ p) {r K S : ℝ}
    (hx : ∀ x, MemLp (fun z => euclidSite z x) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (2*p) (fun z => euclidSite z x) ≤ K)
    (hS : ∀ Y : g.Y, ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤ S)
    (Y : g.Y) :
    MemLp (fun z => siteWeight r z Y) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => siteWeight r z Y) ≤ 1 + K^2*S := by
  apply RegularSizeEstimate.siteWeight_moment hp μ _ (hS Y)
  intro x
  obtain ⟨hm, hb⟩ := hx x
  exact ⟨hm.norm, by
    change (eLpNorm (norm ∘ fun z => euclidSite z x) _ μ).toReal ≤ K
    rw [show (norm ∘ fun z : Z => euclidSite z x) = fun z => ‖euclidSite z x‖ from rfl,
      eLpNorm_norm _ hm.aestronglyMeasurable]
    exact hb⟩

private theorem mixed_continuous {F : P → Z → ℝ} {θ : P}
    (hF : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (θ,z))
    (J : List A) : Continuous (euclidMixed F J θ) := by
  have he : euclidMixed F J θ = fun z =>
      iteratedFDeriv ℝ J.length (Function.uncurry F) (θ,z)
        (fun i => EuclidRecursion.jetDirection (J.get i)) :=
    funext fun z => mixed_eq_iterated J (p := (θ,z)) ((hF z).of_le (by simp))
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro z
  have h := ((hF z).continuousAt_iteratedFDeriv (k := J.length) (by simp)).comp
    (continuous_const.prodMk continuous_id).continuousAt
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ
    (fun i : Fin J.length => EuclidRecursion.jetDirection (J.get i))).continuous.continuousAt.comp h

private theorem moment_of_bound {μ : Measure Z} {p : ℝ≥0} {r K H : ℝ} {Y : g.Y}
    {f : Z → ℝ} (hf : StronglyMeasurable f) (hK : 0 ≤ K)
    (hW : MemLp (fun z => siteWeight r z Y) (p : ℝ≥0∞) μ)
    (hL : euclidLp μ p (fun z => siteWeight r z Y) ≤ H)
    (h : ∀ z, |f z| ≤ K * siteWeight r z Y) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ K * H := by
  let w := fun z : Z => K * siteWeight r z Y
  have hw : MemLp w (p : ℝ≥0∞) μ := hW.const_smul K
  have hc (z : Z) : ‖f z‖ ≤ w z := by simpa [Real.norm_eq_abs, w] using h z
  refine ⟨hw.mono' hf.aestronglyMeasurable (ae_of_all _ hc), ?_⟩
  have hn := ENNReal.toReal_mono hw.eLpNorm_ne_top
    (eLpNorm_mono_real (p := (p : ℝ≥0∞)) hf.aestronglyMeasurable hc)
  exact hn.trans ((GaussianFreeEnergy.euclidLp_const_mul' p K _).trans_le
    (by rw [abs_of_nonneg hK]; exact mul_le_mul_of_nonneg_left hL hK))

/-- An integrable spatial envelope gives the two clauses of PairJetBounds. -/
theorem pair_bounds_of_weight {V₀ V₁ : Config g.Y (d+1)} {F : P → Z → ℝ} {t : ℝ}
    {μ : Measure Z} {p : ℝ≥0} {X Y H r : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hF : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (pairPoint g d t,z))
    (hW : ∀ U : g.Y, MemLp (fun z => siteWeight r z U) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => siteWeight r z U) ≤ H)
    (hsize : ∀ (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)),
      1 ≤ J.length+C.length → J.length+C.length ≤ 8 →
      let ls := J.map Prod.fst ++ C.map (fun c => g.index c.1)
      ∀ Y₁ ∈ ls, ∀ Y₂ ∈ ls, ∀ z,
        |euclidJet F (J.map some) C (pairPoint g d t) z| ≤
          (X * Real.exp (-r * siteDist Y₁ Y₂)) * siteWeight r z Y₁)
    (hdiff : ∀ (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)),
      1 ≤ J.length+C.length → J.length+C.length ≤ 7 →
      let ls := J.map Prod.fst ++ C.map (fun c => g.index c.1)
      ∀ Y₁ ∈ ls, ∀ Y₂ ∈ ls, ∀ Y₃ ∈ ls, ∀ z,
        |euclidJet F (none :: J.map some) C (pairPoint g d t) z| ≤
          (Y * Real.exp (-r * (siteDist Y₁ Y₂ + changedDist V₀ V₁ Y₃))) * siteWeight r z Y₃) :
    PairJetBounds V₀ V₁ F t μ p (X*H) (Y*H) r := by
  intro J C h1 ls
  have hn : ls ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [ls, List.length_append, List.length_map, List.length_nil] at hlen
    omega
  let u := ls.head hn
  have hu : u ∈ ls := List.head_mem hn
  constructor
  · intro h8
    have hm := (mixed_continuous hF ((J.map some).map Sum.inl ++ C.map Sum.inr)).stronglyMeasurable
    have hB (Y₁ : g.Y) (h₁ : Y₁ ∈ ls) (Y₂ : g.Y) (h₂ : Y₂ ∈ ls) :=
      moment_of_bound hm (mul_nonneg hX (Real.exp_nonneg _)) (hW Y₁).1 (hW Y₁).2
        (hsize J C h1 h8 Y₁ h₁ Y₂ h₂)
    exact ⟨(hB u hu u hu).1, fun Y₁ h₁ Y₂ h₂ => (hB Y₁ h₁ Y₂ h₂).2.trans_eq (by ring)⟩
  · intro h7
    have hm := (mixed_continuous hF
      (((none :: J.map some).map Sum.inl) ++ C.map Sum.inr)).stronglyMeasurable
    have hB (Y₁ : g.Y) (h₁ : Y₁ ∈ ls) (Y₂ : g.Y) (h₂ : Y₂ ∈ ls)
        (Y₃ : g.Y) (h₃ : Y₃ ∈ ls) :=
      moment_of_bound hm (mul_nonneg hY (Real.exp_nonneg _)) (hW Y₃).1 (hW Y₃).2
        (hdiff J C h1 h7 Y₁ h₁ Y₂ h₂ Y₃ h₃)
    exact ⟨(hB u hu u hu u hu).1, fun Y₁ h₁ Y₂ h₂ Y₃ h₃ =>
      (hB Y₁ h₁ Y₂ h₂ Y₃ h₃).2.trans_eq (by ring)⟩

/-- Combining two sets of moment estimates whose jets add. -/
theorem pair_bounds_add {V₀ V₁ : Config g.Y (d+1)} {F G T : P → Z → ℝ} {t r : ℝ}
    {μ : Measure Z} {p : ℝ≥0} {X₁ X₂ Y₁ Y₂ : ℝ} (hp : 1 ≤ p)
    (hF : PairJetBounds V₀ V₁ F t μ p X₁ Y₁ r)
    (hG : PairJetBounds V₀ V₁ G t μ p X₂ Y₂ r)
    (he : ∀ l : List A, euclidMixed T l (pairPoint g d t) =
      fun z => euclidMixed F l (pairPoint g d t) z + euclidMixed G l (pairPoint g d t) z) :
    PairJetBounds V₀ V₁ T t μ p (X₁+X₂) (Y₁+Y₂) r := by
  intro J C h ls
  constructor
  · intro h8
    obtain ⟨hf, hfB⟩ := (hF J C h).1 h8
    obtain ⟨hg, hgB⟩ := (hG J C h).1 h8
    dsimp only
    rw [euclidJet, he]
    refine ⟨hf.add hg, fun U hU V hV => ?_⟩
    exact (GaussianFreeEnergy.euclidLp_add_le' hp hf hg).trans
      ((add_le_add (hfB U hU V hV) (hgB U hU V hV)).trans_eq (by ring))
  · intro h7
    obtain ⟨hf, hfB⟩ := (hF J C h).2 h7
    obtain ⟨hg, hgB⟩ := (hG J C h).2 h7
    dsimp only
    rw [euclidJet, he]
    refine ⟨hf.add hg, fun U hU V hV W hW => ?_⟩
    exact (GaussianFreeEnergy.euclidLp_add_le' hp hf hg).trans
      ((add_le_add (hfB U hU V hV W hW) (hgB U hU V hV W hW)).trans_eq (by ring))

end
end SigmaModel.ModifiedPairMoments
