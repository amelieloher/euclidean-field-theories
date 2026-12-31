module

public import SigmaModel.Defs.Stiff.Locality
public import SigmaModel.Proofs.Stiff.RegularPairMoments.Mixing
public import SigmaModel.Proofs.Stiff.RegularPairMoments.Moments
public import SigmaModel.Proofs.Stiff.RegularSize.CutoffMoments
public import SigmaModel.Proofs.Stiff.RegularSize.MixedEnvelope
public import SigmaModel.Proofs.Stiff.Interpolation.Core

/-!
# RegularPairMoments: from pointwise bounds to the moments of the pair family
P2:L2643–2646, L2690–2691. The pair family is the affine interpolation of the two potential
families. Pointwise bounds with the cutoff loss and the site weight at the two ends, and for
their difference, give `PairJetBounds` under any probability law with uniform moments of the
loss and of the weights.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.RegularPairMoments

open SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

theorem siteWeight_nonneg (r : ℝ) (z : EuclidCoords g.X d) (Y : g.Y) :
    0 ≤ siteWeight r z Y :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))

theorem siteWeight_antitone {r r' : ℝ} (h : r ≤ r') (z : EuclidCoords g.X d) (Y : g.Y) :
    siteWeight r' z Y ≤ siteWeight r z Y := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)

theorem cutLoss_nonneg {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (z : EuclidCoords g.X d)
    (I : Fin m → g.X ⊕ g.Y) : 0 ≤ cutLoss τ z I := by
  classical
  unfold cutLoss
  split <;> positivity

/-- The pair family without the wall is the interpolation of the two potential families. -/
theorem pair_interpolated (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) {U₀ U₁ : Set (g.Y × Fin (d+1) → ℝ)}
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hs₀ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (D.ambientFamily V₀ E₀ none)) (U₀ ×ˢ univ))
    (hs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (D.ambientFamily V₁ E₁ none)) (U₁ ×ˢ univ))
    (h₀ : fieldCoord V₀ ∈ U₀) (h₁ : fieldCoord V₁ ∈ U₁) :
    ∃ O : Set (PairLabel g d → ℝ), (∀ t, pairPoint g d t ∈ O) ∧
      Interpolated (D.pairFamily V₀ V₁ E₀ E₁ none) (D.ambientFamily V₀ E₀ none)
        (D.ambientFamily V₁ E₁ none) (fieldCoord V₀) (fieldCoord V₁) U₀ U₁ O := by
  let O : Set (PairLabel g d → ℝ) :=
    {θ | (fieldCoord V₀ + fun k => θ (some k)) ∈ U₀ ∧
      (fieldCoord V₁ + fun k => θ (some k)) ∈ U₁ ∧
      (∀ Y, shiftedField V₀ θ Y ≠ 0) ∧ ∀ Y, shiftedField V₁ θ Y ≠ 0}
  have hcont (V : Config g.Y (d+1)) (Y : g.Y) :
      Continuous fun θ : PairLabel g d → ℝ => shiftedField V θ Y :=
    continuous_const.add ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => continuous_apply (some (Y, k))))
  have hne (V : Config g.Y (d+1)) :
      IsOpen {θ : PairLabel g d → ℝ | ∀ Y, shiftedField V θ Y ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun Y => isOpen_ne_fun (hcont V Y) continuous_const
  have hparam (v : g.Y × Fin (d+1) → ℝ) :
      Continuous fun θ : PairLabel g d → ℝ => v + fun k => θ (some k) :=
    continuous_const.add (continuous_pi fun k => continuous_apply (some k))
  have hO : IsOpen O := (hU₀.preimage (hparam _)).inter
    ((hU₁.preimage (hparam _)).inter ((hne V₀).inter (hne V₁)))
  refine ⟨O, fun t => ?_, ⟨hU₀, hU₁, hs₀, hs₁, hO, fun θ h => h.1, fun θ h => h.2.1, ?_⟩⟩
  · have hz (v : g.Y × Fin (d+1) → ℝ) : (v + fun k => pairPoint g d t (some k)) = v := by
      funext k
      simp [pairPoint]
    have hf (V : Config g.Y (d+1)) (Y : g.Y) : shiftedField V (pairPoint g d t) Y ≠ 0 := by
      have he : shiftedField V (pairPoint g d t) Y = (V Y : Amb (d+1)) := by
        ext k
        simp [shiftedField, coordField, pairPoint]
      rw [he, ← norm_ne_zero_iff, show ‖(V Y : Amb (d+1))‖ = 1 by simp]
      exact one_ne_zero
    exact ⟨(hz _).symm ▸ h₀, (hz _).symm ▸ h₁, hf V₀, hf V₁⟩
  · intro θ h z
    have hc (V : Config g.Y (d+1)) :
        coordField (fieldCoord V + fun k => θ (some k)) = shiftedField V θ := rfl
    unfold ConditionalData.ambientFamily ConditionalData.pairFamily
    rw [hc, hc, ConditionalInterpolation.nExt_of_ne _ h.2.2.1,
      ConditionalInterpolation.nExt_of_ne _ h.2.2.2,
      ConditionalInterpolation.nExt_of_ne _ h.2.2.1,
      ConditionalInterpolation.nExt_of_ne _ h.2.2.2]
    rfl

/-- Every block of the list of a mixed derivative is the block of one of its labels. -/
theorem label_of_mem (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) {Y : g.Y}
    (hY : Y ∈ J.map Prod.fst ++ C.map fun c => g.index c.1) :
    ∃ i : Fin (mixedLabels J C).length, blockLabel g ((mixedLabels J C).get i).1 = Y := by
  have h : ((mixedLabels J C).map fun z => blockLabel g z.1) =
      J.map Prod.fst ++ C.map fun c => g.index c.1 := by
    simp [mixedLabels, List.map_map, Function.comp_def, blockLabel]
  rw [← h] at hY
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hY
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  exact ⟨i, rfl⟩

/-- The moments of the pair family, from pointwise bounds at the two ends and for their
difference. -/
theorem pairJetBounds_of_pointwise {V₀ V₁ : Config g.Y (d+1)}
    {P : (PairLabel g d → ℝ) → EuclidCoords g.X d → ℝ}
    {A₀ A₁ : (g.Y × Fin (d+1) → ℝ) → EuclidCoords g.X d → ℝ}
    {v₀ v₁ : g.Y × Fin (d+1) → ℝ} {U₀ U₁ : Set (g.Y × Fin (d+1) → ℝ)}
    {O : Set (PairLabel g d → ℝ)} (h : Interpolated P A₀ A₁ v₀ v₁ U₀ U₁ O)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hθ : pairPoint g d t ∈ O)
    (μ : Measure (EuclidCoords g.X d)) {p : ℝ≥0} {τ rate A A' B X Y : ℝ}
    (hrate : 0 ≤ rate) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hcut : ∀ m ≤ 8, ∀ I : Fin m → g.X ⊕ g.Y,
      MemLp (fun z => cutLoss τ z I) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
        euclidLp μ (2*p) (fun z => cutLoss τ z I) ≤ 2)
    (hweight : ∀ Y : g.Y, MemLp (fun z => siteWeight rate z Y) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (2*p) (fun z => siteWeight rate z Y) ≤ B)
    (hjet : ∀ (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)),
      1 ≤ (mixedLabels J C).length → (mixedLabels J C).length ≤ 8 → ∀ z i,
      let I := fun k : Fin (mixedLabels J C).length => ((mixedLabels J C).get k).1
      let E := A * cutLoss τ z I * siteWeight rate z (blockLabel g (I i)) *
        Real.exp (-rate * diameter (blockLabel g ∘ I))
      |euclidJet A₀ J C v₀ z| ≤ E ∧ |euclidJet A₁ J C v₁ z| ≤ E)
    (hdiff : ∀ (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)),
      1 ≤ (mixedLabels J C).length → (mixedLabels J C).length ≤ 7 → ∀ z i,
      let I := fun k : Fin (mixedLabels J C).length => ((mixedLabels J C).get k).1
      |euclidJet A₁ J C v₁ z - euclidJet A₀ J C v₀ z| ≤
        A' * cutLoss τ z I * siteWeight rate z (blockLabel g (I i)) *
          Real.exp (-rate *
            (diameter (blockLabel g ∘ I) + changedDist V₀ V₁ (blockLabel g (I i)))))
    (hτ : 0 ≤ τ) (hX : 2*A*B ≤ X) (hY : 2*A'*B ≤ Y) :
    PairJetBounds V₀ V₁ P t μ p X Y rate := by
  intro J C h1 ls
  have hlen : (mixedLabels J C).length = J.length + C.length := by simp [mixedLabels]
  have h1' : 1 ≤ (mixedLabels J C).length := hlen ▸ h1
  set I := fun k : Fin (mixedLabels J C).length => ((mixedLabels J C).get k).1 with hI
  let L : List ((g.Y × Fin (d+1)) ⊕ EuclidCoord g.X d) := J.map Sum.inl ++ C.map Sum.inr
  have hL : (J.map some).map Sum.inl ++ C.map Sum.inr = L.map (Sum.map some id) := by
    simp [L, Function.comp_def]
  have hz (v : g.Y × Fin (d+1) → ℝ) : (v + fun k => pairPoint g d t (some k)) = v := by
    funext k
    simp [pairPoint]
  have hv₀ : v₀ ∈ U₀ := hz v₀ ▸ h.mem₀ _ hθ
  have hv₁ : v₁ ∈ U₁ := hz v₁ ▸ h.mem₁ _ hθ
  have hc₀ : Continuous (euclidJet A₀ J C v₀) := continuous_mixed h.open₀ h.smooth₀ L hv₀
  have hc₁ : Continuous (euclidJet A₁ J C v₁) := continuous_mixed h.open₁ h.smooth₁ L hv₁
  have hB : 0 ≤ B := ENNReal.toReal_nonneg.trans (hweight 0).2
  have hD (i j : Fin (mixedLabels J C).length) :
      (siteDist (blockLabel g (I i)) (blockLabel g (I j)) : ℝ) ≤
        diameter (blockLabel g ∘ I) := by
    exact_mod_cast RegularJetEstimate.siteDist_le_diameter' (blockLabel g ∘ I) i j
  have henv (h8 : (mixedLabels J C).length ≤ 8) (Z : g.Y) (f : EuclidCoords g.X d → ℝ)
      (hf : Continuous f) (A E : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E)
      (hb : ∀ z, |f z| ≤ A * cutLoss τ z I * siteWeight rate z Z * E) :
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ 2 * A * B * E :=
    RegularSizeEstimate.moment_of_cutoff_envelope I Z hf.aestronglyMeasurable hA hE
      (hcut _ h8 I) (hweight Z) hb
  have i₀ : Fin (mixedLabels J C).length := ⟨0, h1'⟩
  constructor
  · intro h8 f
    have h8' : (mixedLabels J C).length ≤ 8 := hlen ▸ h8
    have hf : f = fun z => (1-t) * euclidJet A₀ J C v₀ z + t * euclidJet A₁ J C v₁ z := by
      funext z
      change euclidMixed P ((J.map some).map Sum.inl ++ C.map Sum.inr) (pairPoint g d t) z = _
      rw [hL, mixed_interpolated h L _ hθ z, hz, hz]
      rfl
    have hfc : Continuous f := by
      rw [hf]
      exact (continuous_const.mul hc₀).add (continuous_const.mul hc₁)
    have hbound (i : Fin (mixedLabels J C).length) (z : EuclidCoords g.X d) :
        |f z| ≤ A * cutLoss τ z I * siteWeight rate z (blockLabel g (I i)) *
          Real.exp (-rate * diameter (blockLabel g ∘ I)) := by
      obtain ⟨h0, h1⟩ := hjet J C h1' h8' z i
      rw [congrFun hf z]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      exact (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left h1 ht0)).trans_eq (by ring)
    refine ⟨(henv h8' _ f hfc A _ hA (Real.exp_nonneg _) (hbound i₀)).1, fun Y₁ h₁ Y₂ h₂ => ?_⟩
    obtain ⟨i, hi⟩ := label_of_mem J C h₁
    obtain ⟨j, hj⟩ := label_of_mem J C h₂
    have hE : Real.exp (-rate * diameter (blockLabel g ∘ I)) ≤
        Real.exp (-rate * siteDist Y₁ Y₂) := by
      rw [← hi, ← hj, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left (hD i j) (neg_nonpos.mpr hrate)
    have hb (z : EuclidCoords g.X d) : |f z| ≤ A * cutLoss τ z I * siteWeight rate z
        (blockLabel g (I i)) * Real.exp (-rate * siteDist Y₁ Y₂) :=
      (hbound i z).trans (mul_le_mul_of_nonneg_left hE
        (mul_nonneg (mul_nonneg hA (cutLoss_nonneg hτ z I)) (siteWeight_nonneg _ _ _)))
    exact (henv h8' _ f hfc A _ hA (Real.exp_nonneg _) hb).2.trans
      (mul_le_mul_of_nonneg_right hX (Real.exp_nonneg _))
  · intro h7 f
    have h7' : (mixedLabels J C).length ≤ 7 := hlen ▸ h7
    have h8' : (mixedLabels J C).length ≤ 8 := h7'.trans (by norm_num)
    have hf : f = fun z => euclidJet A₁ J C v₁ z - euclidJet A₀ J C v₀ z := by
      funext z
      change euclidMixed P (Sum.inl none :: ((J.map some).map Sum.inl ++ C.map Sum.inr))
        (pairPoint g d t) z = _
      rw [hL, mixed_interpolated_none h L hθ z, hz, hz]
      rfl
    have hfc : Continuous f := by
      rw [hf]
      exact hc₁.sub hc₀
    have hbound (i : Fin (mixedLabels J C).length) (z : EuclidCoords g.X d) :
        |f z| ≤ A' * cutLoss τ z I * siteWeight rate z (blockLabel g (I i)) *
          Real.exp (-rate *
            (diameter (blockLabel g ∘ I) + changedDist V₀ V₁ (blockLabel g (I i)))) := by
      rw [congrFun hf z]
      exact hdiff J C h1' h7' z i
    refine ⟨(henv h8' _ f hfc A' _ hA' (Real.exp_nonneg _) (hbound i₀)).1,
      fun Y₁ h₁ Y₂ h₂ Y₃ h₃ => ?_⟩
    obtain ⟨i, hi⟩ := label_of_mem J C h₁
    obtain ⟨j, hj⟩ := label_of_mem J C h₂
    obtain ⟨k, hk⟩ := label_of_mem J C h₃
    have hE : Real.exp (-rate *
          (diameter (blockLabel g ∘ I) + changedDist V₀ V₁ (blockLabel g (I k)))) ≤
        Real.exp (-rate * (siteDist Y₁ Y₂ + changedDist V₀ V₁ Y₃)) := by
      rw [← hi, ← hj, ← hk, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left (add_le_add (hD i j) le_rfl) (neg_nonpos.mpr hrate)
    have hb (z : EuclidCoords g.X d) : |f z| ≤ A' * cutLoss τ z I * siteWeight rate z
        (blockLabel g (I k)) *
          Real.exp (-rate * (siteDist Y₁ Y₂ + changedDist V₀ V₁ Y₃)) :=
      (hbound k z).trans (mul_le_mul_of_nonneg_left hE
        (mul_nonneg (mul_nonneg hA' (cutLoss_nonneg hτ z I)) (siteWeight_nonneg _ _ _)))
    exact (henv h8' _ f hfc A' _ hA' (Real.exp_nonneg _) hb).2.trans
      (mul_le_mul_of_nonneg_right hY (Real.exp_nonneg _))

end SigmaModel.RegularPairMoments
