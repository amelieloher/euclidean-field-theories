module

public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Proofs.Mass.MeanChord.Geometry
public import SigmaModel.Proofs.Tools.History.Norms

/-! Normalization and change of origin for the microscopic means, L5273 and L5282. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobMeanProof

theorem measurable_mobMean {ι : Type*} {n : ℕ} (Z : ℝ) (Q : Finset ι) :
    Measurable (fun q : Config ι n => mobMean Z Q q) := by
  have hm : Measurable (fun q : Config ι n => ∑ x ∈ Q, (q x : Amb n)) := by
    exact Finset.measurable_sum _ fun x _ => continuous_subtype_val.measurable.comp
      (measurable_pi_apply x)
  exact (measurable_const (a := ((Z * Q.card)⁻¹ : ℝ))).smul hm

/-- The direction agrees with the radial normalization of any positively scaled mean. -/
theorem dir_eq_normalized_mean {ι : Type*} {n : ℕ} {Z : ℝ} (hZ : 0 < Z)
    (Q : Finset ι) (q : Config ι n) :
    meanDir q Q = ‖mobMean Z Q q‖⁻¹ • mobMean Z Q q := by
  by_cases hQ : Q.card = 0
  · simp [Finset.card_eq_zero.mp hQ, meanDir, mobMean]
  unfold meanDir mobMean
  symm
  apply normalized_pos_smul
  exact inv_pos.mpr (mul_pos hZ (by exact_mod_cast Nat.pos_of_ne_zero hQ))

/-- Normalization changes a vector by at most its length defect, including at zero. -/
theorem norm_sub_normalized_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖v - ‖v‖⁻¹ • v‖ ≤ |‖v‖ - 1| := by
  by_cases hv : v = 0
  · simp [hv]
  rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by simp [sub_smul],
    norm_smul, Real.norm_eq_abs]
  have h : 0 < ‖v‖ := norm_pos_iff.mpr hv
  calc
    _ = |(1 - ‖v‖⁻¹) * ‖v‖| := by rw [abs_mul, abs_of_nonneg h.le]
    _ ≤ _ := by rw [sub_mul, one_mul, inv_mul_cancel₀ h.ne']

/-- Translating a square commutes with reading its sum of spins. -/
theorem square_sum_translate {t w n d : ℕ} (a z : Site t w) (q : Config (Site t w) n) :
    ∑ x ∈ square z d, (q (x + a) : Amb n) =
      ∑ x ∈ square (z + a) d, (q x : Amb n) := by
  classical
  let e := (Equiv.addRight a).toEmbedding
  have h : (square z d).map e = square (z + a) d := by
    rw [Finset.map_eq_image]
    simp only [square, Finset.image_image]
    congr 1
    funext k
    simp [e, add_right_comm]
  rw [← h, Finset.sum_map]
  rfl

/-- Both microscopic estimates are invariant under translating the origin. -/
theorem translate_bounds {t w n d : ℕ} [NeZero t] [NeZero w] (hn : 3 ≤ n)
    (β Z : ℝ) (p : ℝ≥0∞) (a : Site t w) (C₁ C₂ : ℝ≥0∞)
    (h : eLpNorm (fun q => mobMean Z (square (0 : Site t w) d) q -
      meanDir q (square 0 d)) p (torusLaw β t w n) ≤ C₁ ∧
      eLpNorm (fun q => meanDir q (square (0 : Site t w) d) -
        mobRightDir 0 d q) p (torusLaw β t w n) ≤ C₂) :
    eLpNorm (fun q => mobMean Z (square a d) q - meanDir q (square a d))
      p (torusLaw β t w n) ≤ C₁ ∧
    eLpNorm (fun q => meanDir q (square a d) - mobRightDir a d q)
      p (torusLaw β t w n) ≤ C₂ := by
  let T (q : Config (Site t w) n) x := q (x + a)
  have ht : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have hm := LocMicroscopicTranslation.proof n hn (Periods.square t w) β a
  change (periodLaw (Bg.reduceSite t w) n β).map T =
    periodLaw (Bg.reduceSite t w) n β at hm
  rw [periodLaw_reduceSite] at hm
  have hcard (z : Site t w) : (square z d).card = (square (z + a) d).card := by
    classical
    have hmap : (square z d).map (Equiv.addRight a).toEmbedding = square (z + a) d := by
      rw [Finset.map_eq_image]
      simp only [square, Finset.image_image]
      congr 1
      funext k
      simp [add_right_comm]
    rw [← hmap, Finset.card_map]
  have hdir (z : Site t w) (q : Config (Site t w) n) :
      meanDir (T q) (square z d) = meanDir q (square (z + a) d) := by
    unfold meanDir T
    rw [square_sum_translate]
  have hmean (q : Config (Site t w) n) :
      mobMean Z (square (0 : Site t w) d) (T q) = mobMean Z (square a d) q := by
    unfold mobMean T
    rw [square_sum_translate, hcard, zero_add]
  let f (q : Config (Site t w) n) :=
    mobMean Z (square (0 : Site t w) d) q - meanDir q (square 0 d)
  let g (q : Config (Site t w) n) :=
    meanDir q (square (0 : Site t w) d) - mobRightDir 0 d q
  have hf : Measurable f := (measurable_mobMean _ _).sub (measurable_meanDir _)
  have hg : Measurable g := (measurable_meanDir _).sub (measurable_meanDir _)
  have hf' : (fun q => mobMean Z (square a d) q - meanDir q (square a d)) = f ∘ T := by
    funext q
    simp only [f, Function.comp_apply, hmean, hdir, zero_add]
  have hg' : (fun q => meanDir q (square a d) - mobRightDir a d q) = g ∘ T := by
    funext q
    simp only [g, Function.comp_apply, mobRightDir, hdir, zero_add, add_comm, add_zero]
  rw [hf', hg', ← eLpNorm_map_measure hf.aestronglyMeasurable ht.aemeasurable,
    ← eLpNorm_map_measure hg.aestronglyMeasurable ht.aemeasurable, hm]
  exact h

/-- The microscopic history marginal is the Gibbs law on its rectangular side. -/
theorem locMarginal_zero_rect {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    {n : ℕ} (hn : 0 < n) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) :
    (rectChain t w).locMarginal (n := n) g b β 0 = torusLaw β (t 0) (w 0) n := by
  let X := rectChain t w
  let μ := productUnif (X.Grp 0) n
  let F := X.gibbs (n := n) β
  let Z := periodPartition (X.per 0).proj n β
  have hpos := (LocHistoryProof.density_zero (n := n) X g b β hn).2.1
    (fun _ => Classical.choice (show Nonempty (Sph n) from
      ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩))
  change 0 < F _ / Z at hpos
  have hZ : 0 < Z := by
    by_contra! hz
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hz)) hpos
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hF : Continuous F := by unfold F TorusChain.gibbs periodEnergy; fun_prop
  have hFi : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : (μ.withDensity fun q => ENNReal.ofReal (F q)) Set.univ =
      ENNReal.ofReal Z := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hFi (.of_forall fun q => (Real.exp_pos _).le)]
    rfl
  rw [← periodLaw_reduceSite]
  change μ.withDensity (fun q => ENNReal.ofReal (F q / Z)) =
    normalize (μ.withDensity fun q => ENNReal.ofReal (F q))
  unfold normalize
  rw [hmass]
  simp_rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul]
  exact withDensity_smul _ hF.measurable.ennreal_ofReal

end SigmaModel.MobMeanProof
