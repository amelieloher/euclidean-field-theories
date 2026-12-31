module

public import SigmaModel.Proofs.Mob.TrialValue.PositiveMoments
public import SigmaModel.Proofs.Mob.TrialValue.MomentTools
public import SigmaModel.Proofs.Mob.Nested.Mean

/-! Full Gibbs law estimates for the intermediate cell in MobTrialValue, L5521–L5531. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTrialValueTools

/-- The oscillatory microscopic part of one intermediate square, L5529. -/
theorem spin_oscillation_bound {R n s m : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (hβ : 0 ≤ β) (a : Site R R) (hm : 0 < m) (he : Even m)
    (c : Site R R → ℂ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ x ∈ square a s, ‖c x - c a‖ ≤ δ)
    (hmean : eLpNorm (fun q : Config (Site R R) n => ∑ x : MobOffset s,
      firstCoord (q (mobSite a x) : Amb n)) (m : ℝ≥0∞) (torusLaw β R R n) ≤
        ENNReal.ofReal M) :
    eLpNorm (fun q : Config (Site R R) n => ∑ x : MobOffset s,
      (c (mobSite a x) - c a) * (firstCoord (q (mobSite a x) : Amb n) : ℂ))
      (m : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (2*δ*M) := by
  let := isProbabilityMeasure_torusLaw hn β R R
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h := complex_even_moment_le (torusLaw β R R n)
    (fun (x : MobOffset s) q => firstCoord (q (mobSite a x) : Amb n))
    (fun x => continuous_firstCoord.comp (continuous_subtype_val.comp (continuous_apply _)))
    m hm he (fun f => torus_firstCoord_product_nonneg hn hβ (mobSite a ∘ f))
    (fun x => c (mobSite a x) - c a) δ hδ
    (fun x => hc _ (by
      rw [MobNested.square_image]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  exact h.trans (by
    rw [ENNReal.ofReal_mul (p := 2 * δ) (by positivity)]
    exact mul_le_mul_right hmean _)

/-- Average of the smooth fine directions compared to the radially normalized spin mean. -/
theorem radial_average_bound {R n s d : ℕ} [NeZero R] (β : ℝ)
    (a : Site R R) (hs : 0 < s) (hd : 0 < d) (hR : s*d ≤ R)
    {Z α : ℝ} (hZ : 0 < Z) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (Y : Site R R → Config (Site R R) n → Amb n) (C₁ C₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrad : eLpNorm (fun q => mobAverage a s d (fun a' =>
      meanDir q (square a' s) - α • mobMean Z (square a' s) q)) p
      (torusLaw β R R n) ≤ ENNReal.ofReal C₁)
    (hy : ∀ a', eLpNorm (fun q => Y a' q - meanDir q (square a' s)) p
        (torusLaw β R R n) ≤ ENNReal.ofReal C₂) :
    eLpNorm (fun q => α • mobMean Z (square a (s*d)) q -
      mobAverage a s d (fun a' => Y a' q)) p (torusLaw β R R n) ≤
      ENNReal.ofReal (C₁+C₂) := by
  let μ := torusLaw β R R n
  let f (q : Config (Site R R) n) := mobAverage a s d (fun a' =>
    meanDir q (square a' s) - α • mobMean Z (square a' s) q)
  let g (q : Config (Site R R) n) := mobAverage a s d (fun a' =>
    Y a' q - meanDir q (square a' s))
  have hg := average_Lp_bound (s := s) (d := d) μ hp a hd
    (fun a' q => Y a' q - meanDir q (square a' s)) C₂ hC₂ hy
  have hnested (q : Config (Site R R) n) :
      α • mobMean Z (square a (s*d)) q =
        mobAverage a s d (fun a' => α • mobMean Z (square a' s) q) := by
    have h := MobMeanNested.proof n R R s d hs hd (Or.inr hR) (Or.inr hR) a Z Z hZ hZ q
    rw [div_self hZ.ne', one_smul] at h
    rw [← h]
    simp [mobAverage, Finset.smul_sum, smul_comm α ((d : ℝ)^2)⁻¹]
  have heq : (fun q => α • mobMean Z (square a (s*d)) q -
      mobAverage a s d (fun a' => Y a' q)) = -f - g := by
    funext q
    rw [hnested]
    simp [f, g, mobAverage, Finset.sum_sub_distrib, smul_sub]
  rw [heq]
  refine (eLpNorm_sub_le hp).trans ?_
  rw [eLpNorm_neg, ENNReal.ofReal_add hC₁ hC₂]
  exact add_le_add hrad hg

/-- The weighted fine-cell contribution written as a sum over site offsets. -/
@[expose] def fineValue {R n s d : ℕ} (a : Site R R)
    (c : Site R R → ℂ) (Y : Site R R → Config (Site R R) n → Amb n)
    (q : Config (Site R R) n) : ℂ :=
  ∑ x : MobOffset d, ∑ z : MobOffset s,
    c (mobSite (corner a s x) z) * (firstCoord (Y (corner a s x) q) : ℂ)

private theorem radial_scalar_identity {R n s d : ℕ} [NeZero R]
    (a : Site R R) (hs : 0 < s) (hd : 0 < d) (hR : s*d ≤ R)
    {Z α : ℝ} (hZ : 0 < Z) (hα : 0 < α)
    (Y : Site R R → Config (Site R R) n → Amb n) (q : Config (Site R R) n) :
    (∑ x : MobOffset (s*d), (firstCoord (q (mobSite a x) : Amb n) : ℂ)) -
      (Z / α : ℝ) * fineValue (s := s) (d := d) a (fun _ => 1) Y q =
      ((Z / α * ((s*d : ℕ) : ℝ)^2 : ℝ) : ℂ) *
        (firstCoord (α • mobMean Z (square a (s*d)) q -
          mobAverage a s d (fun a' => Y a' q)) : ℂ) := by
  have hsd : 0 < ((s*d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hs hd
  have hcard : ((square a (s*d)).card : ℝ) = ((s*d : ℕ) : ℝ)^2 := by
    exact_mod_cast ScreenPairScore.square_card (a := a) (Or.inr hR) (Or.inr hR)
  have hfirst : ∀ u v : Amb n, firstCoord (u-v) = firstCoord u - firstCoord v := by
    intro u v
    by_cases hn : 0 < n <;> simp [firstCoord, hn]
  simp only [hfirst, firstCoord_smul, mobMean, mobAverage, hcard,
    firstCoord_sum, fineValue, one_mul, Finset.sum_const, nsmul_eq_mul, corner]
  rw [← MobNested.square_sum a (Or.inr hR) (Or.inr hR)
    (fun x => (firstCoord (q x : Amb n) : ℂ))]
  have hsum : (∑ x ∈ square a (s*d), firstCoord (q x : Amb n)) =
      firstCoord (∑ x ∈ square a (s*d), (q x : Amb n)) := by
    by_cases hn : 0 < n <;> simp [firstCoord, hn, WithLp.ofLp_sum]
  rw [← hsum]
  push_cast
  rw [← Finset.mul_sum]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hZ' : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  field_simp
  push_cast
  ring

/-- The difference between the weighted microscopic value and the averaged fine directions
on an intermediate cell. The three error budgets correspond to L5523, L5529 and L5531. -/
theorem intermediate_value_bound {R n s d m : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (hβ : 0 ≤ β) (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s*d ≤ R) (hm : 0 < m) (he : Even m)
    (c : Site R R → ℂ) (Y : Site R R → Config (Site R R) n → Amb n)
    (hY : ∀ a', Continuous (Y a')) (hyNorm : ∀ a' q, ‖Y a' q‖ ≤ 1)
    {Z α δ M E G : ℝ} (hZ : 0 < Z) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hG : 0 ≤ G) (hc₀ : ‖c a‖ ≤ G)
    (hc : ∀ x ∈ square a (s*d), ‖c x - c a‖ ≤ δ)
    (hmean : eLpNorm (fun q : Config (Site R R) n => ∑ x : MobOffset (s*d),
      firstCoord (q (mobSite a x) : Amb n)) (m : ℝ≥0∞) (torusLaw β R R n) ≤
        ENNReal.ofReal (Z * ((s*d : ℕ) : ℝ)^2 * M))
    (hrad : eLpNorm (fun q => α • mobMean Z (square a (s*d)) q -
      mobAverage a s d (fun a' => Y a' q)) (m : ℝ≥0∞) (torusLaw β R R n) ≤
      ENNReal.ofReal E) :
    eLpNorm (fun q : Config (Site R R) n => (∑ x : MobOffset (s*d),
      c (mobSite a x) * (firstCoord (q (mobSite a x) : Amb n) : ℂ)) -
      (Z / α : ℝ) * fineValue (s := s) (d := d) a c Y q)
      (m : ℝ≥0∞) (torusLaw β R R n) ≤
      ENNReal.ofReal (2*δ*(Z*((s*d : ℕ) : ℝ)^2*M) +
        (Z/α)*((s*d : ℕ) : ℝ)^2*δ + G*((Z/α)*((s*d : ℕ) : ℝ)^2*E)) := by
  let μ := torusLaw β R R n
  let := isProbabilityMeasure_torusLaw hn β R R
  let p : ℝ≥0∞ := m
  have hp : 1 ≤ p := by
    change (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞)
    exact_mod_cast (show 1 ≤ m by omega)
  let W : ℝ := ((s*d : ℕ) : ℝ)^2
  let osc (x : Site R R) := c x - c a
  let X (q : Config (Site R R) n) := ∑ x : MobOffset (s*d),
    osc (mobSite a x) * (firstCoord (q (mobSite a x) : Amb n) : ℂ)
  let F (q : Config (Site R R) n) := fineValue (s := s) (d := d) a osc Y q
  let R₀ (q : Config (Site R R) n) :=
    α • mobMean Z (square a (s*d)) q - mobAverage a s d (fun a' => Y a' q)
  have hX : eLpNorm X p μ ≤ ENNReal.ofReal (2*δ*(Z*W*M)) :=
    spin_oscillation_bound hn β hβ a hm he c δ _ hδ hc hmean
  have hFmeas : Continuous F := by
    unfold F fineValue
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun z _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_firstCoord.comp (hY _)))
  have hF : eLpNorm F p μ ≤ ENNReal.ofReal (W*δ) := by
    apply constant_Lp_bound μ (ne_of_gt (zero_lt_one.trans_le hp)) F hFmeas.aestronglyMeasurable
      _ (by positivity)
    intro q
    unfold F fineValue
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x : MobOffset d, ∑ _z : MobOffset s, δ := by
        refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (norm_nonneg _) ((norm_firstCoord_le _).trans
          (hyNorm _ _))).trans ?_
        apply hc
        apply child_subset a x
        rw [MobNested.square_image]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ z)
      _ = W*δ := by simp [W, Fintype.card_prod]; ring
  have hRmeas : Continuous R₀ := by
    unfold R₀ mobMean mobAverage
    have h₁ : Continuous (fun q : Config (Site R R) n =>
        ∑ x ∈ square a (s*d), (q x : Amb n)) :=
      continuous_finsetSum _ fun x _ => continuous_subtype_val.comp (continuous_apply x)
    have h₂ : Continuous (fun q => ∑ x : MobOffset d,
        Y (a + (((s*x.1.val : ℕ) : ZMod R), ((s*x.2.val : ℕ) : ZMod R))) q) :=
      continuous_finsetSum _ fun x _ => hY _
    exact (h₁.const_smul ((Z * (square a (s*d)).card)⁻¹ : ℝ) |>.const_smul α).sub
      (h₂.const_smul ((d : ℝ)^2)⁻¹)
  have hR₀ : eLpNorm (fun q => (firstCoord (R₀ q) : ℂ)) p μ ≤ ENNReal.ofReal E := by
    refine (eLpNorm_mono (Complex.continuous_ofReal.comp
      (continuous_firstCoord.comp hRmeas)).aestronglyMeasurable (fun q => ?_)).trans hrad
    change ‖(firstCoord (R₀ q) : ℂ)‖ ≤ ‖R₀ q‖
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact norm_firstCoord_le _
  have hFc := complex_mul_Lp_bound μ p F (Z/α : ℝ) (C := Z/α) (by positivity)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hZ hα)]) hF
  have hRc := complex_mul_Lp_bound μ p (fun q => (firstCoord (R₀ q) : ℂ))
    (Z/α*W : ℝ) (C := Z/α*W) (by positivity)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]) hR₀
  have hRc' := complex_mul_Lp_bound μ p
    (fun q => (Z/α*W : ℝ) * (firstCoord (R₀ q) : ℂ)) (c a) hG hc₀ hRc
  have heq : (fun q : Config (Site R R) n => (∑ x : MobOffset (s*d),
      c (mobSite a x) * (firstCoord (q (mobSite a x) : Amb n) : ℂ)) -
      (Z / α : ℝ) * fineValue (s := s) (d := d) a c Y q) =
      (X - fun q => (Z/α : ℝ) * F q) +
        fun q => c a * ((Z/α*W : ℝ) * (firstCoord (R₀ q) : ℂ)) := by
    funext q
    simp only [Pi.add_apply, Pi.sub_apply, W, R₀, ← radial_scalar_identity a hs hd hR hZ hα Y q]
    unfold X F osc fineValue
    simp only [one_mul, Finset.sum_sub_distrib, sub_mul, ← Finset.mul_sum]
    ring
  rw [heq]
  refine (eLpNorm_add_le hp).trans ?_
  refine (add_le_add (eLpNorm_sub_le hp) le_rfl).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (add_le_add hX ?_) hRc'
  simpa only [mul_assoc] using hFc

/-- The radial approximation and bounded smooth directions also bound the unweighted
first-coordinate moment at the same intermediate scale. -/
theorem spin_sum_of_radial {R n s d : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (a : Site R R) (hs : 0 < s) (hd : 0 < d) (hR : s*d ≤ R)
    {Z α : ℝ} (hZ : 0 < Z) (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (Y : Site R R → Config (Site R R) n → Amb n) (hY : ∀ a', Continuous (Y a'))
    (hyNorm : ∀ a' q, ‖Y a' q‖ ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (hrad : eLpNorm (fun q => α • mobMean Z (square a (s*d)) q -
      mobAverage a s d (fun a' => Y a' q)) p (torusLaw β R R n) ≤ ENNReal.ofReal E) :
    eLpNorm (fun q : Config (Site R R) n => ∑ x : MobOffset (s*d),
      firstCoord (q (mobSite a x) : Amb n)) p (torusLaw β R R n) ≤
      ENNReal.ofReal (Z / α * ((s*d : ℕ) : ℝ)^2 * (1+E)) := by
  let μ := torusLaw β R R n
  let := isProbabilityMeasure_torusLaw hn β R R
  let W : ℝ := ((s*d : ℕ) : ℝ)^2
  let S (q : Config (Site R R) n) := ∑ x : MobOffset (s*d),
      (firstCoord (q (mobSite a x) : Amb n) : ℂ)
  let F (q : Config (Site R R) n) := fineValue (s := s) (d := d) a (fun _ => 1) Y q
  let R₀ (q : Config (Site R R) n) :=
    α • mobMean Z (square a (s*d)) q - mobAverage a s d (fun a' => Y a' q)
  have hsmeas : Continuous (fun q : Config (Site R R) n => ∑ x : MobOffset (s*d),
      firstCoord (q (mobSite a x) : Amb n)) :=
    continuous_finsetSum _ fun _ _ => continuous_firstCoord.comp
      (continuous_subtype_val.comp (continuous_apply _))
  have hFmeas : Continuous F := by
    unfold F fineValue
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun z _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_firstCoord.comp (hY _)))
  have hF : eLpNorm F p μ ≤ ENNReal.ofReal W := by
    apply constant_Lp_bound μ (ne_of_gt (zero_lt_one.trans_le hp)) F hFmeas.aestronglyMeasurable
      _ (by positivity)
    intro q
    unfold F fineValue
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x : MobOffset d, ∑ _z : MobOffset s, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun z _ => ?_)
        rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (norm_firstCoord_le _).trans (hyNorm _ _)
      _ = W := by simp [W, Fintype.card_prod]; ring
  have hRmeas : Continuous R₀ := by
    unfold R₀ mobMean mobAverage
    have h₁ : Continuous (fun q : Config (Site R R) n =>
        ∑ x ∈ square a (s*d), (q x : Amb n)) :=
      continuous_finsetSum _ fun x _ => continuous_subtype_val.comp (continuous_apply x)
    have h₂ : Continuous (fun q => ∑ x : MobOffset d,
        Y (a + (((s*x.1.val : ℕ) : ZMod R), ((s*x.2.val : ℕ) : ZMod R))) q) :=
      continuous_finsetSum _ fun x _ => hY _
    exact (h₁.const_smul ((Z * (square a (s*d)).card)⁻¹ : ℝ) |>.const_smul α).sub
      (h₂.const_smul ((d : ℝ)^2)⁻¹)
  have hR₀ : eLpNorm (fun q => (firstCoord (R₀ q) : ℂ)) p μ ≤ ENNReal.ofReal E := by
    refine (eLpNorm_mono (Complex.continuous_ofReal.comp
      (continuous_firstCoord.comp hRmeas)).aestronglyMeasurable (fun q => ?_)).trans hrad
    change ‖(firstCoord (R₀ q) : ℂ)‖ ≤ ‖R₀ q‖
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact norm_firstCoord_le _
  have hFc := complex_mul_Lp_bound μ p F (Z/α : ℝ) (C := Z/α) (by positivity)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hZ hα)]) hF
  have hRc := complex_mul_Lp_bound μ p (fun q => (firstCoord (R₀ q) : ℂ))
    (Z/α*W : ℝ) (C := Z/α*W) (by positivity)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]) hR₀
  have hEq : S = (fun q => (Z/α : ℝ) * F q) +
      (fun q => (Z/α*W : ℝ) * (firstCoord (R₀ q) : ℂ)) := by
    funext q
    exact sub_eq_iff_eq_add'.mp (radial_scalar_identity a hs hd hR hZ hα Y q)
  calc
    _ ≤ eLpNorm S p μ := eLpNorm_mono hsmeas.aestronglyMeasurable fun q => by
      unfold S
      rw [← Complex.ofReal_sum, Complex.norm_real]
    _ ≤ _ := by
      rw [hEq]
      refine (eLpNorm_add_le hp).trans (le_trans (add_le_add hFc hRc) ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change Z / α * W + Z / α * W * E ≤ Z / α * W * (1+E)
      linarith only [show Z / α * W + Z / α * W * E = Z / α * W * (1+E) by ring]

end SigmaModel.MobTrialValueTools

