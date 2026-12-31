module

public import SigmaModel.Proofs.Mob.Radial.CalibratingMean

/-! Finite microscopic averages at the calibrating depth, L5263. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinPredictionBounds SpinGrouped MobMeanProof
open scoped ENNReal NNReal

@[expose] noncomputable def radialRead {n t w : ℕ}
    (Ψ : Amb n → Amb n) (Z : ℝ) (a : Site t w) (s d : ℕ) (q : Config (Site t w) n) :
    Amb n := mobAverage a s d (fun z => Ψ (mobMean Z (square z s) q))

@[expose] noncomputable def linearRead {n t w : ℕ}
    (Z : ℝ) (a : Site t w) (s d : ℕ) (q : Config (Site t w) n) :
    Amb n := mobAverage a s d (fun z => mobMean Z (square z s) q)

theorem radial_error_eq {n t w : ℕ} (Ψ : Amb n → Amb n) (Z c : ℝ)
    (a : Site t w) (s d : ℕ) (q : Config (Site t w) n) :
    mobAverage a s d (fun z => Ψ (mobMean Z (square z s) q) - c • mobMean Z (square z s) q) =
      radialRead Ψ Z a s d q - c • linearRead Z a s d q := by
  unfold mobAverage radialRead linearRead
  unfold mobAverage
  rw [Finset.sum_sub_distrib,← Finset.smul_sum,smul_sub,smul_comm ((d:ℝ)^2)⁻¹ c]

theorem radial_read_measurable {n t w : ℕ} (Ψ : Amb n → Amb n) (hΨ : Measurable Ψ)
    (Z : ℝ) (a : Site t w) (s d : ℕ) :
    StronglyMeasurable (radialRead Ψ Z a s d (n := n)) := by
  unfold radialRead mobAverage
  apply Measurable.stronglyMeasurable
  let F (u : MobOffset d) (q : Config (Site t w) n) :=
    Ψ (mobMean Z (square (a+(((s*u.1.val:ℕ):ZMod t),((s*u.2.val:ℕ):ZMod w))) s) q)
  change Measurable (((d:ℝ)^2)⁻¹ • (fun q => ∑ u, F u q))
  exact (Finset.measurable_sum _ fun u _ => hΨ.comp (measurable_mobMean _ _)).const_smul _

theorem linear_read_measurable {n t w : ℕ} (Z : ℝ) (a : Site t w) (s d : ℕ) :
    StronglyMeasurable (linearRead Z a s d (n := n)) :=
  radial_read_measurable id measurable_id Z a s d

/-- Uniform Lp estimates survive averaging the child cells. -/
theorem mobAverage_lp {n t w : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (a : Site t w) (s d : ℕ) (hd : 0 < d)
    (f : Site t w → Ω → Amb n) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ z, SpinLpLe μ p (f z) C) :
    SpinLpLe μ p (fun q => mobAverage a s d (fun z => f z q)) C := by
  let F (u : MobOffset d) := f (a+(((s*u.1.val:ℕ):ZMod t),((s*u.2.val:ℕ):ZMod w)))
  have hh := lp_finsetSum hp (s := Finset.univ) (f := F)
    (fun _ _ => hC) (fun u _ => h _)
  have hsum := lp_scale (show 0 ≤ ((d:ℝ)^2)⁻¹ by positivity) hh
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : ((d:ℝ)^2)⁻¹ * (∑ _ : MobOffset d, C) = C := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,← pow_two,Nat.cast_pow]
    field_simp
  rw [he] at hsum
  exact hsum

/-- The normalized linear mean, after averaging all children, is a scalar
multiple of the normalized mean at the terminal scale. -/
theorem linear_read_moments {n t w s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (ht : s*d ≤ t) (hw : s*d ≤ w) {μ : Measure (Config (Site t w) n)}
    [IsProbabilityMeasure μ] (p : ℝ≥0) (hp : 1 ≤ p) (a : Site t w)
    (Z Z' C : ℝ) (hZ : 0 < Z) (hZ' : 0 < Z') (hC : 0 ≤ C)
    (hlen : SpinLpLe μ p (fun q => ‖mobMean Z' (square a (s*d)) q‖-1) C) :
    SpinLpLe μ p (linearRead Z a s d) ((Z'/Z)*(1+C)) ∧
      (Z'/Z)*(1-C) ≤ lpNorm (linearRead Z a s d) (p:ℝ≥0∞) μ := by
  let f := fun q : Config (Site t w) n => mobMean Z' (square a (s*d)) q
  have hf : StronglyMeasurable f := (measurable_mobMean _ _).stronglyMeasurable
  have hh := mean_moment_bounds hp hf hC hlen
  have he : linearRead Z a s d = (Z'/Z) • f := by
    funext q
    exact MobMeanNested.proof n t w s d hs hd (Or.inr ht) (Or.inr hw) a Z Z' hZ hZ' q
  rw [he,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity)]
  exact ⟨lp_scale (by positivity) hh.1,mul_le_mul_of_nonneg_left hh.2 (by positivity)⟩

/-- Compare coefficients from the two approximations at the same probability law. -/
theorem calibrated_difference {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {X Y : Ω → E} {p : ℝ≥0}
    (hp : 1 ≤ p) {a b δ C ε₁ ε₂ : ℝ} (hδ : 0 < δ)
    (hlower : δ ≤ lpNorm X (p:ℝ≥0∞) μ)
    (hX : SpinLpLe μ p X C) (h₁ : SpinLpLe μ p (Y-a • X) ε₁)
    (h₂ : SpinLpLe μ p (Y-b • X) ε₂) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    |a-b| ≤ (ε₁+ε₂)/δ := by
  have hx : MemLp X (p:ℝ≥0∞) μ := lt_of_le_of_lt hX.2 ENNReal.ofReal_lt_top
  have h₁' : MemLp (Y-a • X) (p:ℝ≥0∞) μ := lt_of_le_of_lt h₁.2 ENNReal.ofReal_lt_top
  have hy : MemLp Y (p:ℝ≥0∞) μ := by
    have hh := h₁'.add (hx.const_smul a)
    rwa [sub_add_cancel] at hh
  have hp' : 1 ≤ (p:ℝ≥0∞) := by exact_mod_cast hp
  refine coefficient_difference hp' hx hy hδ hlower ?_ ?_
  · rw [lpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁.2).trans_eq
      (ENNReal.toReal_ofReal hε₁)
  · rw [lpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂.2).trans_eq
      (ENNReal.toReal_ofReal hε₂)

/-- Both coefficient comparisons at the common calibrating measure. -/
theorem compare_coefficients {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {X Y : Ω → E}
    {a b ψ x M δ C C₂ Cp Cψ : ℝ} (hx : 1 ≤ x) (hM : 1 ≤ M) (hδ : 0 < δ)
    (hC₂ : 0 ≤ C₂) (hCp : 0 ≤ Cp) (hCψ : 0 ≤ Cψ)
    (hlower : δ ≤ lpNorm X 2 μ) (hX : SpinLpLe μ 2 X C)
    (hα : SpinLpLe μ 2 (Y-a • X) (C₂*x^(-M)))
    (hp : SpinLpLe μ 2 (Y-b • X) (Cp*x^(-M)))
    (hψ : SpinLpLe μ 2 (Y-ψ • X) (Cψ/x)) :
    |a-ψ| ≤ ((C₂+Cψ)/δ)/x ∧ |a-b| ≤ ((C₂+Cp)/δ)*x^(-M) := by
  have hxpos : 0 < x := by linarith
  have hh := calibrated_difference (by norm_num : (1:ℝ≥0) ≤ 2) hδ
    (by simpa using hlower) hX hα hψ (by positivity) (by positivity)
  have hh' := calibrated_difference (by norm_num : (1:ℝ≥0) ≤ 2) hδ
    (by simpa using hlower) hX hα hp (by positivity) (by positivity)
  refine ⟨hh.trans ?_,hh'.trans_eq (by ring)⟩
  have hs : x^(-M) ≤ 1/x := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ (C₂*(1/x)+Cψ/x)/δ := div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hs hC₂) le_rfl) hδ.le
    _ = _ := by ring

end SigmaModel.MobRadialBounds
