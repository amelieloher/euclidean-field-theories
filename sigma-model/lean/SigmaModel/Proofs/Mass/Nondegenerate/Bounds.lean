module

public import SigmaModel.Proofs.Mass.Nondegenerate.Moments
public import SigmaModel.Proofs.Mass.Nondegenerate.Test

/-! Moment bounds for the unnormalized score test and the angle weight,
L6342–L6359. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.MassNondegenerate

noncomputable section

section Probability

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem cint {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Length defects and the squared chord control the mean scalar product. -/
theorem inner_mean_lower {n : ℕ} {u v : Ω → Amb n} (hu : Continuous u) (hv : Continuous v)
    {D E : ℝ}
    (hD₁ : ∫ q, (1 - ‖u q‖) ∂μ ≤ D) (hD₂ : ∫ q, (1 - ‖v q‖) ∂μ ≤ D)
    (hE : ∫ q, ‖u q - v q‖ ^ 2 ∂μ ≤ E) :
    1 - 2 * D - E / 2 ≤ ∫ q, ⟪u q, v q⟫_ℝ ∂μ := by
  have hpoint (q : Ω) :
      1 - (1 - ‖u q‖) - (1 - ‖v q‖) - ‖u q - v q‖ ^ 2 / 2 ≤ ⟪u q,v q⟫_ℝ := by
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg (1 - ‖u q‖), sq_nonneg (1 - ‖v q‖)]
  have h := integral_mono (μ := μ)
    (cint (((continuous_const.sub (continuous_const.sub hu.norm)).sub
      (continuous_const.sub hv.norm)).sub ((hu.sub hv).norm.pow 2 |>.div_const 2)))
    (cint (hu.inner hv)) hpoint
  change (∫ q, 1 - (1 - ‖u q‖) - (1 - ‖v q‖) - ‖u q - v q‖ ^ 2 / 2 ∂μ) ≤ _ at h
  have hI₁ : Integrable (fun q => 1 - ‖u q‖) μ := cint (continuous_const.sub hu.norm)
  have hI₂ : Integrable (fun q => 1 - ‖v q‖) μ := cint (continuous_const.sub hv.norm)
  have hI₃ : Integrable (fun q => ‖u q - v q‖ ^ 2 / 2) μ :=
    cint ((hu.sub hv).norm.pow 2 |>.div_const 2)
  have hI₄ : Integrable (fun q => 1 - (1 - ‖u q‖)) μ := (integrable_const _).sub hI₁
  have hI₅ : Integrable (fun q => 1 - (1 - ‖u q‖) - (1 - ‖v q‖)) μ := hI₄.sub hI₂
  rw [integral_sub hI₅ hI₃, integral_sub hI₄ hI₂,
    integral_sub (integrable_const (1 : ℝ)) hI₁, integral_const, integral_div] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  linarith

/-- Some plane has a non-small expectation of the twice differentiated numerator. -/
theorem select_plane {n : ℕ} (hn : 3 ≤ n) {u v : Ω → Amb n}
    (hu : Continuous u) (hv : Continuous v)
    (hmean : 1 / 2 ≤ ∫ q, ⟪u q,v q⟫_ℝ ∂μ) :
    ∃ a ∈ planes n, 1 / ((planes n).card + 1 : ℝ) ≤
      |∫ q, ⟪generator a (generator a (u q)), v q⟫_ℝ ∂μ| := by
  let J (a : Fin n × Fin n) (q : Ω) := ⟪generator a (generator a (u q)),v q⟫_ℝ
  have hj (a : Fin n × Fin n) : Continuous (J a) :=
    ((generator a).continuous.comp ((generator a).continuous.comp hu)).inner hv
  have hsum : ∑ a ∈ planes n, ∫ q, J a q ∂μ =
      -((n : ℝ) - 1) * ∫ q, ⟪u q,v q⟫_ℝ ∂μ := by
    rw [← integral_finsetSum (planes n) (fun a _ => cint (hj a)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    simp only [J, ← sum_inner, generator_squares, real_inner_smul_left]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hneg : ∑ a ∈ planes n, ∫ q, J a q ∂μ ≤ -1 := by
    rw [hsum]
    nlinarith
  have hs : 1 ≤ ∑ a ∈ planes n, |∫ q, J a q ∂μ| :=
    (show 1 ≤ |∑ a ∈ planes n, ∫ q, J a q ∂μ| by rw [abs_of_nonpos (by linarith)]; linarith)
      |>.trans (Finset.abs_sum_le_sum_abs _ _)
  by_contra! h
  have hh := Finset.sum_le_sum (s := planes n) (fun a ha => (h a ha).le)
  simp only [Finset.sum_const, nsmul_eq_mul] at hh
  have hcard : (0 : ℝ) ≤ (planes n).card := by positivity
  have hlt : ((planes n).card : ℝ) * (1 / ((planes n).card + 1 : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- Cauchy–Schwarz on the compact probability space for nonnegative functions. -/
theorem cs_integral {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    ∫ q, f q * g q ∂μ ≤ Real.sqrt (∫ q, f q ^ 2 ∂μ) *
      Real.sqrt (∫ q, g q ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hfn) (Filter.Eventually.of_forall hgn)
    (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

/-- Fourth moment of the smooth chord, in terms of the fourth chord moment. -/
theorem chord_fourth_le {n : ℕ} {u v : Ω → Amb n} (hu : Continuous u)
    (hv : Continuous v) (α : ℝ) :
    ∫ q, massChord α (u q) (v q) ^ 4 ∂μ ≤
      2 + 2 * α ^ 4 * ∫ q, ‖u q - v q‖ ^ 4 ∂μ := by
  have hc : Continuous (fun q => massChord α (u q) (v q)) := by
    unfold massChord
    fun_prop
  have hm (q : Ω) : massChord α (u q) (v q) ^ 4 ≤
      2 + 2 * α ^ 4 * ‖u q - v q‖ ^ 4 := by
    rw [massChord, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (by positivity)]
    norm_num
    nlinarith [sq_nonneg (α ^ 2 * ‖u q - v q‖ ^ 2 - 1)]
  have hI : Integrable (fun q => 2 * α ^ 4 * ‖u q - v q‖ ^ 4) μ :=
    cint (continuous_const.mul ((hu.sub hv).norm.pow 4))
  have h := integral_mono (cint (hc.pow 4)) ((integrable_const (2 : ℝ)).add hI) hm
  change (∫ q, massChord α (u q) (v q) ^ 4 ∂μ) ≤
    ∫ q, 2 + 2 * α ^ 4 * ‖u q - v q‖ ^ 4 ∂μ at h
  rwa [integral_add (integrable_const (2 : ℝ)) hI, integral_const,
    integral_const_mul, probReal_univ, smul_eq_mul, one_mul] at h

/-- Convert a lower bound for the unnormalized angle numerator to one for the
bounded normalized weight using the fourth chord moment. -/
theorem weight_compare {n : ℕ} {u v : Ω → Amb n} (hu : Continuous u) (hv : Continuous v)
    (hu₁ : ∀ q, ‖u q‖ ≤ 1) {a : Fin n × Fin n} (ha : a ∈ planes n)
    {α : ℝ} (hα : 0 ≤ α) :
    α ^ 2 * (∫ q, ⟪generator a (u q),v q⟫_ℝ ^ 2 ∂μ) ≤
      2 * Real.sqrt (∫ q, massAngleWeight α (planeGen a.1 a.2) (u q) (v q) ^ 2 ∂μ) *
        Real.sqrt (∫ q, massChord α (u q) (v q) ^ 4 ∂μ) := by
  let f (q : Ω) := massChord α (u q) (v q)
  let p (q : Ω) := massAngleWeight α (planeGen a.1 a.2) (u q) (v q)
  let w (q : Ω) := ⟪generator a (u q), v q⟫_ℝ
  have hf : Continuous f := by unfold f massChord; fun_prop
  have hw : Continuous w := ((generator a).continuous.comp hu).inner hv
  have hf0 (q : Ω) : 0 < f q := Real.sqrt_pos.mpr (by positivity)
  have hpdef (q : Ω) : p q = α * w q / f q := by
    unfold p w f massAngleWeight
    rw [generator_apply_matrix ha]
  have hp : Continuous p := by
    have he : p = fun q => α * w q / f q := funext hpdef
    rw [he]
    exact (continuous_const.mul hw).div hf (fun q => (hf0 q).ne')
  have hf_sq (q : Ω) : f q ^ 2 = 1 + α ^ 2 * ‖u q - v q‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hpbound (q : Ω) : |p q| ≤ 2 := by
    have hz : ⟪generator a (u q), u q⟫_ℝ = 0 := by
      have hs := generator_skew ha (u q) (u q)
      linarith [real_inner_comm (u q) (generator a (u q))]
    have hwsub : w q = ⟪generator a (u q), v q - u q⟫_ℝ := by
      unfold w
      rw [inner_sub_right, hz, sub_zero]
    have hop : ‖generator a (u q)‖ ≤ 2 :=
      ((generator a).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (generator_bound ha) (norm_nonneg _)).trans
          (by linarith [hu₁ q]))
    have habs : |w q| ≤ 2 * ‖u q - v q‖ := by
      rw [hwsub]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    have hroot : α * ‖u q - v q‖ ≤ f q := by
      apply (sq_le_sq₀ (by positivity) (hf0 q).le).mp
      rw [hf_sq]
      nlinarith
    rw [hpdef, abs_div, abs_mul, abs_of_nonneg hα, abs_of_pos (hf0 q),
      div_le_iff₀ (hf0 q)]
    nlinarith [mul_le_mul_of_nonneg_left habs hα]
  have hpoint (q : Ω) : α ^ 2 * w q ^ 2 ≤ 2 * (|p q| * f q ^ 2) := by
    have hid : p q * f q = α * w q := by rw [hpdef, div_mul_cancel₀ _ (hf0 q).ne']
    have hp2 : p q ^ 2 ≤ 2 * |p q| := by
      rw [← sq_abs]
      nlinarith [mul_nonneg (abs_nonneg (p q)) (sub_nonneg.mpr (hpbound q))]
    calc
      _ = (p q * f q) ^ 2 := by rw [hid]; ring
      _ = p q ^ 2 * f q ^ 2 := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg (f q))]
  have hleft : Integrable (fun q => α ^ 2 * w q ^ 2) μ :=
    cint (continuous_const.mul (hw.pow 2))
  have hright : Integrable (fun q => 2 * (|p q| * f q ^ 2)) μ :=
    cint (continuous_const.mul (hp.abs.mul (hf.pow 2)))
  have hh := integral_mono hleft hright hpoint
  rw [integral_const_mul, integral_const_mul] at hh
  have hcs := cs_integral (μ := μ) hp.abs (hf.pow 2) (fun q => abs_nonneg _)
    (fun q => sq_nonneg _)
  change (∫ q, |p q| * f q ^ 2 ∂μ) ≤
    Real.sqrt (∫ q, |p q| ^ 2 ∂μ) * Real.sqrt (∫ q, (f q ^ 2) ^ 2 ∂μ) at hcs
  simp_rw [sq_abs, ← pow_mul] at hcs
  norm_num at hcs
  change α ^ 2 * (∫ q, w q ^ 2 ∂μ) ≤
    2 * Real.sqrt (∫ q, p q ^ 2 ∂μ) * Real.sqrt (∫ q, f q ^ 4 ∂μ)
  exact hh.trans (by linarith)

end Probability

section Trial

open FormCalc

variable {n R ℓ : ℕ} [NeZero R]

private theorem ambient_continuous {ι : Type*} :
    Continuous (ambient : Config ι n → ι → Amb n) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

omit [NeZero R] in
/-- The Frobenius norm of the cell Jacobian is continuous. -/
theorem jacobian_continuous {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (o : Site R R) :
    Continuous (fun q : Config (Site R R) n => Real.sqrt
      (∑ i : Fin n, ∑ d : MobOffset ℓ × Fin n,
        (mobJacobian y (mobCellSpins o q) i d) ^ 2)) := by
  have hcell : Continuous (mobCellSpins (n := n) (s := ℓ) o) :=
    continuous_pi fun d => continuous_apply (mobSite o d)
  have hJ (i : Fin n) (d : MobOffset ℓ × Fin n) :
      Continuous fun q : Config (MobOffset ℓ) n => mobJacobian y q i d := by
    have hD := (hy.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞)))
      |>.continuous
    have hD' : Continuous (fderiv ℝ y) := hD
    have hF := (Bg.Codifferential.smooth_ambFrame (n := n) d).continuous
    exact (EuclideanSpace.proj i).continuous.comp
      ((hD'.comp ambient_continuous).clm_apply (hF.comp ambient_continuous))
  exact Continuous.sqrt (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun d _ => ((hJ i d).comp hcell).pow 2)

theorem trial_gradient_bound {μ : Measure (Config (Site R R) n)} [IsProbabilityMeasure μ]
    {y : (MobOffset ℓ → Amb n) → Amb n} (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (hb : ∀ q : Config (MobOffset ℓ) n, ‖y (ambient q)‖ ≤ 1)
    (hℓ : ℓ ≤ R) (o o' : Site R R) {a : Fin n × Fin n} (ha : a ∈ planes n)
    {D : ℝ} (hD : 0 ≤ D)
    (hm : ∀ s ∈ ({o, o'} : Finset (Site R R)),
      eLpNorm (fun q : Config (Site R R) n => Real.sqrt
        (∑ i : Fin n, ∑ d : MobOffset ℓ × Fin n, (mobJacobian y (mobCellSpins s q) i d)^2))
          2 μ ≤ ENNReal.ofReal D) :
    ‖(scalarTrial (μ := μ) (angleNumerator y o o' a)
      (angleNumerator_smooth hy o o' a)).val.snd‖ ≤ 4 * D := by
  let S (s : Site R R) (q : Config (Site R R) n) :=
    ∑ i : Fin n, ∑ d : MobOffset ℓ × Fin n, (mobJacobian y (mobCellSpins s q) i d) ^ 2
  have hS (s : Site R R) (hs : s ∈ ({o,o'} : Finset (Site R R))) :
      ∫ q, S s q ∂μ ≤ D ^ 2 := by
    have h := integral_pow_norm_le (jacobian_continuous hy s) (m := 2) (by decide) hD
      (hm s hs)
    have he (q : Config (Site R R) n) : ‖Real.sqrt (S s q)‖ ^ 2 = S s q := by
      rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    change (∫ q, ‖Real.sqrt (S s q)‖ ^ 2 ∂μ) ≤ D ^ 2 at h
    simpa only [he] using h
  have hscont (s : Site R R) : Continuous (S s) := by
    have he : S s = fun q => Real.sqrt (S s q) ^ 2 := by
      funext q
      exact (Real.sq_sqrt (show 0 ≤ S s q from
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [he]
    exact (jacobian_continuous hy s).pow 2
  have hdcont : Continuous (fun q : Config (Site R R) n =>
      ∑ d : Site R R × Fin n, (fderiv ℝ (angleNumerator y o o' a) (ambient q)
        (frame q d)) ^ 2) := by
    apply continuous_finsetSum
    intro d _
    have hF := (angleNumerator_smooth hy o o' a).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
    exact ((hF.continuous.comp ambient_continuous).clm_apply
      ((Bg.Codifferential.smooth_ambFrame d).continuous.comp ambient_continuous)).pow 2
  have hbnd := integral_mono (cint (μ := μ) hdcont)
    (cint (continuous_const.mul ((hscont o).add (hscont o'))))
    (angleNumerator_gradient (hy.differentiable (by simp)) hb hℓ o o' ha)
  change (∫ q, ∑ d : Site R R × Fin n,
    (fderiv ℝ (angleNumerator y o o' a) (ambient q) (frame q d)) ^ 2 ∂μ) ≤
      ∫ q, 8 * (S o q + S o' q) ∂μ at hbnd
  rw [integral_const_mul, integral_add (cint (hscont o)) (cint (hscont o'))] at hbnd
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [(scalarTrial_norms (μ := μ) _ (angleNumerator_smooth hy o o' a)).2]
  nlinarith [hS o (by simp), hS o' (by simp)]

end Trial

end

end SigmaModel.MassNondegenerate

