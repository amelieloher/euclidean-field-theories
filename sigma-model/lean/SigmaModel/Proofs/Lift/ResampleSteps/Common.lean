module

public import SigmaModel.Statements.Lift.ResampleSteps
public import SigmaModel.Proofs.Obs.Law.BlockKernel
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import SigmaModel.Proofs.Bg.Laws.Variation.MaximalCoupling

/-! Common block density and direction estimates for l.lift.resample, L3826–L3842. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SigmaModel.LiftResampleSteps

noncomputable section

variable {n : ℕ} (g : StepGrid)

def density (b : ℝ) (q : Config g.block n) (v : Sph n) : ℝ :=
  g.blockKernel b (fun k => if h : k ∈ g.block then (q ⟨k, h⟩ : Amb n) else 0) v

theorem density_measurable {A : ℕ → ℝ} (hn : 2 ≤ n) (hg : g.IsRegular A)
    {b : ℝ} (hb : 0 < b) :
    Measurable (fun p : Config g.block n × Sph n => density g b p.1 p.2) := by
  let f : Config g.block n × Sph n → (g.block → Amb n) × Amb n :=
    fun p => (fun i => (p.1 i : Amb n), (p.2 : Amb n))
  have hf : Continuous f := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    · exact continuous_subtype_val.comp continuous_snd
  let F : (g.block → Amb n) × Amb n → ℝ := fun p =>
    g.blockKernel b (fun k => if h : k ∈ g.block then p.1 ⟨k, h⟩ else 0) p.2
  have hF : Continuous F := (BlockKernel.proof n g A b hn hg hb).1.continuous
  change Measurable (F ∘ f)
  exact (hF.comp hf).measurable

private theorem density_fiber {A : ℕ → ℝ} (hn : 2 ≤ n) (hg : g.IsRegular A)
    {b : ℝ} (hb : 0 < b) (q : Config g.block n) :
    (∀ v, 0 < density g b q v) ∧ ∫ v, density g b q v ∂sphUnif n = 1 := by
  classical
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  let s : Lattice → Sph n := fun k => if h : k ∈ g.block then q ⟨k, h⟩ else e
  have he (v : Sph n) : density g b q v = g.blockKernel b (fun k => (s k : Amb n)) v := by
    apply LocDerivative.blockKernel_congr
    intro k hk
    simp [s, hk]
  simpa only [he] using (BlockKernel.proof n g A b hn hg hb).2 s

theorem density_mass {A : ℕ → ℝ} (hn : 2 ≤ n) (hg : g.IsRegular A)
    {b : ℝ} (hb : 0 < b) (q : Config g.block n) :
    ∫⁻ v, ENNReal.ofReal (density g b q v) ∂sphUnif n = 1 := by
  obtain ⟨hp, hi⟩ := density_fiber g hn hg hb q
  rw [← ofReal_integral_eq_lintegral_ofReal, hi, ENNReal.ofReal_one]
  · by_contra H
    rw [integral_undef H] at hi
    norm_num at hi
  · exact Filter.Eventually.of_forall fun v => (hp v).le

theorem mean_eq (q : Config g.block n) :
    liftBlockMean g q = ∑ x : g.block, g.weight x • (q x : Amb n) := by
  classical
  unfold liftBlockMean StepGrid.mean
  rw [← Finset.sum_attach]
  simp

theorem mean_measurable : Measurable (liftBlockMean (n := n) g) := by
  rw [show liftBlockMean (n := n) g = fun q =>
    ∑ x : g.block, g.weight x • (q x : Amb n) from funext (mean_eq g)]
  apply Finset.measurable_sum
  intro x hx
  have hm : Measurable (fun q : Config g.block n => (q x : Amb n)) :=
    measurable_subtype_coe.comp (measurable_pi_apply x)
  exact hm.const_smul (g.weight x)

theorem mean_sub_le {A : ℕ → ℝ} (hg : g.IsRegular A)
    (q q' : Config g.block n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x, ‖(q x : Amb n) - (q' x : Amb n)‖ ≤ δ)
    (hc : Nat.card {x : g.block // q x ≠ q' x} ≤ 18) :
    ‖liftBlockMean g q - liftBlockMean g q'‖ ≤ 18 * max 1 (A 0) / g.side ^ 2 * δ := by
  classical
  let S := Finset.univ.filter (fun x : g.block => q x ≠ q' x)
  have hS : S.card ≤ 18 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact hc
  rw [mean_eq, mean_eq, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  have he : (∑ x : g.block, g.weight x • ((q x : Amb n) - (q' x : Amb n))) =
      ∑ x ∈ S, g.weight x • ((q x : Amb n) - (q' x : Amb n)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have h : q x = q' x := by simpa [S] using hx
    simp [h]
  rw [he]
  have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have hK : 0 ≤ max 1 (A 0) / (g.side : ℝ) ^ 2 * δ := by positivity
  calc
    _ ≤ ∑ x ∈ S, ‖g.weight x • ((q x : Amb n) - (q' x : Amb n))‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ S, max 1 (A 0) / (g.side : ℝ) ^ 2 * δ := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_smul, Real.norm_of_nonneg (LocDerivative.weight_nonneg hg x)]
      exact mul_le_mul ((hg.weight_le x).trans (div_le_div_of_nonneg_right
        (le_max_right _ _) (by positivity))) (hd x) (norm_nonneg _) (by positivity)
    _ ≤ 18 * max 1 (A 0) / g.side ^ 2 * δ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (18 : ℝ) * (max 1 (A 0) / (g.side : ℝ) ^ 2 * δ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hK
        _ = _ := by ring

def pole (e : Sph n) (q : Config g.block n) : Sph n :=
  if h : liftBlockMean g q = 0 then e else
    ⟨LocDerivative.meanDir (liftBlockMean g q), by
      rw [Metric.mem_sphere, dist_zero_right]; exact LocDerivative.norm_meanDir h⟩

theorem pole_measurable (e : Sph n) : Measurable (pole g e) := by
  classical
  apply Measurable.subtype_mk
  have hm := mean_measurable (n := n) g
  have he : MeasurableSet {q : Config g.block n | liftBlockMean g q = 0} :=
    measurableSet_eq_fun hm measurable_const
  change Measurable (fun q : Config g.block n => ((pole g e q : Sph n) : Amb n))
  have hp : Measurable (Set.piecewise {q | liftBlockMean g q = 0}
      (fun _ : Config g.block n => (e : Amb n))
      (fun q => ‖liftBlockMean g q‖⁻¹ • liftBlockMean g q)) :=
    measurable_const.piecewise he (hm.norm.inv.smul hm)
  convert hp using 1
  funext q
  by_cases h : liftBlockMean g q = 0 <;> simp [pole, h, LocDerivative.meanDir]

theorem pole_eq (e : Sph n) (q : Config g.block n) (h : 3 / 4 ≤ ‖liftBlockMean g q‖) :
    (pole g e q : Amb n) = ‖liftBlockMean g q‖⁻¹ • liftBlockMean g q := by
  have hn : liftBlockMean g q ≠ 0 := by
    intro he
    rw [he, norm_zero] at h
    norm_num at h
  simp [pole, hn, LocDerivative.meanDir]

theorem pole_density (e : Sph n) (b : ℝ) (q : Config g.block n)
    (h : 3 / 4 ≤ ‖liftBlockMean g q‖) (v : Sph n) :
    density g b q v = outputDensity b (pole g e q) v := by
  unfold density StepGrid.blockKernel outputDensity
  change selector ‖liftBlockMean g q‖ * _ + (1 - selector ‖liftBlockMean g q‖) * _ = _
  have hs := Bg.SelectorFlatDeriv.proof.2.2.2.1 _ h
  rw [hs, pole_eq g e q h]
  simp [liftBlockMean]

theorem pole_sub_le (e : Sph n) (q q' : Config g.block n)
    (h : 3 / 4 ≤ ‖liftBlockMean g q‖) (h' : 3 / 4 ≤ ‖liftBlockMean g q'‖) :
    dist (pole g e q) (pole g e q') ≤ 3 * ‖liftBlockMean g q - liftBlockMean g q'‖ := by
  let u := liftBlockMean g q
  let v := liftBlockMean g q'
  have hu : 0 < ‖u‖ := by dsimp [u]; linarith
  have hv : 0 < ‖v‖ := by dsimp [v]; linarith
  rw [Subtype.dist_eq, dist_eq_norm_sub, pole_eq g e q h, pole_eq g e q' h']
  change ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ _
  have he : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [he]
  have hcoef : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ = ‖u‖⁻¹ * |‖v‖ - ‖u‖| := by
    calc
      _ = |(‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖| := by rw [abs_mul, abs_of_nonneg hv.le]
      _ = _ := by
        rw [show (‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖ = ‖u‖⁻¹ * (‖v‖ - ‖u‖) by
          field_simp, abs_mul, abs_of_nonneg (inv_nonneg.mpr hu.le)]
  calc
    _ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ 2 * ‖u‖⁻¹ * ‖u - v‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le),
        Real.norm_eq_abs, hcoef]
      have hdiff := abs_norm_sub_norm_le v u
      rw [norm_sub_rev] at hdiff
      linarith [mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hu.le)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hh : 3 / 4 ≤ ‖u‖ := h
      rw [← div_eq_mul_inv, div_le_iff₀ hu]
      linarith

end
end SigmaModel.LiftResampleSteps
