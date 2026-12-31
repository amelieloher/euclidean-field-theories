module

public import SigmaModel.Proofs.Spin.Contraction.CenteredNoise
public import SigmaModel.Proofs.Spin.Contraction.SizeComparison
public import SigmaModel.Proofs.Spin.Contraction.ChartChords

/-!
# Conditional input size and pole displacement

L3445–L3448. Compare the tilted Gaussian site fluctuations with centered
Gaussian moments. The graph chord bound and the quadratic mean bound
then give the claimed size moments after the choice of J.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg
open scoped ENNReal

private theorem difference_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℕ} (hp : p ≠ 0) (a b : X → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (haM : Integrable (fun x => a x ^ p) μ) (hbM : Integrable (fun x => b x ^ p) μ)
    (hA : AEStronglyMeasurable a μ) (hB : AEStronglyMeasurable b μ)
    {C : ℝ} (hAm : ∫ x, a x ^ p ∂μ ≤ C) (hBm : ∫ x, b x ^ p ∂μ ≤ C) :
    Integrable (fun x => (a x + b x) ^ p) μ ∧
      (∫ x, (a x + b x) ^ p ∂μ) ≤ 2 ^ p * C := by
  let F := fun x => 2 ^ (p - 1) * (a x ^ p + b x ^ p)
  have hF : Integrable F μ := (haM.add hbM).const_mul _
  have hle (x : X) : (a x + b x) ^ p ≤ F x := add_pow_le (ha x) (hb x) _
  have hi := hF.mono' ((hA.add hB).pow p) (ae_of_all μ fun x => by
    change ‖(a x + b x) ^ p‖ ≤ F x
    rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (ha _) (hb _)) _)]
    exact hle x)
  refine ⟨hi, (integral_mono hi hF hle).trans ?_⟩
  unfold F
  rw [integral_const_mul, integral_add haM hbM]
  have he : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)
  exact (mul_le_mul_of_nonneg_left (add_le_add hAm hBm) (by positivity)).trans_eq (by
    calc
      _ = (2 : ℝ) ^ (p - 1 + 1) * C := by rw [pow_succ]; ring
      _ = _ := by rw [he])

/-- Uniform input size moments in a translated chart with contracted mean differences. -/
theorem chart_size_moments (n p : ℕ) (hp : 2 ≤ p) {K B C₀ : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hchart : ∀ (e : Sph n) (g σ : ℝ), 0 < σ →
      |g| * (2 * σ ^ 20) ≤ 1 / 2 → ∀ x y : Amb n,
      let read := fun t : Amb n => (spinChartPoint e g σ
        (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
      ‖read x - read y‖ ≤ C₀ * |g| * ‖x - y‖) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧
      ∀ {X : Type} [Fintype X] [DecidableEq X] {S : Finset Lattice} (o : S) (ι : S → X)
      (e : Sph n) (b σ J A : ℝ), 0 < spinNoise b → 0 < σ →
      |spinNoise b| * (2 * σ ^ 20) ≤ 1 / 2 → J₀ ≤ J → 1 ≤ A →
      ∀ (P : Matrix (X × Fin n) (X × Fin n) ℝ) (m : X × Fin n → ℝ)
      (μ : Measure (X × Fin n → ℝ)) [IsProbabilityMeasure μ],
      P.PosSemidef → μ ≤ ENNReal.ofReal B • gaussianCoords m P →
      (∀ x, P x x ≤ K) →
      (∀ y : S, ‖(WithLp.toLp 2 fun j => m (ι y, j) - m (ι o, j) : Amb n)‖ ≤
        (A - 1) * J * euclNorm (y.1 - o.1) ^ 2 / (C₀ + 1)) →
      let q := fun z y => spinChartReadAmbient e (spinNoise b) σ z (ι y)
      let a := fun z => (spinSize o b J (q z)).toReal
      Integrable (fun z => a z ^ p) μ ∧ (∫ z, a z ^ p ∂μ) ≤ (2 * A) ^ p := by
  obtain ⟨M, hM, hm⟩ := tilted_centered_site_moment (n := n) p hK hB
  let C := C₀ ^ p * 2 ^ p * M
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨J₀, hJ₀, hsize⟩ := conditional_size_moment p hp hC
  refine ⟨J₀, hJ₀, ?_⟩
  intro X _ _ S o ι e b σ J A hg hσ hclip hJ hA P m μ _ hP hμ hdiag hmean q a
  let noise (y : S) (z : X × Fin n → ℝ) :=
    ‖(WithLp.toLp 2 fun j => z (ι y, j) - m (ι y, j) : Amb n)‖
  have hnoise (y : S) : Integrable (fun z => noise y z ^ p) μ ∧
      (∫ z, noise y z ^ p ∂μ) ≤ M :=
    hm P m μ hP hμ (fun j => (ι y, j)) (fun j => hdiag _)
  have hns (y : S) : Continuous (noise y) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      (continuous_apply (ι y, j)).sub continuous_const)).norm
  let f (y : S) (z : X × Fin n → ℝ) := C₀ * (noise y z + noise o z)
  have hf₀ (y : S) (z : X × Fin n → ℝ) : 0 ≤ f y z := by
    dsimp only [f, noise]
    positivity
  have hf (y : S) : Measurable (f y) := ((hns y).add (hns o)).measurable.const_mul _
  have hfm (y : S) : Integrable (fun z => f y z ^ p) μ ∧ (∫ z, f y z ^ p ∂μ) ≤ C := by
    obtain ⟨hi, hb⟩ := difference_moment μ (by omega : p ≠ 0) (noise y) (noise o)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (hnoise y).1 (hnoise o).1
      (hns y).aestronglyMeasurable (hns o).aestronglyMeasurable (hnoise y).2 (hnoise o).2
    simp only [f, mul_pow]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb (pow_nonneg hC₀ _)).trans_eq (by dsimp [C]; ring)
  have hq (y : S) : Measurable (fun z => (q z y : Amb n)) := by
    have heq : (fun z => (q z y : Amb n)) = fun z =>
        ambientChartReadout (spinNoise b) σ ((e : Amb n), z) (ι y) :=
      funext fun z => (congrFun (ambientChartReadout_agrees e hσ (hclip.trans_lt (by norm_num)) z)
        (ι y)).symm
    rw [heq]
    exact ((continuous_apply (ι y)).comp ((ambientChartReadout_smooth hσ
      (hclip.trans_lt (by norm_num))).continuous.comp
      (continuous_const.prodMk continuous_id))).measurable
  refine hsize o b J A hg hJ hA μ q f hq hf hf₀ hfm (fun y _ z => ?_)
  let u : Amb n := WithLp.toLp 2 fun j => z (ι y, j)
  let v : Amb n := WithLp.toLp 2 fun j => z (ι o, j)
  let U : Amb n := WithLp.toLp 2 fun j => m (ι y, j)
  let V : Amb n := WithLp.toLp 2 fun j => m (ι o, j)
  have H := hchart e (spinNoise b) σ hσ hclip u v
  have hUV : ‖u - v‖ ≤ ‖U - V‖ + (noise y z + noise o z) := by
    have he : u - v = (U - V) + ((u - U) - (v - V)) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  have hM' : C₀ * ‖U - V‖ ≤ (A - 1) * J * euclNorm (y.1 - o.1) ^ 2 := by
    let R := (A - 1) * J * euclNorm (y.1 - o.1) ^ 2
    have hJ' : 0 ≤ J := zero_le_one.trans (hJ₀.trans hJ)
    have hR : 0 ≤ R := by dsimp only [R]; positivity [sub_nonneg.mpr hA]
    have h := hmean y
    change ‖U - V‖ ≤ R / (C₀ + 1) at h
    have hd := (le_div_iff₀ (by positivity : 0 < C₀ + 1)).1 h
    nlinarith only [hd, norm_nonneg (U - V)]
  change ‖(spinChartReadAmbient e (spinNoise b) σ z (ι y) : Amb n) -
    spinChartReadAmbient e (spinNoise b) σ z (ι o)‖ ≤ _
  have H' := H.trans (mul_le_mul_of_nonneg_left hUV (mul_nonneg hC₀ (abs_nonneg _)))
  rw [abs_of_nonneg hg.le] at H'
  refine H'.trans ?_
  have h := mul_le_mul_of_nonneg_left hM' hg.le
  dsimp only [f]
  nlinarith only [h]

/-- At a fixed pole the centre displacement has order noise times the output size. -/
theorem chart_pole_second_moment {n : ℕ} {K B C₀ M : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M)
    (hchart : ∀ (e : Sph n) (g σ : ℝ), 0 < σ →
      |g| * (2 * σ ^ 20) ≤ 1 / 2 → ∀ x y : Amb n,
      let read := fun t : Amb n => (spinChartPoint e g σ
        (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
      ‖read x - read y‖ ≤ C₀ * |g| * ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [Fintype X] [DecidableEq X]
      (o : X) (e : Sph n) (g σ A : ℝ), 0 < g → 0 < σ →
      |g| * (2 * σ ^ 20) ≤ 1 / 2 → 1 ≤ A →
      ∀ (P : Matrix (X × Fin n) (X × Fin n) ℝ) (m : X × Fin n → ℝ)
      (μ : Measure (X × Fin n → ℝ)) [IsProbabilityMeasure μ],
      P.PosSemidef → μ ≤ ENNReal.ofReal B • gaussianCoords m P →
      (∀ x, P x x ≤ K) → ‖(WithLp.toLp 2 fun j => m (o, j) : Amb n)‖ ≤ M * A →
      let c := fun z => ‖(spinChartReadAmbient e g σ z o : Amb n) - e‖
      Integrable (fun z => c z ^ 2) μ ∧ (∫ z, c z ^ 2 ∂μ) ≤ C * (g * A) ^ 2 := by
  obtain ⟨T, hT, hm⟩ := tilted_centered_site_moment (n := n) 2 hK hB
  let C := 1 + 2 * C₀ ^ 2 * (M ^ 2 + T)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro X _ _ o e g σ A hg hσ hclip hA P m μ _ hP hμ hdiag hmean c
  let u : Amb n := WithLp.toLp 2 fun j => m (o,j)
  let ξ (z : X × Fin n → ℝ) : Amb n := WithLp.toLp 2 fun j => z (o,j) - m (o,j)
  obtain ⟨hi, hb⟩ := hm P m μ hP hμ (fun j => (o,j)) (fun j => hdiag _)
  have hcM : Continuous c := by
    have he : c = fun z => ‖ambientChartReadout g σ ((e : Amb n), z) o - e‖ := by
      funext z
      rw [congrFun (ambientChartReadout_agrees e hσ (hclip.trans_lt (by norm_num)) z) o]
      rfl
    rw [he]
    exact (((continuous_apply o).comp ((ambientChartReadout_smooth hσ
      (hclip.trans_lt (by norm_num))).continuous.comp
      (continuous_const.prodMk continuous_id))).sub continuous_const).norm
  have hbound (z : X × Fin n → ℝ) : c z ≤ C₀ * g * (M * A + ‖ξ z‖) := by
    let v : Amb n := WithLp.toLp 2 fun j => z (o,j)
    have H := hchart e g σ hσ hclip v 0
    have hzero : spinChartPoint e g σ (spinChartProject e (fun _ : Unit × Fin n => 0) ()) = e := by
      apply Subtype.ext
      rw [chartPoint_eq_clipped_graph e hσ (hclip.trans_lt (by norm_num))]
      have hz : spinChartProject e (fun _ : Unit × Fin n => 0) () = 0 := by
        apply Subtype.ext
        change spinProj (e : Amb n) (WithLp.toLp 2 (fun _ : Fin n => 0)) = 0
        rw [show (WithLp.toLp 2 (fun _ : Fin n => 0) : Amb n) = 0 from rfl]
        simp [spinProj]
      rw [hz]
      simp [spinGraphChart, spinChartClip]
    change ‖(spinChartReadAmbient e g σ z o : Amb n) -
        spinChartPoint e g σ (spinChartProject e (fun _ : Unit × Fin n => 0) ())‖ ≤
        C₀ * |g| * ‖v - 0‖ at H
    rw [hzero, sub_zero, abs_of_nonneg hg.le] at H
    have he : v = u + ξ z := by ext j; simp [v, u, ξ]
    refine H.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₀ hg.le))
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hmean le_rfl)
  let D := fun z => (2 * C₀ ^ 2 * g ^ 2) * ((M * A) ^ 2 + ‖ξ z‖ ^ 2)
  have hD : Integrable D μ := ((integrable_const _).add hi).const_mul _
  have hle (z : X × Fin n → ℝ) : c z ^ 2 ≤ D z := by
    have H := pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2
    have H' := add_pow_le (mul_nonneg hM (zero_le_one.trans hA)) (norm_nonneg (ξ z)) 2
    dsimp only [D]
    rw [mul_pow, mul_pow] at H
    exact H.trans ((mul_le_mul_of_nonneg_left H' (by positivity)).trans_eq (by ring))
  have hci : Integrable (fun z => c z ^ 2) μ :=
    hD.mono' (hcM.pow 2).aestronglyMeasurable (ae_of_all μ fun z => by
      change ‖c z ^ 2‖ ≤ D z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle z)
  refine ⟨hci, (integral_mono hci hD hle).trans ?_⟩
  unfold D
  rw [integral_const_mul, integral_add (integrable_const _) hi]
  simp only [integral_const, probReal_univ, one_smul]
  have hA₂ : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hh : (M * A) ^ 2 + (∫ z, ‖ξ z‖ ^ 2 ∂μ) ≤ (M ^ 2 + T) * A ^ 2 := by
    change (∫ z, ‖ξ z‖ ^ 2 ∂μ) ≤ T at hb
    have H := (mul_le_mul_of_nonneg_left hA₂ hT.le)
    nlinarith only [hb, H]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  dsimp only [C]
  have H : 0 ≤ g ^ 2 * A ^ 2 := by positivity
  nlinarith only [H]

end SigmaModel.SpinContraction
