module

public import KPZ.Statements.Sec09b.Local
public import KPZ.Statements.Sec09b.Tilt
import KPZ.Proofs.Sec09b.Decorrelation.Average
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Lemma 9.23: an abrupt translation decorrelates on average

The two input statements
give the local approximations and the energy estimate. Young's inequality
controls the replacement error, and the localized covariance is integrated
over shifts using the area of the overlap disks.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

open Decorrelation

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ}

private def squareMean (P : Measure Ω) (f : Ω → ℝ) : ℝ := ∫ ω, f ω ^ 2 ∂P

omit [IsProbabilityMeasure P] in
private theorem abs_integral_mul_le_weighted {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) {δ : ℝ} (hδ : 0 < δ) :
    |∫ ω, f ω * g ω ∂P| ≤ (δ * squareMean P f + δ⁻¹ * squareMean P g) / 2 := by
  refine abs_integral_le_integral_abs.trans ?_
  have hi : Integrable (fun ω => (δ * f ω ^ 2 + δ⁻¹ * g ω ^ 2) / 2) P :=
    (((integrable_sq hf).const_mul δ).add ((integrable_sq hg).const_mul δ⁻¹)).div_const (2 : ℝ)
  have he (ω : Ω) : |f ω * g ω| ≤ (δ * f ω ^ 2 + δ⁻¹ * g ω ^ 2) / 2 := by
    rw [abs_mul]
    have hω := two_mul_le_add_mul_sq (a := |f ω|) (b := |g ω|) hδ
    rw [sq_abs, sq_abs] at hω
    linarith only [hω]
  have h := integral_mono (show Integrable (fun ω => |f ω * g ω|) P from
      (hf.integrable_mul hg).abs) hi he
  rwa [integral_div, integral_add ((integrable_sq hf).const_mul δ)
    ((integrable_sq hg).const_mul δ⁻¹), integral_const_mul, integral_const_mul] at h

omit [IsProbabilityMeasure P] in
private theorem squareMean_sub_bound {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    squareMean P g ≤ 2 * squareMean P f + 2 * squareMean P (f - g) := by
  have he (ω : Ω) : g ω ^ 2 ≤ 2 * f ω ^ 2 + 2 * (f - g) ω ^ 2 := by
    rw [Pi.sub_apply]
    nlinarith only [sq_nonneg (2 * f ω - g ω)]
  have hi₁ := (integrable_sq hf).const_mul (2 : ℝ)
  have hi₂ := (integrable_sq (hf.sub hg)).const_mul (2 : ℝ)
  have h := integral_mono (integrable_sq hg) (show Integrable
    (fun ω => 2 * f ω ^ 2 + 2 * (f - g) ω ^ 2) P from hi₁.add hi₂) he
  unfold squareMean
  rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul] at h
  exact h

private theorem correlation_difference {f g : Config → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (a b : ℝ)
    (hF : MemLp (f ∘ noiseConfig ξ) 2 P) (hG : MemLp (g ∘ noiseConfig ξ) 2 P)
    {δ : ℝ} (hδ : 0 < δ) (x : Plane) :
    |correlation P ξ a b f x - correlation P ξ a b g x| ≤
      δ * (squareMean P (f ∘ noiseConfig ξ) + squareMean P (g ∘ noiseConfig ξ)) / 2 +
        δ⁻¹ * squareMean P ((f - g) ∘ noiseConfig ξ) := by
  let F := f ∘ noiseConfig ξ
  let G := g ∘ noiseConfig ξ
  let TF := f ∘ translate a b x ∘ noiseConfig ξ
  let TG := g ∘ translate a b x ∘ noiseConfig ξ
  have hTF : MemLp TF 2 P := memLp_translate hf hξ a b x hF
  have hTG : MemLp TG 2 P := memLp_translate hg hξ a b x hG
  have h₁ : Integrable (fun ω => TF ω * (F - G) ω) P := hTF.integrable_mul (hF.sub hG)
  have h₂ : Integrable (fun ω => G ω * (TF - TG) ω) P := hG.integrable_mul (hTF.sub hTG)
  have he : correlation P ξ a b f x - correlation P ξ a b g x =
      (∫ ω, TF ω * (F - G) ω ∂P) + (∫ ω, G ω * (TF - TG) ω ∂P) := by
    rw [← integral_add h₁ h₂]
    unfold correlation
    change (∫ ω, F ω * TF ω ∂P) - (∫ ω, G ω * TG ω ∂P) = _
    have hiF : Integrable (fun ω => F ω * TF ω) P := hF.integrable_mul hTF
    have hiG : Integrable (fun ω => G ω * TG ω) P := hG.integrable_mul hTG
    rw [← integral_sub hiF hiG]
    apply integral_congr_ae
    exact .of_forall fun ω => by simp only [Pi.sub_apply]; ring
  have hs₁ : squareMean P TF = squareMean P F := integral_translate (hf.pow_const 2) hξ a b x
  have hs₂ : squareMean P (TF - TG) = squareMean P (F - G) :=
    integral_translate ((hf.sub hg).pow_const 2) hξ a b x
  rw [he]
  refine (abs_add_le ..).trans ?_
  have hbound := add_le_add (abs_integral_mul_le_weighted hTF (hF.sub hG) hδ)
    (abs_integral_mul_le_weighted hG (hTF.sub hTG) hδ)
  rw [hs₁, hs₂] at hbound
  refine hbound.trans_eq ?_
  change (δ * squareMean P F + δ⁻¹ * squareMean P (F - G)) / 2 +
      (δ * squareMean P G + δ⁻¹ * squareMean P (F - G)) / 2 =
        δ * (squareMean P F + squareMean P G) / 2 + δ⁻¹ * squareMean P (F - G)
  ring

private theorem normalized_average_bound {f g : Config → ℝ}
    {a b ρ D L : ℝ} (hρ : 0 < ρ) (hf : Measurable f) (hg : Measurable g)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hF : MemLp (f ∘ noiseConfig ξ) 2 P)
    (hG : MemLp (g ∘ noiseConfig ξ) 2 P)
    (hD : ∀ x, |correlation P ξ a b f x - correlation P ξ a b g x| ≤ D)
    (hL : (∫ x in Metric.closedBall (0 : Plane) ρ, |correlation P ξ a b g x|) ≤ L) :
    |(Real.pi * ρ ^ 2)⁻¹ * (∫ x in Metric.closedBall (0 : Plane) ρ, correlation P ξ a b f x)| ≤
      D + (Real.pi * ρ ^ 2)⁻¹ * L := by
  let μ := (volume : Measure Plane).restrict (Metric.closedBall 0 ρ)
  let : IsFiniteMeasure μ := ball_finite ρ
  have hv : 0 < Real.pi * ρ ^ 2 := by positivity
  have hfi : Integrable (fun x => |correlation P ξ a b f x|) μ :=
    (integrableOn_correlation hf hξ a b hF ρ).abs
  have hgi : Integrable (fun x => |correlation P ξ a b g x|) μ :=
    (integrableOn_correlation hg hξ a b hG ρ).abs
  have hpt (x : Plane) : |correlation P ξ a b f x| ≤ D + |correlation P ξ a b g x| := by
    calc
      _ = |(correlation P ξ a b f x - correlation P ξ a b g x) + correlation P ξ a b g x| :=
        congrArg abs (sub_add_cancel _ _).symm
      _ ≤ _ := (abs_add_le ..).trans (add_le_add (hD x) le_rfl)
  have hi := integral_mono hfi (show Integrable (fun x => D + |correlation P ξ a b g x|) μ
    from (integrable_const D).add hgi) hpt
  rw [integral_add (integrable_const D) hgi] at hi
  change _ ≤ (∫ _ in Metric.closedBall (0 : Plane) ρ, D) +
    ∫ x in Metric.closedBall (0 : Plane) ρ, |correlation P ξ a b g x| at hi
  rw [setIntegral_const, disk_volume_real 0 hρ.le, smul_eq_mul] at hi
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le)]
  calc
    _ ≤ (Real.pi * ρ ^ 2)⁻¹ * (Real.pi * ρ ^ 2 * D + L) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
        (hi.trans (add_le_add le_rfl hL))) (inv_nonneg.mpr hv.le)
    _ = _ := by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]

private theorem centered_memLp {a b : ℝ} {g : Config → ℝ} (hg : Measurable g)
    (hξ : IsWhiteNoise ⊤ ξ P) (hG : MemLp (g ∘ noiseConfig ξ) 2 P) :
    MemLp (centered P ξ a b g ∘ noiseConfig ξ) 2 P := by
  have he := center_ae_slabEffect hξ a b hg (hG.integrable one_le_two)
  exact (hG.sub (hG.condExp (m := offSlabSigma ξ a b) one_le_two)).ae_eq he.symm

/-- Lemma 9.23, from the local approximation and the interval energy bound. -/
public theorem abruptTranslationDecorrelates_of (h1 : IntervalEffectLocal.Stmt)
    (h2 : IntervalEffectBound.Stmt) : AbruptTranslationDecorrelates.Stmt := by
  intro η C₀ hC₀ ε hε
  obtain ⟨C, Cp, hbound⟩ := h2 η C₀ hC₀
  let C₁ := max 1 C
  let C₂ := 2 * (C₁ + 1)
  have hC₁ : 1 ≤ C₁ := le_max_left _ _
  have hC₂ : 0 < C₂ := by dsimp [C₂]; linarith only [hC₁]
  let δ := ε / (2 * (C₁ + C₂))
  have hδ : 0 < δ := div_pos hε (by linarith only [hC₁, hC₂])
  let ε' := min 1 (ε * δ / 4)
  have hε' : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'₁ : ε' ≤ 1 := min_le_left _ _
  have hε'₂ : ε' ≤ ε * δ / 4 := min_le_right _ _
  obtain ⟨K, s₀, hlocal⟩ := h1 η C₀ hC₀ ε' hε'
  let q := 8 * (K : ℝ) ^ 4 * C₂ / ε
  have hq : 0 ≤ q := by positivity
  let M := 1 + q
  have hM : 0 < M := by dsimp [M]; linarith only [hq]
  have hMbound : (4 * (K : ℝ) ^ 4 / M ^ 2) * C₂ ≤ ε / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hM)).2
    have hqM : q ≤ M ^ 2 := by dsimp [M]; nlinarith only [hq, sq_nonneg q]
    have h := mul_le_mul_of_nonneg_left hqM hε.le
    have he : ε * q = 8 * (K : ℝ) ^ 4 * C₂ := by dsimp [q]; field_simp
    rw [he] at h
    linarith only [h]
  refine ⟨M, max s₀ 4, hM, ?_⟩
  intro Ω _ P _ ξ hξ d v hdv s hs n hn t A ρ f Tf corr
  have hs₄ : 4 ≤ s := (le_max_right s₀ 4).trans hs
  have hs₀ : s₀ ≤ s := (le_max_left s₀ 4).trans hs
  obtain ⟨c, g, hloc, herr⟩ := hlocal Ω P ξ hξ d v hdv s hs₀ n hn
  obtain ⟨_, _, henergy⟩ := (hbound Ω P ξ hξ d v hdv).1 s hs₄ n hn
  let a (j : ℕ) := (j : ℝ) * s
  let b (j : ℕ) := (j + 1 : ℝ) * s
  let r := growthRadius η d v P ξ s
  have hA : 0 < A := by
    change 0 < 1 + Real.sqrt _
    positivity
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith only [hs₄]) hA)
  have hρ : 0 < ρ := mul_pos hM hr
  have ht : 2 ≤ t := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    change 2 ≤ (n : ℝ) * s
    exact (by linarith only [hs₄] : (2 : ℝ) ≤ s).trans
      (le_mul_of_one_le_left (by linarith only [hs₄]) hn')
  obtain ⟨H, hHm, hHeight⟩ := exists_heightConfig η hdv.d_pos hdv.v_pos.le ht
  have hH {ζ : NoiseSpace ⊤ → Ω → ℝ} (hζ : IsWhiteNoise ⊤ ζ P) :
      MemLp (H ∘ noiseConfig ζ) 2 P := by
    have hh := Foundations.twoEndedIntegrable η d v ⊤ hdv.d_pos hdv.v_pos.le le_top
      Ω P ζ hζ 0 t (by simpa only [zero_add] using ht) 0 0 2 (by norm_num)
    exact hh.ae_eq (hHeight hζ)
  let u (j : ℕ) := centered P ξ (a j) (b j) H
  let w (j : ℕ) := centered P ξ (a j) (b j) (g j)
  have hu (j : ℕ) : MemLp (u j ∘ noiseConfig ξ) 2 P :=
    centered_memLp hHm hξ.toIsWhiteNoise (hH hξ.toIsWhiteNoise)
  have hw (j : ℕ) (hj : j < n) : MemLp (w j ∘ noiseConfig ξ) 2 P :=
    centered_memLp (hloc j hj).2.1 hξ.toIsWhiteNoise (hloc j hj).2.2.2.2
  have hum (j : ℕ) : Measurable (u j) :=
    measurable_centered hξ.toIsWhiteNoise _ _ hHm
  have hwm (j : ℕ) (hj : j < n) : Measurable (w j) :=
    measurable_centered hξ.toIsWhiteNoise _ _ (hloc j hj).2.1
  have hue (j : ℕ) : u j ∘ noiseConfig ξ =ᵐ[P] f j := by
    have he := center_ae_slabEffect hξ.toIsWhiteNoise (a j) (b j) hHm
      ((hH hξ.toIsWhiteNoise).integrable one_le_two)
    exact he.trans (slabEffect_congr_ae ξ (a j) (b j) (hHeight hξ.toIsWhiteNoise).symm)
  have hwe (j : ℕ) (hj : j < n) : w j ∘ noiseConfig ξ =ᵐ[P]
      slabEffect P ξ (a j) (b j) (g j ∘ noiseConfig ξ) :=
    center_ae_slabEffect hξ.toIsWhiteNoise (a j) (b j) (hloc j hj).2.1
      ((hloc j hj).2.2.2.2.integrable one_le_two)
  have hcEq (j : ℕ) : correlation P ξ (a j) (b j) (u j) = corr j := by
    funext x
    have hζ := (regular_abruptShift hξ (a j) (b j) x).toIsWhiteNoise
    have he := ae_centered_abruptShift hξ (a j) (b j) x hHm ((hH hζ).integrable one_le_two)
    have hte : u j ∘ noiseConfig (abruptShift ξ (a j) (b j) x) =ᵐ[P] Tf j x :=
      he.trans (slabEffect_congr_ae ξ (a j) (b j) (hHeight hζ).symm)
    apply integral_congr_ae
    filter_upwards [hue j, hte] with ω h₁ h₂
    exact congrArg₂ (· * ·) h₁ h₂
  constructor
  · intro j _
    rw [← hcEq j]
    exact integrableOn_correlation (hum j) hξ _ _ (hu j) ρ
  let N := (n : ℝ) * A ^ 2
  have hN : 0 ≤ N := by positivity
  let Ef (j : ℕ) := squareMean P (u j ∘ noiseConfig ξ)
  let Eg (j : ℕ) := squareMean P (w j ∘ noiseConfig ξ)
  let Ee (j : ℕ) := squareMean P ((u j - w j) ∘ noiseConfig ξ)
  have hfSum : ∑ j ∈ Finset.range n, Ef j ≤ C₁ * N := by
    have he (j : ℕ) : Ef j = ∫ ω, f j ω ^ 2 ∂P := by
      exact integral_congr_ae ((hue j).mono fun _ hw => congrArg (· ^ 2) hw)
    simp_rw [he]
    change partitionEnergy P ξ (twoEndedHeight η d v ξ 0 t 0 0) s n ≤ C₁ * N
    exact henergy.trans (by
      change C * (n : ℝ) * A ^ 2 ≤ C₁ * ((n : ℝ) * A ^ 2)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN)
  have heSum : ∑ j ∈ Finset.range n, Ee j ≤ ε' * N := by
    have he (j : ℕ) (hj : j ∈ Finset.range n) :
        Ee j = ∫ ω, (f j ω - slabEffect P ξ (a j) (b j) (g j ∘ noiseConfig ξ) ω) ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hue j, hwe j (Finset.mem_range.1 hj)] with ω h₁ h₂
      exact congrArg (· ^ 2) (congrArg₂ (· - ·) h₁ h₂)
    rw [Finset.sum_congr rfl he]
    exact herr.trans_eq (by dsimp only [N]; ring)
  have hgSum : ∑ j ∈ Finset.range n, Eg j ≤ C₂ * N := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, (2 * Ef j + 2 * Ee j) :=
        Finset.sum_le_sum fun j hj => squareMean_sub_bound (hu j) (hw j (Finset.mem_range.1 hj))
      _ = 2 * (∑ j ∈ Finset.range n, Ef j) + 2 * (∑ j ∈ Finset.range n, Ee j) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (C₁ * N) + 2 * (1 * N) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hfSum (by norm_num))
          (mul_le_mul_of_nonneg_left (heSum.trans (mul_le_mul_of_nonneg_right hε'₁ hN)) (by norm_num))
      _ = _ := by dsimp only [C₂]; ring
  let β := 4 * (K : ℝ) ^ 4 / M ^ 2
  have hβ : 0 ≤ β := by positivity
  have hscale : (Real.pi * ρ ^ 2)⁻¹ * ((K : ℝ) ^ 2 * (Real.pi * (2 * (K * r)) ^ 2)) = β := by
    change (Real.pi * (M * r) ^ 2)⁻¹ * ((K : ℝ) ^ 2 * (Real.pi * (2 * (K * r)) ^ 2)) = _
    dsimp only [β]
    field_simp [Real.pi_pos.ne', hM.ne', hr.ne']
    ring
  have hstep (j : ℕ) (hj : j ∈ Finset.range n) :
      |(Real.pi * ρ ^ 2)⁻¹ * (∫ x in Metric.closedBall (0 : Plane) ρ, corr j x)| ≤
        δ / 2 * (Ef j + Eg j) + δ⁻¹ * Ee j + β * Eg j := by
    have hj' := Finset.mem_range.1 hj
    obtain ⟨hcj, hgj, hcoff, hgloc, hmem⟩ := hloc j hj'
    rw [← hcEq j]
    have hbnd := normalized_average_bound hρ (hum j) (hwm j hj') hξ (hu j) (hw j hj')
      (correlation_difference (hum j) (hwm j hj') hξ (a j) (b j) (hu j) (hw j hj') hδ)
      (localized_average (R := K * r) (by positivity) ρ hcj hgj hcoff hgloc hξ
        (hmem.integrable one_le_two) (hw j hj'))
    refine hbnd.trans_eq ?_
    change δ * (Ef j + Eg j) / 2 + δ⁻¹ * Ee j +
      (Real.pi * ρ ^ 2)⁻¹ * (((K : ℝ) ^ 2 * (Real.pi * (2 * (K * r)) ^ 2)) * Eg j) = _
    rw [← mul_assoc, hscale]
    ring
  have hδscale : δ / 2 * (C₁ + C₂) = ε / 4 := by
    dsimp only [δ]
    field_simp [show C₁ + C₂ ≠ 0 by linarith only [hC₁, hC₂]]
    ring
  have hεscale : δ⁻¹ * ε' ≤ ε / 4 := by
    calc
      _ ≤ δ⁻¹ * (ε * δ / 4) := mul_le_mul_of_nonneg_left hε'₂ (inv_nonneg.mpr hδ.le)
      _ = _ := by field_simp [hδ.ne']
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        |(Real.pi * ρ ^ 2)⁻¹ * (∫ x in Metric.closedBall (0 : Plane) ρ, corr j x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, (δ / 2 * (Ef j + Eg j) + δ⁻¹ * Ee j + β * Eg j) :=
      Finset.sum_le_sum hstep
    _ = δ / 2 * ((∑ j ∈ Finset.range n, Ef j) + (∑ j ∈ Finset.range n, Eg j)) +
        δ⁻¹ * (∑ j ∈ Finset.range n, Ee j) + β * (∑ j ∈ Finset.range n, Eg j) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ δ / 2 * (C₁ * N + C₂ * N) + δ⁻¹ * (ε' * N) + β * (C₂ * N) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hfSum hgSum) (by positivity))
        (mul_le_mul_of_nonneg_left heSum (inv_nonneg.mpr hδ.le)))
        (mul_le_mul_of_nonneg_left hgSum hβ)
    _ = (ε / 4 + δ⁻¹ * ε' + β * C₂) * N := by
      rw [← add_mul, ← mul_assoc, hδscale]
      ring
    _ ≤ (ε / 4 + ε / 4 + ε / 2) * N :=
      mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hεscale) hMbound) hN
    _ = ε * n * A ^ 2 := by dsimp only [N]; ring

end

end KPZ
