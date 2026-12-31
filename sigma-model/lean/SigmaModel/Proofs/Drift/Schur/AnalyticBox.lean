module

public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Uniqueness of the alias expressions on a complex box

A real Fourier identity in L2317–L2320 or L2334 continues to the smaller
complex box on which the covariance symbol and the alias trial are analytic.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftSchur

open FreeStep

@[expose] def aliasBox (r b : ℝ) : Set (Fin 2 → ℂ) :=
  {p | (∀ i, |(p i).re| < r) ∧ ∀ i, |(p i).im| < b}

private def rectangle (r b : ℝ) : Set ℂ :=
  {z | |z.re| < r ∧ |z.im| < b}

private theorem rectangle_convex (r b : ℝ) : Convex ℝ (rectangle r b) := by
  have he : rectangle r b =
      Complex.reCLM.toLinearMap ⁻¹' Set.Ioo (-r) r ∩
        Complex.imCLM.toLinearMap ⁻¹' Set.Ioo (-b) b := by
    ext z
    simp [rectangle, abs_lt]
  rw [he]
  exact ((convex_Ioo (-r) r).linear_preimage _).inter ((convex_Ioo (-b) b).linear_preimage _)

private theorem rectangle_open (r b : ℝ) : IsOpen (rectangle r b) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

private theorem eqOn_rectangle {r b : ℝ} (hr : 0 < r) (hb : 0 < b) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (rectangle r b)) (hg : DifferentiableOn ℂ g (rectangle r b))
    (he : ∀ x : ℝ, |x| < r → f x = g x) : Set.EqOn f g (rectangle r b) := by
  have hmap : Set.MapsTo (fun x : ℝ => (x : ℂ)) ({0}ᶜ : Set ℝ) ({0}ᶜ : Set ℂ) := by
    intro x hx
    simpa using hx
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 0)).tendsto_nhdsWithin hmap
  have hreal : ∀ᶠ x : ℝ in 𝓝[≠] 0, f x = g x := by
    have hh : ∀ᶠ x : ℝ in 𝓝 0, |x| < r := by
      exact Metric.eventually_nhds_iff.mpr ⟨r, hr, by simp⟩
    exact (hh.filter_mono nhdsWithin_le_nhds).mono he
  have hzero : (0 : ℂ) ∈ rectangle r b := by simpa [rectangle] using And.intro hr hb
  exact (hf.analyticOnNhd (rectangle_open r b)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (rectangle_open r b)) (rectangle_convex r b).isPreconnected hzero
    (ht.frequently hreal.frequently)

private theorem pair_mem_box {r b : ℝ} {z w : ℂ}
    (hz : z ∈ rectangle r b) (hw : w ∈ rectangle r b) :
    ![z, w] ∈ aliasBox r b := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact hz.1
    · exact hw.1
  · fin_cases i
    · exact hz.2
    · exact hw.2

private theorem pair_slice_differentiable_left (w : ℂ) :
    Differentiable ℂ (fun z : ℂ => (![(z : ℂ), w] : Fin 2 → ℂ)) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const w

private theorem pair_slice_differentiable_right (z : ℂ) :
    Differentiable ℂ (fun w : ℂ => (![z, (w : ℂ)] : Fin 2 → ℂ)) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_const z
  · exact differentiable_id

theorem aliasBox_identity {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    {f g : (Fin 2 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (aliasBox r b))
    (hg : DifferentiableOn ℂ g (aliasBox r b))
    (he : ∀ x : Fin 2 → ℝ, (∀ i, |x i| < r) → f (realMomentum x) = g (realMomentum x)) :
    Set.EqOn f g (aliasBox r b) := by
  have hreal (x : ℝ) (hx : |x| < r) : (x : ℂ) ∈ rectangle r b := by
    simpa [rectangle] using And.intro hx hb
  have left (y : ℝ) (hy : |y| < r) :
      ∀ z ∈ rectangle r b, f ![z, (y : ℂ)] = g ![z, (y : ℂ)] := by
    refine eqOn_rectangle hr hb
      (hf.comp (pair_slice_differentiable_left y).differentiableOn
        (fun z hz => pair_mem_box hz (hreal y hy)))
      (hg.comp (pair_slice_differentiable_left y).differentiableOn
        (fun z hz => pair_mem_box hz (hreal y hy))) ?_
    intro x hx
    have hm (i : Fin 2) : |(![x, y] : Fin 2 → ℝ) i| < r := by
      fin_cases i
      · exact hx
      · exact hy
    have hh := he ![x, y] hm
    have hp : realMomentum ![x, y] = ![(x : ℂ), (y : ℂ)] := by
      funext i
      fin_cases i <;> rfl
    rwa [hp] at hh
  intro p hp
  have h₀ : p 0 ∈ rectangle r b := ⟨hp.1 0, hp.2 0⟩
  have h₁ : p 1 ∈ rectangle r b := ⟨hp.1 1, hp.2 1⟩
  have hr' := eqOn_rectangle hr hb
    (hf.comp (pair_slice_differentiable_right (p 0)).differentiableOn
      (fun z hz => pair_mem_box h₀ hz))
    (hg.comp (pair_slice_differentiable_right (p 0)).differentiableOn
      (fun z hz => pair_mem_box h₀ hz))
    (fun x hx => left x hx (p 0) h₀) h₁
  have hp' : ![p 0, p 1] = p := by funext i; fin_cases i <;> rfl
  change f ![p 0, p 1] = g ![p 0, p 1] at hr'
  rwa [hp'] at hr'

private theorem norm_sub_realMomentum (p : Fin 2 → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ i, |(p i).im| ≤ b) :
    ‖p - realMomentum (fun i => (p i).re)‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro i
  have he : (p i - (p i).re : ℂ) = ((p i).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simpa only [Pi.sub_apply, realMomentum, he, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs] using hp i

theorem aliasDenominatorLower (b B m : ℝ) (hb : 0 < b) (hB : 0 < B) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ c < b ∧ ∀ {D : (Fin 2 → ℂ) → ℂ},
      DifferentiableOn ℂ D (aliasBox 4 b) →
      (∀ p ∈ aliasBox 4 b, ‖D p‖ ≤ B) →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| < 7 / 2) → m ≤ ‖D (realMomentum p)‖) →
      ∀ p ∈ aliasBox (7 / 2) c, m / 2 ≤ ‖D p‖ := by
  let d := min (b / 2) (1 / 4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdc : d ≤ b / 2 := min_le_left _ _
  let c := min (d / 2) ((m / 2) * d / (2 * B))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, by have := min_le_left (d / 2) ((m / 2) * d / (2 * B)); linarith, ?_⟩
  intro D hD hbound hlo p hp
  let x := realMomentum (fun i => (p i).re)
  have hx : x ∈ aliasBox 4 b :=
    ⟨fun i => (hp.1 i).trans (by norm_num), fun i => by simpa [x, realMomentum] using hb⟩
  have hball : Metric.ball x d ⊆ aliasBox 4 b := by
    intro z hz
    have hnorm : ‖z - x‖ < d := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hval (i : Fin 2) : ‖(z - x) i‖ < d := (norm_le_pi_norm _ _).trans_lt hnorm
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hre := (Complex.abs_re_le_norm _).trans_lt (hval i)
      simp only [Pi.sub_apply, Complex.sub_re, x, realMomentum, Complex.ofReal_re] at hre
      calc
        _ = |(z i).re - (p i).re + (p i).re| := by rw [sub_add_cancel]
        _ ≤ |(z i).re - (p i).re| + |(p i).re| := abs_add_le _ _
        _ < 4 := by linarith [hp.1 i, min_le_right (b / 2) (1 / 4)]
    · have him := (Complex.abs_im_le_norm _).trans_lt (hval i)
      simp only [Pi.sub_apply, Complex.sub_im, x, realMomentum, Complex.ofReal_im, sub_zero] at him
      exact him.trans (hdc.trans_lt (by linarith))
  have hmap :
      Set.MapsTo D (Metric.ball x d) (Metric.closedBall (D x) (2 * B)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hbound z (hball hz), hbound x hx])
  have hpdist : ‖p - x‖ ≤ c := norm_sub_realMomentum p hc.le fun i => (hp.2 i).le
  have hpball : p ∈ Metric.ball x d := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hpdist.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have ht := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hD.mono hball) hmap hpball
  rw [dist_eq_norm, dist_eq_norm] at ht
  have hsmall : ‖D p - D x‖ ≤ m / 2 := by
    calc
      _ ≤ 2 * B / d * ‖p - x‖ := ht
      _ ≤ 2 * B / d * ((m / 2) * d / (2 * B)) := mul_le_mul_of_nonneg_left
        (hpdist.trans (min_le_right _ _)) (by positivity)
      _ = _ := by field_simp
  have htri := norm_sub_le (D p) (D p - D x)
  rw [sub_sub_cancel] at htri
  have hlow := hlo (fun i => (p i).re) hp.1
  change m ≤ ‖D x‖ at hlow
  linarith only [htri, hlow, hsmall]

end SigmaModel.DriftSchur
