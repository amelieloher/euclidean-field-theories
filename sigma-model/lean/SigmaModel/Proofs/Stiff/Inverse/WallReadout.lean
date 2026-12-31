module

public import SigmaModel.Proofs.Stiff.Inverse.SiteVariation
public import SigmaModel.Proofs.Stiff.Inverse.SiteWall
public import SigmaModel.Proofs.Stiff.Inverse.WallProfile
public import SigmaModel.Proofs.Stiff.Inverse.TailMoment

/-!
# ConditionalInverse: the mixed wall source is supported away from the regular minimum
P2:L2540, P2:L2559–2562 and P2:L2577.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff ConditionalInterpolation MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

private theorem chord_nonneg {d : ℕ} (χ : PassProfile (1/4) (1/2)) {v : Amb d}
    (hv : ‖v‖ ≤ 1/8) (u : Amb d) : 0 ≤ chordFn χ v u := by
  have hd : Differentiable ℝ (chordFn χ v) :=
    (chord_polyJets (χ := χ) (v := v)).1.differentiable (by simp)
  have h := convex_gradient hd chord_convex v u
  rwa [chord_at_centre hv, chord_fderiv_centre hv, add_zero] at h

private theorem siteProfile_flat {D : Tests} (ht : D.Valid)
    (pen : PassProfile (2*D.σ^2) (4*D.σ^2)) (wall : PassProfile 1 2)
    {m : ℕ} {b s : ℝ} (hs : s < min (D.kpen*D.δ) (D.σ^2/2)) :
    let f := fun s => penExtension D pen s + wallApprox D wall m s / b
    deriv f s = 0 ∧ deriv (deriv f) s = 0 := by
  let f := fun s => penExtension D pen s + wallApprox D wall m s / b
  have hz : f =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hs] with t ht'
    obtain ⟨hp, hw⟩ := site_profiles_zero ht pen wall m ht'
    simp [f, hp, hw]
  exact ⟨by rw [hz.deriv_eq, deriv_const], by rw [hz.deriv.deriv_eq]; simp⟩

/-- A uniform majorant for the mixed source, with support given by a single site deviation. -/
theorem site_mixed_majorant {D : Tests} {d : ℕ} (ht : D.Valid)
    (pen : PassProfile (2*D.σ^2) (4*D.σ^2)) (wall : PassProfile 1 2)
    (χ : PassProfile (1/4) (1/2)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ m ≥ N₀, ∀ b : ℝ, 1 ≤ b →
      ∀ {v zstar : Amb d}, ‖v‖ ≤ 1/8 → ‖zstar‖ ≤ 1/64 →
      D.σ ≤ 1/100 → Real.sqrt (D.kpen*D.δ) ≤ D.σ/8 →
      ‖zstar-v‖ ≤ Real.sqrt (D.kpen*D.δ)/8 →
      ∀ (u v' h : Amb d),
      let f := fun s => penExtension D pen s + wallApprox D wall m s / b
      let F := fun u => deriv f (chordFn χ v u) * chordVariation χ v v' u
      let A := {u : Amb d | Real.sqrt (D.kpen*D.δ)/8 < ‖u-zstar‖}
      |fderiv ℝ F u h| ≤
        A.indicator (fun _ => 1) u *
          (C * (1+wallApprox D wall m (chordFn χ v u))^3 *
            (1+‖u‖)^3 * ‖v'‖ * ‖h‖) := by
  obtain ⟨N₀, hN₀, C, hC, hprof⟩ := siteProfile_derivs ht pen wall
  refine ⟨N₀, hN₀, 12*C, by positivity, ?_⟩
  intro m hm b hb v zstar hv hzstar hσ hδ hclose u v' h
  obtain ⟨hf, hd⟩ := hprof m hm b hb
  let s := chordFn χ v u
  let f := fun s => penExtension D pen s + wallApprox D wall m s / b
  let A := {u : Amb d | Real.sqrt (D.kpen*D.δ)/8 < ‖u-zstar‖}
  have hbound := siteVariation_deriv_bound (χ := χ) f
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)) v v' u h hv
  change _ ≤ A.indicator (fun _ => 1) u * _
  by_cases hu : u ∈ A
  · rw [Set.indicator_of_mem hu, one_mul]
    have hs : 0 ≤ s := chord_nonneg χ hv u
    obtain ⟨h1, h2⟩ := hd s hs
    have hp : 1 ≤ 1+wallApprox D wall m s := le_add_of_nonneg_right (by
      rw [wallApprox_eq_ramp]
      exact (wall_hump ht wall m).ramp_nonneg _)
    refine hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (norm_nonneg _)) (norm_nonneg _))
    have h1' := h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp (by decide : 2 ≤ 3)) hC.le)
    have hh := add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num : 0 ≤ (9 : ℝ)))
      (mul_le_mul_of_nonneg_left h1' (by norm_num : 0 ≤ (3 : ℝ)))
    refine hh.trans_eq ?_
    dsimp only [s]
    ring
  · have hz : ‖u-zstar‖ ≤ Real.sqrt (D.kpen*D.δ)/8 := le_of_not_gt hu
    have hflat := radialChord_inside_flat ht χ hσ hδ hzstar hclose hz
    rw [radialChord_eq] at hflat
    obtain ⟨h1, h2⟩ := siteProfile_flat ht pen wall (m := m) (b := b) hflat
    change deriv f s = 0 at h1
    change deriv (deriv f) s = 0 at h2
    have : 9 * |deriv (deriv f) s| + 3 * |deriv f s| = 0 := by rw [h1, h2]; simp
    change _ ≤ A.indicator (fun _ => 1) u * _
    rw [Set.indicator_of_notMem hu, zero_mul]
    exact hbound.trans_eq (by rw [this]; simp)

/-- Polynomial majorants of degree three in two factors require only their twelfth-p moments. -/
theorem product_cube_moment {X : Type} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0} (hp : 0 < p) {f g : X → ℝ} (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z)
    (hf : MemLp f ((12*p : ℝ≥0) : ℝ≥0∞) μ) (hg : MemLp g ((12*p : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (fun z => f z ^ 3 * g z ^ 3) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (2*p) (fun z => f z ^ 3 * g z ^ 3) ≤
        euclidLp μ (12*p) f ^ 3 * euclidLp μ (12*p) g ^ 3 := by
  let q : ℝ≥0 := 2*p
  have hq : 0 < q := mul_pos (by norm_num) hp
  have h12 : (3 : ℝ≥0)*(2*q) = 12*p := by dsimp only [q]; ring
  have hf' : MemLp f ((((3 : ℕ) : ℝ≥0)*(2*q) : ℝ≥0) : ℝ≥0∞) μ := by
    change MemLp f (((3 : ℝ≥0)*(2*q) : ℝ≥0) : ℝ≥0∞) μ
    rwa [h12]
  have hg' : MemLp g ((((3 : ℕ) : ℝ≥0)*(2*q) : ℝ≥0) : ℝ≥0∞) μ := by
    change MemLp g (((3 : ℝ≥0)*(2*q) : ℝ≥0) : ℝ≥0∞) μ
    rwa [h12]
  obtain ⟨hfm, hfl⟩ := norm_pow_moment (by decide : 0 < 3) hf'
  obtain ⟨hgm, hgl⟩ := norm_pow_moment (by decide : 0 < 3) hg'
  change euclidLp μ (2*q) (fun z => ‖f z‖^3) = (euclidLp μ (3*(2*q)) f)^3 at hfl
  change euclidLp μ (2*q) (fun z => ‖g z‖^3) = (euclidLp μ (3*(2*q)) g)^3 at hgl
  rw [h12] at hfl hgl
  obtain ⟨hm, hbound⟩ := EuclidPair.norm_mul_lp hq hfm hgm
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hf₀ _),
    abs_of_nonneg (hg₀ _)] at hm hbound hfl hgl
  change euclidLp μ q (fun z => f z^3 * g z^3) ≤
    euclidLp μ (2*q) (fun z => f z^3) * euclidLp μ (2*q) (fun z => g z^3) at hbound
  rw [hfl, hgl] at hbound
  exact ⟨hm, hbound⟩

/-- Exponential smallness of the mixed wall jet on the actual flat neighbourhood,
given the site and wall moments of P2:L2549 and P2:L2557. -/
theorem site_mixed_moment {D : Tests} {d : ℕ} (ht : D.Valid)
    (pen : PassProfile (2*D.σ^2) (4*D.σ^2)) (wall : PassProfile 1 2)
    (χ : PassProfile (1/4) (1/2)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ (p : ℝ≥0), 0 < p → ∀ H R A a : ℝ, 0 ≤ H → 0 ≤ R → 0 < A → 0 < a →
    ∃ C > 0, ∃ c > 0,
    ∀ m ≥ N₀, ∀ b : ℝ, 1 ≤ b → ∀ {v zstar : Amb d}, ‖v‖ ≤ 1/8 → ‖zstar‖ ≤ 1/64 →
      D.σ ≤ 1/100 → Real.sqrt (D.kpen*D.δ) ≤ D.σ/8 →
      ‖zstar-v‖ ≤ Real.sqrt (D.kpen*D.δ)/8 →
      ∀ {X : Type} [MeasurableSpace X] (μ : Measure X), IsProbabilityMeasure μ →
      ∀ U : X → Amb d, Measurable U →
      let gu := fun z => 1+‖U z‖
      let gw := fun z => 1+wallApprox D wall m (chordFn χ v (U z))
      MemLp gu ((12*p : ℝ≥0) : ℝ≥0∞) μ → euclidLp μ (12*p) gu ≤ H →
      MemLp gw ((12*p : ℝ≥0) : ℝ≥0∞) μ → euclidLp μ (12*p) gw ≤ R*(1+b) →
      μ {z | Real.sqrt (D.kpen*D.δ)/8 < ‖U z-zstar‖} ≤ ENNReal.ofReal (A*Real.exp (-a*b)) →
      ∀ (v' h : Amb d),
      let f := fun s => penExtension D pen s + wallApprox D wall m s / b
      let F := fun u => deriv f (chordFn χ v u) * chordVariation χ v v' u
      let J := fun z => fderiv ℝ F (U z) h
      MemLp J (p : ℝ≥0∞) μ ∧
        euclidLp μ p J ≤ C*Real.exp (-c*b)*‖v'‖*‖h‖ := by
  obtain ⟨N, hN, P, hP, hMaj⟩ := site_mixed_majorant (d := d) ht pen wall χ
  obtain ⟨N', _, _, _, hprof⟩ := siteProfile_derivs ht pen wall
  refine ⟨max N N', hN.trans (le_max_left _ _), fun p hp H R A a hH hR hA ha => ?_⟩
  let q := (2*(p : ℝ))⁻¹
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : 0 < q := by dsimp only [q]; positivity
  obtain ⟨K, hK, hKle⟩ := power_absorb (mul_pos ha hq) 3
  let C := A^q * (R^3*H^3+1) * K
  let c := (a*q)/2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C*P, mul_pos hC hP, c, by dsimp only [c]; positivity, ?_⟩
  intro m hm b hb v zstar hv hzstar hσ hδ hc X _ μ hμ U hU gu gw hgu hguB hgw hgwB htail v' h
  obtain ⟨hf, -⟩ := hprof m ((le_max_right _ _).trans hm) b hb
  let f := fun s => penExtension D pen s + wallApprox D wall m s / b
  let J := fun z => fderiv ℝ (fun u => deriv f (chordFn χ v u) * chordVariation χ v v' u) (U z) h
  let S := {z : X | Real.sqrt (D.kpen*D.δ)/8 < ‖U z-zstar‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hU.sub measurable_const).norm
  have hgw₀ (z : X) : 0 ≤ gw z := by
    change 0 ≤ 1+wallApprox D wall m _
    rw [wallApprox_eq_ramp]
    exact add_nonneg zero_le_one ((wall_hump ht wall m).ramp_nonneg _)
  have hgu₀ (z : X) : 0 ≤ gu z := add_nonneg zero_le_one (norm_nonneg _)
  obtain ⟨hg, hgB⟩ := product_cube_moment hp hgw₀ hgu₀ hgw hgu
  have hgB' : euclidLp μ (2*p) (fun z => gw z^3 * gu z^3) ≤ (R^3*H^3)*(1+b)^3 := by
    refine hgB.trans ?_
    calc
      _ ≤ (R*(1+b))^3 * H^3 := mul_le_mul
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hgwB _)
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hguB _) (by positivity)
        (pow_nonneg (mul_nonneg hR (by linarith)) _)
      _ = _ := by ring
  have hF : ContDiff ℝ (⊤ : ℕ∞)
      (fun u => deriv f (chordFn χ v u) * chordVariation χ v v' u) := by
    have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := hf.deriv' (n := (⊤ : ℕ∞))
    have hc := (chord_polyJets (χ := χ) (v := v)).1
    have hcv : ContDiff ℝ (⊤ : ℕ∞) (chordVariation χ v v') := by
      unfold chordVariation
      exact (contDiff_const.mul (radial_smooth.sub contDiff_const)).sub
        (innerSL ℝ v').contDiff
    exact (hd.comp hc).mul hcv
  have hJ : AEStronglyMeasurable J μ :=
    (((hF.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).measurable.comp
      hU).aestronglyMeasurable
  have hpoint (z : X) :
      |J z| ≤ S.indicator (fun _ => (1 : ℝ)) z * ‖gw z^3 * gu z^3‖ * (P*‖v'‖*‖h‖) := by
    have hmajor := hMaj m ((le_max_left _ _).trans hm) b hb hv hzstar hσ hδ hc (U z) v' h
    change |J z| ≤ _ at hmajor
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hgw₀ z) _) (pow_nonneg (hgu₀ z) _))]
    apply hmajor.trans_eq
    have hi : ({u : Amb d | Real.sqrt (D.kpen*D.δ)/8 < ‖u-zstar‖}).indicator
        (fun _ => (1 : ℝ)) (U z) = S.indicator (fun _ => (1 : ℝ)) z := by
      by_cases hmem : Real.sqrt (D.kpen*D.δ)/8 < ‖U z-zstar‖ <;>
        simp [S, hmem]
    rw [hi]
    change S.indicator (fun _ => (1 : ℝ)) z * (P*gw z^3*gu z^3*‖v'‖*‖h‖) = _
    ring
  let L := P * ‖v'‖ * ‖h‖
  let G : X → ℝ := fun z => gw z^3 * gu z^3
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hSG (z : X) : ‖J z‖ ≤ S.indicator (fun _ => (1 : ℝ)) z * ‖(L • G) z‖ := by
    change |J z| ≤ _ * ‖L * G z‖
    rw [norm_mul, Real.norm_of_nonneg hL, mul_comm L, ← mul_assoc]
    exact hpoint z
  let _ := hμ
  obtain ⟨hJM, hJL⟩ := lp_of_supported_bound hp hS hJ (hg.const_smul L) hSG
  refine ⟨hJM, hJL.trans ?_⟩
  have hms : (μ S).toReal ≤ A*Real.exp (-a*b) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) htail
  have hmq : (μ S).toReal ^ q ≤ A^q * Real.exp (-(a*q)*b) := by
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hms hq.le).trans_eq ?_
    rw [Real.mul_rpow hA.le (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  have hg' : euclidLp μ (2*p) (L • G) ≤ L*(R^3*H^3)*(1+b)^3 := by
    change lpNorm (L • G) _ _ ≤ _
    rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hL, NNReal.coe_mk]
    exact (mul_le_mul_of_nonneg_left hgB' hL).trans_eq (by ring)
  change (μ S).toReal ^ q * euclidLp μ (2*p) (L • G) ≤ _
  calc
    _ ≤ (A^q * Real.exp (-(a*q)*b)) * (L*(R^3*H^3)*(1+b)^3) :=
      mul_le_mul hmq hg' ENNReal.toReal_nonneg (by positivity)
    _ = A^q * (R^3*H^3) * L * ((1+b)^3 * Real.exp (-(a*q)*b)) := by ring
    _ ≤ A^q * (R^3*H^3+1) * L * ((1+b)^3 * Real.exp (-(a*q)*b)) := by
      gcongr
      linarith
    _ ≤ A^q * (R^3*H^3+1) * L * (K * Real.exp (-c*b)) :=
      mul_le_mul_of_nonneg_left (hKle b hb) (by positivity)
    _ = _ := by dsimp only [C,L]; ring

end

end SigmaModel.ConditionalInverse
