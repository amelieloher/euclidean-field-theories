module

public import SigmaModel.Statements.Geom.Flow
public import SigmaModel.Proofs.Loc.Chords.ChartChord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # ProjectedConstantFlow and ProjectedFlowDerivativeBounds
P2:L1541–1547, L1594–1598, L1722.
The tangential component and height are transformed by a hyperbolic boost.
-/

public section

namespace SigmaModel
namespace ProjectedFlow

noncomputable section

private def denom (a c : ℝ) : ℝ := Real.cosh a + c * Real.sinh a

private def height (a c : ℝ) : ℝ := c * Real.cosh a + Real.sinh a

private def boost {n : ℕ} (a : ℝ) (z q : Amb n) : Amb n :=
  let c := inner ℝ z q
  (denom a c)⁻¹ • (q - c • z + height a c • z)

private def flow {n : ℕ} (p : (ℝ × ℝ) × (Amb n × Amb n)) : Amb n :=
  boost (p.1.1 * p.1.2) p.2.1 p.2.2

private theorem denominator_bound (a c : ℝ) (hc : |c| ≤ 1) :
    Real.exp (-|a|) ≤ denom a c := by
  have h : -|a| ≤ c * a := by
    have h' : |c * a| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg a) hc
    exact (neg_le_neg h').trans (neg_abs_le _)
  exact (Real.exp_monotone h).trans (Real.exp_mul_le_cosh_add_mul_sinh hc a)

private theorem spin_inner_bound {n : ℕ} (z q : Sph n) :
    |inner ℝ (z : Amb n) (q : Amb n)| ≤ 1 := by
  simpa only [LocChordWindow.spinNorm, mul_one] using
    abs_real_inner_le_norm (z : Amb n) (q : Amb n)

private theorem denominator_pos {n : ℕ} (a : ℝ) (z q : Sph n) :
    0 < denom a (inner ℝ (z : Amb n) (q : Amb n)) :=
  (Real.exp_pos _).trans_le (denominator_bound a _ (spin_inner_bound z q))

private theorem height_identity (a c : ℝ) :
    denom a c ^ 2 = 1 - c ^ 2 + height a c ^ 2 := by
  unfold denom height
  calc
    _ = (1 - c ^ 2) * (Real.cosh a ^ 2 - Real.sinh a ^ 2) +
          (c * Real.cosh a + Real.sinh a) ^ 2 := by ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]

private theorem boost_height {n : ℕ} (a : ℝ) (z q : Amb n) (hz : ‖z‖ = 1) :
    inner ℝ z (boost a z q) =
      (denom a (inner ℝ z q))⁻¹ * height a (inner ℝ z q) := by
  simp [boost, inner_add_right, inner_sub_right, real_inner_smul_right, hz]

private theorem boost_norm {n : ℕ} (a : ℝ) (z q : Sph n) :
    ‖boost a (z : Amb n) q‖ = 1 := by
  let c := inner ℝ (z : Amb n) (q : Amb n)
  let v := Bg.spinProj (z : Amb n) q
  have hv : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    dsimp only [v, c]
    rw [LocChordWindow.proj_norm_sq, LocChordWindow.spinNorm, one_pow]
  have hvz : inner ℝ v (z : Amb n) = 0 := by
    rw [real_inner_comm]
    exact LocChordWindow.proj_tangent z q
  have hd : 0 < denom a c := denominator_pos a z q
  have hnorm : ‖v + height a c • (z : Amb n)‖ ^ 2 = denom a c ^ 2 := by
    rw [norm_add_sq_real, hv, real_inner_smul_right, hvz, mul_zero, mul_zero, add_zero,
      norm_smul, LocChordWindow.spinNorm, mul_one, Real.norm_eq_abs, sq_abs, height_identity]
  have hnorm' : ‖v + height a c • (z : Amb n)‖ = denom a c :=
    (sq_eq_sq₀ (norm_nonneg _) hd.le).mp hnorm
  change ‖(denom a c)⁻¹ • (v + height a c • (z : Amb n))‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hnorm', inv_mul_cancel₀ hd.ne']

private theorem boost_zero {n : ℕ} (z q : Amb n) : boost 0 z q = q := by
  simp [boost, denom, height]

private theorem denom_reverse (a c : ℝ) (hd : denom a c ≠ 0) :
    denom (-a) ((denom a c)⁻¹ * height a c) = (denom a c)⁻¹ := by
  simp only [denom, Real.cosh_neg, Real.sinh_neg] at *
  field_simp
  unfold height
  linear_combination Real.cosh_sq_sub_sinh_sq a

private theorem height_reverse (a c : ℝ) (hd : denom a c ≠ 0) :
    height (-a) ((denom a c)⁻¹ * height a c) = (denom a c)⁻¹ * c := by
  simp only [height, Real.cosh_neg, Real.sinh_neg]
  field_simp
  unfold denom
  linear_combination c * Real.cosh_sq_sub_sinh_sq a

private theorem boost_inverse {n : ℕ} (a : ℝ) (z q : Amb n)
    (hz : ‖z‖ = 1) (hd : denom a (inner ℝ z q) ≠ 0) :
    boost (-a) z (boost a z q) = q := by
  let c := inner ℝ z q
  let d := denom a c
  let b := height a c
  have hc : inner ℝ z (boost a z q) = d⁻¹ * b := boost_height a z q hz
  have hd' : denom (-a) (d⁻¹ * b) = d⁻¹ := denom_reverse a c hd
  have hb' : height (-a) (d⁻¹ * b) = d⁻¹ * c := height_reverse a c hd
  calc
    boost (-a) z (boost a z q) =
        d • (boost a z q - (d⁻¹ * b) • z + (d⁻¹ * c) • z) := by
      rw [boost, hc, hd', hb', inv_inv]
    _ = q := by
      rw [smul_add, smul_sub]
      have h : d • boost a z q = q - c • z + b • z := smul_inv_smul₀ hd _
      rw [h, smul_smul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul,
        ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      abel

private theorem denom_deriv (η t c : ℝ) :
    HasDerivAt (fun u => denom (η * u) c) (η * height (η * t) c) t := by
  have h := (hasDerivAt_id t).const_mul η
  have h' : HasDerivAt (fun u => denom (η * u) c)
      (Real.sinh (η * t) * (η * 1) + c * (Real.cosh (η * t) * (η * 1))) t :=
    h.cosh.add (h.sinh.const_mul c)
  convert h' using 1
  unfold height
  ring

private theorem height_deriv (η t c : ℝ) :
    HasDerivAt (fun u => height (η * u) c) (η * denom (η * t) c) t := by
  have h := (hasDerivAt_id t).const_mul η
  have h' : HasDerivAt (fun u => height (η * u) c)
      (c * (Real.sinh (η * t) * (η * 1)) + Real.cosh (η * t) * (η * 1)) t :=
    (h.cosh.const_mul c).add h.sinh
  convert h' using 1
  unfold denom
  ring

private theorem boost_deriv {n : ℕ} (η t : ℝ) (z q : Amb n)
    (hz : ‖z‖ = 1) (hd : denom (η * t) (inner ℝ z q) ≠ 0) :
    HasDerivAt (fun u => boost (η * u) z q)
      (η • Bg.spinProj (boost (η * t) z q) z) t := by
  let c := inner ℝ z q
  let d := denom (η * t) c
  let b := height (η * t) c
  let v := q - c • z
  have hn : HasDerivAt (fun u => v + height (η * u) c • z) ((η * d) • z) t := by
    convert (hasDerivAt_const t v).add ((height_deriv η t c).smul_const z) using 1
    simp [d]
  have h := ((denom_deriv η t c).inv hd).smul hn
  have h' : HasDerivAt (fun u => boost (η * u) z q)
      (d⁻¹ • ((η * d) • z) + (-(η * b) / d ^ 2) • (v + b • z)) t := h
  convert h' using 1
  unfold Bg.spinProj
  have hinner : inner ℝ (boost (η * t) z q) z = d⁻¹ * b := by
    rw [real_inner_comm z (boost (η * t) z q)]
    exact boost_height _ _ _ hz
  rw [hinner, smul_sub, smul_smul, smul_smul]
  change η • z - (η * (d⁻¹ * b)) • (d⁻¹ • (v + b • z)) =
    (d⁻¹ * (η * d)) • z + (-(η * b) / d ^ 2) • (v + b • z)
  have hd' : d ≠ 0 := hd
  rw [smul_smul, show d⁻¹ * (η * d) = η by
    rw [mul_comm η d, ← mul_assoc, inv_mul_cancel₀ hd', one_mul]]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  field_simp [hd']

private def domain (n : ℕ) : Set ((ℝ × ℝ) × (Amb n × Amb n)) :=
  {p | denom (p.1.1 * p.1.2) (inner ℝ p.2.1 p.2.2) ≠ 0}

private theorem inner_smooth (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × (Amb n × Amb n) => inner ℝ p.2.1 p.2.2) :=
  (contDiff_fst.comp contDiff_snd).inner ℝ (contDiff_snd.comp contDiff_snd)

private theorem denom_smooth (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (ℝ × ℝ) × (Amb n × Amb n) =>
      denom (p.1.1 * p.1.2) (inner ℝ p.2.1 p.2.2)) := by
  have ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × (Amb n × Amb n) => p.1.1 * p.1.2) := by fun_prop
  exact ha.cosh.add ((inner_smooth n).mul ha.sinh)

private theorem domain_open (n : ℕ) : IsOpen (domain n) :=
  isOpen_ne_fun (denom_smooth n).continuous continuous_const

private theorem flow_smooth (n : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (@flow n) (domain n) := by
  have ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × (Amb n × Amb n) => p.1.1 * p.1.2) := by fun_prop
  have hnum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × (Amb n × Amb n) =>
        p.2.2 - inner ℝ p.2.1 p.2.2 • p.2.1 +
          height (p.1.1 * p.1.2) (inner ℝ p.2.1 p.2.2) • p.2.1) :=
    ((contDiff_snd.comp contDiff_snd).sub
      ((inner_smooth n).smul (contDiff_fst.comp contDiff_snd))).add
        ((((inner_smooth n).mul ha.cosh).add ha.sinh).smul
          (contDiff_fst.comp contDiff_snd))
  exact ((denom_smooth n).contDiffOn.inv (fun _ hp => hp)).smul hnum.contDiffOn

end

end ProjectedFlow

open ProjectedFlow

theorem ProjectedConstantFlow.proof : ProjectedConstantFlow.Stmt := by
  intro n
  refine ⟨flow, ?_, flow_smooth n, ?_⟩
  · intros
    rfl
  intro η t z q
  have hd := denominator_pos (η * t) z q
  have hn := boost_norm (η * t) z q
  have hz := LocChordWindow.spinNorm z
  have hv := boost_deriv η t (z : Amb n) q hz hd.ne'
  refine ⟨denominator_bound _ _ (spin_inner_bound z q), hn, ?_, ?_, hv, ?_⟩
  · change boost (η * 0) (z : Amb n) q = (q : Amb n)
    rw [mul_zero, boost_zero]
  · change boost (η * -t) (z : Amb n) (boost (η * t) z q) = (q : Amb n)
    rw [mul_neg]
    exact boost_inverse (η * t) (z : Amb n) (q : Amb n) hz hd.ne'
  · change ‖deriv (fun u => boost (η * u) (z : Amb n) q) t‖ ≤ |η|
    rw [hv.deriv, norm_smul, Real.norm_eq_abs]
    let p : Sph n := ⟨boost (η * t) z q, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
    have hp := LocChordWindow.proj_norm p (z : Amb n)
    rw [hz] at hp
    exact mul_le_of_le_one_right (abs_nonneg _) hp

theorem ProjectedFlowDerivativeBounds.proof : ProjectedFlowDerivativeBounds.Stmt := by
  intro n k T hT
  let K : Set ((ℝ × ℝ) × (Amb n × Amb n)) :=
    (Set.Icc (-1) 1 ×ˢ Set.Icc (-T) T) ×ˢ
      (Metric.sphere (0 : Amb n) 1 ×ˢ Metric.sphere (0 : Amb n) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hsub : K ⊆ domain n := by
    rintro ⟨⟨η, t⟩, z, q⟩ hp
    exact (denominator_pos (η * t) ⟨z, hp.2.1⟩ ⟨q, hp.2.2⟩).ne'
  have hc : ContinuousOn (iteratedFDeriv ℝ k (@flow n)) (domain n) :=
    ContinuousOn.continuousOn_iteratedFDeriv (flow_smooth n) (domain_open n) (by simp)
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hc.mono hsub).norm
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro F hF η t hη ht z q
  have he : F = @flow n := by
    funext p
    rcases p with ⟨⟨η, t⟩, z, q⟩
    exact hF η t z q
  rw [he]
  have hp : ((η, t), ((z : Amb n), (q : Amb n))) ∈ K :=
    ⟨⟨abs_le.mp hη, abs_le.mp ht⟩, z.property, q.property⟩
  exact (hM (Set.mem_image_of_mem _ hp)).trans (le_max_left _ _)

end SigmaModel
