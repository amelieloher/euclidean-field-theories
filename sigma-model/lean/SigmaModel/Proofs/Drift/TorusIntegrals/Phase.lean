module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Chart
public import SigmaModel.Proofs.Drift.TorusIntegrals.Coercivity
public import SigmaModel.Proofs.Drift.TorusIntegrals.ScaledLaplace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

/-!
# Energy and area in the pinned chart for `DriftTorusIntegrals`

The smooth rescaled exponent represents L2188–L2192 on the local chart,
including the area density used at L2458–L2463.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace SigmaModel.DriftTorus

noncomputable section

private def clipped (x : ℝ) : ℝ := x * Real.smoothTransition (2 - 4*x)

private theorem clipped_eq {x : ℝ} (hx : x ≤ 1/4) : clipped x = x := by
  rw [clipped, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem clipped_lt (x : ℝ) : clipped x < 1 := by
  unfold clipped
  by_cases hx : x ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.smoothTransition.nonneg _)).trans_lt one_pos
  by_cases hy : x < 1/2
  · exact (mul_le_of_le_one_right (le_of_not_ge hx) (Real.smoothTransition.le_one _)).trans_lt
      (hy.trans (by norm_num))
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    norm_num

private theorem clipped_smooth : ContDiff ℝ 3 clipped :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

private def radial (x : ℝ) := √(1 - clipped x)

private theorem radial_pos (x : ℝ) : 0 < radial x :=
  Real.sqrt_pos_of_pos (sub_pos.mpr (clipped_lt x))

private theorem radial_smooth : ContDiff ℝ 3 radial :=
  (contDiff_const.sub clipped_smooth).sqrt (fun x => (sub_pos.mpr (clipped_lt x)).ne')

variable {s : ℕ} [NeZero s] {n : ℕ} (o : Site s s) (e : Sph n)

private def norms (v : PinnedField o e) (x : Site s s) : ℝ := ‖extendTangent o e v x‖^2

private theorem norms_smooth (x : Site s s) : ContDiff ℝ 3 (fun v => norms o e v x) :=
  (contDiff_norm_sq ℝ).comp (extendTangent_smooth o e x)

private def gramSlope (v : PinnedField o e) (w : ℝ) (x y : Site s s) : ℝ :=
  let a := norms o e v x
  let b := norms o e v y
  inner ℝ (extendTangent o e v x : Amb n) (extendTangent o e v y : Amb n) -
    a * radial (w*b) / (1 + radial (w*a)) - b / (1 + radial (w*b))

private theorem gramSlope_smooth :
    ContDiff ℝ 3 (fun vw : PinnedField o e × ℝ => gramSlope o e vw.1 vw.2) := by
  have hs (x : Site s s) : ContDiff ℝ 3 (fun vw : PinnedField o e × ℝ =>
      radial (vw.2 * norms o e vw.1 x)) :=
    radial_smooth.comp (contDiff_snd.mul ((norms_smooth o e x).comp contDiff_fst))
  have hA (x : Site s s) : ContDiff ℝ 3 (fun vw : PinnedField o e × ℝ =>
      (1 + radial (vw.2 * norms o e vw.1 x))⁻¹) :=
    (contDiff_const.add (hs x)).inv (fun vw => (by positivity [radial_pos (vw.2 * norms o e vw.1 x)]
      : 0 < 1 + radial (vw.2 * norms o e vw.1 x)).ne')
  have hU (x : Site s s) : ContDiff ℝ 3 (fun vw : PinnedField o e × ℝ =>
      (extendTangent o e vw.1 x : Amb n)) :=
    ((Bg.SpinTangent e).subtypeL.contDiff.comp (extendTangent_smooth o e x)).comp contDiff_fst
  refine contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => ?_
  have hN (x : Site s s) :
      ContDiff ℝ 3 (fun z : PinnedField o e × ℝ => norms o e z.1 x) :=
    (norms_smooth o e x).comp contDiff_fst
  simp only [gramSlope, div_eq_mul_inv]
  exact ((ContDiff.inner ℝ (hU x) (hU y)).sub
    (((hN x).mul (hs y)).mul (hA x))).sub ((hN y).mul (hA y))

def chartLogDensity (v : PinnedField o e) (w : ℝ) : ℝ :=
  -(∑ x : FreeSites o, Real.log (1 - clipped (w * ‖v x‖ ^ 2))) / 2

private theorem chartLogDensity_smooth :
    ContDiff ℝ 3 (fun vw : PinnedField o e × ℝ => chartLogDensity o e vw.1 vw.2) := by
  have h (x : FreeSites o) : ContDiff ℝ 3 (fun vw : PinnedField o e × ℝ =>
      Real.log (1 - clipped (vw.2 * ‖vw.1 x‖ ^ 2))) := by
    have hn : ContDiff ℝ 3 (fun v : PinnedField o e => ‖v x‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (Bg.SpinTangent e) x)
    exact (contDiff_const.sub (clipped_smooth.comp
      (contDiff_snd.mul (hn.comp contDiff_fst)))).log
      (fun vw => (sub_pos.mpr (clipped_lt (vw.2 * ‖vw.1 x‖^2))).ne')
  exact (ContDiff.sum (s := Finset.univ) (fun x _ => h x)).neg.div_const 2

private abbrev PhaseInput := (PinnedField o e × ℝ) × ℝ

private def phaseGram (v : PhaseInput o e) := gramSlope o e v.1.1 v.2

private def phasePolynomial (a : PolyCoef) (v : PhaseInput o e) : ℝ :=
  ∑ p ∈ polyOrders, v.2 ^ p.1 * v.1.2 ^ (1 + p.1 - p.2) *
    ∑ x : Site s s, anchorPoly (Periods.square s s) Finset.univ a p x
      (scaledTangentGram x v.2 (phaseGram o e v))

/-- The smooth representative of the exponent on normalized tangent fields. -/
def phase (κ : Lattice → ℝ) (a : PolyCoef) (v : (PinnedField o e × ℝ) × ℝ) : ℝ :=
  -kineticGram (kinetic s κ) (phaseGram o e v) - phasePolynomial o e a v +
    v.1.2 * chartLogDensity o e v.1.1 v.2

private theorem phaseGram_smooth : ContDiff ℝ 3 (phaseGram o e) := by
  unfold phaseGram
  exact (gramSlope_smooth o e).comp (contDiff_fst.fst.prodMk contDiff_snd)

private theorem phaseAnchor_smooth (a : PolyCoef) (p : ℕ × ℕ) (x : Site s s) :
    ContDiff ℝ 3 (fun v : PhaseInput o e =>
      anchorPoly (Periods.square s s) Finset.univ a p x
        (scaledTangentGram x v.2 (phaseGram o e v))) := by
  have hM := phaseGram_smooth o e
  have hxy (y z : Site s s) : ContDiff ℝ 3 (fun v : PhaseInput o e => phaseGram o e v y z) :=
    contDiff_pi.mp (contDiff_pi.mp hM y) z
  have hG : ContDiff ℝ 3 (fun v : PhaseInput o e => scaledTangentGram x v.2 (phaseGram o e v)) := by
    refine contDiff_pi.mpr fun y => contDiff_pi.mpr fun z => ?_
    unfold scaledTangentGram
    exact (((hxy y z).sub (hxy x y)).sub (hxy x z)).sub
      ((contDiff_snd.mul (hxy x y)).mul (hxy x z))
  exact (anchorPoly_smooth _ _ _ _ _).comp hG

private theorem phasePolynomial_smooth (a : PolyCoef) :
    ContDiff ℝ 3 (phasePolynomial o e a) := by
  have hw : ContDiff ℝ 3 (fun v : PhaseInput o e => v.2) := contDiff_snd
  have hd : ContDiff ℝ 3 (fun v : PhaseInput o e => v.1.2) := contDiff_snd.comp contDiff_fst
  have hA (p : ℕ × ℕ) : ContDiff ℝ 3 (fun v : PhaseInput o e =>
      ∑ x : Site s s, anchorPoly (Periods.square s s) Finset.univ a p x
        (scaledTangentGram x v.2 (phaseGram o e v))) :=
    ContDiff.sum (s := Finset.univ) fun x _ => phaseAnchor_smooth o e a p x
  unfold phasePolynomial
  exact ContDiff.sum (s := polyOrders) fun p _ =>
    ((hw.pow p.1).mul (hd.pow (1+p.1-p.2))).mul (hA p)

private theorem phaseKinetic_smooth (κ : Lattice → ℝ) :
    ContDiff ℝ 3 (fun v : PhaseInput o e => kineticGram (kinetic s κ) (phaseGram o e v)) := by
  exact (kineticGram_smooth (X := Site s s) (k := 3) (kinetic s κ)).comp (phaseGram_smooth o e)

private theorem phaseArea_smooth :
    ContDiff ℝ 3 (fun v : PhaseInput o e => v.1.2 * chartLogDensity o e v.1.1 v.2) := by
  let proj : PhaseInput o e → PinnedField o e × ℝ := fun v => (v.1.1, v.2)
  let J : PinnedField o e × ℝ → ℝ := fun v => chartLogDensity o e v.1 v.2
  have hp : ContDiff ℝ 3 proj := contDiff_fst.fst.prodMk contDiff_snd
  have hJ : ContDiff ℝ 3 J := chartLogDensity_smooth o e
  have hc : ContDiff ℝ 3 (J ∘ proj) := hJ.comp hp
  have hd : ContDiff ℝ 3 (fun v : PhaseInput o e => v.1.2) := contDiff_snd.comp contDiff_fst
  change ContDiff ℝ 3 (fun v : PhaseInput o e => v.1.2 * (J ∘ proj) v)
  exact hd.mul hc

theorem phase_smooth (κ : Lattice → ℝ) (a : PolyCoef) :
    ContDiff ℝ 3 (phase o e κ a) := by
  unfold phase
  apply ContDiff.add
  · exact (phaseKinetic_smooth o e κ).neg.sub (phasePolynomial_smooth o e a)
  · exact phaseArea_smooth o e

omit [NeZero s] in
private theorem gramSlope_zero (v : PinnedField o e) (x y : Site s s) :
    gramSlope o e v 0 x y =
      inner ℝ (extendTangent o e v x : Amb n) (extendTangent o e v y : Amb n) -
        norms o e v x / 2 - norms o e v y / 2 := by
  simp only [gramSlope, zero_mul, radial, clipped, sub_zero, Real.sqrt_one, mul_one]
  norm_num

theorem scaled_phase_coercive {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (a : PolyCoef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖^2 ≤ -scaledExponent (phase o e κ a) 0 u := by
  obtain ⟨c, hc, hK⟩ := kinetic_coercive hκ o
  refine ⟨c, hc, fun u => ?_⟩
  let scale := laplaceScale u
  have hscale : 0 < scale := laplaceScale_pos u
  let v := (laplaceBase u).1
  have hzero : chartLogDensity o e v 0 = 0 := by simp [chartLogDensity, clipped]
  have hj (p : ℕ × ℕ) (hp : p ∈ polyOrders) : (0 : ℝ) ^ p.1 = 0 := by
    apply zero_pow
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hval : -scaledExponent (phase o e κ a) 0 u =
      scale^2 * kineticGram (kinetic s κ) (gramSlope o e v 0) := by
    simp only [scaledExponent, zero_mul]
    let b := (laplaceBase u).2
    change -(scale^2 * phase o e κ a ((v,b),0)) = _
    have hP : (∑ p ∈ polyOrders, (0 : ℝ)^p.1 * b^(1+p.1-p.2) *
        ∑ x : Site s s, anchorPoly (Periods.square s s) Finset.univ a p x
          (scaledTangentGram x 0 (gramSlope o e v 0))) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hj p hp, zero_mul, zero_mul]
    simp only [phase, phasePolynomial, phaseGram, hP, sub_zero, hzero, mul_zero, add_zero,
      mul_neg, neg_neg]
  rw [hval]
  have hs : kineticGram (kinetic s κ) (gramSlope o e v 0) =
      kineticGram (kinetic s κ) (fun x y =>
        inner ℝ (extendTangent o e v x : Amb n) (extendTangent o e v y : Amb n)) := by
    unfold kineticGram
    simp only [gramSlope_zero, mul_sub, Finset.sum_sub_distrib]
    have hr := kinetic_row_zero (s := s) hκ
    have hq := kinetic_col_zero (s := s) hκ
    have h₁ : ∑ x, ∑ y, kinetic s κ x y * (norms o e v x / 2) = 0 := by
      simp only [← Finset.sum_mul, hr, zero_mul, Finset.sum_const_zero]
    have h₂ : ∑ x, ∑ y, kinetic s κ x y * (norms o e v y / 2) = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hq, zero_mul, Finset.sum_const_zero]
    rw [h₁, h₂, sub_zero, sub_zero]
  rw [hs]
  have hk := hK n (fun x => (extendTangent o e v x : Amb n)) (by simp)
  have hle : ‖v‖^2 ≤ ∑ x : Site s s, ‖(extendTangent o e v x : Amb n)‖^2 := by
    let S := ∑ x : Site s s, ‖(extendTangent o e v x : Amb n)‖^2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : ‖v‖ ≤ √S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x => by
      apply (Real.le_sqrt (norm_nonneg _) hS).2
      have h := Finset.single_le_sum (f := fun y => ‖(extendTangent o e v y : Amb n)‖^2)
        (fun y _ => sq_nonneg _) (Finset.mem_univ x.val)
      change ‖(extendTangent o e v x.val : Amb n)‖^2 ≤ S at h
      have he : extendTangent o e v x.val = v x := by
        rw [extendTangent, dite_eq_left x.property]
      rw [he] at h
      exact h
    exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (Real.sq_sqrt hS)
  have hcomb := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hle hc.le).trans hk)
    (sq_nonneg scale)
  have hv' : ‖v‖ = ‖u‖ / scale := by
    change ‖scale⁻¹ • u‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le), div_eq_inv_mul]
  rw [hv'] at hcomb
  have hscale_eq : scale ^ 2 * (c * (‖u‖ / scale) ^ 2) = c * ‖u‖ ^ 2 := by
    field_simp
  rw [hscale_eq] at hcomb
  exact hcomb

private theorem radial_sub_one {x : ℝ} (hx : x ≤ 1/4) :
    radial x - 1 = -x / (1 + radial x) := by
  apply (eq_div_iff (show 1 + radial x ≠ 0 from (by positivity [radial_pos x] :
    0 < 1 + radial x).ne')).mpr
  have hs : radial x ^ 2 = 1 - x := by
    rw [radial, Real.sq_sqrt (sub_pos.mpr (clipped_lt x)).le, clipped_eq hx]
  nlinarith only [hs]

private theorem gramSlope_value (v : PinnedField o e) {w : ℝ} (hw : 0 ≤ w)
    (hvw : w * ‖v‖^2 ≤ 1/4) (x y : Site s s) :
    inner ℝ (pinnedGraph o e (√w • v) x) (pinnedGraph o e (√w • v) y) =
      1 + w * gramSlope o e v w x y := by
  have hr (x : Site s s) : w * norms o e v x ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (extendTangent_norm o e v x) 2) hw).trans hvw
  have hnorm (x : Site s s) : ‖extendTangent o e (√w • v) x‖^2 = w * norms o e v x := by
    rw [extendTangent_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hw, norms]
  have hrad (x : Site s s) : √(1 - w * norms o e v x) = radial (w * norms o e v x) := by
    rw [radial, clipped_eq (hr x)]
  simp only [pinnedGraph, graph_inner, hnorm, hrad]
  simp only [extendTangent_smul, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, Real.sq_sqrt hw]
  let a := norms o e v x
  let b := norms o e v y
  have ha := radial_sub_one (hr x)
  have hb := radial_sub_one (hr y)
  change radial (w*a) - 1 = -(w*a) / (1 + radial (w*a)) at ha
  change radial (w*b) - 1 = -(w*b) / (1 + radial (w*b)) at hb
  unfold gramSlope
  calc
    _ = 1 + (radial (w*a)-1) * radial (w*b) + (radial (w*b)-1) +
        w * inner ℝ (extendTangent o e v x : Amb n) (extendTangent o e v y : Amb n) := by ring
    _ = _ := by rw [ha, hb]; ring

private theorem chartLogDensity_value (v : PinnedField o e) {w : ℝ} (hw : 0 ≤ w)
    (hvw : w * ‖v‖^2 ≤ 1/4) :
    Real.exp (chartLogDensity o e v w) = ∏ x : FreeSites o, chartDensity e ((√w • v) x) := by
  have hn (x : FreeSites o) : w * ‖v x‖^2 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v x) 2) hw).trans hvw
  unfold chartLogDensity
  rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hq : 0 < 1 - w * ‖v x‖^2 := by linarith [hn x]
  have hs : ‖(√w • v) x‖^2 = w * ‖v x‖^2 := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hw]
  have hx : ‖(√w • v) x‖ < 1 := by nlinarith only [hs, hn x, norm_nonneg ((√w • v) x)]
  simp only [clipped_eq (hn x), chartDensity, hx, ite_true]
  rw [hs, neg_div, Real.exp_neg, ← Real.log_sqrt hq.le, Real.exp_log (Real.sqrt_pos_of_pos hq)]

private theorem chartLogDensity_le (v : PinnedField o e) {w : ℝ} (hw : 0 ≤ w)
    (hvw : w * ‖v‖^2 ≤ 1/4) :
    chartLogDensity o e v w ≤ (Fintype.card (FreeSites o) : ℝ) * (w * ‖v‖^2) := by
  unfold chartLogDensity
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  have h (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/4) : -Real.log (1-y) / 2 ≤ y := by
    have hpos : 0 < 1-y := by linarith
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hl
    have hh : (1-y)⁻¹ - 1 ≤ 2*y := by
      rw [show (1-y)⁻¹-1 = y/(1-y) by field_simp; ring, div_le_iff₀ hpos]
      nlinarith only [mul_nonneg hy (show 0 ≤ 1 - 2*y by linarith)]
    linarith
  calc
    _ ≤ ∑ _x : FreeSites o, w * ‖v‖^2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm v x) 2) hw
      rw [clipped_eq (hx.trans hvw)]
      exact (h _ (by positivity) (hx.trans hvw)).trans hx
    _ = _ := by simp

theorem scaled_phase_value (κ : Lattice → ℝ) {F : FormClass} (hκ : IsForm F κ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (u : PinnedField o e) {t : ℝ} (ht : 0 < t) (hsmall : t * laplaceScale u ^ 2 ≤ 1/4) :
    let z := √t • u
    let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
    ∃ hz : ‖z‖ ≤ 1,
      scaledExponent (phase o e κ a) t u =
        -U (pinnedGraphSpin o e z hz) t / t +
          chartLogDensity o e (laplaceBase u).1 (t * laplaceScale u ^ 2) ∧
      Real.exp (chartLogDensity o e (laplaceBase u).1 (t * laplaceScale u ^ 2)) =
        ∏ x : FreeSites o, chartDensity e (z x) ∧
      chartLogDensity o e (laplaceBase u).1 (t * laplaceScale u ^ 2) ≤
        (Fintype.card (FreeSites o) : ℝ) * (t * ‖u‖^2) := by
  intro z U
  let scale := laplaceScale u
  have hscale : 0 < scale := laplaceScale_pos u
  let w := t * scale^2
  let v := (laplaceBase u).1
  let b := (laplaceBase u).2
  have hw : 0 < w := by dsimp [w]; positivity
  have hv : ‖v‖ = scale⁻¹ * ‖u‖ := by
    change ‖scale⁻¹ • u‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
  have hb : b = (scale^2)⁻¹ := rfl
  have hwb : w*b = t := by rw [hb]; dsimp [w]; field_simp
  have hvw : w * ‖v‖^2 = t * ‖u‖^2 := by
    rw [hv]
    dsimp [w]
    field_simp
  have hv₁ : ‖v‖ ≤ 1 := by
    rw [hv, ← div_eq_inv_mul, div_le_one hscale]
    exact le_add_of_nonneg_left zero_le_one
  have hvw' : w * ‖v‖^2 ≤ 1/4 :=
    (mul_le_of_le_one_right hw.le (pow_le_one₀ (norm_nonneg _) hv₁)).trans hsmall
  have hz' : √w • v = z := by
    change (√(t*scale^2)) • (scale⁻¹ • u) = √t • u
    rw [Real.sqrt_mul ht.le, Real.sqrt_sq hscale.le, smul_smul, mul_assoc,
      mul_inv_cancel₀ hscale.ne', mul_one]
  have hzsq : ‖z‖^2 = t * ‖u‖^2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le]
  have hz : ‖z‖ ≤ 1 := by nlinarith only [hzsq, hvw, hvw', norm_nonneg z]
  let q := pinnedGraphSpin o e z hz
  let M := gramSlope o e v w
  let K := kinetic s κ
  have hG (x y : Site s s) : spinGram q x y = 1 + w * M x y := by
    change inner ℝ (pinnedGraph o e z x) (pinnedGraph o e z y) = _
    rw [← hz', gramSlope_value o e v hw.le hvw']
  have hkg : kineticGram K (spinGram q) = w * kineticGram K M := by
    rw [show spinGram q = fun x y => 1 + w * M x y from funext fun x => funext (hG x)]
    exact kineticGram_scaled K (kinetic_row_zero hκ) w M
  have hpoly (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      (t ^ (1+p.1-p.2) * w ^ p.2) / t = scale^2 * (w^p.1 * b^(1+p.1-p.2)) := by
    rw [hb]
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num <;> dsimp [w] <;> field_simp
  refine ⟨hz, ?_, ?_, ?_⟩
  · let A (p : ℕ × ℕ) := ∑ x : Site s s, anchorPoly (Periods.square s s) Finset.univ a p x
        (scaledTangentGram x w M)
    let P := ∑ p ∈ polyOrders, w^p.1 * b^(1+p.1-p.2) * A p
    have he : U q t / t = scale^2 * (kineticGram K M + P) := by
      change driftFormalEnergy (Periods.square s s) Finset.univ κ a q t / t = _
      rw [energy_eq_scaled _ _ _ _ ha q t w M hG]
      change (kineticGram K (spinGram q) + ∑ p ∈ polyOrders,
        (t^(1+p.1-p.2) * w^p.2) * A p) / t = _
      rw [hkg, add_div, mul_div_right_comm, Finset.sum_div, mul_add]
      have hwt : w / t = scale^2 := by dsimp [w]; field_simp
      rw [hwt]
      congr 1
      dsimp only [P]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => by rw [mul_div_right_comm, hpoly p hp, mul_assoc]
    change scale^2 * (-kineticGram K M - P + b * chartLogDensity o e v w) =
      -U q t / t + chartLogDensity o e v w
    rw [neg_div, he, hb]
    field_simp
    ring
  · rw [← hz']
    exact chartLogDensity_value o e v hw.le hvw'
  · exact (chartLogDensity_le o e v hw.le hvw').trans_eq (by rw [hvw])

end

end SigmaModel.DriftTorus
