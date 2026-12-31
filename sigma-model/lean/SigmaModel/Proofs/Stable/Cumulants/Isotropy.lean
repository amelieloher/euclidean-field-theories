module

public import SigmaModel.Proofs.Stable.Cumulants.Sources
import SigmaModel.Proofs.Bg.Laws.Tower.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The order-two directional cumulant for the graph law

Simultaneous orthogonal invariance and the spin correlation identity at L6542–L6547.
-/

public section

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace SigmaModel.RotorCumulantSources

noncomputable section

variable {V : Type*} [Fintype V]

private theorem law_rotation {n : ℕ} (hs : Bg.SphereUniform.Stmt)
    (g : SpinGraph V) (R : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (rotConfig R : Config V n → Config V n) (g.law n) (g.law n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have hp : MeasurePreserving (rotConfig R : Config V n → Config V n)
      (productUnif V n) (productUnif V n) :=
    measurePreserving_pi (fun _ : V => sphUnif n) (fun _ : V => sphUnif n) (fun _ => hs n R)
  let W (q : Config V n) := ENNReal.ofReal (Real.exp (g.interaction q))
  have hW : Measurable W :=
    (Real.continuous_exp.comp g.continuous_interaction).measurable.ennreal_ofReal
  have hinv : W ∘ rotConfig R = W := by
    funext q
    change ENNReal.ofReal (Real.exp (g.interaction (rotConfig R q))) = W q
    congr 2
    unfold SpinGraph.interaction
    exact sum_congr rfl fun e _ => congrArg (g.weight e * ·) (R.inner_map_map (q e.1) (q e.2))
  refine ⟨hp.measurable, ?_⟩
  change (normalize ((productUnif V n).withDensity W)).map (rotConfig R) = _
  rw [Bg.LawTower.normalize_map _ hp.measurable, ← hinv,
    Bg.LawTower.map_withDensity_comp hp hW]
  rfl

private theorem integral_rotation {n : ℕ} (hs : Bg.SphereUniform.Stmt)
    (g : SpinGraph V) (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Config V n → E}
    (hf : Continuous f) :
    (∫ q, f (rotConfig R q) ∂g.law n) = ∫ q, f q ∂g.law n := by
  have hp := law_rotation hs g R
  have he := integral_map (μ := g.law n) hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.symm

private def flip {n : ℕ} (i : Fin n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem flip_apply {n : ℕ} (i j : Fin n) (x : Amb n) :
    flip i x j = if j = i then -x j else x j := by
  change (if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x j) = _
  by_cases h : j = i <;> simp [h]

theorem integral_directionalSource_eq_zero {d : ℕ} (hs : Bg.SphereUniform.Stmt)
    (g : SpinGraph V) (A : Finset V) (v : V × Fin (d + 1) → ℝ) :
    (∫ q, rotorDirectionalSource A v q ∂g.law (d + 1)) = 0 := by
  have he := integral_rotation hs g (LinearIsometryEquiv.neg ℝ)
    (continuous_directionalSource A v)
  have hq (q : Config V (d + 1)) :
      rotorDirectionalSource A v (rotConfig (LinearIsometryEquiv.neg ℝ) q) =
        -rotorDirectionalSource A v q := by
    simp only [directionalSource_eq_sum, rotConfig, rotSpin, LinearIsometryEquiv.coe_neg,
      PiLp.neg_apply, Complex.ofReal_neg, mul_neg, sum_neg_distrib]
  simp_rw [hq, integral_neg] at he
  linear_combination -he / 2

omit [Fintype V] in
private theorem continuous_coordMul {n : ℕ} (x y : V) (i j : Fin n) :
    Continuous (fun q : Config V n => (q x : Amb n) i * (q y : Amb n) j) := by
  fun_prop

private theorem integral_coordMul_eq {n : ℕ} (hs : Bg.SphereUniform.Stmt)
    (g : SpinGraph V) (x y : V) (i j : Fin n) :
    (∫ q, (q x : Amb n) i * (q y : Amb n) j ∂g.law n) =
      if i = j then g.correlation n x y / (n : ℝ) else 0 := by
  split_ifs with hij
  · subst j
    have hdiag (j : Fin n) :
        (∫ q, (q x : Amb n) j * (q y : Amb n) j ∂g.law n) =
          ∫ q, (q x : Amb n) i * (q y : Amb n) i ∂g.law n := by
      let R : Amb n ≃ₗᵢ[ℝ] Amb n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
      have hr (q : Config V n) (z : V) : (rotConfig R q z : Amb n) i = (q z : Amb n) j := by
        change (q z : Amb n) ((Equiv.swap i j).symm i) = _
        simp
      simpa only [hr] using integral_rotation hs g R (continuous_coordMul x y i i)
    let _ : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have htrace : g.correlation n x y =
        (n : ℝ) * (∫ q, (q x : Amb n) i * (q y : Amb n) i ∂g.law n) := by
      unfold SpinGraph.correlation
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
      rw [integral_finsetSum _ (fun j _ =>
        (continuous_coordMul x y j j).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp [hdiag]
    have hn : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)
    rw [htrace, mul_comm, mul_div_cancel_right₀ _ hn]
  · have he := integral_rotation hs g (flip i) (continuous_coordMul x y i j)
    have hq (q : Config V n) :
        (rotConfig (flip i) q x : Amb n) i * (rotConfig (flip i) q y : Amb n) j =
          -((q x : Amb n) i * (q y : Amb n) j) := by
      change flip i (q x) i * flip i (q y) j = _
      simp [flip_apply, Ne.symm hij]
    simp_rw [hq, integral_neg] at he
    linarith

omit [Fintype V] in
private theorem integral_sum_mul_sum {X I J : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (s : Finset I) (t : Finset J) (f : I → X → ℂ) (g : J → X → ℂ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (∫ q, (∑ i ∈ s, f i q) * (∑ j ∈ t, g j q) ∂μ) =
      ∑ i ∈ s, ∑ j ∈ t, ∫ q, f i q * g j q ∂μ := by
  have hi {F : X → ℂ} (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [sum_mul, mul_sum]
  rw [integral_finsetSum (f := fun i q => ∑ j ∈ t, f i q * g j q) s
    (fun i _ => hi (continuous_finsetSum t fun j _ => (hf i).mul (hg j)))]
  exact sum_congr rfl fun i _ =>
    integral_finsetSum (f := fun j q => f i q * g j q) t fun j _ => hi ((hf i).mul (hg j))

private def siteSource {d : ℕ} (v : V × Fin (d + 1) → ℝ) (x : V)
    (q : Config V (d + 1)) : ℂ :=
  ∑ i : Fin (d + 1), phase i * (v (x, i) : ℂ) * ((q x : Amb (d + 1)) i : ℂ)

omit [Fintype V] in
private theorem continuous_siteSource {d : ℕ} (v : V × Fin (d + 1) → ℝ) (x : V) :
    Continuous (siteSource v x) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_coordinate x i)

private theorem siteSource_cross {d : ℕ} (hs : Bg.SphereUniform.Stmt) (g : SpinGraph V)
    (v : V × Fin (d + 1) → ℝ) (x y : V) :
    (∫ q, siteSource v x q * siteSource v y q ∂g.law (d + 1)).re =
      inner ℝ (flip 0 (WithLp.toLp 2 (fun i => v (x, i)) : Amb (d + 1)))
        (WithLp.toLp 2 (fun i => v (y, i))) * (g.correlation (d + 1) x y / ((d + 1 : ℕ) : ℝ)) := by
  let _ : CompactSpace (Sph (d + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (z : V) (i : Fin (d + 1)) (q : Config V (d + 1)) :=
    phase i * (v (z, i) : ℂ) * ((q z : Amb (d + 1)) i : ℂ)
  let c := g.correlation (d + 1) x y / ((d + 1 : ℕ) : ℝ)
  have hterm (i j : Fin (d + 1)) :
      (∫ q, f x i q * f y j q ∂g.law (d + 1)).re =
        if i = j then (if i = 0 then -v (x, i) else v (x, i)) * v (y, i) * c else 0 := by
    have he (q : Config V (d + 1)) :
        f x i q * f y j q = ((phase i * phase j) * ((v (x, i) * v (y, j) : ℝ) : ℂ)) *
          (((q x : Amb (d + 1)) i * (q y : Amb (d + 1)) j : ℝ) : ℂ) := by
      simp only [f, Complex.ofReal_mul]
      ring
    simp_rw [he, integral_const_mul, integral_complex_ofReal, integral_coordMul_eq hs]
    by_cases hij : i = j
    · subst j
      simp only
      rw [phase_mul_self, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      change (if i = 0 then -1 else 1 : ℝ) * (v (x, i) * v (y, i)) * c = _
      split_ifs <;> ring
    · simp [hij]
  have he := integral_sum_mul_sum (g.law (d + 1)) univ univ (f x) (f y)
    (fun i => continuous_const.mul (continuous_coordinate x i))
    (fun j => continuous_const.mul (continuous_coordinate y j))
  change (∫ q, (∑ i, f x i q) * (∑ j, f y j q) ∂g.law (d + 1)).re = _
  rw [he]
  simp only [Complex.re_sum, hterm, sum_ite_eq, mem_univ, ite_true,
    PiLp.inner_apply, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, flip_apply]
  change (if i = 0 then -v (x, i) else v (x, i)) * v (y, i) * c =
    v (y, i) * (if i = 0 then -v (x, i) else v (x, i)) * c
  ring

/-- The negative real covariance of the two directional sources is bounded by the
average of the spin correlations over the two source sets. -/
theorem neg_re_source_product_le {d : ℕ} [DecidableEq V] (hs : Bg.SphereUniform.Stmt)
    (g : SpinGraph V) (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (hv : RotorDirections (A ∪ B) v) (hpos : ∀ x y, 0 ≤ g.correlation (d + 1) x y) :
    -(∫ q, rotorDirectionalSource A v q * rotorDirectionalSource B v q ∂g.law (d + 1)).re ≤
      1 / ((d + 1 : ℕ) : ℝ) * ∑ x ∈ A, ∑ y ∈ B, g.correlation (d + 1) x y := by
  let _ : CompactSpace (Sph (d + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  simp_rw [directionalSource_eq_sum]
  change -(∫ q, (∑ x ∈ A, siteSource v x q) * (∑ y ∈ B, siteSource v y q) ∂g.law (d + 1)).re ≤ _
  rw [integral_sum_mul_sum _ _ _ _ _ (continuous_siteSource v) (continuous_siteSource v)]
  simp only [Complex.re_sum, siteSource_cross hs, ← sum_neg_distrib, mul_sum]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  let X : Amb (d + 1) := WithLp.toLp 2 (fun i => v (x, i))
  let Y : Amb (d + 1) := WithLp.toLp 2 (fun i => v (y, i))
  have norm_le (x : V) (hx : x ∈ A ∪ B) :
      ‖(WithLp.toLp 2 (fun i => v (x, i)) : Amb (d + 1))‖ ≤ 1 := by
    have hx' := (hv x hx).2.2
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (by norm_num) (by decide : (2 : ℕ) ≠ 0)
    rw [EuclideanSpace.real_norm_sq_eq] at hh
    norm_num at hh
    exact (not_lt_of_ge hh.le) hx'
  have hdot : -(inner ℝ (flip 0 X) Y) ≤ 1 := by
    have h := abs_real_inner_le_norm (flip 0 X) Y
    rw [LinearIsometryEquiv.norm_map] at h
    have hb : ‖X‖ * ‖Y‖ ≤ 1 := by
      simpa only [one_mul] using
        mul_le_mul (norm_le x (mem_union_left B hx)) (norm_le y (mem_union_right A hy))
          (norm_nonneg _) zero_le_one
    exact (neg_le_abs _).trans (h.trans hb)
  have hc : 0 ≤ g.correlation (d + 1) x y / ((d + 1 : ℕ) : ℝ) :=
    div_nonneg (hpos x y) (by positivity)
  change -(inner ℝ (flip 0 X) Y * _) ≤ _
  rw [← neg_mul, one_div_mul_eq_div]
  exact (mul_le_mul_of_nonneg_right hdot hc).trans_eq (one_mul _)

end

end SigmaModel.RotorCumulantSources
