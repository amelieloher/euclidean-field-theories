module

public import Phi44.Proofs.S7b.HsBl.Mollify
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The local energy of a regularized weakly harmonic function

Let `v = w exp(-V)` satisfy `∫ v L u dx = 0` for every compactly supported smooth `u`, with
`L = Δ - ∇V · ∇`. The regularization `v_ρ` gives a `C¹` function `exp(V) v_ρ` whose gradient is
bounded on a ball by the gradient of a cutoff and by the oscillation of `∇V` at the scale of `ρ`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace Filter Topology
open scoped ContDiff

namespace Phi44.Proofs.HsBl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem locallyIntegrable_mul_continuous {g a : E → ℝ} (hg : LocallyIntegrable g)
    (ha : Continuous a) : LocallyIntegrable fun x => g x * a x :=
  locallyIntegrable_iff.mpr fun _ hK =>
    (hg.integrableOn_isCompact hK).mul_continuousOn ha.continuousOn hK

private abbrev B (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := stdOrthonormalBasis ℝ E

variable {V v : E → ℝ}

private theorem le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

/-- The locally integrable drift contribution to the regularized flux. -/
private theorem drift_locallyIntegrable (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v) (z : E) :
    LocallyIntegrable fun y => v y * dd z V y :=
  locallyIntegrable_mul_continuous hv (contDiff_dd hV (m := 0) (by norm_num) z).continuous

/-- The flux of the regularized equation in the direction `z`. -/
private def flux (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v) {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (z x : E) : ℝ :=
  dd_src z (moll_src hv hρ.continuous hc) x
      (contDiff_moll hv hρ hc |>.differentiable (by simp) x) +
    moll_src (drift_locallyIntegrable hV hv z) hρ.continuous hc x

/-- The commutator of the regularization with the drift. -/
private def comm (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v) {ρ : E → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (z x : E) : ℝ :=
  moll_src (drift_locallyIntegrable hV hv z) hρ hc x -
    moll_src hv hρ hc x * dd_src z V x (hV.differentiable (by norm_num) x)

/-- The regularized function `exp(V) v_ρ` for admissible inputs. -/
@[expose] def regular {V v ρ : E → ℝ} (_hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v)
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (x : E) : ℝ :=
  Real.exp (V x) * moll_src hv hρ hc x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a reflected translate. -/
theorem dd_reflect {u : E → ℝ} (hu : ContDiff ℝ 1 u) (z x y : E) :
    dd z (fun y => u (x - y)) y = -dd z u (x - y) := by
  have h1 : HasFDerivAt (fun y : E => x - y) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 : HasFDerivAt (fun y => u (x - y)) _ y :=
    (hu.differentiable (by norm_num) (x - y)).hasFDerivAt.comp y h1
  rw [dd, h2.fderiv]
  simp [dd]

private theorem contDiff_flux (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v) {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (z : E) : ContDiff ℝ 1 (flux hV hv hρ hc z) := by
  have hz := (contDiff_dd hV (m := 0) (by norm_num) z).continuous
  exact (contDiff_dd ((contDiff_moll hv hρ hc).of_le (le_infty 2))
    (by norm_num) z).add ((contDiff_moll (locallyIntegrable_mul_continuous hv hz) hρ hc).of_le
      (le_infty 1))

/-- The regularized equation: the flux is divergence free. -/
private theorem sum_dd_flux (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v)
    (h : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → ∫ x, v x * generator V u x = 0)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (x : E) :
    ∑ i, dd (B E i) (flux hV hv hρ hc (B E i)) x = 0 := by
  have hz (z : E) := (contDiff_dd hV (m := 0) (by norm_num) z).continuous
  have hli (z : E) := locallyIntegrable_mul_continuous hv (hz z)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (le_infty 1)
  have hd (z : E) : ContDiff ℝ ∞ (dd z ρ) := contDiff_dd hρ (by simp) z
  have hd' (z : E) : Continuous (dd z (dd z ρ)) :=
    (contDiff_dd (hd z) (m := ∞) (by simp) z).continuous
  have hi (z : E) : Integrable fun y =>
      v y * (dd z (dd z ρ) (x - y) + dd z V y * dd z ρ (x - y)) := by
    refine ((integrable_moll_integrand hv (hd' z) (compact_dd (compact_dd hc z) z) x).add
      (integrable_moll_integrand (hli z) (hd z).continuous (compact_dd hc z) x)).congr
      (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    ring
  have e1 (z : E) : dd z (flux hV hv hρ hc z) x =
      ∫ y, v y * (dd z (dd z ρ) (x - y) + dd z V y * dd z ρ (x - y)) := by
    have d1 : ContDiff ℝ 1 (dd z (moll v ρ)) :=
      contDiff_dd ((contDiff_moll hv hρ hc).of_le (le_infty 2)) (by norm_num) z
    have d2 : ContDiff ℝ 1 (moll (fun y => v y * dd z V y) ρ) :=
      (contDiff_moll (hli z) hρ hc).of_le (le_infty 1)
    have hs : HasFDerivAt (flux hV hv hρ hc z) _ x :=
      (d1.differentiable (by norm_num) x).hasFDerivAt.add
        (d2.differentiable (by norm_num) x).hasFDerivAt
    rw [dd, hs.fderiv, add_apply]
    change dd z (dd z (moll v ρ)) x + dd z (moll (fun y => v y * dd z V y) ρ) x = _
    rw [dd_moll hv hρ1 hc, dd_moll hv ((hd z).of_le (le_infty 1)) (compact_dd hc z),
      dd_moll (hli z) hρ1 hc, moll, moll, ← integral_add
        (integrable_moll_integrand hv (hd' z) (compact_dd (compact_dd hc z) z) x)
        (integrable_moll_integrand (hli z) (hd z).continuous (compact_dd hc z) x)]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  let u : E → ℝ := fun y => ρ (x - y)
  have hu : ContDiff ℝ ∞ u := hρ.comp (contDiff_const.sub contDiff_id)
  have huc : HasCompactSupport u := hc.comp_homeomorph (Homeomorph.subLeft x)
  have h0 := h u hu huc
  simp only [e1]
  rw [← integral_finsetSum _ fun i _ => hi (B E i), ← h0]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [generator_eq_sum (B E) V (hu.of_le (le_infty 2)), ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have k1 : dd (B E i) u = fun y => -dd (B E i) ρ (x - y) := funext fun y => dd_reflect hρ1 _ x y
  have k2 : dd (B E i) (fun y => -dd (B E i) ρ (x - y)) y = dd (B E i) (dd (B E i) ρ) (x - y) := by
    have k3 := dd_reflect (((hd (B E i)).of_le (le_infty 1)).neg) (B E i) x y
    refine k3.trans ?_
    rw [dd, fderiv_fun_neg, neg_apply, neg_neg]
    rfl
  rw [k1, k2, smul_eq_mul]
  ring

/-- The flux pairs to zero with every gradient. -/
private theorem sum_integral_flux (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v)
    (h : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → ∫ x, v x * generator V u x = 0)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) {η : E → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∑ i, ∫ x, flux hV hv hρ hc (B E i) x * dd (B E i) η x = 0 := by
  have hf (i) := contDiff_flux hV hv hρ hc (B E i)
  have i1 (i) : Integrable fun x => flux hV hv hρ hc (B E i) x * dd (B E i) η x :=
    ((hf i).continuous.mul (contDiff_dd hη (m := 0) (by norm_num) _).continuous
      ).integrable_of_hasCompactSupport (compact_dd hηc _).mul_left
  have i2 (i) : Integrable fun x => dd (B E i) (flux hV hv hρ hc (B E i)) x * η x :=
    ((contDiff_dd (hf i) (m := 0) (by norm_num) _).continuous.mul hη.continuous
      ).integrable_of_hasCompactSupport hηc.mul_left
  have e (i) : ∫ x, flux hV hv hρ hc (B E i) x * dd (B E i) η x =
      -∫ x, dd (B E i) (flux hV hv hρ hc (B E i)) x * η x := by
    have h0 := integral_dd_eq_zero ((hf i).mul hη) hηc.mul_left (B E i)
    have hp (x : E) : dd (B E i) (fun x => flux hV hv hρ hc (B E i) x * η x) x =
        flux hV hv hρ hc (B E i) x * dd (B E i) η x + dd (B E i) (flux hV hv hρ hc (B E i)) x * η x := by
      have hd : HasFDerivAt (fun x => flux hV hv hρ hc (B E i) x * η x) _ x :=
        ((hf i).differentiable (by norm_num) x).hasFDerivAt.mul
          (hη.differentiable (by norm_num) x).hasFDerivAt
      rw [dd, hd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, dd]
      ring
    rw [integral_congr_ae (Eventually.of_forall hp), integral_add (i1 i) (i2 i)] at h0
    linarith only [h0]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => i2 i]
  simp only [← Finset.sum_mul, sum_dd_flux hV hv h hρ hc, zero_mul, integral_zero, neg_zero]

theorem contDiff_regular (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v) {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) : ContDiff ℝ 1 (regular hV hv hρ.continuous hc) :=
  hV.exp.mul ((contDiff_moll hv hρ hc).of_le (le_infty 1))

private theorem dd_regular (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v) {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (z x : E) :
    flux hV hv hρ hc z x = Real.exp (-V x) * dd z (regular hV hv hρ.continuous hc) x + comm hV hv hρ.continuous hc z x := by
  have h1 : HasFDerivAt (regular hV hv hρ.continuous hc) _ x :=
    ((hV.differentiable (by norm_num) x).hasFDerivAt.exp).mul
      (((contDiff_moll hv hρ hc).of_le (le_infty 1)).differentiable (by norm_num) x).hasFDerivAt
  have h2 : Real.exp (-V x) * Real.exp (V x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : dd z (regular hV hv hρ.continuous hc) x =
      Real.exp (V x) * (dd z (moll v ρ) x + moll v ρ x * dd z V x) := by
    rw [dd, h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, dd, moll_src]
    ring
  rw [h3, ← mul_assoc, h2]
  simp only [flux, comm, dd_src, moll_src]
  have hm : moll_src hv hρ.continuous hc = moll v ρ := rfl
  rw [hm]
  ring

/-- The regularized function at the weight `exp(V / 2)`. -/
private theorem weighted_moll_le {ψ : E → ℝ} (hV : Continuous V) (hψ : LocallyIntegrable ψ)
    (hv : ∀ y, v y = ψ y * Real.exp (-V y / 2)) (φ : ContDiffBump (0 : E)) (x : E) {a : E → ℝ}
    (ha : Continuous a) {r : ℝ} (hr : ∀ y, dist y x < φ.rOut → |a y| ≤ r)
    (h : ∀ y, dist y x < φ.rOut → V x - V y ≤ 1) :
    Real.exp (V x / 2) * |moll (fun y => v y * a y) (φ.normed volume) x| ≤
      2 * r * moll (fun y => |ψ y|) (φ.normed volume) x := by
  have hva : LocallyIntegrable fun y => Real.exp (V x / 2) * (v y * a y) := by
    have h1 := locallyIntegrable_mul_continuous hψ
      (a := fun y => Real.exp (V x / 2) * (Real.exp (-V y / 2) * a y)) (by fun_prop)
    refine h1.congr (Eventually.of_forall fun y => ?_)
    simp only [hv]
    ring
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2) : ℝ)
    rw [Real.exp_neg] at h1
    have h2 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2))⁻¹ := by linarith only [h1]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h2
  rw [← abs_of_pos (Real.exp_pos (V x / 2)), ← abs_mul, ← moll_const_mul, ← moll_const_mul]
  refine abs_moll_le (by simpa only [abs_of_pos (Real.exp_pos (V x / 2))] using hva)
    (LocallyIntegrable.smul (fun z => (hψ z).norm) (2 * r)) φ x fun y hy => ?_
  rw [hv]
  have h1 : Real.exp (V x / 2) * Real.exp (-V y / 2) ≤ 2 := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [h y hy])).trans he
  have h2 : |Real.exp (V x / 2) * (ψ y * Real.exp (-V y / 2) * a y)| =
      (Real.exp (V x / 2) * Real.exp (-V y / 2)) * |a y| * |ψ y| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h1 (hr y hy) (abs_nonneg _) (by norm_num)) (abs_nonneg _)

private theorem comm_eq_moll (hV : ContDiff ℝ 1 V) (hv : LocallyIntegrable v) {ρ : E → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (z x : E) :
    comm hV hv hρ hc z x = moll (fun y => v y * (dd z V y - dd z V x)) ρ x := by
  have hz := (contDiff_dd hV (m := 0) (by norm_num) z).continuous
  rw [comm, moll_src, moll_src, dd_src, moll, moll, moll, ← integral_mul_const, ← integral_sub
    (integrable_moll_integrand (locallyIntegrable_mul_continuous hv hz) hρ hc x)
    ((integrable_moll_integrand hv hρ hc x).mul_const _)]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

private theorem regular_flux_pointwise {ψ χ : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hψ : LocallyIntegrable ψ) (hv : LocallyIntegrable v)
    (hvψ : ∀ y, v y = ψ y * Real.exp (-V y / 2))
    (φ : ContDiffBump (0 : E)) (hχ : ContDiff ℝ 1 χ)
    (hχ1 : ∀ x, |χ x| ≤ 1) {Λ r : ℝ}
    (hΛ : ∀ i x, |dd (B E i) χ x| ≤ Λ)
    (hnear : ∀ x ∈ tsupport χ, ∀ y, dist y x < φ.rOut → V x - V y ≤ 1 ∧
      ∀ i, |dd (B E i) V y - dd (B E i) V x| ≤ r)
    (i : Fin (Module.finrank ℝ E)) (x : E) :
    let ρ := φ.normed (volume : Measure E)
    let hρ : ContDiff ℝ ∞ ρ := φ.contDiff_normed
    let hc : HasCompactSupport ρ := φ.hasCompactSupport_normed
    let W := regular hV hv hρ.continuous hc
    let η : E → ℝ := fun x => χ x ^ 2 * W x
    let N := moll (fun y => |ψ y|) ρ
    Real.exp (-V x) * χ x ^ 2 * dd (B E i) W x ^ 2 ≤
      2 * (flux hV hv hρ hc (B E i) x * dd (B E i) η x) +
        (16 * Λ ^ 2 + 4 * r ^ 2) * N x ^ 2 := by
  intro ρ hρ hc W η N
  have hW : ContDiff ℝ 1 W := contDiff_regular hV hv hρ hc
  have hη : ContDiff ℝ 1 η := (hχ.pow 2).mul hW
  let g : Fin (Module.finrank ℝ E) → E → ℝ := fun j y =>
    Real.exp (-V y) * χ y ^ 2 * dd (B E j) W y ^ 2
  change g i x ≤ _
  let m := moll v ρ x
  let e := Real.exp (V x / 2)
  let e' := Real.exp (-V x / 2)
  have he : e * e' = 1 := by rw [← Real.exp_add]; simp [neg_div]
  have he1 : Real.exp (-V x) = e' ^ 2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hWx : W x = e ^ 2 * m := by
    rw [pow_two, ← Real.exp_add, add_halves]; rfl
  let p := dd (B E i) W x
  let q := dd (B E i) χ x
  let R := comm hV hv hρ.continuous hc (B E i) x
  have hη' : dd (B E i) η x = χ x ^ 2 * p + 2 * χ x * q * W x := by
    have h1 : HasFDerivAt η _ x := ((hχ.differentiable (by norm_num) x).hasFDerivAt.pow 2).mul
      (hW.differentiable (by norm_num) x).hasFDerivAt
    rw [dd, h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, p, q, dd, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, nsmul_eq_mul]
    ring
  have hsq : 2 * (flux hV hv hρ hc (B E i) x * dd (B E i) η x) - g i x +
      (4 * (e * m * q) ^ 2 + (e * χ x * R) ^ 2) =
      (e' * χ x * p + 2 * (e * m * q) + e * χ x * R) ^ 2 := by
    have hf : flux hV hv hρ hc (B E i) x = e' ^ 2 * p + R := by
      rw [dd_regular hV hv hρ hc, he1]
    have hgx : g i x = e' ^ 2 * χ x ^ 2 * p ^ 2 := by simp only [g, he1]; rfl
    rw [hf, hη', hgx, hWx]
    linear_combination (4 * χ x * p * q * m * (e * e') - 2 * χ x ^ 2 * p * R) * he
  have hQS : 4 * (e * m * q) ^ 2 + (e * χ x * R) ^ 2 ≤
      (16 * Λ ^ 2 + 4 * r ^ 2) * N x ^ 2 := by
    by_cases hx : x ∈ tsupport χ
    · have b1 : e * |m| ≤ 2 * N x := by
        have h1 := weighted_moll_le hV.continuous hψ hvψ φ x (a := fun _ => 1) continuous_const
          (r := 1) (fun _ _ => by simp) fun y hy => (hnear x hx y hy).1
        simpa only [mul_one] using h1
      have b2 : e * |R| ≤ 2 * r * N x := by
        have h1 := weighted_moll_le hV.continuous hψ hvψ φ x
          (a := fun y => dd (B E i) V y - dd (B E i) V x)
          ((contDiff_dd hV (m := 0) (by norm_num) _).continuous.sub continuous_const) (r := r)
          (fun y hy => (hnear x hx y hy).2 i) fun y hy => (hnear x hx y hy).1
        rwa [← comm_eq_moll hV hv φ.continuous_normed hc] at h1
      have c1 : (e * m) ^ 2 ≤ (2 * N x) ^ 2 := by
        rw [mul_pow, ← sq_abs m, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) b1 2
      have c2 : (e * R) ^ 2 ≤ (2 * r * N x) ^ 2 := by
        rw [mul_pow, ← sq_abs R, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) b2 2
      have c3 : q ^ 2 ≤ Λ ^ 2 := by
        rw [← sq_abs q]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΛ i x) 2
      have c4 : χ x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hχ1 x)
      calc 4 * (e * m * q) ^ 2 + (e * χ x * R) ^ 2 =
          4 * ((e * m) ^ 2 * q ^ 2) + (e * R) ^ 2 * χ x ^ 2 := by ring
        _ ≤ 4 * ((2 * N x) ^ 2 * Λ ^ 2) + (2 * r * N x) ^ 2 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul c1 c3 (sq_nonneg _) (sq_nonneg _)) (by norm_num))
            (mul_le_mul c2 c4 (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
    · have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h2 : q = 0 := by
        have h0 : χ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        simp only [q, dd]
        rw [h0.fderiv_eq]
        simp
      rw [h1, h2]
      have : 0 ≤ (16 * Λ ^ 2 + 4 * r ^ 2) * N x ^ 2 := by positivity
      simpa using this
  have h0 := sq_nonneg (e' * χ x * p + 2 * (e * m * q) + e * χ x * R)
  linarith only [hsq, hQS, h0]

private theorem integral_of_flux_bound {g fluxTerm : Fin (Module.finrank ℝ E) → E → ℝ}
    {N : E → ℝ} {C M : ℝ} (hC : 0 ≤ C) (hN : Integrable fun x => N x ^ 2)
    (hN2 : (∫ x, N x ^ 2) ≤ M) (hg : ∀ i, Integrable (g i))
    (hg0 : ∀ i x, 0 ≤ g i x) (hfl : ∀ i, Integrable (fluxTerm i))
    (hflux : (∑ i, ∫ x, fluxTerm i x) = 0)
    (hpt : ∀ i x, g i x ≤ 2 * fluxTerm i x + C * N x ^ 2)
    (i : Fin (Module.finrank ℝ E)) :
    (∫ x, g i x) ≤ Module.finrank ℝ E * (C * M) := by
  calc
    (∫ x, g i x) ≤ ∑ j, ∫ x, g j x :=
      Finset.single_le_sum (f := fun j => ∫ x, g j x)
        (fun j _ => integral_nonneg (hg0 j)) (Finset.mem_univ i)
    _ ≤ ∑ j, (2 * (∫ x, fluxTerm j x) + C * ∫ x, N x ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hfl j).const_mul 2)
        (hN.const_mul _)]
      exact integral_mono (hg j) (((hfl j).const_mul 2).add (hN.const_mul _)) (hpt j)
    _ = ∑ _j : Fin (Module.finrank ℝ E), C * ∫ x, N x ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hflux, mul_zero, zero_add]
    _ ≤ ∑ _j : Fin (Module.finrank ℝ E), C * M :=
      Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left hN2 hC
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The energy of the regularized function inside a cutoff `χ` of slope `Λ`, for a bump at whose
scale `V` oscillates by at most `1` and `∇V` by at most `r`. -/
theorem integral_energy_regular_le {ψ χ : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hψ : LocallyIntegrable ψ) (hψ2 : Integrable fun x => ψ x ^ 2) (hv : LocallyIntegrable v)
    (hvψ : ∀ y, v y = ψ y * Real.exp (-V y / 2))
    (h : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → ∫ x, v x * generator V u x = 0)
    (φ : ContDiffBump (0 : E)) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, |χ x| ≤ 1) {Λ r : ℝ}
    (hΛ : ∀ i x, |dd (stdOrthonormalBasis ℝ E i) χ x| ≤ Λ)
    (hnear : ∀ x ∈ tsupport χ, ∀ y, dist y x < φ.rOut → V x - V y ≤ 1 ∧
      ∀ i, |dd (stdOrthonormalBasis ℝ E i) V y - dd (stdOrthonormalBasis ℝ E i) V x| ≤ r)
    (i : Fin (Module.finrank ℝ E)) :
    Integrable (fun x => Real.exp (-V x) * χ x ^ 2 *
      dd (stdOrthonormalBasis ℝ E i) (regular (ρ := φ.normed volume) hV hv φ.continuous_normed φ.hasCompactSupport_normed) x ^ 2) ∧
    ∫ x, Real.exp (-V x) * χ x ^ 2 *
      dd (stdOrthonormalBasis ℝ E i) (regular (ρ := φ.normed volume) hV hv φ.continuous_normed φ.hasCompactSupport_normed) x ^ 2 ≤
      Module.finrank ℝ E * ((16 * Λ ^ 2 + 4 * r ^ 2) * ∫ x, ψ x ^ 2) := by
  let ρ := φ.normed (volume : Measure E)
  have hρ : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  let W := regular hV hv hρ.continuous hc
  have hW : ContDiff ℝ 1 W := contDiff_regular hV hv hρ hc
  let N := moll (fun y => |ψ y|) ρ
  obtain ⟨hN, hN2⟩ := integral_moll_sq_le (ψ := fun y => |ψ y|) (fun z => (hψ z).norm)
    (by simpa only [sq_abs] using hψ2) φ
  simp only [sq_abs] at hN2
  let η : E → ℝ := fun x => χ x ^ 2 * W x
  have hη : ContDiff ℝ 1 η := (hχ.pow 2).mul hW
  have hηc : HasCompactSupport η := hχc.mono fun x hx h0 => hx (by simp [η, h0])
  let g : Fin (Module.finrank ℝ E) → E → ℝ := fun i x =>
    Real.exp (-V x) * χ x ^ 2 * dd (B E i) W x ^ 2
  have hg (i) : Integrable (g i) := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hχc.mono fun x hx h0 => hx (by simp [g, h0]))
    have h1 := (contDiff_dd hW (m := 0) (by norm_num) (B E i)).continuous
    have h2 := hV.continuous
    have h3 := hχ.continuous
    fun_prop
  have hfl (i) : Integrable fun x => flux hV hv hρ hc (B E i) x * dd (B E i) η x :=
    ((contDiff_flux hV hv hρ hc (B E i)).continuous.mul
      (contDiff_dd hη (m := 0) (by norm_num) _).continuous).integrable_of_hasCompactSupport
      (compact_dd hηc _).mul_left
  exact ⟨hg i, integral_of_flux_bound (by positivity) hN hN2 hg
    (fun j x => show 0 ≤ Real.exp (-V x) * χ x ^ 2 * dd (B E j) W x ^ 2 by positivity)
    hfl (sum_integral_flux hV hv h hρ hc hη hηc) (regular_flux_pointwise hV hψ hv hvψ φ hχ hχ1 hΛ hnear) i⟩

end Phi44.Proofs.HsBl
