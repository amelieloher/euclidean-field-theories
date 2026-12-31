module

public import KPZ.Proofs.Sec11.Kernels.Compare
public import KPZ.Proofs.Sec11.Kernels.CutGeometry

/-! Local comparison of two intervals using a common cut from each end. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

@[expose] public noncomputable def cutMaximum (W : KernelScale Cw) (η : Mollifier)
    (s u t : ℝ) (x y : Plane) (ω : W.Ω) : ℝ :=
  ⨆ z : Plane, W.landscape η s u x z ω + W.landscape η u t z y ω

public structure CutApprox (W : KernelScale Cw) (η : Mollifier)
    (s u t : ℝ) (x y : Plane) (ω : W.Ω) (R e : ℝ) : Prop where
  attained : IsAttainedMax (fun z => W.landscape η s u x z ω + W.landscape η u t z y ω)
    (cutMaximum W η s u t x y ω)
  confined : ∀ z, W.landscape η s u x z ω + W.landscape η u t z y ω =
    cutMaximum W η s u t x y ω → ‖z‖ ≤ R
  error : |W.landscape η s t x y ω - cutMaximum W η s u t x y ω| ≤ e

/-- Cut approximation with a common polynomial bound on all relevant locations. -/
public theorem cutApprox_of_error (W : KernelScale Cw) {s u t D M V α e : ℝ}
    (hT : 0 < W.T) (hsu : W.T * s + 2 ≤ W.T * u) (hut : W.T * u + 2 ≤ W.T * t)
    (hD : 1 ≤ D) (hD' : t - s ≤ D) (hM : 1 ≤ M) (hV : 1 ≤ V) (hα : α ≤ 1)
    {ω : W.Ω} {x y : Plane} (hx : ‖x‖ < M) (hy : ‖y‖ < M)
    (h₁ : weightedGain α (fun x z => W.gain η s u x z ω) ≤ ENNReal.ofReal (D * V))
    (h₂ : weightedGain α (fun z y => W.gain η u t z y ω) ≤ ENNReal.ofReal (D * V))
    (he : |W.landscape η s t x y ω - cutMaximum W η s u t x y ω| ≤ e) :
    CutApprox W η s u t x y ω ((2 + 20 * D ^ 2) * M * V) e := by
  have hn : 0 ≤ D * V := mul_nonneg (zero_le_one.trans hD) (zero_le_one.trans hV)
  obtain ⟨ha, hc, _⟩ := cut_laplace W hT hsu hut hM hn hα h₁ h₂ hx hy
  refine ⟨ha, fun z hz => (hc z hz).le.trans ?_, he⟩
  have hMv : M ≤ M * V := le_mul_of_one_le_right (zero_le_one.trans hM) hV
  have hMv' : 1 ≤ M * V := hM.trans hMv
  have hDb := mul_le_mul_of_nonneg_right hD'
    (show 0 ≤ 20 * M * (D * V) by positivity)
  nlinarith only [hDb, hMv, hMv']

private theorem short_difference {M V R τ q a b g₁ g₂ : ℝ} {x y z : Plane}
    (hM : 1 ≤ M) (hV : 1 ≤ V) (hR : 0 ≤ R) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hq : q ≤ 1 / 3) (ha : τ ^ (1 / 3 : ℝ) ≤ a) (hb : τ ^ (1 / 3 : ℝ) ≤ b)
    (hab : |a - b| ≤ τ) (hxy : ‖x - y‖ ≤ τ) (hx : ‖x‖ < M) (hy : ‖y‖ < M)
    (hz : ‖z‖ ≤ R * M * V)
    (hg₁ : |g₁| ≤ (2 * V * τ ^ q) * (1 + ‖x‖ + ‖z‖))
    (hg₂ : |g₂| ≤ (2 * V * τ ^ q) * (1 + ‖y‖ + ‖z‖)) :
    |(g₁ - ‖z - x‖ ^ 2 / (2 * a)) - (g₂ - ‖z - y‖ ^ 2 / (2 * b))| ≤
      (4 * (R + 2) + (R + 2) ^ 2) * M ^ 2 * V ^ 2 * τ ^ q := by
  have hM0 := zero_lt_one.trans_le hM
  have hV0 := zero_lt_one.trans_le hV
  have hMv : M ≤ M * V := le_mul_of_one_le_right hM0.le hV
  have hMv' : 1 ≤ M * V := hM.trans hMv
  have hz' : ‖z - x‖ ≤ (R + 1) * M * V :=
    (norm_sub_le _ _).trans (by nlinarith only [hz, hx, hMv])
  have hh := short_parabola_bound hτ hτ1 ha hb hab hxy hz'
  have hfactor : 1 + (R + 1) * M * V ≤ (R + 2) * M * V := by nlinarith only [hMv']
  have hb₁ : 1 + ‖x‖ + ‖z‖ ≤ (R + 2) * M * V := by nlinarith only [hz, hx, hMv, hMv']
  have hb₂ : 1 + ‖y‖ + ‖z‖ ≤ (R + 2) * M * V := by nlinarith only [hz, hy, hMv, hMv']
  have hpow : τ ^ (1 / 3 : ℝ) ≤ τ ^ q := Real.rpow_le_rpow_of_exponent_ge hτ hτ1 hq
  have hpar := hh.trans (mul_le_mul
    (pow_le_pow_left₀ (show 0 ≤ 1 + (R + 1) * M * V by positivity) hfactor _)
    hpow (Real.rpow_nonneg hτ.le _) (sq_nonneg _))
  have hg₁' := hg₁.trans (mul_le_mul_of_nonneg_left hb₁
    (show 0 ≤ 2 * V * τ ^ q by positivity))
  have hg₂' := hg₂.trans (mul_le_mul_of_nonneg_left hb₂
    (show 0 ≤ 2 * V * τ ^ q by positivity))
  have he : (g₁ - ‖z - x‖ ^ 2 / (2 * a)) - (g₂ - ‖z - y‖ ^ 2 / (2 * b)) =
      (g₁ - g₂) - (‖z - x‖ ^ 2 / (2 * a) - ‖z - y‖ ^ 2 / (2 * b)) := by ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hg₁' hg₂')) hpar)
    |>.trans ?_
  have hM' : M ≤ M ^ 2 := by nlinarith [mul_nonneg hM0.le (sub_nonneg.2 hM)]
  have he' : (2 * V * τ ^ q) * ((R + 2) * M * V) + (2 * V * τ ^ q) * ((R + 2) * M * V) =
      (4 * (R + 2) * V ^ 2 * τ ^ q) * M := by ring
  rw [he']
  refine (add_le_add (mul_le_mul_of_nonneg_left hM' (by positivity)) le_rfl).trans_eq ?_
  ring

public theorem linear_weight {α : ℝ} (hα : α ≤ 1) (x y : Plane) :
    (1 + ‖x‖ + ‖y‖) ^ α ≤ 1 + ‖x‖ + ‖y‖ := by
  calc
    _ ≤ (1 + ‖x‖ + ‖y‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      ((le_add_of_nonneg_right (norm_nonneg x)).trans (le_add_of_nonneg_right (norm_nonneg y))) hα
    _ = _ := Real.rpow_one _

public theorem move_start (W : KernelScale Cw) {a a' u b M V R τ q α e : ℝ} {ω : W.Ω}
    {x x' y : Plane} (hM : 1 ≤ M) (hV : 1 ≤ V) (hR : 0 ≤ R) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hq : q ≤ 1 / 3) (hα : α ≤ 1) (ha : τ ^ (1 / 3 : ℝ) ≤ u - a)
    (ha' : τ ^ (1 / 3 : ℝ) ≤ u - a') (haa : |a - a'| ≤ τ)
    (hxx : ‖x - x'‖ ≤ τ) (hx : ‖x‖ < M) (hx' : ‖x'‖ < M)
    (hg : weightedGain α (fun x z => W.gain η a u x z ω) ≤ ENNReal.ofReal (2 * V * τ ^ q))
    (hg' : weightedGain α (fun x z => W.gain η a' u x z ω) ≤ ENNReal.ofReal (2 * V * τ ^ q))
    (hc : CutApprox W η a u b x y ω (R * M * V) e)
    (hc' : CutApprox W η a' u b x' y ω (R * M * V) e) :
    |W.landscape η a b x y ω - W.landscape η a' b x' y ω| ≤
      (4 * (R + 2) + (R + 2) ^ 2) * M ^ 2 * V ^ 2 * τ ^ q + 2 * e := by
  have hd : |(u - a) - (u - a')| ≤ τ := by rw [show u - a - (u - a') = a' - a by ring, abs_sub_comm]; exact haa
  have hg₀ : 0 ≤ 2 * V * τ ^ q := by positivity
  have hg₁ (z : Plane) : |W.gain η a u x z ω| ≤ 2 * V * τ ^ q * (1 + ‖x‖ + ‖z‖) :=
    (weighted_pointwise hg₀ hg x z).trans (mul_le_mul_of_nonneg_left (linear_weight hα x z) hg₀)
  have hg₂ (z : Plane) : |W.gain η a' u x' z ω| ≤ 2 * V * τ ^ q * (1 + ‖x'‖ + ‖z‖) :=
    (weighted_pointwise hg₀ hg' x' z).trans (mul_le_mul_of_nonneg_left (linear_weight hα x' z) hg₀)
  obtain ⟨hmax, z, hz⟩ := hc.attained
  obtain ⟨hmax', z', hz'⟩ := hc'.attained
  have hdiff (w : Plane) (hw : ‖w‖ ≤ R * M * V) :
      |W.landscape η a u x w ω - W.landscape η a' u x' w ω| ≤
        (4 * (R + 2) + (R + 2) ^ 2) * M ^ 2 * V ^ 2 * τ ^ q := by
    have hh := short_difference hM hV hR hτ hτ1 hq ha ha' hd hxx hx hx' hw (hg₁ w) (hg₂ w)
    simpa only [KernelScale.gain, norm_sub_rev x w, norm_sub_rev x' w, add_sub_cancel_right] using hh
  exact compare_attained
    (f := fun w => W.landscape η a u x w ω) (g := fun w => W.landscape η a' u x' w ω)
    (h := fun w => W.landscape η u b w y ω) (x := z) (y := z')
    hc.error hc'.error hz hz' hmax hmax'
    (hdiff z (hc.confined z hz)) (hdiff z' (hc'.confined z' hz'))

public theorem move_end (W : KernelScale Cw) {a v b b' M V R τ q α e : ℝ} {ω : W.Ω}
    {x y y' : Plane} (hM : 1 ≤ M) (hV : 1 ≤ V) (hR : 0 ≤ R) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hq : q ≤ 1 / 3) (hα : α ≤ 1) (hb : τ ^ (1 / 3 : ℝ) ≤ b - v)
    (hb' : τ ^ (1 / 3 : ℝ) ≤ b' - v) (hbb : |b - b'| ≤ τ)
    (hyy : ‖y - y'‖ ≤ τ) (hy : ‖y‖ < M) (hy' : ‖y'‖ < M)
    (hg : weightedGain α (fun z y => W.gain η v b z y ω) ≤ ENNReal.ofReal (2 * V * τ ^ q))
    (hg' : weightedGain α (fun z y => W.gain η v b' z y ω) ≤ ENNReal.ofReal (2 * V * τ ^ q))
    (hc : CutApprox W η a v b x y ω (R * M * V) e)
    (hc' : CutApprox W η a v b' x y' ω (R * M * V) e) :
    |W.landscape η a b x y ω - W.landscape η a b' x y' ω| ≤
      (4 * (R + 2) + (R + 2) ^ 2) * M ^ 2 * V ^ 2 * τ ^ q + 2 * e := by
  have hd : |(b - v) - (b' - v)| ≤ τ := by rwa [show b - v - (b' - v) = b - b' by ring]
  have hg₀ : 0 ≤ 2 * V * τ ^ q := by positivity
  have hweight (z y : Plane) : (1 + ‖z‖ + ‖y‖) ^ α ≤ 1 + ‖y‖ + ‖z‖ :=
    (linear_weight hα z y).trans_eq (by ring)
  obtain ⟨hmax, z, hz⟩ := hc.attained
  obtain ⟨hmax', z', hz'⟩ := hc'.attained
  have hdiff (w : Plane) (hw : ‖w‖ ≤ R * M * V) :
      |W.landscape η v b w y ω - W.landscape η v b' w y' ω| ≤
        (4 * (R + 2) + (R + 2) ^ 2) * M ^ 2 * V ^ 2 * τ ^ q := by
    have h₁ := (weighted_pointwise hg₀ hg w y).trans
      (mul_le_mul_of_nonneg_left (hweight w y) hg₀)
    have h₂ := (weighted_pointwise hg₀ hg' w y').trans
      (mul_le_mul_of_nonneg_left (hweight w y') hg₀)
    have hh := short_difference hM hV hR hτ hτ1 hq hb hb' hd hyy hy hy' hw h₁ h₂
    simpa only [KernelScale.gain, add_sub_cancel_right] using hh
  exact compare_attained
    (f := fun w => W.landscape η v b w y ω) (g := fun w => W.landscape η v b' w y' ω)
    (h := fun w => W.landscape η a v x w ω) (x := z) (y := z')
    hc.error hc'.error ((add_comm _ _).trans hz) ((add_comm _ _).trans hz')
    (fun w => (add_comm _ _).le.trans (hmax w)) (fun w => (add_comm _ _).le.trans (hmax' w))
    (hdiff z (hc.confined z hz)) (hdiff z' (hc'.confined z' hz'))

end KPZ.KernelEstimates
