module

public import Phi44.Proofs.Foundations.GPPS.Limit.SpinPolynomials

/-! # Covariance estimates for locally exponentially bounded tests -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

@[expose] public noncomputable def spinCov (ν : Measure Field) (f h : Field → ℝ) : ℝ :=
  (∫ φ, f φ * h φ ∂ν) - (∫ φ, f φ ∂ν) * ∫ φ, h φ ∂ν

public theorem spinCov_comm (ν : Measure Field) (f h : Field → ℝ) :
    spinCov ν f h = spinCov ν h f := by
  simp only [spinCov, mul_comm]

public theorem spinCov_add (ν : Measure Field) {f k h : Field → ℝ}
    (hf : Integrable f ν) (hk : Integrable k ν)
    (hfh : Integrable (fun φ => f φ * h φ) ν) (hkh : Integrable (fun φ => k φ * h φ) ν) :
    spinCov ν (f + k) h = spinCov ν f h + spinCov ν k h := by
  simp only [spinCov, Pi.add_apply, add_mul, integral_add hf hk, integral_add hfh hkh]
  ring

public theorem spinCov_sub (ν : Measure Field) {f k h : Field → ℝ}
    (hf : Integrable f ν) (hk : Integrable k ν)
    (hfh : Integrable (fun φ => f φ * h φ) ν) (hkh : Integrable (fun φ => k φ * h φ) ν) :
    spinCov ν (f - k) h = spinCov ν f h - spinCov ν k h := by
  simp only [spinCov, Pi.sub_apply, sub_mul, integral_sub hf hk, integral_sub hfh hkh]
  ring

public theorem spinCov_smul (ν : Measure Field) (k : ℝ) (f h : Field → ℝ) :
    spinCov ν (k • f) h = k * spinCov ν f h := by
  simp only [spinCov, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, mul_sub]

/-- Covariance is uniformly bounded in the relative position of the
two finite test regions, in either translation convention. -/
public theorem free_spinCov_bound (hm : GibbsMoments.Stmt)
    (hf : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam C c : ℝ) (d e : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (V W : Finset Site), V.card ≤ d → W.card ≤ e → ∀ {B b f h},
      SpinEnvelope V B C f → SpinEnvelope W b c h →
      |spinCov (freeState g lam) f h| ≤ (B * b) * Z := by
  classical
  obtain ⟨Z, hZ, HZ⟩ := SpinEnvelope.integral_bound hm hf hg lam (C + c) (d + e)
  obtain ⟨X, hX, HX⟩ := SpinEnvelope.integral_bound hm hf hg lam C d
  obtain ⟨Y, hY, HY⟩ := SpinEnvelope.integral_bound hm hf hg lam c e
  refine ⟨Z + X * Y, by positivity, fun V W hV hW {B b f h} hF hH => ?_⟩
  have hc : (V ∪ W).card ≤ d + e := (Finset.card_union_le _ _).trans (Nat.add_le_add hV hW)
  have h₁ := (HZ _ hc (hF.mul hH)).2
  have h₂ := (HX V hV hF).2
  have h₃ := (HY W hW hH).2
  unfold spinCov
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ (B * b) * Z + (B * X) * (b * Y) :=
      add_le_add h₁ (mul_le_mul h₂ h₃ (abs_nonneg _) (mul_nonneg hF.1 hX))
    _ = _ := by ring

private theorem tendsto_zero_of_uniform_error {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} {F : ℕ → ι → ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n a, |f a - F n a| ≤ b n)
    (hF : ∀ n, Tendsto (F n) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (hb.eventually_lt_const (show 0 < ε / 2 by positivity)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hF n) (ε / 2) (by positivity)] with a ha
  rw [Real.dist_eq, sub_zero] at ha ⊢
  have H := abs_add_le (f a - F n a) (F n a)
  rw [sub_add_cancel] at H
  linarith only [H, h n a, ha, hn]

/-- Passing covariance decay to a test with uniformly controlled
approximation error on its fixed set of sites. -/
public theorem free_spinCov_approx_left (hm : GibbsMoments.Stmt)
    (hh : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    {V W : Finset Site} {B C b c D : ℝ} {f h : Field → ℝ}
    (hf : SpinEnvelope V B C f) (hH : SpinEnvelope W b c h)
    (F : ℕ → Field → ℝ) (err : ℕ → ℝ) (he : Tendsto err atTop (𝓝 0))
    (hF : ∀ n, ∃ V B C, SpinEnvelope V B C (F n))
    (hE : ∀ n, SpinEnvelope V (err n) D (f - F n))
    (hlim : ∀ n, Tendsto (fun a : Site => spinCov (freeState g lam) (F n)
      (h ∘ shiftField a)) cofinite (𝓝 0)) :
    Tendsto (fun a : Site => spinCov (freeState g lam) f (h ∘ shiftField a)) cofinite (𝓝 0) := by
  obtain ⟨Z, _, hZ⟩ := free_spinCov_bound hm hh hg lam D c V.card W.card
  apply tendsto_zero_of_uniform_error (b := fun n => (err n * b) * Z)
    (by simpa only [zero_mul] using (he.mul_const b).mul_const Z) _ hlim
  intro n a
  obtain ⟨_, _, _, hFn⟩ := hF n
  have hHa := hH.shift a
  rw [← spinCov_sub _ (hf.integrable hm hh hg lam) (hFn.integrable hm hh hg lam)
    ((hf.mul hHa).integrable hm hh hg lam) ((hFn.mul hHa).integrable hm hh hg lam)]
  exact hZ V (translateSites W a) le_rfl (by simp [translateSites]) (hE n) hHa

/-- The uniform estimate also controls approximations of the translated
test, because every translate has the same number of sites. -/
public theorem free_spinCov_approx_right (hm : GibbsMoments.Stmt)
    (hh : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    {V W : Finset Site} {B C b c D : ℝ} {f h : Field → ℝ}
    (hf : SpinEnvelope V B C f) (hH : SpinEnvelope W b c h)
    (H : ℕ → Field → ℝ) (err : ℕ → ℝ) (he : Tendsto err atTop (𝓝 0))
    (hHp : ∀ n, ∃ W b c, SpinEnvelope W b c (H n))
    (hE : ∀ n, SpinEnvelope W (err n) D (h - H n))
    (hlim : ∀ n, Tendsto (fun a : Site => spinCov (freeState g lam) f
      (H n ∘ shiftField a)) cofinite (𝓝 0)) :
    Tendsto (fun a : Site => spinCov (freeState g lam) f (h ∘ shiftField a)) cofinite (𝓝 0) := by
  obtain ⟨Z, _, hZ⟩ := free_spinCov_bound hm hh hg lam D C W.card V.card
  apply tendsto_zero_of_uniform_error (b := fun n => (err n * B) * Z)
    (by simpa only [zero_mul] using (he.mul_const B).mul_const Z) _ hlim
  intro n a
  obtain ⟨_, _, _, hHn⟩ := hHp n
  have hHa := hH.shift a
  have hHna := hHn.shift a
  simp only [spinCov_comm (freeState g lam) f]
  rw [← spinCov_sub _ (hHa.integrable hm hh hg lam) (hHna.integrable hm hh hg lam)
    ((hHa.mul hf).integrable hm hh hg lam) ((hHna.mul hf).integrable hm hh hg lam)]
  exact hZ (translateSites W a) V (by simp [translateSites]) le_rfl ((hE n).shift a) hf

end Phi44.Proofs.GPPSLimit
