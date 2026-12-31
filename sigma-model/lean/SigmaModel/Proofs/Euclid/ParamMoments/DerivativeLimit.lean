module

public import SigmaModel.Proofs.Euclid.ParamMoments.MeanCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Convergence of coordinate derivatives from uniform higher bounds

P2:L2635, finite-difference passage for EuclidParamMeanLimit.
-/

public section

open Filter Set Finset
open scoped Topology

namespace SigmaModel.ParamMoments

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem coord_line {f : (κ → ℝ) → ℝ} {x : κ → ℝ} {t : ℝ}
    (k : κ) (hf : DifferentiableAt ℝ f (x+t • Pi.single k 1)) :
    HasDerivAt (fun s : ℝ => f (x+s • Pi.single k 1))
      (Bg.coordDeriv k f (x+t • Pi.single k 1)) t := by
  have hd := hasDerivAt_line hf
  convert hd using 1
  simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq']

private theorem slope_error {V : Set (κ → ℝ)} (hV : IsOpen V)
    {f : (κ → ℝ) → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) f V)
    (x : κ → ℝ) (k : κ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hline : ∀ s ∈ Icc (0:ℝ) δ, x+s • Pi.single k 1 ∈ V)
    (hbound : ∀ z ∈ V, ‖Bg.coordDeriv k (Bg.coordDeriv k f) z‖ ≤ C) :
    ‖Bg.coordDeriv k f x - (f (x+δ • Pi.single k 1) - f x) / δ‖ ≤ C * δ := by
  let z : ℝ → κ → ℝ := fun s => x+s • Pi.single k 1
  have hz : Continuous z := by fun_prop
  have hc : ContinuousOn (fun s => f (z s)) (Icc 0 δ) :=
    hf.continuousOn.comp hz.continuousOn hline
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) δ) :
      HasDerivAt (fun s => f (z s)) (Bg.coordDeriv k f (z s)) s :=
    coord_line k ((hf.contDiffAt (hV.mem_nhds (hline s (Ioo_subset_Icc_self hs)))).differentiableAt
      (by simp))
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope (fun s => f (z s))
    (fun s => Bg.coordDeriv k f (z s)) hδ hc hd
  let g := Bg.coordDeriv k f
  have hg := coordDeriv_contDiffOn hV hf k
  have hcs : ContinuousOn (fun t => g (z t)) (Icc 0 s) := hg.continuousOn.comp
    hz.continuousOn (fun t ht => hline t ⟨ht.1, ht.2.trans hs.2.le⟩)
  have hds (t : ℝ) (ht : t ∈ Ioo (0:ℝ) s) :
      HasDerivAt (fun t => g (z t)) (Bg.coordDeriv k g (z t)) t :=
    coord_line k ((hg.contDiffAt (hV.mem_nhds
      (hline t ⟨ht.1.le, ht.2.le.trans hs.2.le⟩))).differentiableAt (by simp))
  obtain ⟨u, hu, hEq⟩ := exists_hasDerivAt_eq_slope (fun t => g (z t))
    (fun t => Bg.coordDeriv k g (z t)) hs.1 hcs hds
  have h0 : z 0 = x := by simp [z]
  rw [h0, sub_zero] at heq hEq
  change ‖g x - (f (z δ) - f x) / δ‖ ≤ _
  rw [← heq, ← norm_sub_rev]
  have he := (eq_div_iff hs.1.ne').mp hEq
  rw [← he, norm_mul, Real.norm_eq_abs s, abs_of_nonneg hs.1.le]
  exact mul_le_mul (hbound _ (hline u ⟨hu.1.le, hu.2.le.trans hs.2.le⟩)) hs.2.le
    hs.1.le hC

/-- Pointwise convergence of smooth functions with a locally common second
coordinate-derivative bound implies convergence of that first derivative. -/
theorem coordDeriv_tendsto {V : Set (κ → ℝ)} (hV : IsOpen V)
    {f : ℝ → (κ → ℝ) → ℝ} {g : (κ → ℝ) → ℝ}
    (hf : ∀ t, 0 ≤ t → ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (f t) V)
    (hg : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g V)
    (k : κ) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ t, 0 ≤ t → ∀ z ∈ V, ‖Bg.coordDeriv k (Bg.coordDeriv k (f t)) z‖ ≤ C)
    (hgb : ∀ z ∈ V, ‖Bg.coordDeriv k (Bg.coordDeriv k g) z‖ ≤ C)
    (hl : ∀ x ∈ V, Tendsto (fun t => f t x) atTop (𝓝 (g x)))
    (x : κ → ℝ) (hx : x ∈ V) :
    Tendsto (fun t => Bg.coordDeriv k (f t) x) atTop (𝓝 (Bg.coordDeriv k g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV x hx
  let δ := min (r/2) (ε/(4*(C+1)))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδC : C * δ ≤ ε/4 := by
    have hle := (le_div_iff₀ (show 0 < 4*(C+1) by positivity)).mp (min_le_right (r/2) (ε/(4*(C+1))))
    dsimp [δ] at *
    nlinarith
  let e : κ → ℝ := Pi.single k 1
  have hline : ∀ s ∈ Icc (0:ℝ) δ, x+s • e ∈ V := by
    intro s hs
    apply hrV
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
    rw [he, mul_one]
    exact hs.2.trans_lt hδr
  have hlim := ((hl (x+δ • e) (hline δ ⟨hδ.le,le_rfl⟩)).sub (hl x hx)).div_const δ
  rw [Metric.tendsto_nhds] at hlim
  filter_upwards [hlim (ε/2) (by positivity), eventually_ge_atTop (0:ℝ)] with t ht ht0
  have h1 := slope_error hV (hf t ht0) x k hδ hC hline (hfb t ht0)
  have h2 := slope_error hV hg x k hδ hC hline hgb
  rw [dist_eq_norm] at ht ⊢
  have h3 := norm_add_le
    (Bg.coordDeriv k (f t) x - (f t (x+δ • e)-f t x)/δ)
    (((f t (x+δ • e)-f t x)/δ - (g (x+δ • e)-g x)/δ) +
      ((g (x+δ • e)-g x)/δ - Bg.coordDeriv k g x))
  have h4 := norm_add_le
    ((f t (x+δ • e)-f t x)/δ - (g (x+δ • e)-g x)/δ)
    ((g (x+δ • e)-g x)/δ - Bg.coordDeriv k g x)
  have heq : Bg.coordDeriv k (f t) x - Bg.coordDeriv k g x =
      (Bg.coordDeriv k (f t) x - (f t (x+δ • e)-f t x)/δ) +
      (((f t (x+δ • e)-f t x)/δ - (g (x+δ • e)-g x)/δ) +
        ((g (x+δ • e)-g x)/δ - Bg.coordDeriv k g x)) := by ring
  rw [heq]
  apply h3.trans_lt
  rw [norm_sub_rev ((g (x+δ • e)-g x)/δ)] at h4
  change ‖Bg.coordDeriv k (f t) x - (f t (x+δ • e)-f t x)/δ‖ ≤ C*δ at h1
  change ‖Bg.coordDeriv k g x - (g (x+δ • e)-g x)/δ‖ ≤ C*δ at h2
  linarith

theorem paramPartial_tendsto {V : Set (κ → ℝ)} (hV : IsOpen V)
    {f : ℝ → (κ → ℝ) → ℝ} {g : (κ → ℝ) → ℝ}
    (hf : ∀ t, 0 ≤ t → ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (f t) V)
    (hg : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g V)
    (hb : ∀ J : List κ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ t, 0 ≤ t → ∀ z ∈ V, ‖euclidParamPartial (f t) J z‖ ≤ C) ∧
      (∀ z ∈ V, ‖euclidParamPartial g J z‖ ≤ C))
    (hl : ∀ x ∈ V, Tendsto (fun t => f t x) atTop (𝓝 (g x)))
    (J : List κ) (x : κ → ℝ) (hx : x ∈ V) :
    Tendsto (fun t => euclidParamPartial (f t) J x) atTop (𝓝 (euclidParamPartial g J x)) := by
  induction J generalizing x with
  | nil => exact hl x hx
  | cons k J ih =>
    obtain ⟨C,hC,hfb,hgb⟩ := hb (k::k::J)
    exact coordDeriv_tendsto hV (fun t ht => paramPartial_contDiffOn hV (hf t ht) J)
      (paramPartial_contDiffOn hV hg J) k hC hfb hgb ih x hx

end

end SigmaModel.ParamMoments

