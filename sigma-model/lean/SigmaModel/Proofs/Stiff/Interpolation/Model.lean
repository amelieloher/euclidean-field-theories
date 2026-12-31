module

public import SigmaModel.Proofs.Stiff.Interpolation.Shape
public import SigmaModel.Proofs.Stiff.Interpolation.Wall
public import SigmaModel.Proofs.Compact.Minimum.Geometry

/-!
# ConditionalInterpolation: estimates for a potential of the interpolated shape
Convexity and the Hessian range on a grid, the block gradient at a small reference field,
and the moments of the coordinates and of the wall, P2:L2538–2557.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

/-! ### Convexity and range -/

section Range

variable {g : Grid} {d : ℕ} {S : Shape g.X d} {β β₁ M₂ c cstar a B Γ Γ₂ : ℝ}
  {P : g.X → g.X → ℝ}

/-- Convexity and the Hessian range, for a remainder small against the grid sums. -/
theorem shape_bounds (hgood : S.Good (c / (g.L : ℝ)^2) β β₁ M₂ P) (hL : 0 < (g.L : ℝ))
    (hk : ∀ x, ∑ y, P x y ≤ Γ)
    (hk2 : ∀ x, ∑ y, P x y * ((siteDist x y : ℝ)^2 *
      Real.exp (cstar * siteDist x y / g.L)) ≤ Γ₂)
    (hβ1 : β * Γ ≤ c / (2 * (g.L : ℝ)^2)) (hβ2 : β * Γ₂ ≤ 1)
    (hcs : 0 < cstar) (hcsc : cstar ≤ c/2) (hcsa : cstar ≤ a) (hB : 0 ≤ B)
    (hrow : ∀ x, ∑ y, |S.A x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) :
    letI : PseudoMetricSpace g.X := CompactMinimumTools.siteMetric g.fine
    EuclidPotential S.W (cstar / (g.L : ℝ)^2) ∧ ConditionalRange cstar (B+1) S.W ∧
      EuclidRange S.W (S.env β M₂ P) (cstar / g.L) (B+1) := by
  let : PseudoMetricSpace g.X := CompactMinimumTools.siteMetric g.fine
  have hγ : 0 < cstar / (g.L : ℝ)^2 := by positivity
  have hγle : cstar / (g.L : ℝ)^2 ≤ c / (g.L : ℝ)^2 - β * Γ := by
    have h3 : cstar / (g.L : ℝ)^2 ≤ (c/2) / (g.L : ℝ)^2 :=
      div_le_div_of_nonneg_right hcsc (sq_nonneg _)
    have h4 : c / (g.L : ℝ)^2 = (c/2) / (g.L : ℝ)^2 + c / (2 * (g.L : ℝ)^2) := by
      field_simp
      ring
    linarith
  have hrange : ∀ x, ∑ y, S.env β M₂ P x y *
      ((siteDist x y : ℝ)^2 * Real.exp (cstar * siteDist x y / g.L)) ≤ B + 1 := by
    intro x
    have hsplit : ∀ y, S.env β M₂ P x y *
          ((siteDist x y : ℝ)^2 * Real.exp (cstar * siteDist x y / g.L)) =
        |S.A x y| * ((siteDist x y : ℝ)^2 * Real.exp (cstar * siteDist x y / g.L)) +
          β * (P x y * ((siteDist x y : ℝ)^2 * Real.exp (cstar * siteDist x y / g.L))) := by
      intro y
      by_cases hxy : x = y
      · subst hxy
        have : siteDist x x = 0 := by simp [siteDist]
        simp [this]
      · unfold Shape.env
        rw [ite_eq_right hxy]
        ring
    rw [Finset.sum_congr rfl fun y _ => hsplit y, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (le_trans (Finset.sum_le_sum fun y _ => ?_) (hrow x))
      ((mul_le_mul_of_nonneg_left (hk2 x) hgood.β_nonneg).trans hβ2)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcsa (Nat.cast_nonneg _)) hL.le
  refine ⟨Shape.euclidPotential hgood hk hγ hγle, ?_, ?_⟩
  · refine ⟨S.env β M₂ P,
      fun x y => ⟨Shape.env_nonneg hgood x y, Shape.env_symm hgood x y⟩,
      Shape.hess_le hgood, fun x => ?_⟩
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) (hrange x)
    ring
  · refine ⟨div_pos hcs hL, by linarith,
      fun x y => ⟨Shape.env_nonneg hgood x y, Shape.env_symm hgood x y⟩,
      fun z x y v w => Shape.hess_le hgood z x y (WithLp.toLp 2 v) (WithLp.toLp 2 w),
      fun x => ?_⟩
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) (hrange x)
    change (siteDist x y : ℝ)^2 * Real.exp (cstar / g.L * siteDist x y) *
      S.env β M₂ P x y = _
    rw [div_mul_eq_mul_div]
    ring

end Range

/-! ### The reference field -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The block gradient at a small reference field where the site terms are critical. -/
theorem shape_grad {S : Shape ι d} {lam β β₁ M₂ δ A₀ D : ℝ} {P : ι → ι → ℝ}
    (hgood : S.Good lam β β₁ M₂ P) (z0 : EuclidCoords ι d)
    (hcrit : ∀ x, fderiv ℝ (S.s x) (euclidSite z0 x) = 0) (hδ : 0 ≤ δ)
    (hz0 : ∀ y, ‖euclidSite z0 y‖ ≤ δ) (hrow : ∀ x, ∑ y, |S.A x y| ≤ A₀)
    (hD : β₁ + A₀ * δ ≤ D) (hD0 : 0 ≤ D) (x : ι) :
    ‖euclidSite (euclidGrad S.W z0) x‖ ≤ D := by
  refine grad_site_le hD0 fun v => (Shape.grad_le hgood z0 hcrit x v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 : ∑ y, |S.A x y| * ‖euclidSite z0 y‖ ≤ (∑ y, |S.A x y|) * δ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hz0 y) (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (hrow x) hδ
  linarith

/-! ### Moments -/

omit [DecidableEq ι] in
/-- A bound of a site coordinate from its distance to a small reference. -/
theorem coord_lp {μ : Measure (EuclidCoords ι d)} [IsProbabilityMeasure μ]
    {z0 : EuclidCoords ι d} {x : ι} (hz : ‖euclidSite z0 x‖ ≤ 1/8) {p : ℝ≥0} (hp : 1 ≤ p)
    {G : ℝ} (hG : 0 ≤ G)
    (h : eLpNorm (siteDev z0 x) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal G) :
    MemLp (fun z => euclidSite z x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => euclidSite z x) ≤ G + 1 := by
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hc : Continuous fun z : EuclidCoords ι d => euclidSite z x :=
    (siteL x).continuous
  have hbound : eLpNorm (fun z => euclidSite z x) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (G + 1) := by
    have h1 : eLpNorm (fun z => euclidSite z x) (p : ℝ≥0∞) μ ≤
        eLpNorm (siteDev z0 x + fun _ => (1/8 : ℝ)) (p : ℝ≥0∞) μ := by
      refine eLpNorm_mono_real hc.aestronglyMeasurable fun z => ?_
      have e : euclidSite (z - z0) x = euclidSite z x - euclidSite z0 x := by
        rw [← siteL_apply, map_sub]
        rfl
      change ‖euclidSite z x‖ ≤ ‖euclidSite (z - z0) x‖ + 1/8
      rw [e]
      have := norm_le_norm_sub_add (euclidSite z x) (euclidSite z0 x)
      linarith
    have h2 : eLpNorm (fun _ : EuclidCoords ι d => (1/8 : ℝ)) (p : ℝ≥0∞) μ =
        ENNReal.ofReal (1/8) := by
      have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
      rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
        ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg (by norm_num)]
    refine h1.trans ((eLpNorm_add_le hp1).trans ?_)
    rw [h2]
    refine (add_le_add h le_rfl).trans ?_
    rw [← ENNReal.ofReal_add hG (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal (by linarith) hbound⟩

section Moments

variable [PseudoMetricSpace ι] {γ a M b : ℝ} {W : EuclidCoords ι d → ℝ} {H : ι → ι → ℝ}
  (hb : 0 < b) (hW : EuclidPotential W γ) (hR : EuclidRange W H a M)
  {z0 : EuclidCoords ι d} {D S0 : ℝ} (hD : 0 ≤ D)
  (hgrad : ∀ x, ‖euclidSite (euclidGrad W z0) x‖ ≤ D)
  (hS : ∀ x : ι, ∑ y, Real.exp (-euclidRate γ a M * dist y x) ≤ S0)
  {F : ℕ → ℝ} (hF : ∀ n, momentBase d γ b D S0 n ≤ F n)

include hb hW hR hD hgrad hS hF

/-- The moments of the coordinates. -/
theorem coord_moment (hz0 : ∀ y, ‖euclidSite z0 y‖ ≤ 1/8) {p : ℝ≥0} (hp : 2 ≤ p) (x : ι) :
    MemLp (fun z => euclidSite z x) (p : ℝ≥0∞) (euclidLaw b W) ∧
      euclidLp (euclidLaw b W) p (fun z => euclidSite z x) ≤
        Real.sqrt (F (⌈p⌉₊ + 1)) + 1 := by
  have : IsProbabilityMeasure (euclidLaw b W) := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp
  have hpk : p ≤ (⌈p⌉₊ : ℝ≥0) := Nat.le_ceil p
  have hsq : (p : ℝ≥0∞) ≤ 2 * ((⌈p⌉₊+1 : ℕ) : ℝ≥0∞) := by
    have h : p ≤ 2 * ((⌈p⌉₊+1 : ℕ) : ℝ≥0) := by
      refine hpk.trans ?_
      rw [two_mul]
      exact le_add_right (by exact_mod_cast Nat.le_succ _)
    exact_mod_cast h
  have hdev := (site_lp hb hW hR x z0 hD hgrad (hS x) (n := ⌈p⌉₊+1) (Nat.succ_pos _) hsq).2
  exact coord_lp (hz0 x) hp1 (Real.sqrt_nonneg _)
    (hdev.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hF _))))

end Moments

/-- The wall moment at a general exponent. -/
theorem wall_lp [PseudoMetricSpace ι] (S : Shape ι d) {lam β β₁ M₂ a M : ℝ}
    {P H : ι → ι → ℝ} (hgood : S.Good lam β β₁ M₂ P) {γ b : ℝ} (hb : 0 < b)
    (hW : EuclidPotential S.W γ) (hR : EuclidRange S.W H a M)
    (z0 : EuclidCoords ι d) (hz0 : ∀ y, ‖euclidSite z0 y‖ ≤ 1/8) {D S0 : ℝ} (hD : 0 ≤ D)
    (hgrad : ∀ x, ‖euclidSite (euclidGrad S.W z0) x‖ ≤ D)
    (hS : ∀ x : ι, ∑ y, Real.exp (-euclidRate γ a M * dist y x) ≤ S0)
    {F : ℕ → ℝ} (hF : ∀ n, momentBase d γ b D S0 n ≤ F n)
    (χ : PassProfile (1/4) (1/2)) {ηp ηw : ℝ → ℝ} {cp Sp cw Sw : ℝ}
    (hηp : Hump ηp cp Sp) (hηw : Hump ηw cw Sw)
    (hs : ∀ y u, S.s y u = siteFn ηp χ (euclidSite z0 y) u +
      b⁻¹ * siteFn ηw χ (euclidSite z0 y) u)
    {A : ℕ → ℝ} (hA0 : ∀ k, 0 ≤ A k) (hA : ∀ k : ℕ, ∀ s, ramp ηw s ≤ 2 * k → slope ηw s ≤ A k)
    {A₀ : ℝ} (hrow : ∀ x, ∑ y, |S.A x y| ≤ A₀) (hD₁ : β₁ + A₀/8 ≤ D)
    {p : ℝ≥0} (x : ι) :
    let f := fun z => 1 + siteFn ηw χ (euclidSite z0 x) (euclidSite z x)
    MemLp f (p : ℝ≥0∞) (euclidLaw b S.W) ∧
      euclidLp (euclidLaw b S.W) p f ≤
        2 * (d + 1 + b * (D + (D + 2 * A₀) * F (⌈p⌉₊ + 1))) +
          (((2*⌈p⌉₊ : ℕ) + 1 : ℝ)^(⌈p⌉₊+1) +
            2*⌈p⌉₊*((2*⌈p⌉₊ : ℕ) + 1 : ℝ)^⌈p⌉₊*(3*A ⌈p⌉₊)*(1+F (⌈p⌉₊+1))) ^
              (1 / ((⌈p⌉₊+1 : ℕ) : ℝ)) := by
  intro f
  have : IsProbabilityMeasure (euclidLaw b S.W) :=
    (EuclidNormalize.proof d γ b S.W hb hW).2.2.1
  set k := ⌈p⌉₊ with hk
  have hS0 : ∀ x : ι, 0 ≤ S0 := fun x =>
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hS x)
  have hF0 : 0 ≤ F (k+1) :=
    (momentBase_nonneg hW.1 hb (hS0 x) _).trans (hF _)
  have hsqlp : ∀ y, eLpNorm (fun z => siteDev z0 y z ^ 2) ((k+1 : ℕ) : ℝ≥0∞)
      (euclidLaw b S.W) ≤ ENNReal.ofReal (F (k+1)) := fun y =>
    (site_sq_lp hb hW hR y z0 hD hgrad (hS y) (n := k+1) (Nat.succ_pos _) le_rfl).2.trans
      (ENNReal.ofReal_le_ofReal (hF _))
  have hint : ∫ z, siteDev z0 x z ^ 2 ∂euclidLaw b S.W ≤ F (k+1) := by
    have h := (site_moments hb hW hR x z0 hD hgrad (hS x) (n := k+1) (k := 1)
      one_pos (by omega)).2
    rw [mul_one, pow_one] at h
    exact h.trans (hF _)
  have hD₁' : β₁ + (∑ y, |S.A x y|) / 8 ≤ D := by linarith [hrow x]
  obtain ⟨hwm, hwle⟩ := wall_moment S hgood hb hW x z0 hz0 χ hηp hηw hs k (hA0 k) (hA k)
    hF0 hsqlp hint (hrow x) hD₁'
  have hpq : (p : ℝ≥0∞) ≤ ((k+1 : ℕ) : ℝ≥0∞) := by
    have h : p ≤ ((k+1 : ℕ) : ℝ≥0) :=
      (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
    exact_mod_cast h
  refine ⟨hwm.mono_exponent hpq, ?_⟩
  exact (ENNReal.toReal_mono hwm.ne (eLpNorm_le_eLpNorm_of_exponent_le
    (μ := euclidLaw b S.W) (f := f) hpq)).trans hwle

end SigmaModel.ConditionalInterpolation
