module

public import Phi44Eps.Statements.Foundations.FndB.ScaleCalculus
public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Compose
public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Heat
public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Tilt

/-!
# The means `f_t(k)` as quotients of solutions of the heat equation

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5871–5881). For a base `(t,k)` the mean `f_t(k)` of `F(φ,h_s)` is `W_t(k)/Z_t(k)`, where `W_t` and `Z_t` are the
Gaussian means of the unnormalised means for the length `s` (`scaleMean_eq`). Both solve the heat equation, and `Z_t` is bounded below on compact intervals (`exists_setup`). The gradient of `f_t` is
that of the quotient.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix ENNReal Topology ContDiff

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

variable {N : ℕ} [NeZero N]

variable (N) in
/-- `W_t(k) = Z_t(k) f_t(k)` up to a constant. -/
@[expose] noncomputable def numer (ε : ℝ) (g : ℝ≥0∞) (lam s : ℝ) (F : TorusField N × TorusField N → ℝ) : ℝ → TorusField N → ℝ :=
  heatMean N ε s (tilt g (-lam) (cutMatrix N ε lam (.ofReal s)) F)

variable (N) in
/-- `Z_t(k)` up to a constant. -/
@[expose] noncomputable def denom (ε : ℝ) (g : ℝ≥0∞) (lam s : ℝ) : ℝ → TorusField N → ℝ := numer N ε g lam s fun _ => 1

variable {ε : ℝ} {g : ℝ≥0∞} {lam s : ℝ}

theorem denom_eq (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) (hs : 0 < s) {t : ℝ} (ht : s ≤ t) (k : TorusField N) :
    denom N ε g lam s t k = tilt g (-lam) (cutMatrix N ε lam (.ofReal t)) (fun _ => 1) k :=
  integral_tilt_one hε hε1 hg lam hs (ENNReal.ofReal_le_ofReal ht) k

theorem scaleMean_eq (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) (hs : 0 < s) {t : ℝ} (ht : s ≤ t) {F : TorusField N × TorusField N → ℝ} (hF : Good F) :
    scaleMean N ε g lam s F t = ratio (numer N ε g lam s F) (denom N ε g lam s) t := by
  funext k
  rw [scaleMean, (integral_pairLaw hε hε1 hg lam hs (ENNReal.ofReal_le_ofReal ht) k hF).2, ratio, denom_eq hε hε1 hg hs ht, div_eq_inv_mul]
  rfl

theorem contDiff_scaleMean (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) (hs : 0 < s) {t : ℝ} (ht : s < t) {F : TorusField N × TorusField N → ℝ} (hF : Good F) :
    ContDiff ℝ ∞ (scaleMean N ε g lam s F t) := by
  have h (F : TorusField N × TorusField N → ℝ) (hF : Good F) : ContDiff ℝ ∞ (numer N ε g lam s F t) :=
    have hT := tilt_data hg (-lam) (cutMatrix N ε lam (.ofReal s)) hF
    contDiff_heatMean hε hε1 hs hT.1 hT.2 ht
  rw [scaleMean_eq hε hε1 hg hs ht.le hF]
  refine (h F hF).div (h _ good_one) fun k => ?_
  have h0 := tilt_one_pos (b := -lam) hg (cutMatrix N ε lam (.ofReal t)) k
  rw [← denom_eq hε hε1 hg hs ht.le] at h0
  exact h0.ne'

/-- Both functions solve the heat equation, and the partition function is bounded below. -/
theorem exists_setup (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) (hs : 0 < s) {r r' : ℝ} (hr : s < r) (hrr : r ≤ r') {F : TorusField N × TorusField N → ℝ} (hF : Good F) :
    ∃ W₁ W₂ Z₁ Z₂ c, IsHeat (rateMatrix N ε) (Icc r r') (numer N ε g lam s F) W₁ W₂ ∧ IsHeat (rateMatrix N ε) (Icc r r') (denom N ε g lam s) Z₁ Z₂ ∧ 0 < c ∧
      ∀ t ∈ Icc r r', ∀ k, c ≤ denom N ε g lam s t k := by
  have hT := tilt_data hg (-lam) (cutMatrix N ε lam (.ofReal s)) hF
  have h1 := tilt_data hg (-lam) (cutMatrix N ε lam (.ofReal s)) good_one
  obtain ⟨W₁, W₂, hW⟩ := isHeat_mean (N := N) hε hε1 hs hT.1 hT.2 (b := r') hr
  obtain ⟨Z₁, Z₂, hZ⟩ := isHeat_mean (N := N) hε hε1 hs h1.1 h1.2 (b := r') hr
  have hc : ContinuousOn (fun t => denom N ε g lam s t 0) (Icc r r') := hZ.c₀.comp (f := fun t : ℝ => (t, (0 : TorusField N))) (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩
  obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hrr) hc
  refine ⟨W₁, W₂, Z₁, Z₂, denom N ε g lam s t₀ 0, hW, hZ, ?_, fun t ht k => (hm ht).trans ?_⟩
  · rw [denom_eq hε hε1 hg hs (hr.le.trans ht₀.1)]
    exact tilt_one_pos hg _ _
  · simp only [denom_eq hε hε1 hg hs (hr.le.trans ht.1)]
    exact tilt_one_ge hg _ k

theorem continuousOn_rateMatrix (ε : ℝ) {K : Set ℝ} (hK : K ⊆ Ioi 0) (x y : TorusSite N) : ContinuousOn (fun t => rateMatrix N ε t x y) K :=
  (((continuousOn_rate ε).mono hK).div_const 2).mul (continuous_torusSmoothingKernel (x - y)).continuousOn

/-- `½ (α d_t/t) |K_t^{1/2} ∂f_t|²` as the quadratic form of the matrix of the heat equation. -/
theorem scaleGradientSq_eq {F : TorusField N × TorusField N → ℝ} {t : ℝ} {k : TorusField N} {a : TorusSite N → ℝ} (h : HasFDerivAt (scaleMean N ε g lam s F t) (form a) k) :
    scaleGradientSq N ε g lam s F t k = ∑ x, ∑ y, torusSmoothingKernel N t (x - y) * (a x * a y) := by
  have e : spinGradient (scaleMean N ε g lam s F t) k = a := by
    funext x
    rw [spinGradient, h.fderiv]
    simp [Pi.single_apply]
  rw [scaleGradientSq, e, sqNorm_halfSmooth]

/-- `f_t(k)` and `|K_t^{1/2} ∂f_t(k)|²` are continuous in `(t,k)` and grow slowly. -/
theorem scale_data (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) (hs : 0 < s) {r r' : ℝ} (hr : s < r) (hrr : r ≤ r') {F : TorusField N × TorusField N → ℝ} (hF : Good F) :
    (ContinuousOn (Function.uncurry (scaleMean N ε g lam s F)) (Icc r r' ×ˢ univ) ∧ Small (Icc r r') (scaleMean N ε g lam s F)) ∧
      ContinuousOn (Function.uncurry (scaleGradientSq N ε g lam s F)) (Icc r r' ×ˢ univ) ∧ Small (Icc r r') (scaleGradientSq N ε g lam s F) := by
  obtain ⟨W₁, W₂, Z₁, Z₂, c, hW, hZ, hc, hcZ⟩ := exists_setup (lam := lam) hε hε1 hg hs hr hrr hF
  have e (t : ℝ) (ht : t ∈ Icc r r') := scaleMean_eq (N := N) (lam := lam) hε hε1 hg hs (hr.le.trans ht.1) hF
  refine ⟨⟨(continuousOn_ratio hW hZ hc hcZ).congr fun p hp => congrFun (e p.1 hp.1) p.2, (small_ratio hW hc hcZ).congr fun t ht k => congrFun (e t ht) k⟩, ?_⟩
  have hd (t : ℝ) (ht : t ∈ Icc r r') (k : TorusField N) : HasFDerivAt (scaleMean N ε g lam s F t) (form fun x => ratio₁ (numer N ε g lam s F) (denom N ε g lam s) W₁ Z₁ x t k) k := by
    rw [e t ht]
    exact hasFDerivAt_ratio (hW.d₁ t ht k) (hZ.d₁ t ht k) (hc.trans_le (hcZ t ht k)).ne'
  have cR := continuousOn_ratio₁ hW hZ hc hcZ
  have sR := small_ratio₁ hW hZ hc hcZ
  have cK (x : TorusSite N) : ContinuousOn (fun p : ℝ × TorusField N => torusSmoothingKernel N p.1 x) (Icc r r' ×ˢ univ) := ((continuous_torusSmoothingKernel x).comp continuous_fst).continuousOn
  have sK (x : TorusSite N) : Small (Icc r r') fun t (_ : TorusField N) => torusSmoothingKernel N t x :=
    have ⟨_, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_torusSmoothingKernel (N := N) x).continuousOn
    Small.bdd ha
  exact ⟨ContinuousOn.congr (f := fun p : ℝ × TorusField N => ∑ x, ∑ y, torusSmoothingKernel N p.1 (x - y) *
      (ratio₁ (numer N ε g lam s F) (denom N ε g lam s) W₁ Z₁ x p.1 p.2 * ratio₁ (numer N ε g lam s F) (denom N ε g lam s) W₁ Z₁ y p.1 p.2))
      (continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y _ => (cK (x - y)).mul ((cR x).mul (cR y))) fun p hp => scaleGradientSq_eq (hd p.1 hp.1 p.2),
    Small.congr (Small.sum _ fun x _ => Small.sum _ fun y _ => (sK (x - y)).mul ((sR x).mul (sR y))) fun t ht k => scaleGradientSq_eq (hd t ht k)⟩

/-- **Means over the observation `h_t` are continuous in `t`.** -/
theorem continuousOn_obsMean (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') {R : ℝ≥0∞} (hR : ENNReal.ofReal r' ≤ R) (h : TorusField N)
    {v : ℝ → TorusField N → ℝ} (cv : ContinuousOn (Function.uncurry v) (Icc r r' ×ˢ univ)) (sv : Small (Icc r r') v) :
    (∀ t ∈ Icc r r', Integrable (v t) (torusObsLaw N ε g lam t R h) ∧ ∫ k, v t k ∂torusObsLaw N ε g lam t R h = (tilt g (-lam) (cutMatrix N ε lam R) (fun _ => 1) h)⁻¹ *
      ∫ w, v t (h + windowRoot N ε t R *ᵥ w) * denom N ε g lam (r / 2) t (h + windowRoot N ε t R *ᵥ w) ∂stdG (TorusSite N)) ∧
    ContinuousOn (fun t => ∫ k, v t k ∂torusObsLaw N ε g lam t R h) (Icc r r') := by
  have hs : 0 < r / 2 := by positivity
  obtain ⟨-, -, Z₁, Z₂, c, -, hZ, -, -⟩ := exists_setup (lam := lam) hε hε1 hg hs (by linarith) hrr (good_one (X := TorusSite N))
  have hint : ∀ t ∈ Icc r r', Integrable (v t) (torusObsLaw N ε g lam t R h) ∧ ∫ k, v t k ∂torusObsLaw N ε g lam t R h = (tilt g (-lam) (cutMatrix N ε lam R) (fun _ => 1) h)⁻¹ *
      ∫ w, v t (h + windowRoot N ε t R *ᵥ w) * denom N ε g lam (r / 2) t (h + windowRoot N ε t R *ᵥ w) ∂stdG (TorusSite N) := fun t ht => by
    have cvt : Continuous (v t) := continuousOn_univ.1 (cv.comp (f := fun k : TorusField N => (t, k)) (by fun_prop) fun k _ => ⟨ht, mem_univ _⟩)
    have h1 := integral_obsLaw (N := N) hε hε1 hg lam (hr.trans_le ht.1) ((ENNReal.ofReal_le_ofReal ht.2).trans hR) h cvt.measurable (sv.comp (fun _ => t) fun _ _ => ht)
    refine ⟨h1.1, h1.2.trans ?_⟩
    simp only [denom_eq (N := N) (lam := lam) hε hε1 hg hs (by linarith [ht.1] : r / 2 ≤ t)]
  refine ⟨hint, ?_⟩
  have hB (x y : TorusSite N) : ContinuousOn (fun t => windowRoot N ε t R x y) (Icc r r') := ((lowerRoot hε hε1 R).1 x y).mono fun t ht => hr.trans_le ht.1
  obtain ⟨M, hM⟩ := matBdd_of_continuousOn isCompact_Icc hB
  have hc := (continuousOn_mean (sv.mul hZ.s₀) (cv.mul hZ.c₀) hM hB).comp (f := fun t : ℝ => (t, h)) (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩
  exact (continuousOn_const.mul hc).congr fun t ht => (hint t ht).2

end Phi44Eps.Proofs.Scale
