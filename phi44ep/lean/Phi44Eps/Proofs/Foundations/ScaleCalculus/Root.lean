module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Defs.S16.Sizes
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Roots of the matrices `D_{r,R}`

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5871–5881). On the torus `D_{r,R}` is a function of the Laplacian with the symbol
`σ(λ) = c_α ∫_{r²}^{R²} e^{-uλ} u^{-1-α/2} du`. The function `√σ` of the Laplacian, `windowRoot`, is a root `B` of `D_{r,R}`. It is continuous in both lengths, and for `r < R` it is
differentiable, with `Ḃ Bᵀ = ∓ ½ (α d_t / t) K_t`; this is `t ∂_t D_t = -α d_t K_t` (line 201).
-/

open MeasureTheory Set Filter
open scoped Matrix ENNReal Topology

public section

namespace Phi44Eps.Proofs.Scale

variable {N : ℕ} [NeZero N]

/-! ### Functions of the Laplacian as matrices -/

variable (N) in
/-- The matrix of the function `F` of the Laplacian. -/
@[expose] noncomputable def kmat (F : ℝ → ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := fun x y => torusLaplaceKernel N F (x - y)

theorem kmat_transpose (F : ℝ → ℝ) : (kmat N F)ᵀ = kmat N F := by
  ext x y
  rw [Matrix.transpose_apply, kmat, kmat, ← neg_sub, (torusFourier N).2.2.2.2.2.1]

theorem kmat_mul (F G : ℝ → ℝ) : kmat N F * kmat N G = kmat N fun u => F u * G u := by
  ext x y
  rw [Matrix.mul_apply, kmat, ← (torusFourier N).2.2.2.2.1 F G (x - y), ← Equiv.sum_comp (Equiv.addRight y)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [kmat, Equiv.coe_addRight, add_sub_cancel_right]
  rw [show x - (z + y) = x - y - z by abel]

theorem lapSymbol_nonneg (p : Space) : 0 ≤ lapSymbol p :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => sub_nonneg.2 (Real.cos_le_one _))

theorem kmat_congr {F G : ℝ → ℝ} (h : ∀ u, 0 ≤ u → F u = G u) : kmat N F = kmat N G := by
  ext x y
  simp only [kmat, torusLaplaceKernel, h _ (lapSymbol_nonneg _)]

theorem continuousOn_kmat {T : Type*} [TopologicalSpace T] {I : Set T} {F : T → ℝ → ℝ} (h : ∀ u, 0 ≤ u → ContinuousOn (fun t => F t u) I) (x y : TorusSite N) :
    ContinuousOn (fun t => kmat N (F t) x y) I := by
  simp only [kmat, torusLaplaceKernel]
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => (h _ (lapSymbol_nonneg _)).mul continuousOn_const)

private theorem hasDerivAt_kmat {F : ℝ → ℝ → ℝ} {F' : ℝ → ℝ} {t : ℝ} (h : ∀ u, 0 ≤ u → HasDerivAt (fun t => F t u) (F' u) t) (x y : TorusSite N) :
    HasDerivAt (fun t => kmat N (F t) x y) (kmat N F' x y) t := by
  simp only [kmat, torusLaplaceKernel]
  exact (HasDerivAt.fun_sum fun k _ => (h _ (lapSymbol_nonneg _)).mul_const _).const_mul _

/-! ### The symbol of `D_r` -/

/-- The symbol `c_α ∫_{r²}^∞ e^{-uλ} u^{-1-α/2} du` of `D_r`. -/
@[expose] noncomputable def cutSym (ε r l : ℝ) : ℝ := subordConst ε * ∫ u in Ioi (r ^ 2), Real.exp (-u * l) * u ^ (-1 - alphaExp ε / 2)

/-- The symbol of `D_R` for `R ≤ ∞`. -/
@[expose] noncomputable def cutSymTop (ε : ℝ) (R : ℝ≥0∞) (l : ℝ) : ℝ := if R = ⊤ then 0 else cutSym ε R.toReal l

/-- The rate `α d_t / t`. -/
@[expose] noncomputable def rate (ε t : ℝ) : ℝ := alphaExp ε * cutMass ε t / t

private theorem integrableOn_exp {ε : ℝ} (hε : 0 ≤ ε) {l : ℝ} (hl : 0 ≤ l) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u => Real.exp (-u * l) * u ^ (-1 - alphaExp ε / 2)) (Ioi a) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by rw [alphaExp]; linarith) ha) (by fun_prop)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := ha.trans ht
  have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left hp (Real.exp_le_one_iff.2 (by nlinarith))

private theorem hasDerivAt_cutSym {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {l : ℝ} (hl : 0 ≤ l) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => cutSym ε r l) (-(rate ε r * Real.exp (-r ^ 2 * l))) r := by
  have hα : alphaExp ε = 2 * (alphaExp ε / 2) := by ring
  set β := alphaExp ε / 2 with hβdef
  have hβ1 : β < 1 := by rw [hβdef, alphaExp]; linarith
  have hG : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hc : ContinuousOn (fun u => Real.exp (-u * l) * u ^ (-1 - β)) (Ioi 0) := fun t ht =>
    ((by fun_prop : Continuous fun u : ℝ => Real.exp (-u * l)).continuousAt.mul (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht)))).continuousWithinAt
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h := HasDerivAt.comp (h := fun r : ℝ => r ^ 2) r (Kernels.hasDerivAt_integral_Ioi hc (fun b hb => integrableOn_exp hε hl hb) (by positivity : 0 < r ^ 2)) hsq
  refine (h.const_mul (subordConst ε)).congr_deriv ?_
  have hp : (r ^ 2) ^ (-1 - β) = r ^ (-(2 * β)) / r ^ 2 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, show ((2 : ℕ) : ℝ) * (-1 - β) = -(2 * β) - (2 : ℕ) by push_cast; ring, Real.rpow_sub_natCast hr.ne', Real.rpow_natCast]
  rw [hp, subordConst, rate, cutMass, ← hβdef, hα]
  field_simp

theorem rate_pos {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {t : ℝ} (ht : 0 < t) : 0 < rate ε t := by
  have hG : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith)
  have hα : 0 < alphaExp ε := by rw [alphaExp]; linarith
  rw [rate, cutMass]
  positivity

theorem continuousOn_rate (ε : ℝ) : ContinuousOn (rate ε) (Ioi 0) := by
  intro t ht
  have h0 : t ≠ 0 := ne_of_gt ht
  refine ContinuousAt.continuousWithinAt ?_
  unfold rate cutMass
  exact (continuousAt_const.mul ((Real.continuousAt_rpow_const t _ (Or.inl h0)).div_const _)).div continuousAt_id h0

private theorem continuousOn_cutSym {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {l : ℝ} (hl : 0 ≤ l) : ContinuousOn (fun r => cutSym ε r l) (Ioi 0) :=
  fun _ ht => (hasDerivAt_cutSym hε hε1 hl ht).continuousAt.continuousWithinAt

private theorem cutSym_strictAnti {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {l : ℝ} (hl : 0 ≤ l) : StrictAntiOn (fun r => cutSym ε r l) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_cutSym hε hε1 hl) fun r hr => ?_
  rw [interior_Ioi] at hr
  rw [(hasDerivAt_cutSym hε hε1 hl hr).deriv, neg_neg_iff_pos]
  exact mul_pos (rate_pos hε hε1 hr) (Real.exp_pos _)

private theorem cutSym_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (r l : ℝ) : 0 ≤ cutSym ε r l := by
  have hG : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith)
  refine mul_nonneg (div_nonneg (by rw [alphaExp]; linarith) hG.le) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ((sq_nonneg r).trans (le_of_lt ht)) _)

/-- The symbol of `D_{r,R}` is positive for `r < R`. -/
private theorem window_pos {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {l : ℝ} (hl : 0 ≤ l) {r : ℝ} (hr : 0 < r) {R : ℝ≥0∞} (hR : ENNReal.ofReal r < R) :
    0 < cutSym ε r l - cutSymTop ε R l := by
  unfold cutSymTop
  split_ifs with h
  · have h1 : cutSym ε (2 * r) l < cutSym ε r l := cutSym_strictAnti hε hε1 hl hr (show (0 : ℝ) < 2 * r by positivity) (by linarith)
    linarith [cutSym_nonneg hε hε1 (2 * r) l]
  · have h1 : r < R.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hr.le h).1 hR
    exact sub_pos.2 (cutSym_strictAnti hε hε1 hl hr (hr.trans h1) h1)

private theorem window_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {l : ℝ} (hl : 0 ≤ l) {r : ℝ} (hr : 0 < r) {R : ℝ≥0∞} (hR : ENNReal.ofReal r ≤ R) :
    0 ≤ cutSym ε r l - cutSymTop ε R l := by
  rcases hR.eq_or_lt with rfl | h
  · simp [cutSymTop, ENNReal.toReal_ofReal hr.le]
  · exact (window_pos hε hε1 hl hr h).le

private theorem torusCutKernel_eq {ε : ℝ} (hε : 0 ≤ ε) {r : ℝ} (hr : 0 < r) (x : TorusSite N) : torusCutKernel N ε r x = torusLaplaceKernel N (cutSym ε r) x := by
  simp only [torusCutKernel, torusHeatKernel, torusLaplaceKernel, cutSym]
  have e (u : ℝ) : (N : ℝ)⁻¹ ^ 3 * (∑ k : TorusSite N, Real.exp (-u * lapSymbol (torusMomentum k)) * Real.cos (momentumDot (torusMomentum k) (torusRep x))) * u ^ (-1 - alphaExp ε / 2) =
      ∑ k : TorusSite N, (N : ℝ)⁻¹ ^ 3 * Real.cos (momentumDot (torusMomentum k) (torusRep x)) * (Real.exp (-u * lapSymbol (torusMomentum k)) * u ^ (-1 - alphaExp ε / 2)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun k _ => (integrableOn_exp hε (lapSymbol_nonneg _) (by positivity)).const_mul _, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  ring

/-! ### The root -/

variable (N) in
/-- The root of `D_{r,R}` which is a function of the Laplacian. -/
@[expose] noncomputable def windowRoot (ε r : ℝ) (R : ℝ≥0∞) : Matrix (TorusSite N) (TorusSite N) ℝ := kmat N fun l => √(cutSym ε r l - cutSymTop ε R l)

variable (N) in
/-- The derivative of the root, for the derivative `q e^{-t²λ}` of the symbol. -/
@[expose] noncomputable def windowRoot' (ε q t r : ℝ) (R : ℝ≥0∞) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  kmat N fun l => q * Real.exp (-t ^ 2 * l) / (2 * √(cutSym ε r l - cutSymTop ε R l))

theorem windowRoot_mul {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {r : ℝ} (hr : 0 < r) {R : ℝ≥0∞} (hR : ENNReal.ofReal r ≤ R) :
    windowRoot N ε r R * (windowRoot N ε r R)ᵀ = torusWindowMatrix N ε r R := by
  rw [windowRoot, kmat_transpose, kmat_mul, kmat_congr fun l hl => Real.mul_self_sqrt (window_nonneg hε hε1 hl hr hR)]
  ext x y
  have h0 : R ≠ 0 := ((ENNReal.ofReal_pos.2 hr).trans_le hR).ne'
  have h1 : torusCutKernelTop N ε R (x - y) = torusLaplaceKernel N (cutSymTop ε R) (x - y) := by
    unfold torusCutKernelTop
    split_ifs with h
    · simp [torusLaplaceKernel, cutSymTop, h]
    · rw [torusCutKernel_eq hε (ENNReal.toReal_pos h0 h)]
      simp [torusLaplaceKernel, cutSymTop, h]
  rw [torusWindowMatrix, torusWindowKernel, h1, torusCutKernel_eq hε hr]
  simp only [kmat, torusLaplaceKernel, sub_mul, Finset.sum_sub_distrib, mul_sub]

private theorem windowRoot'_mul {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {r : ℝ} (hr : 0 < r) {R : ℝ≥0∞} (hR : ENNReal.ofReal r < R) (q t : ℝ) (x y : TorusSite N) :
    (windowRoot' N ε q t r R * (windowRoot N ε r R)ᵀ) x y = q / 2 * torusSmoothingKernel N t (x - y) := by
  have h : ∀ l, 0 ≤ l → q * Real.exp (-t ^ 2 * l) / (2 * √(cutSym ε r l - cutSymTop ε R l)) * √(cutSym ε r l - cutSymTop ε R l) = q / 2 * Real.exp (-t ^ 2 * l) := fun l hl => by
    have := Real.sqrt_pos.2 (window_pos hε hε1 hl hr hR)
    field_simp
  rw [windowRoot, windowRoot', kmat_transpose, kmat_mul, kmat_congr h]
  simp only [kmat, torusSmoothingKernel, torusHeatKernel, torusLaplaceKernel, mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- The root in the lower length `t < R`. -/
theorem lowerRoot {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (R : ℝ≥0∞) :
    (∀ x y, ContinuousOn (fun t => windowRoot N ε t R x y) (Ioi 0)) ∧
    (∀ t, 0 < t → ENNReal.ofReal t < R → ∀ x y, HasDerivAt (fun t => windowRoot N ε t R x y) (windowRoot' N ε (-rate ε t) t t R x y) t) ∧
    (∀ x y, ContinuousOn (fun t => windowRoot' N ε (-rate ε t) t t R x y) {t | 0 < t ∧ ENNReal.ofReal t < R}) ∧
    ∀ t, 0 < t → ENNReal.ofReal t < R → ∀ x y, (windowRoot' N ε (-rate ε t) t t R * (windowRoot N ε t R)ᵀ) x y = -(rate ε t / 2) * torusSmoothingKernel N t (x - y) := by
  have hc (l : ℝ) (hl : 0 ≤ l) : ContinuousOn (fun t => √(cutSym ε t l - cutSymTop ε R l)) (Ioi 0) := ((continuousOn_cutSym hε hε1 hl).sub continuousOn_const).sqrt
  refine ⟨fun x y => continuousOn_kmat hc x y, fun t ht hR x y => ?_, fun x y => ?_, fun t ht hR x y => ?_⟩
  · refine hasDerivAt_kmat (fun l hl => ?_) x y
    refine (((hasDerivAt_cutSym hε hε1 hl ht).sub_const _).sqrt (window_pos hε hε1 hl ht hR).ne').congr_deriv ?_
    ring
  · refine continuousOn_kmat (fun l hl => ?_) x y
    refine ContinuousOn.div ?_ (continuousOn_const.mul ((hc l hl).mono fun t ht => ht.1)) fun t ht => (mul_pos two_pos (Real.sqrt_pos.2 (window_pos hε hε1 hl ht.1 ht.2))).ne'
    exact (((continuousOn_rate ε).mono fun t ht => ht.1).neg).mul (by fun_prop)
  · rw [windowRoot'_mul hε hε1 ht hR]
    ring

/-- The root in the upper length `t > s`. -/
theorem upperRoot {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {s : ℝ} (hs : 0 < s) :
    (∀ x y, ContinuousOn (fun t => windowRoot N ε s (.ofReal t) x y) (Ioi 0)) ∧
    (∀ t, s < t → ∀ x y, HasDerivAt (fun t => windowRoot N ε s (.ofReal t) x y) (windowRoot' N ε (rate ε t) t s (.ofReal t) x y) t) ∧
    (∀ x y, ContinuousOn (fun t => windowRoot' N ε (rate ε t) t s (.ofReal t) x y) (Ioi s)) ∧
    ∀ t, s < t → ∀ x y, (windowRoot' N ε (rate ε t) t s (.ofReal t) * (windowRoot N ε s (.ofReal t))ᵀ) x y = rate ε t / 2 * torusSmoothingKernel N t (x - y) := by
  have e (t : ℝ) (ht : 0 < t) (l : ℝ) : cutSymTop ε (.ofReal t) l = cutSym ε t l := by simp [cutSymTop, ENNReal.toReal_ofReal ht.le]
  have hlt (t : ℝ) (ht : s < t) : ENNReal.ofReal s < .ofReal t := (ENNReal.ofReal_lt_ofReal_iff (hs.trans ht)).2 ht
  have hc (l : ℝ) (hl : 0 ≤ l) : ContinuousOn (fun t => √(cutSym ε s l - cutSymTop ε (.ofReal t) l)) (Ioi 0) := by
    have h : ContinuousOn (fun t => √(cutSym ε s l - cutSym ε t l)) (Ioi 0) := (continuousOn_const.sub (continuousOn_cutSym hε hε1 hl)).sqrt
    exact h.congr fun t ht => by simp only [e t ht]
  refine ⟨fun x y => continuousOn_kmat hc x y, fun t ht x y => ?_, fun x y => ?_, fun t ht x y => ?_⟩
  · refine hasDerivAt_kmat (fun l hl => ?_) x y
    have ht0 := hs.trans ht
    have h1 : HasDerivAt (fun t => cutSym ε s l - cutSymTop ε (.ofReal t) l) (rate ε t * Real.exp (-t ^ 2 * l)) t := by
      refine (((hasDerivAt_cutSym hε hε1 hl ht0).const_sub (cutSym ε s l)).congr_deriv (neg_neg _)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht0] with t ht using by rw [e t ht]
    exact h1.sqrt (window_pos hε hε1 hl hs (hlt t ht)).ne'
  · refine continuousOn_kmat (fun l hl => ?_) x y
    refine ContinuousOn.div ?_ (continuousOn_const.mul ((hc l hl).mono fun t ht => hs.trans ht)) fun t ht => (mul_pos two_pos (Real.sqrt_pos.2 (window_pos hε hε1 hl hs (hlt t ht)))).ne'
    exact ((continuousOn_rate ε).mono fun t ht => hs.trans ht).mul (by fun_prop)
  · rw [windowRoot'_mul hε hε1 hs (hlt t ht)]

/-- The root of the empty window is zero. -/
theorem windowRoot_self (ε : ℝ) {s : ℝ} (hs : 0 < s) : windowRoot N ε s (.ofReal s) = 0 := by
  ext x y
  simp [windowRoot, kmat, torusLaplaceKernel, cutSymTop, ENNReal.toReal_ofReal hs.le]

/-- The window of `(s,R)` is the sum of the windows of `(t,R)` and `(s,t)`. -/
theorem windowMatrix_add {ε s t : ℝ} (ht : 0 < t) (R : ℝ≥0∞) : torusWindowMatrix N ε t R + torusWindowMatrix N ε s (.ofReal t) = torusWindowMatrix N ε s R := by
  ext x y
  rw [Matrix.add_apply, torusWindowMatrix, torusWindowMatrix, torusWindowMatrix, torusWindowKernel_ofReal N ε s ht, torusWindowKernel, torusWindowKernel]
  ring

/-- `|K_t^{1/2} v|² = ⟨v, K_t v⟩`. -/
theorem sqNorm_halfSmooth (t : ℝ) (v : TorusField N) : sqNorm (halfSmoothMatrix N t *ᵥ v) = ∑ x, ∑ y, torusSmoothingKernel N t (x - y) * (v x * v y) := by
  have h1 : halfSmoothMatrix N t = kmat N fun l => Real.exp (-(t ^ 2 / 2) * l) := by
    ext x y
    rfl
  have h2 : (kmat N fun l => Real.exp (-(t ^ 2 / 2) * l)) * (kmat N fun l => Real.exp (-(t ^ 2 / 2) * l)) = fun x y => torusSmoothingKernel N t (x - y) := by
    rw [kmat_mul]
    ext x y
    simp only [kmat, torusSmoothingKernel, torusHeatKernel, ← Real.exp_add]
    congr 2
    funext l
    congr 1
    ring
  have h3 : sqNorm (halfSmoothMatrix N t *ᵥ v) = v ⬝ᵥ ((halfSmoothMatrix N t * halfSmoothMatrix N t) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h1, kmat_transpose]
    simp only [sqNorm, dotProduct, pow_two]
  rw [h3, h1, h2]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end Phi44Eps.Proofs.Scale
