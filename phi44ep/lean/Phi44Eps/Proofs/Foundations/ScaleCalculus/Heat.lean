module

public import Phi44Eps.Proofs.Foundations.ScaleCalculus.HeatCurve
public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Root
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Smooth
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Mathlib.Tactic.Linarith

/-!
# The heat equation along the scales

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 206–210 and 5877). For a measurable function `H` of slow growth and the root `B_{s,t}` of `D_{s,t}` the function
`u_t(k) = ∫ H(k + B_{s,t} w)` is smooth in `k` for `t > s`, and `t ∂_t u_t = ½ α d_t tr(K_t ∂² u_t)` (`isHeat_mean`). With an intermediate length `s < s' < t` it is a mean of a smooth function,
so the derivatives and their bounds are locally uniform in `t`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix ENNReal Topology ContDiff

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

variable {N : ℕ} [NeZero N]

variable (N) in
/-- The matrix `½ (α d_t / t) K_t`. -/
@[expose] noncomputable def rateMatrix (ε t : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := fun x y => rate ε t / 2 * torusSmoothingKernel N t (x - y)

theorem continuous_torusSmoothingKernel (x : TorusSite N) : Continuous fun t => torusSmoothingKernel N t x := by
  unfold torusSmoothingKernel torusHeatKernel torusLaplaceKernel
  fun_prop

variable (N) in
/-- The mean `∫ H(k + B_{s,t} w)`. -/
@[expose] noncomputable def heatMean (ε s : ℝ) (H : TorusField N → ℝ) (t : ℝ) (k : TorusField N) : ℝ := ∫ w, H (k + windowRoot N ε s (.ofReal t) *ᵥ w) ∂stdG (TorusSite N)

private theorem root_posDef {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (windowRoot N ε s (.ofReal t) * (windowRoot N ε s (.ofReal t))ᵀ).PosDef := by
  have h : ENNReal.ofReal s < .ofReal t := (ENNReal.ofReal_lt_ofReal_iff (hs.trans hst)).2 hst
  rw [windowRoot_mul hε hε1 hs h.le]
  exact ObsEnergy.torusWindowMatrix_posDef hε hε1 hs h

theorem contDiff_heatMean {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {s : ℝ} (hs : 0 < s) {H : TorusField N → ℝ} (hH : Measurable H) (sH : Small (univ : Set Unit) fun _ => H) {t : ℝ}
    (ht : s < t) : ContDiff ℝ ∞ (heatMean N ε s H t) :=
  (smooth_mean (root_posDef hε hε1 hs ht) hH sH).1

/-- The property of a semigroup. -/
theorem heatMean_heatMean {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {s : ℝ} (hs : 0 < s) {H : TorusField N → ℝ} (hH : Measurable H) (sH : Small (univ : Set Unit) fun _ => H) {t : ℝ}
    (ht : s ≤ t) {R : ℝ≥0∞} (hR : ENNReal.ofReal t ≤ R) (k : TorusField N) :
    ∫ w, heatMean N ε s H t (k + windowRoot N ε t R *ᵥ w) ∂stdG (TorusSite N) = ∫ w, H (k + windowRoot N ε s R *ᵥ w) ∂stdG (TorusSite N) := by
  have ht0 := hs.trans_le ht
  have h1 : ENNReal.ofReal s ≤ .ofReal t := ENNReal.ofReal_le_ofReal ht
  refine integral_mean_mean ?_ hH sH k
  rw [windowRoot_mul hε hε1 ht0 hR, windowRoot_mul hε hε1 hs h1, windowRoot_mul hε hε1 hs (h1.trans hR), windowMatrix_add ht0]

/-- **The heat equation** for the Gaussian means of a measurable function. -/
theorem isHeat_mean {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {s : ℝ} (hs : 0 < s) {H : TorusField N → ℝ} (hH : Measurable H) (sH : Small (univ : Set Unit) fun _ => H) {a b : ℝ}
    (ha : s < a) : ∃ u₁ u₂, IsHeat (rateMatrix N ε) (Icc a b) (heatMean N ε s H) u₁ u₂ := by
  obtain ⟨s', hs1, hs2⟩ := exists_between ha
  obtain ⟨lo, hl1, hl2⟩ := exists_between hs2
  have hs0 := hs.trans hs1
  obtain ⟨-, G₁, G₂, d₁, d₂, cG₂, sG₁, sG₂⟩ := smooth_mean (root_posDef (N := N) hε hε1 hs hs1) hH sH
  obtain ⟨M₀, hM₀⟩ := MatBdd.const (windowRoot N ε s (.ofReal s'))
  have sG := sH.mean hM₀
  obtain ⟨r1, r2, r3, r4⟩ := upperRoot (N := N) hε hε1 hs0
  have hsub : Icc lo (b + 1) ⊆ Ioi s' := fun t ht => hl1.trans_le ht.1
  have hsub' : Ioo lo (b + 1) ⊆ Ioi s' := Ioo_subset_Icc_self.trans hsub
  obtain ⟨M, hM⟩ := matBdd_of_continuousOn isCompact_Icc fun x y => (r1 x y).mono fun t (ht : t ∈ Icc lo (b + 1)) => (hs0.trans (hsub ht) : 0 < t)
  obtain ⟨M', hM'⟩ := matBdd_of_continuousOn isCompact_Icc fun x y => (r3 x y).mono hsub
  have hK : Icc a b ⊆ Ioo lo (b + 1) := fun t ht => ⟨hl2.trans_le ht.1, by linarith [ht.2]⟩
  have h := isHeat_of_curve isOpen_Ioo hK d₁ d₂ cG₂ sG sG₁ sG₂ (fun t ht => r2 t (hsub' ht)) (hM.mono Ioo_subset_Icc_self) (hM'.mono Ioo_subset_Icc_self)
    (A := rateMatrix N ε) fun t ht => Matrix.ext (r4 t (hsub' ht))
  exact ⟨_, _, h.congr isOpen_Ioo hK fun t ht => funext fun k => (heatMean_heatMean hε hε1 hs hH sH hs1.le (ENNReal.ofReal_le_ofReal (hsub' ht).le) k).symm⟩

end Phi44Eps.Proofs.Scale
