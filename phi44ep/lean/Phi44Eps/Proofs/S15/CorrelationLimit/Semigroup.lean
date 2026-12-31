module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Phi44Eps.Defs.P1b.Langevin
public import Phi44Eps.Defs.Core.Ferromagnet
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S15.Correlation.Semigroup

/-!
# Differences of the correlation of a function in the time

Paper `paper/phi44eps.tex`, e.vol.spectral (line 5740). For a reversible finite system `c(t) = 𝔼[F(φ(0)) F(φ(t))] = |e^{t𝓛/2} F|²`, and the paper writes it as the Laplace transform of a positive measure. Here only
three consequences are used, which follow from the semigroup property, the symmetry and the contraction property: `c` does not increase, its second differences are nonnegative, and they do not increase in `t`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.CorrelationLimit

/-- A symmetric operator that is defined everywhere is additive. -/
private theorem symmetric_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E → E} (h : ∀ u v, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ) (u v : E) : T (u - v) = T u - T v := by
  refine ext_inner_left ℝ fun w => ?_
  rw [h, inner_sub_right, inner_sub_right, h, h]

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} {m : ℝ} {g : ℝ≥0∞} {J : Matrix X X ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → X → ℝ}

/-- `c(t) = 𝔼[F(φ(0)) F(φ(t))]` does not increase, and `0 ≤ c(t) - 2c(t+h) + c(t+2h)` does not increase in `t`. -/
theorem observableCorr_differences (hA : A.IsSymm) (hg : 0 < g) (hg' : g < ⊤) (hJ : J = -(A + Matrix.diagonal fun _ => m))
    (h : IsLangevinFrom A m g.toReal (ferroLaw g 0 J 0) W φ P) {F : (X → ℝ) → ℝ} (hF : MemLp F 2 (ferroLaw g 0 J 0)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    observableCorr φ P F F t ≤ observableCorr φ P F F s ∧ ∀ d : ℝ, 0 ≤ d →
      0 ≤ observableCorr φ P F F t - 2 * observableCorr φ P F F (t + d) + observableCorr φ P F F (t + 2 * d) ∧
      observableCorr φ P F F t - 2 * observableCorr φ P F F (t + d) + observableCorr φ P F F (t + 2 * d) ≤
        observableCorr φ P F F s - 2 * observableCorr φ P F F (s + d) + observableCorr φ P F F (s + 2 * d) := by
  have hJs : J.IsSymm := by
    rw [hJ]
    exact (hA.add (Matrix.isSymm_diagonal _)).neg
  obtain ⟨hU, hlaw, -⟩ := Phi44Eps.Proofs.spinEnergy X g 0 J 0 hg hg' hJs
  have hp := hU.isProbabilityMeasure
  rw [← hlaw] at hp
  have H := (diffusionSemigroupProperties X 1 _ (by simp) hU.contDiff (ferroLaw g 0 J 0) hlaw hp).2
  let T := diffusionSemigroup 1 (ferroLaw g 0 J 0)
  have hadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f) : T (a + b) f = T a (T b f) := (H f).2.2.1 a b ha hb
  have hsymm {a : ℝ} (ha : 0 ≤ a) (u v) : ⟪u, T a v⟫_ℝ = ⟪T a u, v⟫_ℝ := (H v).2.2.2.1 a u ha
  have hcontr {a : ℝ} (ha : 0 ≤ a) (u) : ‖T a u‖ ≤ ‖u‖ := (H u).2.2.2.2.1 a ha
  have key {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : observableCorr φ P F F (a + b) = ⟪T a hF.toLp, T b hF.toLp⟫_ℝ := by
    have h1 := (Correlation.observableCorr_eq hA hg hg' hJ h hF hF (a + b).toNNReal).2
    rw [Real.coe_toNNReal _ (add_nonneg ha hb)] at h1
    rw [h1]
    exact (congrArg _ (hadd ha hb _)).trans (hsymm ha _ _)
  -- the correlation and its second difference as squares
  have hsq {r : ℝ} (hr : 0 ≤ r) : observableCorr φ P F F r = ‖T (r / 2) hF.toLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← key (by positivity) (by positivity), add_halves]
  have hdiff {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) :
      observableCorr φ P F F r - 2 * observableCorr φ P F F (r + d) + observableCorr φ P F F (r + 2 * d) = ‖T (r / 2) (hF.toLp - T d hF.toLp)‖ ^ 2 := by
    have h1 := key (half_pos_nonneg hr) (add_nonneg (half_pos_nonneg hr) hd)
    rw [show r / 2 + (r / 2 + d) = r + d by ring] at h1
    rw [symmetric_sub (hsymm (half_pos_nonneg hr)), ← hadd (half_pos_nonneg hr) hd, norm_sub_sq_real, ← h1, ← hsq hr, hsq (by positivity : 0 ≤ r + 2 * d),
      show (r + 2 * d) / 2 = r / 2 + d by ring]
  have hts : 0 ≤ (t - s) / 2 := by linarith only [hst]
  have hmove (f) : T (t / 2) f = T ((t - s) / 2) (T (s / 2) f) := by
    rw [← hadd hts (half_pos_nonneg hs)]
    congr 1
    ring
  refine ⟨?_, fun d hd => ⟨?_, ?_⟩⟩
  · rw [hsq hs, hsq (hs.trans hst), hmove]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcontr hts _) 2
  · rw [hdiff (hs.trans hst) hd]
    exact sq_nonneg _
  · rw [hdiff hs hd, hdiff (hs.trans hst) hd, hmove]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcontr hts _) 2
where
  half_pos_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ r / 2 := by positivity

end Phi44Eps.Proofs.CorrelationLimit
