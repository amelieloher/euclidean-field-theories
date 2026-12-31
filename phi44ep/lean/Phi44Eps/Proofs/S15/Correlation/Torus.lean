module

public import Phi44Eps.Defs.S15.Response
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S15.Correlation.Semigroup

/-!
# The dynamics on a torus: symmetries of the covariance

Paper `paper/phi44eps.tex`, line 5750: `𝔼[φ(0,y) φ(t,x)]` "is a function of `x - y`, and it is even by reversibility". The translate of the dynamics solves the same equation with the translated noise and starts from the
same law, and the correlations depend on the law of the system only (`observableCorr_eq`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs.Correlation

variable {n : ℕ} [NeZero n] {ε lam : ℝ} {g : ℝ≥0∞}

/-- For `g < ∞` the law on the torus is that of the finite system with the matrix `-(A + λ)`. -/
theorem torusLaw_eq_ferroLaw (hg : g < ⊤) : torusLaw n ε g lam 0 0 = ferroLaw g 0 (torusMatrix n ε lam 0) 0 := by
  have h2 : singleSpin g (-lam) = singleSpin g 0 := by simp only [singleSpin, hg.ne, ite_false]
  simp only [torusLaw, ferroLaw, ferroPartition, ferroMeasure, h2]

theorem torusMatrix_eq : torusMatrix n ε lam 0 = -(Matrix.of (torusInteraction n ε) + Matrix.diagonal fun _ => lam) := by
  ext x y
  simp only [torusMatrix, torusInteraction, Pi.zero_apply, add_zero, Matrix.neg_apply, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]

theorem isSymm_torusInteraction (n : ℕ) [NeZero n] (ε : ℝ) : (Matrix.of (torusInteraction n ε)).IsSymm := Matrix.IsSymm.ext fun x y => by
  rw [Matrix.of_apply, Matrix.of_apply, torusInteraction, torusInteraction, ← neg_sub x y, torusKineticKernel_even]

/-- The law on the torus is invariant under translations. -/
theorem torusLaw_translate (hg : g < ⊤) (z : TorusSite n) : (torusLaw n ε g lam 0 0).map (fun φ x => φ (x + z)) = torusLaw n ε g lam 0 0 := by
  rw [torusLaw_eq_ferroLaw hg]
  have h := FreeInequalities.ferroLaw_map_equiv (Equiv.addRight z) g 0 (torusMatrix n ε lam 0) 0
  refine h.trans ?_
  congr 1
  ext x y
  simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj, Pi.zero_apply]

/-- The second moment does not depend on the site. -/
theorem integral_sq_eq_twoPoint (hg : g < ⊤) (x : TorusSite n) : ∫ u, u x ^ 2 ∂torusLaw n ε g lam 0 0 = twoPoint (torusLaw n ε g lam 0 0) 0 := by
  have hm : Measurable fun (φ : TorusField n) y => φ (y + x) := by fun_prop
  have h := integral_map (μ := torusLaw n ε g lam 0 0) hm.aemeasurable (f := fun u : TorusField n => u 0 ^ 2) ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable
  rw [torusLaw_translate hg] at h
  simp only [zero_add] at h
  rw [← h, twoPoint]
  simp only [sq]

theorem memLp_spin (hg : 0 < g) (hg' : g < ⊤) (x : TorusSite n) : MemLp (fun u : TorusField n => u x) 2 (ferroLaw g 0 (torusMatrix n ε lam 0) 0) := by
  have hJ : (torusMatrix n ε lam 0).IsSymm := by
    rw [torusMatrix_eq]
    exact ((isSymm_torusInteraction n ε).add (Matrix.isSymm_diagonal _)).neg
  obtain ⟨hU, hlaw, -⟩ := Phi44Eps.Proofs.spinEnergy (TorusSite n) g 0 _ 0 hg hg' hJ
  rw [hlaw]
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable).2 ?_
  refine (hU.moments 2).mono' ((measurable_pi_apply x).pow_const 2).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u x) 2

section Dynamics

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : TorusSite n → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → TorusField n}

omit [IsProbabilityMeasure P] in
theorem isLangevinFrom_of_torus (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) :
    IsLangevinFrom (Matrix.of (torusInteraction n ε)) lam g.toReal (ferroLaw g 0 (torusMatrix n ε lam 0) 0) W φ P := by
  rw [← torusLaw_eq_ferroLaw hg']
  exact h

omit [IsProbabilityMeasure P] in
/-- The translate of the dynamics is the dynamics with the translated noise. -/
theorem isTorusDynamics_translate (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) (z : TorusSite n) :
    IsTorusDynamics ε g lam n (fun x => W (x + z)) (fun t ω x => φ t ω (x + z)) P where
  data :=
    { noise := ⟨fun x => h.data.noise.brownian (x + z), h.data.noise.indep.precomp (g := fun x => x + z) (add_left_injective z)⟩
      initial_law := by
        have hm : Measurable fun (φ : TorusField n) y => φ (y + z) := by fun_prop
        refine ⟨hm.comp_aemeasurable h.data.initial_law.aemeasurable, ?_⟩
        have h1 := AEMeasurable.map_map_of_aemeasurable (μ := P) hm.aemeasurable h.data.initial_law.aemeasurable
        rw [h.data.initial_law.map_eq, torusLaw_translate hg'] at h1
        exact h1.symm
      indep := by
        have hm : Measurable fun (φ : TorusField n) y => φ (y + z) := by fun_prop
        have hm' : Measurable fun (w : TorusSite n → ℝ≥0 → ℝ) y => w (y + z) := by fun_prop
        exact h.data.indep.comp hm hm' }
  solution := by
    filter_upwards [h.solution] with ω hω
    have hA (x y : TorusSite n) : torusInteraction n ε (x + z) (y + z) = torusInteraction n ε x y := by
      simp only [torusInteraction, add_sub_add_right_eq_sub]
    refine ⟨fun x => hω.continuous (x + z), fun x T => ?_, fun t x => ?_⟩
    · refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) (hω.interaction_integrable (x + z) T)
      rw [← (Equiv.addRight z).tsum_eq fun y => ‖torusInteraction n ε (x + z) y * φ s.toNNReal ω y‖ₑ]
      simp only [Equiv.coe_addRight, hA]
    · refine (hω.integral_eq t (x + z)).trans ?_
      have hd (s : ℝ) : langevinDrift (torusInteraction n ε) lam g.toReal (φ s.toNNReal ω) (x + z) =
          langevinDrift (torusInteraction n ε) lam g.toReal (fun x => φ s.toNNReal ω (x + z)) x := by
        rw [langevinDrift, langevinDrift, ← (Equiv.addRight z).tsum_eq fun y => torusInteraction n ε (x + z) y * φ s.toNNReal ω y]
        simp only [Equiv.coe_addRight, hA]
      simp only [hd]
      rfl

/-- The covariance is a function of the difference of the sites. -/
theorem timeCorr_translate (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) (x y z : TorusSite n) :
    timeCorr φ P (x + z) (y + z) = timeCorr φ P x y := by
  funext t
  have hA := isSymm_torusInteraction n ε
  have h1 := (observableCorr_eq hA hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' h) (memLp_spin hg hg' y) (memLp_spin hg hg' x) t.toNNReal).2
  have h2 := (observableCorr_eq hA hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' (isTorusDynamics_translate hg' h z)) (memLp_spin hg hg' y) (memLp_spin hg hg' x)
    t.toNNReal).2
  have h3 := h2.trans h1.symm
  simp only [observableCorr, Real.toNNReal_coe] at h3
  exact h3

/-- The covariance is even. -/
theorem timeCorr_symm (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) (x y : TorusSite n) : timeCorr φ P x y = timeCorr φ P y x := by
  funext t
  have h1 := observableCorr_symm (isSymm_torusInteraction n ε) hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' h) (memLp_spin hg hg' y) (memLp_spin hg hg' x) t.toNNReal
  simp only [observableCorr, Real.toNNReal_coe] at h1
  exact h1

/-- The products `φ(0,x) φ(t,y)` are integrable. -/
theorem integrable_spin_mul (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) (t : ℝ≥0) (x y : TorusSite n) :
    Integrable (fun ω => φ 0 ω x * φ t ω y) P :=
  (observableCorr_eq (isSymm_torusInteraction n ε) hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' h) (memLp_spin hg hg' y) (memLp_spin hg hg' x) t).1

/-- The covariance of the sum of the spins is midpoint convex in the time. -/
theorem sum_timeCorr_midpoint (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2 * ∑ x, ∑ y, timeCorr φ P x y (s + t) ≤ (∑ x, ∑ y, timeCorr φ P x y (2 * s)) + ∑ x, ∑ y, timeCorr φ P x y (2 * t) := by
  have hF : MemLp (fun u : TorusField n => ∑ x, u x) 2 (ferroLaw g 0 (torusMatrix n ε lam 0) 0) := memLp_finsetSum _ fun x _ => memLp_spin hg hg' x
  have e (r : ℝ) : ∑ x, ∑ y, timeCorr φ P x y r = observableCorr φ P (fun u => ∑ x, u x) (fun u => ∑ x, u x) r := by
    simp only [observableCorr, timeCorr, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_spin_mul hg hg' h _ x y]
    exact Finset.sum_congr rfl fun x _ => (integral_finsetSum _ fun y _ => integrable_spin_mul hg hg' h _ x y).symm
  rw [e, e, e]
  exact observableCorr_midpoint (isSymm_torusInteraction n ε) hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' h) hF hs ht

end Dynamics

end Phi44Eps.Proofs.Correlation
