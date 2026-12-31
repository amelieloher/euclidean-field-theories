module

public import Phi44Eps.Defs.S9.Chain
import Phi44Eps.Proofs.Foundations.FerroContinuity.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Partition.Torus
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Sources.Local

/-!
# The drift of the chain

Paper `paper/phi44eps.tex`, e.src.sde (line 2975) and line 2996: "The entries of `∂m_r = G_r(·)` are bounded. So the drift is Lipschitz". In the time `t = log(R/r)` the drift
`α d_r K_r m_r(k)` is continuous in `(t,k)`, and Lipschitz in `k` uniformly for `t` in a bounded interval. The constant depends on the interval: for Ising spins it is not bounded as
`t → ∞`, since `d_r → ∞`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.ChainEquation

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem length_pos (hR : 0 < R) (t : ℝ) : 0 < R * Real.exp (-t) := mul_pos hR (Real.exp_pos _)

theorem continuous_length (R : ℝ) : Continuous fun t : ℝ => R * Real.exp (-t) := by fun_prop

/-- The means of functions of the spins under `E_{r,k}` are continuous in `(t,k)`. -/
private theorem continuous_integral (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {F : TorusField N → ℝ} (hF : Continuous F) (hFb : ExpBounded F) :
    Continuous fun p : ℝ × TorusField N => ∫ φ, F φ ∂torusCutLaw N ε g lam (R * Real.exp (-p.1)) p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hJ (x y : TorusSite N) : Tendsto (fun p : ℝ × TorusField N => torusMatrix N ε lam (torusCutKernel N ε (R * Real.exp (-p.1))) x y) (𝓝 p₀)
      (𝓝 (torusMatrix N ε lam (torusCutKernel N ε (R * Real.exp (-p₀.1))) x y)) := by
    have h1 := (Partition.hasDerivAt_torusCutKernel N hε (by linarith) (length_pos hR p₀.1) (x - y)).continuousAt
    have h2 : Tendsto (fun p : ℝ × TorusField N => R * Real.exp (-p.1)) (𝓝 p₀) (𝓝 (R * Real.exp (-p₀.1))) := by
      have h : Continuous fun p : ℝ × TorusField N => R * Real.exp (-p.1) := by fun_prop
      exact h.tendsto p₀
    exact (tendsto_const_nhds.add (h1.tendsto.comp h2)).neg
  exact (ferroLawContinuous (TorusSite N) (ℝ × TorusField N) (𝓝 p₀) (fun _ => g) (fun _ => -lam) _ (fun p => p.2) g (-lam) _ p₀.2 (.of_forall fun _ => hg) hg
    tendsto_const_nhds (fun x y _ => hJ x y) (fun x => ((continuous_apply x).comp continuous_snd).tendsto p₀) (fun _ x => hJ x x)
    (fun h x => by simp only [h, ite_true]; exact tendsto_const_nhds) F hF hFb).2.2

private theorem expBounded_apply (x : TorusSite N) : ExpBounded fun φ : TorusField N => φ x := by
  simpa using Sources.expBounded_monomial (m := 1) fun _ => x

private theorem expBounded_mul (x y : TorusSite N) : ExpBounded fun φ : TorusField N => φ x * φ y := by
  simpa [Fin.prod_univ_two] using Sources.expBounded_monomial ![x, y]

/-- The mean `m_r(k)`, `r = R e^{-t}`, is continuous in `(t,k)`. -/
theorem continuous_mean (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (x : TorusSite N) :
    Continuous fun p : ℝ × TorusField N => fieldMean (torusCutLaw N ε g lam (R * Real.exp (-p.1)) p.2) x :=
  continuous_integral hε hε1 hg hR (continuous_apply x) (expBounded_apply x)

theorem continuous_cutMass (ε : ℝ) (hR : 0 < R) : Continuous fun t : ℝ => cutMass ε (R * Real.exp (-t)) := by
  unfold cutMass
  exact ((continuous_length R).rpow_const fun t => Or.inl (length_pos hR t).ne').div_const _

theorem continuous_smoothing (R : ℝ) (x : TorusSite N) : Continuous fun t : ℝ => torusSmoothingKernel N (R * Real.exp (-t)) x := by
  unfold torusSmoothingKernel
  exact (differentiable_torusHeatKernel N x).continuous.comp ((continuous_length R).pow 2)

/-- The drift is continuous in `(t,k)`. -/
theorem continuous_drift (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) :
    Continuous fun p : ℝ × TorusField N => chainDrift N ε g lam (R * Real.exp (-p.1)) p.2 := by
  refine continuous_pi fun x => ?_
  unfold chainDrift
  exact (continuous_const.mul ((continuous_cutMass ε hR).comp continuous_fst)).mul
    (continuous_finsetSum _ fun y _ => ((continuous_smoothing R _).comp continuous_fst).mul (continuous_mean hε hε1 hg hR y))

/-- The influence of the source on the mean of one spin (Lemma 5.5(ii)). -/
private theorem abs_mean_sub_le {X : Type} [Fintype X] {b : ℝ} {J : Matrix X X ℝ} (hg : IsFerroParam g b) (hJ : IsFerromagnetic J) (k k' : X → ℝ) (x : X) :
    |fieldMean (ferroLaw g b J k) x - fieldMean (ferroLaw g b J k') x| ≤ (∑ y, |pairMoment (ferroLaw g b J 0) x y|) * ‖k - k'‖ := by
  classical
  have h := (sourceInfluence.1 X g b J k k' hg hJ (fun φ => φ x) (Pi.single x 1) fun φ φ' => by simp [Pi.single_apply]).2.2
  refine h.trans ?_
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) fun hx => absurd (Finset.mem_univ x) hx, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Pi.single_eq_same, one_mul]
  exact mul_le_mul (le_abs_self _) (norm_le_pi_norm (k - k') y) (abs_nonneg _) (abs_nonneg _)

private theorem continuous_pairMoment (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (x y : TorusSite N) :
    Continuous fun t : ℝ => pairMoment (torusCutLaw N ε g lam (R * Real.exp (-t)) 0) x y := by
  have h1 := continuous_integral (N := N) hε hε1 hg hR (F := fun φ => φ x * φ y) (by fun_prop) (expBounded_mul x y)
  have h2 : Continuous fun t : ℝ => (t, (0 : TorusField N)) := by fun_prop
  simpa only [Function.comp_def, pairMoment] using h1.comp h2

/-- The mean is Lipschitz in the source, uniformly for `t` in a bounded interval. -/
private theorem exists_lipschitz_mean (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (T : ℝ) (x : TorusSite N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ k k' : TorusField N,
      |fieldMean (torusCutLaw N ε g lam (R * Real.exp (-t)) k) x - fieldMean (torusCutLaw N ε g lam (R * Real.exp (-t)) k') x| ≤ L * ‖k - k'‖ := by
  have hc : Continuous fun t : ℝ => ∑ y, |pairMoment (torusCutLaw N ε g lam (R * Real.exp (-t)) 0) x y| :=
    continuous_finsetSum _ fun y _ => (continuous_pairMoment hε hε1 hg hR x y).abs
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T) |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|, abs_nonneg _, fun t ht k k' => ?_⟩
  refine (abs_mean_sub_le hg (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨hε, hε1⟩ lam (length_pos hR t)) k k' x).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hB t ht).trans (le_abs_self _))) (norm_nonneg _)

/-- **The drift is Lipschitz** (line 2996), uniformly for `t` in a bounded interval. -/
theorem exists_lipschitz_drift (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ k k' : TorusField N,
      ‖chainDrift N ε g lam (R * Real.exp (-t)) k - chainDrift N ε g lam (R * Real.exp (-t)) k'‖ ≤ L * ‖k - k'‖ := by
  choose L hL0 hL using fun y => exists_lipschitz_mean (N := N) hε hε1 hg hR T y
  obtain ⟨A, hA⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T) |>.exists_bound_of_continuousOn (continuous_const.mul (continuous_cutMass ε hR) : Continuous fun t => alphaExp ε * _).continuousOn
  choose K hK using fun y : TorusSite N => isCompact_Icc (a := (0 : ℝ)) (b := T) |>.exists_bound_of_continuousOn (continuous_smoothing R y).continuousOn
  have hsum (x : TorusSite N) : 0 ≤ ∑ y, |K (x - y)| * L y := Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hL0 y)
  refine ⟨∑ x, |A| * ∑ y, |K (x - y)| * L y, Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hsum x), fun t ht k k' => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hsum x)) (norm_nonneg _))).2 fun x => ?_
  have h1 : chainDrift N ε g lam (R * Real.exp (-t)) k x - chainDrift N ε g lam (R * Real.exp (-t)) k' x =
      alphaExp ε * cutMass ε (R * Real.exp (-t)) * ∑ y, torusSmoothingKernel N (R * Real.exp (-t)) (x - y) *
        (fieldMean (torusCutLaw N ε g lam (R * Real.exp (-t)) k) y - fieldMean (torusCutLaw N ε g lam (R * Real.exp (-t)) k') y) := by
    simp only [chainDrift, mul_sub, Finset.sum_sub_distrib]
  rw [Pi.sub_apply, h1, norm_mul]
  calc _ ≤ |A| * ((∑ y, |K (x - y)| * L y) * ‖k - k'‖) := by
        refine mul_le_mul ((hA t ht).trans (le_abs_self _)) ((norm_sum_le _ _).trans ?_) (norm_nonneg _) (abs_nonneg _)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [norm_mul, mul_assoc]
        exact mul_le_mul ((hK _ t ht).trans (le_abs_self _)) (hL y t ht k k') (norm_nonneg _) (abs_nonneg _)
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x => |A| * ∑ y, |K (x - y)| * L y) (fun x _ => mul_nonneg (abs_nonneg _) (hsum x))
          (Finset.mem_univ x)) (norm_nonneg _)

end Phi44Eps.Proofs.ChainEquation
