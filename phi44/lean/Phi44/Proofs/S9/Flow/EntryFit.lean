module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S7.FirstEnergy
import Phi44.Proofs.S9.Flow.EntryContinuity
import Phi44.Proofs.S9.Flow.ReferenceMarginals
import Phi44.Proofs.S7.Entry.Diagonal
import Phi44.Proofs.S7.Entry.FieldEstimates
import Mathlib.Tactic.Linarith

/-!
# Level-zero coordinate convergence from the scalar covariance limit

Only the diagonal fourth derivative contributes to the total of the
quartic jet. At fitted stiffness one and quartic profile total one,
the scalar Gaussian average is six times the fitted coupling, as in
paper line 2936.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem entry_fourth_total {b N : ℕ} [NeZero b] [NeZero N]
    (p : Entry.Parameters) (t : ℝ) :
    tensorTotal (refAvgDeriv b 0 N 1 t 4 (firstEnergy N p.mass p.g)) =
      ∫ φ, iteratedDeriv 4 (singleSitePotential p.mass p.g) (φ 0) ∂refLaw b 0 N 1 t := by
  classical
  have he (φ : TorusField N) (y : Fin 3 → TorusSite N) :
      derivEntry 4 (firstEnergy N p.mass p.g) φ (Fin.cons 0 y) =
        if y = 0 then iteratedDeriv 4 (singleSitePotential p.mass p.g) (φ 0) else 0 := by
    rw [Entry.firstEnergy_eq_siteEnergy, derivEntry,
      Entry.siteEnergy_iteratedFDeriv _ (Entry.sitePotential_contDiff p) (by norm_num)]
    rw [Finset.sum_eq_single (0 : TorusSite N)]
    · by_cases hy : y = 0
      · subst y
        have hprod (j : Fin 4) : (Pi.single ((Fin.cons (0 : TorusSite N) (0 : Fin 3 → TorusSite N) : Fin 4 → TorusSite N) j) (1 : ℝ) :
            TorusField N) 0 = 1 := by
          refine Fin.cases ?_ (fun _ => ?_) j
          · simp only [Fin.cons_zero, Pi.single_eq_same]
          · simp only [Fin.cons_succ, Pi.zero_apply, Pi.single_eq_same]
        simp only [hprod, Finset.prod_const_one, mul_one, ite_true]
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
        have hp : (∏ j : Fin 4, (Pi.single ((Fin.cons 0 y : Fin 4 → TorusSite N) j) (1 : ℝ) : TorusField N) 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j.succ) ?_
          rw [Fin.cons_succ, Pi.single_eq_of_ne]
          exact Ne.symm hj
        simp only [hp, mul_zero, ite_eq_right hy]
    · intro x _ hx
      have hp : (∏ j : Fin 4, (Pi.single ((Fin.cons 0 y : Fin 4 → TorusSite N) j) (1 : ℝ) : TorusField N) x) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4))
          (by rw [Fin.cons_zero, Pi.single_eq_of_ne hx])
      rw [hp, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  unfold tensorTotal refAvgDeriv
  simp_rw [he]
  rw [Finset.sum_eq_single (0 : Fin 3 → TorusSite N)]
  · simp only [ite_true]
  · intro j _ hj
    simp only [ite_eq_right hj, integral_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem entry_coupling_eq {b N : ℕ} [NeZero b] [NeZero N]
    (p : Entry.Parameters) {t θ r coup : ℝ} (hc : (refCov b 0 N 1 t).PosDef)
    (hp : tensorTotal (quarticProfile b 0 N 1 t) = 1)
    (hr : IsCoords b 0 N θ t (firstEnergy N p.mass p.g) 1 r coup) :
    (∫ u, iteratedDeriv 4 (singleSitePotential p.mass p.g) u
      ∂gaussianReal 0 (refCov b 0 N 1 t 0 0).toNNReal) / 6 = coup := by
  let F := iteratedDeriv 4 (singleSitePotential p.mass p.g)
  have hc' : Continuous F :=
    (Entry.sitePotential_contDiff p).continuous_iteratedDeriv 4 (by simp)
  have h := criticalFlow_refLaw_eval hc.posSemidef 0
  rw [← h, integral_map (measurable_pi_apply (0 : TorusSite N)).aemeasurable hc'.aestronglyMeasurable]
  have hco := hr.2.2.2.2.2.2
  rw [hp, one_pow, mul_one, mul_one, entry_fourth_total p] at hco
  rw [show (∫ x, F (x 0) ∂refLaw b 0 N 1 t) = _ from hco.symm]
  ring

/-- The fitted coupling of the first observation converges with the
bare mass and the variance of the centered one-site reference law. -/
public theorem criticalFlow_entry_coupling_limit {b : ℕ} [NeZero b]
    {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    {mass t coup : ℕ → ℝ} {a s g θ : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hmass : Tendsto mass atTop (𝓝 a))
    (hVar : Tendsto (fun n => refCov b 0 (N n) 1 (t n) 0 0) atTop (𝓝 s))
    (hFit : ∀ᶠ n in atTop, -1 ≤ mass n ∧ (refCov b 0 (N n) 1 (t n)).PosDef ∧
      tensorTotal (quarticProfile b 0 (N n) 1 (t n)) = 1 ∧
      ∃ r, IsCoords b 0 (N n) θ (t n) (firstEnergy (N n) (mass n) g) 1 r (coup n)) :
    ∃ l : ℝ, Tendsto coup atTop (𝓝 l) := by
  let F (l u : ℝ) := iteratedDeriv 4 (singleSitePotential l g) u
  let V (n : ℕ) := refCov b 0 (N n) 1 (t n) 0 0
  obtain ⟨C, _, hC⟩ := Entry.siteDerivative_bound 2
  have hB : ∃ B, ∀ᶠ n in atTop, ∀ u, |F (mass n) u| ≤ B := by
    refine ⟨C * √g ^ 2, ?_⟩
    filter_upwards [hFit] with n hn u
    exact hC ⟨mass n, hn.1, g, hg, hg₁⟩ u
  have hv := criticalFlow_scalarGaussianAverage (F := F) (σ₂ := V) hmass hVar
    (criticalFlow_entry_quartic_continuous hg) hB
  refine ⟨_, (hv.div_const 6).congr' ?_⟩
  filter_upwards [hFit] with n hn
  obtain ⟨hm, hc, hp, r, hr⟩ := hn
  let p : Entry.Parameters := ⟨mass n, hm, g, hg, hg₁⟩
  exact entry_coupling_eq p hc hp hr

end Phi44.Proofs
