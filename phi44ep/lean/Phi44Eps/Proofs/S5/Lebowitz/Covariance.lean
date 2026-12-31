module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Lebowitz.LinearForms
import Phi44Eps.Proofs.S5.Lebowitz.Signs
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.Signs.Normalisation

/-!
# The upper bound for covariances (Lemma 5.1, second part)

Paper `paper/phi44eps.tex`, lines 784 and 800–802. The bound for signs passes to the Ising model with any `b > 0`, whose spins are `√b σ`, and to quartic spins: for blocks of
signs it holds by linearity, and the moments of the blocks converge.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open Lebowitz

private theorem covarianceBound_ising {X : Type} [Fintype X] {b : ℝ} (hb : 0 < b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) :
    CovarianceBound (ferroLaw ⊤ b J 0) := by
  classical
  intro m n x y
  have hJb : IsFerromagnetic (b • J) := ⟨hJ.1.smul _, fun u v huv => mul_nonneg hb.le (hJ.2 u v huv)⟩
  have hμ := (((correlationInequalitiesGriffiths X ⊤).1 b J ⟨ENNReal.zero_lt_top, fun _ => hb⟩ hJ)).1
  have hν := (((correlationInequalitiesGriffiths X ⊤).1 1 (b • J) ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩ hJb)).1
  have hlaw : ferroLaw ⊤ b J 0 = (ferroLaw ⊤ 1 (b • J) 0).map fun σ x => √b * σ x := by
    simpa only [smul_zero] using (isingNormalisation X b hb J 0).2
  have hm : AEMeasurable (fun (σ : X → ℝ) x => √b * σ x) (ferroLaw ⊤ 1 (b • J) 0) :=
    (show Continuous fun (σ : X → ℝ) x => √b * σ x by fun_prop).aemeasurable
  have hint {F : (X → ℝ) → ℝ} (hF : Continuous F) : ∫ φ, F φ ∂ferroLaw ⊤ b J 0 = ∫ σ, F (fun x => √b * σ x) ∂ferroLaw ⊤ 1 (b • J) 0 := by
    rw [hlaw, integral_map hm hF.aestronglyMeasurable]
  have key := covarianceBound_linear hν (covarianceBound_signs hJb) (c := fun i v => if v = x i then √b else 0)
    (d := fun j v => if v = y j then √b else 0) (fun i v => by split_ifs <;> positivity) fun j v => by split_ifs <;> positivity
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at key
  rw [covariance_spinProd hμ]
  simp only [pairMoment]
  rw [hint (by fun_prop), hint (by fun_prop), hint (by fun_prop)]
  refine key.trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
  rw [hint (by fun_prop), hint (by fun_prop)]

private theorem covarianceBound_quartic {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {J : Matrix X X ℝ}
    (hJ : IsFerromagnetic J) : CovarianceBound (ferroLaw g b J 0) := by
  classical
  intro m n x y
  have hμ := (((correlationInequalitiesGriffiths X g).1 b J ⟨hg, fun h => absurd h ht.ne⟩ hJ)).1
  obtain ⟨hpos, happ⟩ := signApproximation X g b hg ht J hJ
  have hlim {F : (X → ℝ) → ℝ} (hF : Continuous F) (hb : ExpBounded F) := (happ 0 F hF hb).2.2
  rw [covariance_spinProd hμ]
  have hpp {ι κ : Type} (s : Finset ι) (t : Finset κ) (x : ι → X) (y : κ → X) := hlim (F := fun φ => (∏ i ∈ s, φ (x i)) * ∏ j ∈ t, φ (y j))
    (by fun_prop) (expBounded_mul (expBounded_prod s x) (expBounded_prod t y))
  have hp {ι : Type} (s : Finset ι) (x : ι → X) := hlim (F := fun φ => ∏ i ∈ s, φ (x i)) (by fun_prop) (expBounded_prod s x)
  have hG (i : Fin m) (j : Fin n) := hpp {i} {j} x y
  simp only [prod_singleton] at hG
  refine le_of_tendsto_of_tendsto ((hpp univ univ x y).sub ((hp univ x).mul (hp univ y)))
    (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => (hG i j).mul (hpp (univ.erase i) (univ.erase j) x y)) ?_
  filter_upwards [hpos] with N hN
  have hη : 0 ≤ blockScale g N := by unfold blockScale; positivity
  have hB : IsFerromagnetic (blockMatrix g J N) := by
    refine ⟨Matrix.IsSymm.ext fun p q => ?_, fun p q _ => hN p q⟩
    simp only [blockMatrix, eq_comm (a := q.1), hJ.1.apply p.1 q.1]
  have hν := (((correlationInequalitiesGriffiths (X × Fin N) ⊤).1 1 _ ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩ hB)).1
  have hform (σ : X × Fin N → ℝ) (z : X) : ∑ p : X × Fin N, (if p.1 = z then blockScale g N else 0) * σ p = signBlockSpin g N σ z := by
    rw [signBlockSpin, Fintype.sum_prod_type, sum_eq_single z (fun u _ hu => sum_eq_zero fun a _ => by rw [ite_eq_right hu, zero_mul])
      fun h => absurd (mem_univ z) h, mul_sum]
    exact sum_congr rfl fun a _ => by rw [ite_eq_left rfl]
  have key := covarianceBound_linear hν (covarianceBound_signs hB) (c := fun i p => if p.1 = x i then blockScale g N else 0)
    (d := fun j p => if p.1 = y j then blockScale g N else 0) (fun i v => by split_ifs <;> first | exact hη | exact le_rfl)
    fun j v => by split_ifs <;> first | exact hη | exact le_rfl
  simp only [hform] at key
  have hlaw : blockSignLaw g J 0 N = ferroLaw ⊤ 1 (blockMatrix g J N) 0 := by
    simp only [blockSignLaw, Pi.zero_apply, mul_zero]
    rfl
  simp only [hlaw]
  exact key

/-- **Lemma 5.1**, part 2: the upper bound in (e.ferro.cov). -/
theorem correlationInequalitiesCovariance : Phi44Eps.CorrelationInequalities.partCovariance.Stmt := fun X _ g b J hgb hJ => by
  refine ⟨((correlationInequalitiesGriffiths X g).1 b J hgb hJ).1, ?_⟩
  by_cases ht : g = ⊤
  · subst ht
    exact covarianceBound_ising (hgb.2 rfl) hJ
  · exact covarianceBound_quartic hgb.1 (lt_top_iff_ne_top.2 ht) b hJ

end Phi44Eps.Proofs
