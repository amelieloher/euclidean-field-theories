module

public import SigmaModel.Proofs.Drift.TorusMatch.OuterPolynomial
import all SigmaModel.Proofs.Drift.TorusMatch.OuterJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Continuity of outer Taylor coefficients in the Gram coefficients,
L2236 and L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter FormalBoundsEstimates
open scoped Topology

variable {X Y : Type} [Fintype Y] {k : ℕ}

private noncomputable def outerCarrier (X Y : Type) [Fintype Y] (k : ℕ) :
    Finset (Monomial X Y) :=
  (monomial_finite (Finset.univ.image (fun p : Y × Y =>
    s(Leg.out (X := X) p.1, Leg.out p.2))) k).toFinset

private theorem outerCarrier_mem {F : Gram X Y} (hF : F.IsOuterLe k)
    {m : Monomial X Y} (hm : MvPowerSeries.coeff m F ≠ 0) :
    m ∈ outerCarrier X Y k := by
  unfold outerCarrier
  rw [Set.Finite.mem_toFinset]
  refine ⟨?_,fun a => (exponent_le_degree m a).trans (hF m hm).2⟩
  intro a ha
  obtain ⟨x,y,rfl⟩ := (hF m hm).1 a ha
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩

private theorem outer_sum_eval {F : Gram X Y} (hF : F.IsOuterLe k)
    {n : ℕ} (φ : Leg X Y → Amb n) :
    F.eval φ = ∑ m ∈ outerCarrier X Y k, MvPowerSeries.coeff m F *
      m.prod (fun s a => letterEval φ s ^ a) := by
  unfold Gram.eval
  apply tsum_eq_sum
  intro m hm
  have hz : MvPowerSeries.coeff m F = 0 := by
    by_contra h
    exact hm (outerCarrier_mem hF h)
  simp [hz]

omit [Fintype Y] in
private theorem monomial_path_smooth {n r : ℕ}
    (φ : ℝ → Leg X Y → Amb n) (hφ : ∀ a, ContDiffAt ℝ r (fun g => φ g a) 0)
    (m : Monomial X Y) :
    ContDiffAt ℝ r (fun g => m.prod (fun s a => letterEval (φ g) s ^ a)) 0 := by
  unfold Finsupp.prod
  apply contDiffAt_prod
  intro s hs
  induction s using Sym2.ind with
  | _ a b =>
    simp only [letterEval,Sym2.lift_mk]
    exact (ContDiffAt.inner ℝ (hφ a) (hφ b)).pow _

private theorem outer_path_derivative {F : Gram X Y} (hF : F.IsOuterLe k)
    {n r : ℕ} (φ : ℝ → Leg X Y → Amb n)
    (hφ : ∀ a, ContDiffAt ℝ r (fun g => φ g a) 0) :
    iteratedDeriv r (fun g => F.eval (φ g)) 0 =
      ∑ m ∈ outerCarrier X Y k, MvPowerSeries.coeff m F *
        iteratedDeriv r (fun g => m.prod fun s a => letterEval (φ g) s ^ a) 0 := by
  simp_rw [outer_sum_eval hF]
  rw [iteratedDeriv_fun_sum (fun m _ => contDiffAt_const.mul (monomial_path_smooth φ hφ m))]
  simp only [iteratedDeriv_const_mul_field]

/-- Bounded-degree outer evaluation jets are continuous under coefficientwise
convergence on a fixed finite output carrier. -/
theorem outer_path_limit {F : ℕ → Gram X Y} {G : Gram X Y}
    (hF : ∀ i, (F i).IsOuterLe k) (hG : G.IsOuterLe k)
    (hlim : ∀ m, Tendsto (fun i => MvPowerSeries.coeff m (F i)) atTop
      (𝓝 (MvPowerSeries.coeff m G)))
    {n r : ℕ} (φ : ℝ → Leg X Y → Amb n)
    (hφ : ∀ a, ContDiffAt ℝ r (fun g => φ g a) 0) :
    Tendsto (fun i => iteratedDeriv r (fun g => (F i).eval (φ g)) 0) atTop
      (𝓝 (iteratedDeriv r (fun g => G.eval (φ g)) 0)) := by
  simp_rw [outer_path_derivative (hF _) φ hφ]
  rw [outer_path_derivative hG φ hφ]
  exact tendsto_finsetSum _ (fun m _ => (hlim m).mul_const _)

end SigmaModel.DriftTorusMatch
