module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
import Phi44Eps.Proofs.Foundations.LatticeLangevin.Lattice
import Phi44Eps.Proofs.Foundations.LatticeLangevin.Sampling
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The solution on `ℤ³` is a measurable function of the initial field and the noise

The target is `latticeLangevinWellPosedMeasurable` (`paper/phi44eps.tex`, lines 5710–5711). Fix a time `t`. The solution at the time `t` for the data in the box `[-k,k]³`,
with the noise sampled at the times `j t/k`, is a continuous function of finitely many real numbers by `LatticeLangevin.stability`. By the same bound it converges to the
solution for every initial field and every path in the weighted classes. So the upper limit in `k` is measurable and is the solution there.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Phi44Eps.Proofs

namespace LatticeLangevin

private theorem eventually_mem_box (x : Site) : ∀ᶠ k : ℕ in atTop, x ∈ box k := by
  filter_upwards [eventually_ge_atTop (∑ i, (x i).natAbs)] with k hk
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hk

/-- The solution for the sampled data is continuous in the data. -/
private theorem continuous_sampled {ϱ : Site → ℝ} {M : Site → Site → ℝ} {K : ℝ} (hM : IsWeightedKernel ϱ M K) {a : Site → ℝ} {g : ℝ} (ha : ∀ x, 0 ≤ a x)
    (hg : 0 ≤ g) (Q : Finset Site) (k : ℕ) (t : ℝ≥0) {S : Field × (Site → Fin (k + 1) → ℝ) → ℝ≥0 → Field}
    (hS0 : ∀ p, S p 0 = cutField Q p.1) (hS : ∀ p, IsSolution ϱ M a g (sampledNoise Q k t p.2) (S p)) (x : Site) : Continuous fun p => S p t x := by
  refine continuous_iff_continuousAt.2 fun q => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hb : ∀ p, ‖S p t x - S q t x‖ ≤ (ϱ x)⁻¹ * (2 * (∑ y ∈ Q, ϱ y * (|p.1 y - q.1 y| + 2 * (√2 * ∑ j, |p.2 y j - q.2 y j|))) * Real.exp ((2 * K + 1) * t)) := by
    intro p
    have h := stability hM ha hg (hS p) (hS q) (T := t) (by rw [hS0, hS0]; exact dataBound_sampled Q k t t p.1 q.1 p.2 q.2)
      (isMajorant_sampled Q k p.1 q.1 p.2 q.2) t le_rfl x
    rw [tsum_eq_sum (s := Q) fun y hy => by simp [hy]] at h
    rw [le_inv_mul_iff₀ (hM.pos x), Real.norm_eq_abs]
    refine h.trans_eq ?_
    congr 2
    exact Finset.sum_congr rfl fun y hy => by simp [hy]
  have hc : Continuous fun p : Field × (Site → Fin (k + 1) → ℝ) =>
      (ϱ x)⁻¹ * (2 * (∑ y ∈ Q, ϱ y * (|p.1 y - q.1 y| + 2 * (√2 * ∑ j, |p.2 y j - q.2 y j|))) * Real.exp ((2 * K + 1) * t)) := by fun_prop
  have h0 := hc.tendsto q
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero, zero_mul] at h0
  exact squeeze_zero (fun _ => norm_nonneg _) hb h0

end LatticeLangevin

open LatticeLangevin

/-- **The solution is a measurable function of the initial field and the noise** (`Phi44Eps.LatticeLangevinWellPosed.partMeasurable.Stmt`; paper, lines 5710–5711). -/
theorem latticeLangevinWellPosedMeasurable : Phi44Eps.LatticeLangevinWellPosed.partMeasurable.Stmt := by
  intro ε hε m g hg
  obtain ⟨K, hM⟩ := exists_isWeightedKernel hε m
  have ha := latticeInteraction_diag_nonneg ε
  choose S hS0 hS using fun (t : ℝ≥0) (k : ℕ) (p : Field × (Site → Fin (k + 1) → ℝ)) =>
    exists_solution hM ha hg (isData_sampled (ϱ := dynamicsWeight ε) (box k) k t p.1 p.2)
  refine ⟨fun p t x => limsup (fun k => S t k (p.1, samples k t p.2) t x) atTop, fun t => measurable_pi_iff.2 fun x => .limsup fun k => ?_, fun u₀ w hu₀ hw => ?_⟩
  · refine (continuous_sampled hM ha hg (box k) k t (hS0 t k) (hS t k) x).measurable.comp (measurable_fst.prodMk ?_)
    exact measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp ((measurable_pi_apply y).comp measurable_snd)
  · have hd := isData_of_weighted hu₀ hw
    obtain ⟨u, hu0, hu⟩ := exists_solution hM ha hg hd
    have key : (fun t x => limsup (fun k => S t k (u₀, samples k t w) t x) atTop) = u := by
      funext t x
      refine Tendsto.limsup_eq (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
      obtain ⟨e, heM, he, hlim⟩ := exists_sampled_bound hM.pos hd t eventually_mem_box
      have h1 := (((hlim.const_mul 2).mul_const (Real.exp ((2 * K + 1) * t))).const_mul (dynamicsWeight ε x)⁻¹)
      simp only [mul_zero, zero_mul] at h1
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h1
      rw [le_inv_mul_iff₀ (hM.pos x), Real.norm_eq_abs]
      exact stability hM ha hg (hS t k _) hu (by rw [hS0, hu0]; exact he k) (heM k) t le_rfl x
    change (fun t x => limsup (fun k => S t k (u₀, samples k t w) t x) atTop) 0 = u₀ ∧
      IsLangevinPath (latticeInteraction ε) m g w (fun t x => limsup (fun k => S t k (u₀, samples k t w) t x) atTop)
    rw [key]
    exact ⟨hu0, isLangevinPath_of_isSolution hM hu⟩

end Phi44Eps.Proofs
