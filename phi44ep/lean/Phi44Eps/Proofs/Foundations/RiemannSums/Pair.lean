module

public import Phi44Eps.Statements.Foundations.FndA.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.RiemannSums.Zone
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Riemann sums over two momenta

Proofs of `Phi44Eps.PairRiemannSum.Stmt` (paper line 8491) and `Phi44Eps.TripleRiemannSum.Stmt` (paper line 9148). The second is the first for a function with
values in the Banach space `C(T, ℝ)`: convergence in its norm is uniform convergence in the parameter.
-/

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs

open Phi44Eps.Proofs.Fourier Phi44Eps.Proofs.RiemannSums

/-- **Riemann sums over pairs of momenta** (`Phi44Eps.PairRiemannSum.Stmt`). -/
public theorem pairRiemannSum : Phi44Eps.PairRiemannSum.Stmt := by
  intro F hF hper Ns _ hNs
  have hq := (isOpenQuotientMap_momentumQuotient.prodMap isOpenQuotientMap_momentumQuotient).isQuotientMap
  let q : C(Space × Space, UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3)) := ⟨Prod.map momentumQuotient momentumQuotient, hq.continuous⟩
  have hq' : Topology.IsQuotientMap q := hq
  have hfac : Function.FactorsThrough F q := by
    rintro ⟨p, p'⟩ ⟨r, r'⟩ h
    have h' := Prod.ext_iff.mp h
    obtain ⟨z, rfl⟩ := (momentumQuotient_eq_iff p r).mp h'.1
    obtain ⟨z', rfl⟩ := (momentumQuotient_eq_iff p' r').mp h'.2
    exact hper (r, r') z z'
  let G := hq'.lift ⟨F, hF⟩ hfac
  have hG (p p' : Space) : G (momentumQuotient p, momentumQuotient p') = F (p, p') :=
    ContinuousMap.congr_fun (hq'.lift_comp ⟨F, hF⟩ hfac) (p, p')
  have h := tendsto_riemannSum_prod G.continuous hNs
  have hint : ∫ p in brillouinZone ×ˢ brillouinZone, F p = (2 * Real.pi) ^ 6 • ∫ t, G t := by
    rw [← setIntegral_brillouinZone_prod_comp G.continuous.stronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun p => (hG p.1 p.2).symm)
  have hpi : (2 * Real.pi) ^ 6 ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
  rw [hint, smul_eq_mul, inv_pow (2 * Real.pi), inv_mul_cancel_left₀ hpi]
  simpa only [← momentumQuotient_torusMomentum, hG, smul_eq_mul] using h

/-- The sum over the torus of a product of three kernels is a sum over two momenta. -/
private theorem sum_mul_kernels {N : ℕ} [NeZero N] (A B C : ℝ → ℝ) :
    ∑ x, torusLaplaceKernel N A x * torusLaplaceKernel N B x * torusLaplaceKernel N C x =
      (N : ℝ)⁻¹ ^ 6 * ∑ k : TorusSite N, ∑ k' : TorusSite N,
        A (lapSymbol (torusMomentum k)) * B (lapSymbol (torusMomentum k')) * C (lapSymbol (torusMomentum (k + k'))) := by
  classical
  apply Complex.ofReal_injective
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  let a (k : TorusSite N) : ℂ := A (lapSymbol (torusMomentum k))
  let b (k : TorusSite N) : ℂ := B (lapSymbol (torusMomentum k))
  let c (k : TorusSite N) : ℂ := C (lapSymbol (torusMomentum k))
  have hc (k : TorusSite N) : c (-k) = c k := by simp only [c, lapSymbol_torusMomentum_neg]
  have horth (k k' : TorusSite N) : ∑ l, c l * ∑ x, torusChar x (k + k' + l) = (N : ℂ) ^ 3 * c (k + k') := by
    simp only [sum_torusChar, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (-(k + k'))]
    · rw [ite_eq_left (add_neg_cancel _), hc, mul_comm]
    · intro l _ hl
      exact ite_eq_right fun h => hl (eq_neg_of_add_eq_zero_right h)
    · simp
  have key : ∑ x, (∑ k, a k * torusChar k x) * (∑ k', b k' * torusChar k' x) * (∑ l, c l * torusChar l x) =
      (N : ℂ) ^ 3 * ∑ k, ∑ k', a k * b k' * c (k + k') := by
    calc
      _ = ∑ x, ∑ k, ∑ k', ∑ l, a k * b k' * (c l * torusChar x (k + k' + l)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun k' _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [torusChar_add_right, torusChar_add_right, torusChar_comm x k, torusChar_comm x k', torusChar_comm x l]
        ring
      _ = ∑ k, ∑ k', a k * b k' * ∑ l, c l * ∑ x, torusChar x (k + k' + l) := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k' _ => ?_
        rw [sum_comm, mul_sum]
        exact sum_congr rfl fun l _ => by rw [mul_sum, mul_sum]
      _ = _ := by
        simp_rw [horth, mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring
  push_cast [torusLaplaceKernel_eq_sum_char]
  change ∑ x, ((N : ℂ)⁻¹ ^ 3 * ∑ k, a k * torusChar k x) * ((N : ℂ)⁻¹ ^ 3 * ∑ k', b k' * torusChar k' x) *
    ((N : ℂ)⁻¹ ^ 3 * ∑ l, c l * torusChar l x) = (N : ℂ)⁻¹ ^ 6 * ∑ k, ∑ k', a k * b k' * c (k + k')
  have hfac (u v w : ℂ) : ((N : ℂ)⁻¹ ^ 3 * u) * ((N : ℂ)⁻¹ ^ 3 * v) * ((N : ℂ)⁻¹ ^ 3 * w) = (N : ℂ)⁻¹ ^ 9 * (u * v * w) := by ring
  simp_rw [hfac]
  rw [← mul_sum, key, ← mul_assoc]
  congr 1
  field_simp

/-- **Sums over two momenta converge to integrals, uniformly in a compact family** (`Phi44Eps.TripleRiemannSum.Stmt`). -/
public theorem tripleRiemannSum : Phi44Eps.TripleRiemannSum.Stmt := by
  intro T _ _ S hS η hη
  obtain ⟨ℓ, hℓ, hℓ0⟩ := exists_lapSymbol_lift
  have hSℓ (i : Fin 3) {Y : Type} [TopologicalSpace Y] {u : Y → T} {v : Y → UnitAddTorus (Fin 3)} (hu : Continuous u) (hv : Continuous v) :
      Continuous fun y => S i (u y) (ℓ (v y)) :=
    (hS i).comp_continuous (hu.prodMk (ℓ.continuous.comp hv)) fun y => ⟨Set.mem_univ _, hℓ0 _⟩
  let G₀ : C((UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3)) × T, ℝ) :=
    ⟨fun y => S 0 y.2 (ℓ y.1.1) * S 1 y.2 (ℓ y.1.2) * S 2 y.2 (ℓ (y.1.1 + y.1.2)),
      ((hSℓ 0 (by fun_prop) (by fun_prop)).mul (hSℓ 1 (by fun_prop) (by fun_prop))).mul (hSℓ 2 (by fun_prop) (by fun_prop))⟩
  let G := G₀.curry
  have hGint : Integrable G := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn G.continuous.continuousOn
    exact Integrable.of_bound G.continuous.aestronglyMeasurable M (Eventually.of_forall fun t => hM t (Set.mem_univ t))
  have h := tendsto_riemannSum_prod (Ns := fun n => n + 1) G.continuous (tendsto_add_atTop_nat 1)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp h η hη
  refine ⟨n₀ + 1, fun N _ hN τ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn := (hn₀ n (by omega)).le
  rw [dist_eq_norm] at hn
  refine le_trans (le_of_eq ?_) ((ContinuousMap.norm_coe_le_norm _ τ).trans hn)
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.integral_apply hGint]
  congr 2
  · rw [sum_mul_kernels]
    simp only [ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
    change _ = S 0 τ (ℓ (gridPoint k)) * S 1 τ (ℓ (gridPoint k')) * S 2 τ (ℓ (gridPoint k + gridPoint k'))
    rw [← gridPoint_add]
    simp only [← momentumQuotient_torusMomentum, hℓ]
  · have hint := setIntegral_brillouinZone_prod_comp (G := fun t => G t τ)
      ((continuous_eval_const τ).comp G.continuous).stronglyMeasurable
    have hpi : (2 * Real.pi) ^ 6 ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
    have hcongr : ∫ p in brillouinZone ×ˢ brillouinZone, S 0 τ (lapSymbol p.1) * S 1 τ (lapSymbol p.2) * S 2 τ (lapSymbol (p.1 + p.2)) =
        ∫ p in brillouinZone ×ˢ brillouinZone, G (momentumQuotient p.1, momentumQuotient p.2) τ := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change _ = S 0 τ (ℓ (momentumQuotient p.1)) * S 1 τ (ℓ (momentumQuotient p.2)) * S 2 τ (ℓ (momentumQuotient p.1 + momentumQuotient p.2))
      rw [← momentumQuotient_add, hℓ, hℓ, hℓ]
    rw [hcongr, hint, smul_eq_mul, inv_pow (2 * Real.pi), inv_mul_cancel_left₀ hpi]

end Phi44Eps.Proofs
