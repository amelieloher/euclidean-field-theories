module

public import Phi44.Statements.S1314.Kernel
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lattice walk series

The recursion for nearest-neighbour walks counts eight choices per jump.
The exponential series then gives convergence and total mass for the walk
in (e.walkbound), and convergence of the tail in (e.compare)
(`paper/phi44.tex`, lines 4474–4482).
-/

namespace Phi44.Proofs

open scoped BigOperators Topology

private theorem walkCount_hasSum_real (k : ℕ) :
    HasSum (fun z : Site => (walkCount k z : ℝ)) ((8 : ℝ) ^ k) := by
  classical
  induction k with
  | zero =>
      simpa only [walkCount, ite_true, Nat.cast_one, pow_zero] using
        (hasSum_single (f := fun z : Site => (walkCount 0 z : ℝ)) 0
          (fun z hz => by simp [walkCount, hz]))
  | succ k ih =>
      have shifted (a : Site) :
          HasSum (fun z : Site => (walkCount k (z + a) : ℝ)) ((8 : ℝ) ^ k) :=
        ((Equiv.addRight a).hasSum_iff (f := fun z : Site => (walkCount k z : ℝ))).mpr ih
      have step (i : Fin 4) :
          HasSum (fun z : Site =>
            (walkCount k (z - unitVec i) : ℝ) + (walkCount k (z + unitVec i) : ℝ))
            ((8 : ℝ) ^ k + 8 ^ k) := by
        simpa only [sub_eq_add_neg] using (shifted (-unitVec i)).add (shifted (unitVec i))
      convert hasSum_sum (s := Finset.univ) (fun i _ => step i) using 1
      · funext z
        simp only [walkCount, Nat.cast_sum, Nat.cast_add]
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_succ]
        ring

private noncomputable def walkSeriesTerm (t : ℝ) (k : ℕ) (z : Site) : ℝ :=
  Real.exp (-(8 * t)) * (8 * t) ^ k / (k.factorial : ℝ) * ((walkCount k z : ℝ) / 8 ^ k)

private theorem walkSeriesTerm_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (z : Site) :
    0 ≤ walkSeriesTerm t k z := by
  unfold walkSeriesTerm
  positivity

private theorem walkSeriesTerm_le {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (k : ℕ) (z : Site) :
    walkSeriesTerm t k z ≤ (8 * T) ^ k / (k.factorial : ℝ) := by
  have hc : (walkCount k z : ℝ) ≤ 8 ^ k := by
    rw [← (walkCount_hasSum_real k).tsum_eq]
    exact (walkCount_hasSum_real k).summable.le_tsum z (fun _ _ => Nat.cast_nonneg _)
  have hratio : (walkCount k z : ℝ) / 8 ^ k ≤ 1 :=
    (div_le_one (by positivity)).2 hc
  have hexp : Real.exp (-(8 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hp : (8 * t) ^ k ≤ (8 * T) ^ k :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htT (by norm_num)) _
  calc
    walkSeriesTerm t k z ≤ Real.exp (-(8 * t)) * (8 * t) ^ k / (k.factorial : ℝ) :=
      mul_le_of_le_one_right (by positivity) hratio
    _ ≤ (8 * t) ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hexp) (by positivity)
    _ ≤ (8 * T) ^ k / (k.factorial : ℝ) := div_le_div_of_nonneg_right hp (by positivity)

private theorem walkKernel_continuousOn (z : Site) :
    ContinuousOn (fun t => walkKernel t z) (Set.Ici 0) := by
  intro t ht
  have hlt : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have hcont : ContinuousOn (fun s => walkKernel s z) (Set.Icc 0 (t + 1)) := by
    unfold walkKernel
    change ContinuousOn (fun s => ∑' k, walkSeriesTerm s k z) _
    refine continuousOn_tsum (fun k => ?_) (Real.summable_pow_div_factorial (8 * (t + 1))) ?_
    · unfold walkSeriesTerm
      fun_prop
    · intro k s hs
      rw [Real.norm_of_nonneg (walkSeriesTerm_nonneg hs.1 k z)]
      exact walkSeriesTerm_le hs.1 hs.2 k z
  refine (hcont t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin ?_
  rw [← Set.Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds hlt)

private theorem walkSeries_hasSum (t : ℝ) (ht : 0 ≤ t) (z : Site) :
    HasSum (fun k => walkSeriesTerm t k z) (walkKernel t z) := by
  exact (Summable.of_nonneg_of_le (fun k => walkSeriesTerm_nonneg ht k z)
    (fun k => walkSeriesTerm_le ht le_rfl k z) (Real.summable_pow_div_factorial (8 * t))).hasSum

private theorem walkSeriesTerm_site_hasSum (t : ℝ) (k : ℕ) :
    HasSum (walkSeriesTerm t k)
      (Real.exp (-(8 * t)) * ((8 * t) ^ k / (k.factorial : ℝ))) := by
  have hpow : (8 : ℝ) ^ k ≠ 0 := by positivity
  unfold walkSeriesTerm
  simpa only [div_self hpow, mul_one, mul_div_assoc] using
    (((walkCount_hasSum_real k).div_const ((8 : ℝ) ^ k)).mul_left
      (Real.exp (-(8 * t)) * (8 * t) ^ k / (k.factorial : ℝ)))

private theorem walkKernel_hasSum (t : ℝ) (ht : 0 ≤ t) : HasSum (walkKernel t) 1 := by
  have jumpMass : HasSum
      (fun k : ℕ => Real.exp (-(8 * t)) * ((8 * t) ^ k / (k.factorial : ℝ))) 1 := by
    have hexp : HasSum (fun k : ℕ => (8 * t) ^ k / (k.factorial : ℝ)) (Real.exp (8 * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (8 * t)
    simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using
      hexp.mul_left (Real.exp (-(8 * t)))
  have hjoint : Summable (fun p : ℕ × Site => walkSeriesTerm t p.1 p.2) := by
    refine (summable_prod_of_nonneg (fun p => walkSeriesTerm_nonneg ht p.1 p.2)).2
      ⟨fun k => (walkSeriesTerm_site_hasSum t k).summable, ?_⟩
    simpa only [(walkSeriesTerm_site_hasSum t _).tsum_eq] using jumpMass.summable
  have htotal : HasSum (fun p : ℕ × Site => walkSeriesTerm t p.1 p.2) 1 :=
    hjoint.hasSum_iff.mpr
      ((hjoint.hasSum.prod_fiberwise (walkSeriesTerm_site_hasSum t)).unique jumpMass)
  exact ((Equiv.prodComm Site ℕ).hasSum_iff.mpr htotal).prod_fiberwise (walkSeries_hasSum t ht)

public theorem latticeWalkSeriesDomain : LatticeWalkSeriesDomain.Stmt := by
  refine ⟨walkKernel_continuousOn, fun t ht => ⟨fun z => ?_, walkKernel_hasSum t ht, fun ρ => ?_⟩⟩
  · exact ⟨tsum_nonneg (fun k => walkSeriesTerm_nonneg ht k z), walkSeries_hasSum t ht z⟩
  · unfold expTail
    refine (Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (Real.summable_pow_div_factorial (8 * t))).hasSum
    · split <;> positivity
    · split
      · exact le_rfl
      · positivity

end Phi44.Proofs
