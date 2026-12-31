module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Phi44.Proofs.Foundations.GPPS.Lifts.Normalize
import Phi44.Proofs.Foundations.GPPS.Lifts.Parity
import Phi44.Proofs.Foundations.GPPS.Lifts.MassSum

/-! # GPPS Proposition 3.28

The labeled exterior lift sum factors over the sites. The mass of all lifts
and the mass of good lifts have the same finite limit. At one block, the
endpoint recurrence toggles the first assignment against the current mark
set. Hitting a marked site cancels its two occurrences and carries the
factor N c_N². This gives the vanishing complement in (3.5), also for
bonds to the common ghost.
-/

open Filter Phi44.GPPS Phi44.Proofs.GPPS.Lifts
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

variable {V : Type} {N : ℕ} {U : Finset V} {ghost : Bool} {n : Current (Option V)}

private noncomputable def totalLift (g lam : ℝ) (N : ℕ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) (n : Current (Option V)) : ℝ≥0∞ :=
  normFactor g lam N U A * rawMass g lam N U ghost K A n (fun P => false = true → P)

private theorem goodLift_eq (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V) :
    liftMass g lam U ghost K A n true N =
      normFactor g lam N U A * rawMass g lam N U ghost K A n (fun P => true = true → P) := by
  classical
  unfold liftMass normFactor radius rawMass
  congr 1
  apply tsum_congr
  intro m
  simp

private theorem lift_sum (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V) :
    liftMass g lam U ghost K A n true N + liftMass g lam U ghost K A n false N =
      totalLift g lam N U ghost K A n := by
  classical
  unfold liftMass totalLift normFactor radius rawMass
  rw [← mul_add, ← ENNReal.tsum_add]
  congr 1
  apply tsum_congr
  intro m
  by_cases hs : IsLiftSource U A m <;> by_cases hp : ProjectsTo m n <;>
    by_cases hg : IsGoodLift m <;> simp [hs, hp, hg]

private theorem local_finite (g lam : ℝ) (N a d : ℕ) (ok : (Fin d → Fin N) → Prop)
    (hz : 0 < blockMass g lam N ∅) : localMass g lam N a d ok < ⊤ := by
  classical
  unfold localMass radius
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) ?_
  apply ENNReal.sum_lt_top.mpr
  intro f _
  split_ifs
  · exact ENNReal.div_lt_top (blockMass_finite g lam N _).ne hz.ne'
  · simp

private theorem finite_bondWeight (K : Edge (Option V) → ℝ≥0) (n : Current (Option V)) :
    bondWeight K n < ⊤ := by
  classical
  unfold bondWeight Finsupp.prod
  apply ENNReal.prod_lt_top
  intro e _
  dsimp only
  split_ifs
  · simp
  · exact ENNReal.div_lt_top (by simp) (by exact_mod_cast Nat.factorial_ne_zero _)

private theorem total_finite (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V)
    (hz : 0 < blockMass g lam N ∅) : totalLift g lam N U ghost K A n < ⊤ := by
  classical
  by_cases hn : Supported U ghost n
  · unfold totalLift
    rw [normalized_labeled hn]
    exact ENNReal.mul_lt_top (finite_bondWeight _ _)
      (ENNReal.prod_lt_top fun x _ => local_finite g lam N _ _ _ hz)
  · unfold totalLift
    rw [raw_unsupported g lam K A _ hn, mul_zero]
    simp

private theorem badLift_sub (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V)
    (hz : 0 < blockMass g lam N ∅) :
    liftMass g lam U ghost K A n false N =
      totalLift g lam N U ghost K A n - liftMass g lam U ghost K A n true N := by
  rw [← lift_sum]
  have hgood : liftMass g lam U ghost K A n true N < ⊤ := by
    apply lt_of_le_of_lt (self_le_add_right _ _)
    rw [lift_sum]
    exact total_finite g lam K A hz
  exact (ENNReal.add_sub_cancel_left hgood.ne).symm

private theorem wrong_parity_witness (A : Moment V) (hs : ¬ HasSources U A n) :
    ∃ x ∈ U, Odd (A x + degree n (some x)) := by
  unfold HasSources at hs
  push Not at hs
  obtain ⟨x, hx, hp⟩ := hs
  refine ⟨x, hx, ?_⟩
  rw [Nat.odd_iff]
  omega

private theorem weight_eq_product (h : Phi44.GPPSBlockMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V) :
    currentWeight g lam U ghost K A n = bondWeight (cutCoupling K U ghost) n *
      ∏ x : U, ENNReal.ofReal (singleMoment g lam (A x.val + degree n (some x.val))) := by
  classical
  unfold currentWeight
  by_cases hs : HasSources U A n
  · rw [ite_eq_left hs, ← Finset.prod_attach U]
    simp_rw [Nat.add_comm (degree n (some _))]
    rfl
  · rw [ite_eq_right hs]
    obtain ⟨x, hx, hodd⟩ := wrong_parity_witness A hs
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : U))
      (show ENNReal.ofReal (singleMoment g lam (A x + degree n (some x))) = 0 by
        rw [singleMoment_odd_zero h g lam hg hodd, ENNReal.ofReal_zero]), mul_zero]

private theorem mass_limit (h : Phi44.GPPSBlockMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V)
    (onlyGood : Bool) :
    Tendsto (fun N => normFactor g lam N U A *
      rawMass g lam N U ghost K A n (fun P => onlyGood = true → P)) atTop
      (𝓝 (currentWeight g lam U ghost K A n)) := by
  classical
  by_cases hn : Supported U ghost n
  · by_cases hs : HasSources U A n
    · rw [weight_eq_product h hg]
      have hlocal (x : U) : Tendsto
          (fun N => localMass g lam N (A x.val) (degree n (some x.val))
            (EndpointTest (a := A x.val) onlyGood)) atTop
          (𝓝 (ENNReal.ofReal (singleMoment g lam (A x.val + degree n (some x.val))))) := by
        cases onlyGood
        · apply (local_all_limit h g lam hg (A x.val) (degree n (some x.val))).congr
          intro N
          congr 1
          funext f
          simp [EndpointTest]
        · apply (local_good_limit h g lam hg (A x.val) (degree n (some x.val))).congr
          intro N
          congr 1
          funext f
          simp [EndpointTest]
      have hprod := ENNReal.tendsto_finsetProd_of_ne_top
        (Finset.univ : Finset U) (fun x _ => hlocal x) (fun _ _ => ENNReal.ofReal_ne_top)
      exact (ENNReal.Tendsto.const_mul hprod
        (Or.inr (finite_bondWeight (cutCoupling K U ghost) n).ne)).congr
          (fun N => (normalized_labeled hn onlyGood g lam K A).symm)
    · have hzero : currentWeight g lam U ghost K A n = 0 := by
        unfold currentWeight
        exact ite_eq_right hs
      rw [hzero]
      obtain ⟨x, hx, hodd⟩ := wrong_parity_witness A hs
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (A x)] with N hN
      rw [normalized_labeled hn]
      have hloc : localMass g lam N (A x) (degree n (some x))
          (EndpointTest (a := A x) onlyGood) = 0 :=
        localMass_odd_zero g lam hN hodd _
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : U)) hloc, mul_zero]
  · rw [weight_eq_product h hg, bondWeight_zero_of_unsupported U ghost K n hn, zero_mul]
    exact tendsto_const_nhds.congr fun N => by
      rw [raw_unsupported g lam K A _ hn, mul_zero]

/-- GPPS Proposition 3.28, including ghost edges as in Remark 3.46. -/
public theorem gppsLiftWeights_of (h : Phi44.GPPSBlockMoments.Stmt) : Phi44.GPPSLiftWeights.Stmt := by
  intro g hg lam V U ghost K A n
  refine ⟨(h g hg lam 0).1, fun p => (h g hg lam p).2.1, ?_, ?_, ?_⟩
  · filter_upwards [(h g hg lam 0).2.2.1] with N hN
    obtain ⟨_, hx, hz, hzfin, _⟩ := hN
    have hf := total_finite (n := n) (U := U) (ghost := ghost) g lam K A hz
    rw [← lift_sum] at hf
    let a := liftMass g lam U ghost K A n true N
    let b := liftMass g lam U ghost K A n false N
    have ht : a + b < ⊤ := hf
    exact ⟨hx, hz, hzfin, (self_le_add_right a b).trans_lt ht,
      (self_le_add_left b a).trans_lt ht⟩
  · exact (mass_limit h hg lam K A true).congr fun N => (goodLift_eq g lam K A).symm
  · have htot : Tendsto (fun N => totalLift g lam N U ghost K A n) atTop
          (𝓝 (currentWeight g lam U ghost K A n)) := mass_limit h hg lam K A false
    have hgood : Tendsto (liftMass g lam U ghost K A n true) atTop
          (𝓝 (currentWeight g lam U ghost K A n)) :=
      (mass_limit h hg lam K A true).congr fun _ => (goodLift_eq g lam K A).symm
    have hf : currentWeight g lam U ghost K A n < ⊤ := by
      rw [weight_eq_product h hg]
      exact ENNReal.mul_lt_top (finite_bondWeight _ _) (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
    have hsub := ENNReal.Tendsto.sub htot hgood (Or.inl hf.ne)
    rw [tsub_self] at hsub
    apply hsub.congr'
    exact (h g hg lam 0).2.2.1.mono fun N hN => (badLift_sub g lam K A hN.2.2.1).symm

end Phi44.Proofs
