module

public import SigmaModel.Statements.Spin.Action
public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# SpinActionKernelSpec

The finite kinetic term has zero mass and an exponentially small discarded tail
(l.spin.action, L3259 and L3267).
-/

public section

namespace SigmaModel

private theorem mem_action_sites {σ : ℝ} {z : Lattice} :
    z ∈ spinActionSites σ ↔ euclNorm z ≤ σ ^ 5 := by
  simp only [spinActionSites, Finset.mem_filter, spinWindow, Fintype.mem_piFinset, Finset.mem_Icc,
    Pi.zero_apply, zero_sub, zero_add]
  refine ⟨And.right, fun hz => ⟨fun j => ?_, hz⟩⟩
  have hj := (ObsTorus.coord_abs_le z j).trans (hz.trans (Nat.le_ceil (σ ^ 5)))
  exact_mod_cast abs_le.mp hj

private theorem action_kernel_sum (σ : ℝ) (κ : Lattice → ℝ) :
    HasSum (spinActionKernel σ κ) 0 := by
  classical
  let S := spinActionSites σ
  have hz : (0 : Lattice) ∈ insert 0 S := Finset.mem_insert_self _ _
  have hs : ∀ z ∉ insert 0 S, spinActionKernel σ κ z = 0 := by
    intro z h
    have hz' : z ≠ 0 := fun he => h (he ▸ hz)
    have hzS : z ∉ S := fun hm => h (Finset.mem_insert_of_mem hm)
    simp [spinActionKernel, hz', hzS, S]
  have ht : HasSum (spinActionKernel σ κ) (∑ z ∈ insert 0 S, spinActionKernel σ κ z) :=
    hasSum_sum_of_ne_finset_zero hs
  rw [← Finset.sum_erase_add _ _ hz, Finset.erase_insert_eq_erase] at ht
  have he : ∑ z ∈ S.erase 0, spinActionKernel σ κ z = ∑ z ∈ S.erase 0, κ z := by
    apply Finset.sum_congr rfl
    intro z hz'
    have hm := Finset.mem_erase.mp hz'
    have hm' : z ∈ spinActionSites σ := hm.2
    simp [spinActionKernel, hm.1, hm']
  rw [he, spinActionKernel, ite_eq_left rfl, add_neg_cancel] at ht
  exact ht

private theorem action_kernel_even {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (σ : ℝ) (z : Lattice) : spinActionKernel σ κ (-z) = spinActionKernel σ κ z := by
  have hturn : quarterTurn (quarterTurn z) = -z := by
    funext j
    fin_cases j <;> simp [quarterTurn]
  have hsymm : κ (-z) = κ z := by rw [← hturn, hκ.turn, hκ.turn]
  simp only [spinActionKernel, neg_eq_zero, mem_action_sites, ObsTorus.euclNorm_neg, hsymm]

private theorem form_hasSum_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    HasSum κ 0 := by
  have hs : Summable (fun z => |κ z|) := by
    apply summable_of_sum_le (fun z => abs_nonneg (κ z))
    intro S
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay S)
    have he : 1 ≤ Real.exp (F.rate * euclNorm z) :=
      Real.one_le_exp (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (abs_nonneg (κ z))
  have h := hκ.elliptic (fun _ => 0) (fun _ => by simp [Real.pi_nonneg])
  simp only [latticeSymbol, formSymbol, zero_mul, Finset.sum_const_zero, Real.cos_zero, mul_one,
    sub_self, mul_zero] at h
  rw [← le_antisymm h.2 h.1]
  exact (Summable.of_norm (by simpa only [Real.norm_eq_abs] using hs)).hasSum

private theorem action_tail_bound {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (σ : ℝ) :
    let tail := fun z => if z ∈ spinActionSites σ then 0 else κ z
    Summable (fun z => |tail z|) ∧
      (∑' z, |tail z|) ≤ F.upper * Real.exp (-F.rate * σ ^ 5) := by
  intro tail
  have hp (z : Lattice) :
      |tail z| ≤ Real.exp (-F.rate * σ ^ 5) * (Real.exp (F.rate * euclNorm z) * |κ z|) := by
    by_cases hz : z ∈ spinActionSites σ
    · simp only [tail, ite_eq_left hz, abs_zero]
      positivity
    · simp only [tail, ite_eq_right hz, ← mul_assoc, ← Real.exp_add]
      have he : 0 ≤ -F.rate * σ ^ 5 + F.rate * euclNorm z := by
        have hz' : σ ^ 5 < euclNorm z := lt_of_not_ge (fun h => hz (mem_action_sites.mpr h))
        nlinarith [mul_nonneg F.rate_pos.le (sub_nonneg.mpr hz'.le)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp he) (abs_nonneg _)
  have hb (S : Finset Lattice) :
      (∑ z ∈ S, |tail z|) ≤ F.upper * Real.exp (-F.rate * σ ^ 5) := by
    calc
      _ ≤ ∑ z ∈ S, Real.exp (-F.rate * σ ^ 5) * (Real.exp (F.rate * euclNorm z) * |κ z|) :=
        Finset.sum_le_sum fun z _ => hp z
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm F.upper]
        exact mul_le_mul_of_nonneg_left (hκ.decay S) (Real.exp_pos _).le
  exact ⟨summable_of_sum_le (fun z => abs_nonneg (tail z)) hb,
    Real.tsum_le_of_sum_le (fun z => abs_nonneg (tail z)) hb⟩

private theorem action_kernel_error {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun z => |spinActionKernel σ κ z - κ z|) ∧
      (∑' z, |spinActionKernel σ κ z - κ z|) ≤ 2 * F.upper * Real.exp (-F.rate * σ ^ 5) := by
  classical
  let S := spinActionSites σ
  let tail (z : Lattice) := if z ∈ S then 0 else κ z
  let kept (z : Lattice) := if z ∈ S then κ z else 0
  have hzero : (0 : Lattice) ∈ S := mem_action_sites.mpr (by
    simpa [euclNorm] using (pow_nonneg (zero_le_one.trans hσ) 5))
  obtain ⟨htail, hbound⟩ := action_tail_bound hκ σ
  change Summable (fun z => |tail z|) at htail
  change (∑' z, |tail z|) ≤ _ at hbound
  have ht : Summable tail := Summable.of_norm (by simpa only [Real.norm_eq_abs] using htail)
  have hk : HasSum kept (∑ z ∈ S, κ z) := by
    have hs : HasSum kept (∑ z ∈ S, kept z) :=
      hasSum_sum_of_ne_finset_zero (fun z hz => ite_eq_right hz)
    have he : (∑ z ∈ S, kept z) = ∑ z ∈ S, κ z :=
      Finset.sum_congr rfl (fun z hz => ite_eq_left hz)
    rwa [he] at hs
  have hkt : (fun z => kept z + tail z) = κ := by
    funext z
    by_cases hz : z ∈ S <;> simp [kept, tail, hz]
  have htotal : (∑ z ∈ S, κ z) + ∑' z, tail z = 0 :=
    (hkt ▸ hk.add ht.hasSum).unique (form_hasSum_zero hκ)
  have hdiag : spinActionKernel σ κ 0 - κ 0 = ∑' z, tail z := by
    have hsplit := Finset.sum_erase_add S κ hzero
    simp only [spinActionKernel, ite_true]
    linarith only [hsplit, htotal]
  have hnorm : |∑' z, tail z| ≤ ∑' z, |tail z| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := tail) (by simpa only [Real.norm_eq_abs] using htail))
  let majorant (z : Lattice) := (if z = 0 then ∑' y, |tail y| else 0) + |tail z|
  have hmajorant : HasSum majorant ((∑' z, |tail z|) + (∑' z, |tail z|)) :=
    (hasSum_ite_eq 0 (∑' z, |tail z|)).add htail.hasSum
  have hle (z : Lattice) : |spinActionKernel σ κ z - κ z| ≤ majorant z := by
    by_cases hz : z = 0
    · subst z
      simpa only [majorant, ite_true, tail, ite_eq_left hzero, abs_zero, add_zero, hdiag]
        using hnorm
    · by_cases hS : z ∈ S
      · simp [spinActionKernel, majorant, tail, hz, show z ∈ spinActionSites σ from hS]
      · have hS' : z ∉ spinActionSites σ := hS
        simp [spinActionKernel, majorant, tail, hz, hS', S]
  have hs := hmajorant.summable.of_nonneg_of_le (fun z => abs_nonneg _) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hmajorant.summable).trans ?_⟩
  rw [hmajorant.tsum_eq, mul_assoc, two_mul]
  exact add_le_add hbound hbound

theorem SpinActionKernelSpec.proof : SpinActionKernelSpec.Stmt := by
  intro F
  refine ⟨F.rate, 2 * max 1 F.upper, F.rate_pos, by positivity, ?_⟩
  intro κ hκ σ hσ
  obtain ⟨hs, hb⟩ := action_kernel_error hκ hσ
  refine ⟨action_kernel_even hκ σ, action_kernel_sum σ κ, hs, hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    (Real.exp_pos _).le

end SigmaModel
