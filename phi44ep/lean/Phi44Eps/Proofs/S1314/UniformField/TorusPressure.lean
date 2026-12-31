module

public import Phi44Eps.Statements.S1314.UniformField
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.S1314.UniformField.Partition
import Phi44Eps.Proofs.S1314.UniformField.TorusMatrix
import Phi44Eps.Proofs.S5.FreeState.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Tori have the same pressure

Paper `paper/phi44eps.tex`, line 4637: "The interaction between `Q` and its complement sums to `o(|Q|)`, and therefore tori have the same pressure."

On the torus of side `N` let `n = ⌊(N-1)/2⌋`, so that `2n + 1` is `N` or `N - 1`. The matrix `decoupled N n J` has the partition function of the box `[-n,n]³`, times a constant for
every other site. By the first inequality of Griffiths its logarithm is a lower bound for that of the torus; by Jensen's inequality the difference is at most `½ M ∑ |J^N - decoupled|`,
where `M` bounds the second moments on all tori. This sum is `o(N³)`.

* `log_partitionIntegral_decoupled`: the partition function of the decoupled matrix;
* `tendsto_ratio`, `tendsto_defect`: the two limits;
* `torusPressure`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace UniformField

/-- The side of the box in the torus of side `N`. -/
private theorem side_le (N : ℕ+) : 2 * (((N : ℕ) - 1) / 2) + 1 ≤ (N : ℕ) := by
  have := N.pos
  omega

/-- The partition function of the decoupled matrix. -/
private theorem log_partitionIntegral_decoupled (g : ℝ≥0∞) (b h : ℝ) (J : Site → ℝ) : ∃ c : ℝ, ∀ (N n : ℕ) [NeZero N], 0 < g → 2 * n + 1 ≤ N →
    Real.log (partitionIntegral g b (decoupled N n J) fun _ => h) =
      Real.log (partitionIntegral g b (kernelMatrix J (box n)) fun _ => h) + ((N : ℝ) ^ 3 - ((2 * n + 1 : ℕ) : ℝ) ^ 3) * c := by
  classical
  obtain ⟨c, hc⟩ := log_partitionIntegral_isolated g b (J 0) h
  refine ⟨c, fun N n _ hg hn => ?_⟩
  let p : TorusSite N → Prop := fun u => torusRep u ∈ box n
  have h1 := partitionIntegral_split p g b (J := decoupled N n J) (fun u v hu hv => by
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    simp only [p] at hu hv
    simp only [decoupled, hv, huv, huv.symm, and_false, false_and, ite_false, and_self]) fun _ => h
  have s1 : (decoupled N n J).submatrix Subtype.val Subtype.val = (kernelMatrix J (box n)).submatrix (boxEquiv N n hn) (boxEquiv N n hn) := by
    ext u v
    have hu : torusRep u.1 ∈ box n := u.2
    have hv : torusRep v.1 ∈ box n := v.2
    simp only [Matrix.submatrix_apply, decoupled, hu, hv, and_self, ite_true, kernelMatrix, boxEquiv_apply]
  have s2 : (decoupled N n J).submatrix Subtype.val Subtype.val = fun u v : {u // ¬p u} => if u = v then J 0 else 0 := by
    ext u v
    have hu : torusRep u.1 ∉ box n := u.2
    simp only [Matrix.submatrix_apply, decoupled, hu, false_and, ite_false, Subtype.ext_iff]
  have hcard : (Fintype.card {u // ¬p u} : ℝ) = (N : ℝ) ^ 3 - ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by
    have e1 : Fintype.card {u // p u} = (2 * n + 1) ^ 3 := (Fintype.card_subtype p).trans (card_box_torus hn)
    have e2 : Fintype.card (TorusSite N) = N ^ 3 := by simp [ZMod.card]
    rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le p), e1, e2, Nat.cast_pow, Nat.cast_pow]
  have h2 := partitionIntegral_submatrix (boxEquiv N n hn) g b (kernelMatrix J (box n)) fun _ => h
  have hpos1 : 0 < partitionIntegral g b (kernelMatrix J (box n)) fun _ => h := integral_exp_ferroExponent_pos hg b _ _
  have hpos2 : 0 < partitionIntegral g b (fun u v : {u // ¬p u} => if u = v then J 0 else 0) fun _ => h := integral_exp_ferroExponent_pos hg b _ _
  rw [h1, s1, s2, h2, Real.log_mul hpos1.ne' hpos2.ne', hc, hcard]

/-- The box `[-(n-m),n-m]³` contains almost all sites of the torus. -/
private theorem tendsto_ratio (m : ℕ) :
    Tendsto (fun N : ℕ+ => ((2 * (((N : ℕ) - 1) / 2 - m) + 1 : ℕ) : ℝ) ^ 3 / ((N : ℕ) : ℝ) ^ 3) atTop (𝓝 1) := by
  have hN : Tendsto (fun N : ℕ+ => (N : ℕ)) atTop atTop := tendsto_PNat_val_atTop_atTop
  have h1 : Tendsto (fun N : ℕ+ => 1 - ((2 * m + 1 : ℕ) : ℝ) / ((N : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_div_atTop_nhds_zero_nat ((2 * m + 1 : ℕ) : ℝ)).comp hN)
  have h2 : Tendsto (fun N : ℕ+ => ((2 * (((N : ℕ) - 1) / 2 - m) + 1 : ℕ) : ℝ) / ((N : ℕ) : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun N => ?_) fun N => ?_
    · have hpos : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
      have h : (N : ℕ) ≤ (2 * (((N : ℕ) - 1) / 2 - m) + 1) + (2 * m + 1) := by omega
      have h' : ((N : ℕ) : ℝ) ≤ ((2 * (((N : ℕ) - 1) / 2 - m) + 1 : ℕ) : ℝ) + ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast h
      change 1 - _ ≤ _
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos, one_mul]
      exact h'
    · have hpos : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
      have h : 2 * (((N : ℕ) - 1) / 2 - m) + 1 ≤ (N : ℕ) := by
        have := N.pos
        omega
      exact (div_le_one hpos).2 (by exact_mod_cast h)
  simpa only [div_pow, one_pow] using h2.pow 3

/-- The interaction that the decoupled matrix leaves out is `o(N³)`. -/
private theorem tendsto_defect {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) :
    Tendsto (fun N : ℕ+ => (((N : ℕ) : ℝ) ^ 3)⁻¹ * ∑ u, ∑ v, |torusCutInteraction N ε lam R u v -
      decoupled N (((N : ℕ) - 1) / 2) (cutInteraction ε lam R) u v|) atTop (𝓝 0) := by
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  set τ : ℕ → ℝ := fun m => ∑' x, cutInteraction ε lam R x - ∑ x ∈ box m, cutInteraction ε lam R x with hτ
  have hτlim : Tendsto τ atTop (𝓝 0) := by
    simpa [hτ] using (hJ.2.2.hasSum.comp FreeState.tendsto_box).const_sub (∑' x, cutInteraction ε lam R x)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun N => ha.trans_le (by positivity), fun δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := (hτlim.eventually (gt_mem_nhds (half_pos hδ))).exists
  have h1 : Tendsto (fun N : ℕ+ => τ 0 * (1 - ((2 * (((N : ℕ) - 1) / 2 - m) + 1 : ℕ) : ℝ) ^ 3 / ((N : ℕ) : ℝ) ^ 3)) atTop (𝓝 0) := by
    simpa using ((tendsto_ratio m).const_sub 1).const_mul (τ 0)
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hδ)), eventually_ge_atTop (⟨2 * m + 1, by omega⟩ : ℕ+)] with N hN hNm
  have hNm' : 2 * m + 1 ≤ (N : ℕ) := hNm
  have hpos : (0 : ℝ) < ((N : ℕ) : ℝ) ^ 3 := by
    have : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    positivity
  have h2 := mul_le_mul_of_nonneg_left (sum_sub_le hε lam hR (side_le N) (m := m) (by omega)) (inv_pos.2 hpos).le
  refine h2.trans_lt ?_
  calc _ = τ m + τ 0 * (1 - ((2 * (((N : ℕ) - 1) / 2 - m) + 1 : ℕ) : ℝ) ^ 3 / ((N : ℕ) : ℝ) ^ 3) := by
        simp only [hτ]
        field_simp
    _ < δ := by linarith

end UniformField

open UniformField

/-- **Tori have the same pressure** (line 4637). -/
theorem torusPressure : Phi44Eps.TorusPressure.Stmt := by
  intro ε hε0 hε1 g lam hgb R hR h hh
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, hε1⟩
  have hg := hgb.1
  classical
  set l : ℝ := if g = ⊤ then 0 else lam with hl
  set J : Site → ℝ := cutInteraction ε l R with hJdef
  have hJ : IsInteractionKernel J := isInteractionKernel_cutInteraction hε l hR
  -- the pressures as integrals
  have eT (N : ℕ+) : Phi44Eps.torusPressure N ε g lam R h =
      (((N : ℕ) : ℝ) ^ 3)⁻¹ * Real.log (partitionIntegral g (-lam) (torusCutInteraction N ε l R) fun _ => h) := by
    rw [Phi44Eps.torusPressure, log_ferroPartition hg, hl]
  have eB (n : ℕ) : Real.log (partitionIntegral g (-lam) (kernelMatrix J (box n)) fun _ => h) =
      ((2 * n + 1 : ℕ) : ℝ) ^ 3 * boxPressure ε g lam (cutKernelTop ε R) h n := by
    have hK : pressureKernel ε g lam (cutKernelTop ε R) = J := by
      rw [pressureKernel, hJdef, cutInteraction, hl]
    have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by positivity
    rw [boxPressure, hK, log_ferroPartition hg, Pressure.card_box, Nat.cast_pow, mul_inv_cancel_left₀ hpos.ne']
  have hB : Tendsto (boxPressure ε g lam (cutKernelTop ε R) h) atTop (𝓝 (pressure ε g lam (cutKernelTop ε R) h)) :=
    pressureExists ε g lam h _ hε0 hε1 hg (fun ht => neg_pos.1 (hgb.2 ht)) hh (isCutoff_iff.2 ⟨R, hR, rfl⟩)
  -- the second moments on tori
  have hF (N : ℕ+) : IsFerromagnetic (torusCutInteraction N ε l R) := isFerromagnetic_torusCutInteraction hε l hR
  set S := ∑' x, J x with hS
  have hdiag (N : ℕ+) (u : TorusSite N) : |torusCutInteraction N ε l R u u| ≤ |J 0| + |S| := by
    have h1 : J 0 ≤ torusCutInteraction N ε l R u u := by
      simpa [decoupled] using decoupled_le hε l hR (side_le N) u u
    have h2 : torusCutInteraction N ε l R u u ≤ S := by
      rw [hS, hJdef, ← sum_torusCutInteraction hε l hR u, ← add_sum_erase univ _ (mem_univ u)]
      exact le_add_of_nonneg_right (sum_nonneg fun v hv => (hF N).2 u v (ne_of_mem_erase hv).symm)
    exact abs_le.2 ⟨by linarith [neg_abs_le (J 0), abs_nonneg S], by linarith [le_abs_self S, abs_nonneg (J 0)]⟩
  have hrow (N : ℕ+) (u : TorusSite N) : ∑ v, |torusCutInteraction N ε l R u v| ≤ |S| + 2 * (|J 0| + |S|) := by
    have h1 := sum_torusCutInteraction hε l hR u
    rw [← add_sum_erase univ _ (mem_univ u)] at h1 ⊢
    have h2 : ∑ v ∈ univ.erase u, |torusCutInteraction N ε l R u v| = ∑ v ∈ univ.erase u, torusCutInteraction N ε l R u v :=
      sum_congr rfl fun v hv => abs_of_nonneg ((hF N).2 u v (ne_of_mem_erase hv).symm)
    have h3 := hdiag N u
    have h4 := neg_abs_le (torusCutInteraction N ε l R u u)
    have h5 := le_abs_self S
    rw [h2]
    linarith
  obtain ⟨M, hM0, hM⟩ := exists_secondMoment_bound hgb (S := |S| + 2 * (|J 0| + |S|)) (by positivity) hh
  -- the bounds
  obtain ⟨c, hc⟩ := log_partitionIntegral_decoupled g (-lam) h J
  let r : ℕ+ → ℝ := fun N => ((2 * (((N : ℕ) - 1) / 2) + 1 : ℕ) : ℝ) ^ 3 / ((N : ℕ) : ℝ) ^ 3
  let L : ℕ+ → ℝ := fun N => r N * boxPressure ε g lam (cutKernelTop ε R) h (((N : ℕ) - 1) / 2) + (1 - r N) * c
  have hr : Tendsto r atTop (𝓝 1) := tendsto_ratio 0
  have hn : Tendsto (fun N : ℕ+ => ((N : ℕ) - 1) / 2) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (⟨2 * k + 1, by omega⟩ : ℕ+)).mono fun N hN => by
      have h1 : 2 * k + 1 ≤ (N : ℕ) := hN
      change k ≤ ((N : ℕ) - 1) / 2
      omega
  have hL : Tendsto L atTop (𝓝 (pressure ε g lam (cutKernelTop ε R) h)) := by
    simpa using (hr.mul (hB.comp hn)).add ((hr.const_sub 1).mul_const c)
  have hpos (N : ℕ+) : (0 : ℝ) < ((N : ℕ) : ℝ) ^ 3 := by
    have : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    positivity
  have eL (N : ℕ+) : L N = (((N : ℕ) : ℝ) ^ 3)⁻¹ * Real.log (partitionIntegral g (-lam) (decoupled N (((N : ℕ) - 1) / 2) J) fun _ => h) := by
    rw [hc N _ hg (side_le N), eB]
    have := (hpos N).ne'
    simp only [L, r]
    field_simp
  have hU : Tendsto (fun N : ℕ+ => L N + M / 2 * ((((N : ℕ) : ℝ) ^ 3)⁻¹ * ∑ u, ∑ v, |torusCutInteraction N ε l R u v -
      decoupled N (((N : ℕ) - 1) / 2) J u v|)) atTop (𝓝 (pressure ε g lam (cutKernelTop ε R) h)) := by
    simpa using hL.add ((tendsto_defect hε l hR).const_mul (M / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun N => ?_) fun N => ?_
  · change L N ≤ Phi44Eps.torusPressure N ε g lam R h
    rw [eL, eT]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (integral_exp_ferroExponent_pos hg _ _ _) ?_) (inv_pos.2 (hpos N)).le
    exact partitionIntegral_mono hg _ (isFerromagnetic_decoupled hε l hR) (fun _ => hh) (decoupled_le hε l hR (side_le N))
  · change Phi44Eps.torusPressure N ε g lam R h ≤ L N + _
    rw [eL, eT, mul_left_comm (M / 2), ← mul_add]
    refine mul_le_mul_of_nonneg_left (log_partitionIntegral_le hg _ _ _ _ fun x => ?_) (inv_pos.2 (hpos N)).le
    exact hM _ _ _ (hF N).1 (hrow N) (fun _ => (abs_of_nonneg hh).le) x

end Phi44Eps.Proofs
