module

public import YMFlow.M456.Statements.Local
public import YMFlow.M456.Proofs.LinearSolution.Four
public import YMFlow.M456.Proofs.LinearSolution.Lie
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.PF1

/-!
# The part of the filtered field outside `Y_r` (x.linearsolution, step 7 of the notes)

* a link which is not internal to `Y_r = [-r,r]⁴` has distance `≥ r/2` from a point of `Y_{⌊r/2⌋}`
  (`half_le_pdist`);
* the test field `f_{p,ξ}`, `|ξ| ≤ 1`, is local with the bound `4` around the base point of `p`
  (`isLocalField_testField`);
* the tail bound of x.filters gives `Σ_{e ∉ Y_r} |G_e| ≤ C e^{-cr}` (`tail_L1`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.LinearSolution

open M456

variable {N : ℕ}

private theorem exists_big {r : ℕ} {e : Link ℤ} (he : ¬InBox r e) : ∃ α, (r : ℤ) ≤ |e.1 α| := by
  unfold InBox InCube at he
  simp only [Pi.zero_apply, sub_zero, not_and_or, not_forall, not_le] at he
  rcases he with ⟨α, hα⟩ | ⟨α, hα⟩
  · exact ⟨α, hα.le⟩
  · refine ⟨α, ?_⟩
    have hu : |(unit e.2 : Pt ℤ) α| ≤ 1 := by
      rw [YMFlow.Lib.Misc.unit_apply]; split_ifs <;> simp
    have h1 : |e.tgt α| ≤ |e.1 α| + |(unit e.2 : Pt ℤ) α| := by
      unfold Link.tgt; rw [Pi.add_apply]; exact abs_add_le _ _
    omega

/-- A link not internal to `Y_r` has distance `≥ r/2` from a point of `Y_{⌊r/2⌋}`. -/
theorem half_le_pdist {r : ℕ} {z : Pt ℤ} (hz : InCube 0 (r / 2) z) {e : Link ℤ} (he : ¬InBox r e) :
    (r : ℝ) / 2 ≤ pdist e.1 z := by
  obtain ⟨α, hα⟩ := exists_big he
  have hzα : |z α| ≤ ((r / 2 : ℕ) : ℤ) := by simpa using hz α
  have h1 : (e.1 α - z α).natAbs ≤ pdist e.1 z :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - z i)) (Finset.mem_univ α)
  have h2 : (r : ℤ) ≤ 2 * ((e.1 α - z α).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    have h3 : |e.1 α| - |z α| ≤ |e.1 α - z α| := abs_sub_abs_le_abs_sub _ _
    have h4 : (r : ℤ) ≤ 2 * (((r - r / 2 : ℕ)) : ℤ) := by omega
    have h5 : ((r - r / 2 : ℕ) : ℤ) = (r : ℤ) - ((r / 2 : ℕ) : ℤ) := by omega
    linarith
  have h6 : (r : ℝ) ≤ 2 * (pdist e.1 z : ℝ) := by
    have : (r : ℤ) ≤ 2 * (pdist e.1 z : ℤ) := h2.trans (by exact_mod_cast Nat.mul_le_mul_left 2 h1)
    exact_mod_cast this
  linarith

theorem pdist_link_le (q : Plaq ℤ) (s : Fin 4) : pdist (q.links s).1 q.1 ≤ 1 := by
  have hu : ∀ i : Dir, pdist (q.1 + unit i) q.1 ≤ 1 := fun i => by
    unfold pdist
    refine Finset.sup_le fun α _ => ?_
    show (((q.1 + unit i : Pt ℤ)) α - q.1 α).natAbs ≤ 1
    rw [Pi.add_apply, add_sub_cancel_left, YMFlow.Lib.Misc.unit_apply]
    split_ifs <;> simp
  have h0 : pdist q.1 q.1 = 0 := by
    unfold pdist; simp [CoordAbs.cabs]
  fin_cases s <;> simp [Plaq.links, h0, hu]

/-- The test field is local with the bound `4` around the base point of the plaquette. -/
theorem isLocalField_testField (q : Plaq ℤ) {ξ : Lie N} (hξ : ‖ξ‖ ≤ 1) :
    Filters.IsLocalField 4 q.1 (testField q ξ) := by
  intro e
  have hF : |curlTest q e| ≤ 4 := by
    rw [YMFlow.Lib.Torus.curlTest_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ s : Fin 4, |(if q.links s = e then plaqSign s else 0)| ≤ 1 := fun s => by
      split_ifs
      · fin_cases s <;> simp [plaqSign]
      · simp
    calc ∑ s : Fin 4, |(if q.links s = e then plaqSign s else 0)| ≤ ∑ _s : Fin 4, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ => this s
      _ = 4 := by simp
  refine ⟨?_, fun hne => ?_⟩
  · show ‖curlTest q e • ξ‖ ≤ 4
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg ξ, abs_nonneg (curlTest q e)]
  · have hc : curlTest q e ≠ 0 := fun h => hne (by show curlTest q e • ξ = 0; rw [h, zero_smul])
    rw [YMFlow.Lib.Torus.curlTest_apply] at hc
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hs' : q.links s = e := by by_contra h; exact hs (if_neg h)
    rw [← hs']
    exact (by exact_mod_cast pdist_link_le q s : ((pdist (q.links s).1 q.1 : ℕ) : ℝ) ≤ 1).trans (by norm_num)

/-- The tail bound of x.filters controls `Σ_{e ∉ Y_r} |G_e|`. -/
theorem tail_L1 {G : Field ℤ ℝ} {ξ : Lie N} (hξ : ‖ξ‖ = 1) {r : ℕ} {z : Pt ℤ} (hz : InCube 0 (r / 2) z)
    {C c : ℝ} (hC : 0 ≤ C * Real.exp (-(c * r)))
    (h : ∑' e, (if (r : ℝ) / 2 ≤ pdist e.1 z then ENNReal.ofReal ((1 + (pdist e.1 z : ℝ)) ^ 12 *
      ‖sF G ξ e‖) else 0) ≤ ENNReal.ofReal (C * Real.exp (-(c * r)))) :
    Lib.Torus.L1 (G - restrictBox r G) ∧ ∑' e, |(G - restrictBox r G) e| ≤ C * Real.exp (-(c * r)) := by
  refine YMFlow.Lib.Series.real_of_ennreal_tsum (fun _ => abs_nonneg _) hC
    (le_trans (ENNReal.tsum_le_tsum fun e => ?_) h)
  by_cases he : InBox r e
  · simp [restrictBox, he]
  · have hd := half_le_pdist hz he
    rw [if_pos hd]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ (1 + (pdist e.1 z : ℝ)) ^ 12 := one_le_pow₀ (by linarith [(pdist e.1 z).cast_nonneg (α := ℝ)])
    simp only [Pi.sub_apply, restrictBox, he, if_false, sub_zero, sF, norm_smul, hξ, mul_one,
      Real.norm_eq_abs]
    nlinarith [abs_nonneg (G e)]

end YMFlow.M456.Proofs.LinearSolution
