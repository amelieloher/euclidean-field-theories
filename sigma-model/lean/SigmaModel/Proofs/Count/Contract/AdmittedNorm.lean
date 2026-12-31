module

public import SigmaModel.Statements.Count.Rule

/-! # CountAdmittedNorm (L6953–L6957)
Finite-sum majorants control each of the six lists at lower order and exponent. -/

public section

open scoped ENNReal

namespace SigmaModel
namespace CountContractReadout

private theorem jet_zero_of_no_tests {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (r : ℕ) (u : ℝ) (o : G) (E : Finset (EdgeOf G))
    (f : Config G n → ℂ)
    (h : ¬ ∃ q : Config G n, ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) :
    CountRemainder.jet T r u o E f = 0 := by
  apply le_antisymm _ bot_le
  exact (iInf_le _ ⟨0, fun _ => 0, by simp, fun m hm q hq => (h ⟨q, hq⟩).elim⟩).trans
    (by simp)

private theorem jet_zero {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (r : ℕ) (u : ℝ) (o : G) (E : Finset (EdgeOf G)) :
    CountRemainder.jet T r u o E (0 : Config G n → ℂ) = 0 := by
  apply le_antisymm _ bot_le
  refine (iInf_le _ ⟨0, fun _ => 0, by simp, fun m hm q hq A hA => ?_⟩).trans (by simp)
  change ‖iteratedFDeriv ℝ m (0 : (Fin m → ℝ) → ℂ) 0 _‖ ≤ 0
  simp [iteratedFDeriv_zero]

private theorem regular_jet_le {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r r' M : ℕ} {u p δ : ℝ} {F : TermFamily ℂ n G}
    (h : F.IsRegular T r M u p δ) (hr : r' ≤ r) (o : G) (P : Finset G)
    (E : Finset (EdgeOf G)) {N : ℝ} (hN : T.JetLe r u o E (F o P E) N) :
    CountRemainder.jet T r' u o E (F o P E) ≤ ENNReal.ofReal N := by
  by_cases hz : F o P E = 0
  · rw [hz, jet_zero]
    exact bot_le
  by_cases ht : ∃ q : Config G n, ∀ e ∈ E, ‖T.diff q e‖ < 4 * u
  · obtain ⟨q, hq⟩ := ht
    have he : E.Nonempty := by
      by_contra hn
      have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have ho := (h.supp o P E hz).1
      simp [Periods.sites, he] at ho
    obtain ⟨e, he⟩ := he
    have hu : 0 < u := by linarith [hq e he, norm_nonneg (T.diff q e)]
    obtain ⟨a, ha, hb⟩ := hN
    have hpos : ∀ m ≤ r, 0 ≤ a m := by
      intro m hm
      refine (norm_nonneg _).trans (hb m hm q hq (fun _ _ => 0) ?_)
      intro j x v
      simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
      positivity
    have hsmall : T.JetLe r' u o E (F o P E) N := by
      refine ⟨a, ?_, fun m hm => hb m (hm.trans hr)⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans ha
      · exact Finset.range_mono (Nat.succ_le_succ hr)
      · intro m hm _
        exact hpos m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    exact iInf_le _ (⟨N, hsmall⟩ : {N : ℝ // T.JetLe r' u o E (F o P E) N})
  · rw [jet_zero_of_no_tests T r' u o E _ ht]
    exact bot_le

private theorem weighted_majorant {ι : Type} (w : ι → ℝ) (N : ι → ℝ)
    (g : ι → ℝ≥0∞) (D : ℝ)
    (hg : ∀ k, g k ≤ ENNReal.ofReal (w k * N k))
    (hN : ∀ S : Finset ι, ∑ k ∈ S, w k * N k ≤ D) :
    ∑' k, g k ≤ ENNReal.ofReal D := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let S' := S.filter (fun k => 0 ≤ w k * N k)
  have hsum : ∑ k ∈ S, ENNReal.ofReal (w k * N k) =
      ∑ k ∈ S', ENNReal.ofReal (w k * N k) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hk
    · rfl
    · exact ENNReal.ofReal_eq_zero.mpr (le_of_lt (lt_of_not_ge hk))
  calc
    ∑ k ∈ S, g k ≤ ∑ k ∈ S, ENNReal.ofReal (w k * N k) :=
      Finset.sum_le_sum fun k _ => hg k
    _ = ∑ k ∈ S', ENNReal.ofReal (w k * N k) := hsum
    _ = ENNReal.ofReal (∑ k ∈ S', w k * N k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k hk => (Finset.mem_filter.mp hk).2]
    _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal (hN S')

private theorem smooth_le {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r r' M : ℕ} {u p p' δ : ℝ} {F : TermFamily ℂ n G}
    (h : F.IsRegular T r M u p δ) (hr : r' ≤ r) (hp : p' ≤ p) :
    CountRemainder.smoothNorm T r' M u p' F ≤ ENNReal.ofReal δ := by
  obtain ⟨N, hN, hs⟩ := h.bound
  unfold CountRemainder.smoothNorm
  apply iSup_le
  intro o
  refine weighted_majorant (fun k : Finset G × Finset (EdgeOf G) =>
    Real.exp (p * T.load M k.1)) (fun k => N o k.1 k.2) _ δ ?_ (hs o)
  intro k
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply mul_le_mul'
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))
  · exact regular_jet_le h hr o k.1 k.2 (hN o k.1 k.2)

private theorem cover_le {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {M : ℕ} {u p p' ω : ℝ} {K : WeightFamily ℂ n G}
    (h : K.IsRegular T M u p ω) (hp : p' ≤ p) :
    CountRemainder.coverNorm T M p' K ≤ ENNReal.ofReal ω := by
  classical
  obtain ⟨N, hN, hs⟩ := h.bound
  unfold CountRemainder.coverNorm
  apply iSup_le
  intro x
  refine weighted_majorant (fun k : Finset G × Finset (EdgeOf G) =>
    Real.exp (p * T.load M k.1)) (fun k => if x ∈ k.1 then N k.1 k.2 else 0) _ ω ?_ ?_
  · intro k
    split_ifs with hk
    · rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply mul_le_mul'
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))
      · apply iSup_le
        intro q
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hN k.1 k.2 q)
    · simp
  · intro S
    have h := hs x (S.filter fun k => x ∈ k.1) (fun k hk => (Finset.mem_filter.mp hk).2)
    rw [Finset.sum_filter] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp

private theorem normalized_le {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (r M : ℕ) (u p δ ω : ℝ) (a : CountRemainder n G)
    (hδ : 0 < δ) (hω : 0 < ω) (C : ℝ≥0∞)
    (hb : CountRemainder.smoothNorm Periods.plane r M u p a.bulkSmooth ≤
      C * ENNReal.ofReal δ)
    (hf : CountRemainder.smoothNorm T r M u p a.foldedSmooth ≤ C * ENNReal.ofReal δ)
    (hp : CountRemainder.smoothNorm T r M u p a.periodSmooth ≤ C * ENNReal.ofReal δ)
    (hbc : CountRemainder.coverNorm Periods.plane M p a.bulkCover ≤ C * ENNReal.ofReal ω)
    (hfc : CountRemainder.coverNorm T M p a.foldedCover ≤ C * ENNReal.ofReal ω)
    (hpc : CountRemainder.coverNorm T M p a.periodCover ≤ C * ENNReal.ofReal ω) :
    a.norm T r M u p δ ω ≤ C := by
  unfold CountRemainder.norm
  simp only [max_le_iff, ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    ENNReal.ofReal_ne_top, ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hω))
    ENNReal.ofReal_ne_top]
  exact ⟨⟨hb, hf, hp⟩, hbc, hfc, hpc⟩

end CountContractReadout

theorem CountAdmittedNorm.proof : CountAdmittedNorm.Stmt := by
  intro n G _ U s i r r' p p' B w sym a hδ hω hr hp ha
  apply CountContractReadout.normalized_le U r' (s.M i) (s.u i) p' (s.δ i) (s.ω i) a hδ hω
  all_goals rw [mul_comm, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  · exact CountContractReadout.smooth_le ha.1.smooth hr hp
  · exact CountContractReadout.smooth_le ha.2.1 hr hp
  · exact CountContractReadout.smooth_le ha.2.2.1 hr hp
  · exact CountContractReadout.cover_le ha.1.cover hp
  · exact CountContractReadout.cover_le ha.2.2.2.1 hp
  · exact CountContractReadout.cover_le ha.2.2.2.2.1 hp

end SigmaModel

