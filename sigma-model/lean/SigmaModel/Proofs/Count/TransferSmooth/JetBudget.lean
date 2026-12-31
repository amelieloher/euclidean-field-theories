module

public import SigmaModel.Proofs.Count.Contract.JetReadout
public import SigmaModel.Defs.Step.Restore

/-! # Reading exact budgets from the count smooth norm (L6953–L6957, L7005–L7021). -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransfer

open CountContractReadout

variable {n : ℕ} {G : Type} [AddCommGroup G] [Nonempty (Sph n)]

/-- A finite jet infimum is attained at positive scale. -/
theorem jetLe_toReal (T : Periods G) (r : ℕ) {u : ℝ} (hu : 0 < u)
    (o : G) (E : Finset (EdgeOf G)) (f : Config G n → ℂ)
    (hf : CountRemainder.jet T r u o E f < ∞) :
    T.JetLe r u o E f (CountRemainder.jet T r u o E f).toReal := by
  classical
  have hex (m : Fin (r + 1)) : Nonempty (JetTest (n := n) T u o E m.val) := by
    refine ⟨⟨(fun _ => Classical.choice inferInstance, fun _ _ => 0), ?_, ?_⟩⟩
    · intro e he
      simp only [Periods.diff, sub_self, norm_zero]
      positivity
    · intro j x v
      simp only [Submodule.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
      positivity
  let S (m : Fin (r + 1)) := ⨆ y, ‖jetRead T r u o E f m y‖ₑ
  have hsum : ∑ m, S m ≤ CountRemainder.jet T r u o E f :=
    jetRead_sum_le_jet T r u o E f
  have hfin (m : Fin (r + 1)) : S m < ∞ :=
    ((Finset.single_le_sum (f := S) (fun _ _ => bot_le) (Finset.mem_univ m)).trans hsum).trans_lt hf
  let a (m : ℕ) := if hm : m < r + 1 then (S ⟨m, hm⟩).toReal else 0
  refine ⟨a, ?_, ?_⟩
  · rw [← Fin.sum_univ_eq_sum_range]
    have he : ∑ m : Fin (r + 1), a m.val = ∑ m : Fin (r + 1), (S m).toReal := by
      apply Finset.sum_congr rfl
      intro m _
      exact dite_eq_left m.isLt
    rw [he]
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal hf.ne,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact (Finset.sum_congr rfl fun m _ => ENNReal.ofReal_toReal (hfin m).ne).le.trans hsum
  · intro m hm q hq A hA
    have hm' : m < r + 1 := Nat.lt_succ_of_le hm
    let y : JetTest (n := n) T u o E m := ⟨(q, A), hq, hA⟩
    have hv : ‖jetValue f y‖ₑ ≤ S ⟨m, hm'⟩ := by
      have hv := le_iSup (fun y => ‖jetRead T r u o E f ⟨m, hm'⟩ y‖ₑ) (some y)
      simpa [jetRead, hex, S] using hv
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal (hfin ⟨m, hm'⟩).ne] at hv
    simpa [a, hm, jetValue, y] using
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hv

/-- The finite weighted norm supplies a family of exact real jet budgets. -/
theorem normLe_of_smoothNorm_le {T : Periods G} {r M : ℕ} {u p B : ℝ}
    (hu : 0 < u) (hB : 0 ≤ B) (F : TermFamily ℂ n G)
    (h : CountRemainder.smoothNorm T r M u p F ≤ ENNReal.ofReal B) :
    F.NormLe T r M u p B := by
  let J (o : G) (k : Finset G × Finset (EdgeOf G)) :=
    CountRemainder.jet T r u o k.2 (F o k.1 k.2)
  let w (k : Finset G × Finset (EdgeOf G)) := Real.exp (p * T.load M k.1)
  have hw (k : Finset G × Finset (EdgeOf G)) : 0 < w k := Real.exp_pos _
  have hs (o : G) : ∑' k, ENNReal.ofReal (w k) * J o k ≤ ENNReal.ofReal B := by
    refine (le_iSup (fun o => ∑' k, ENNReal.ofReal (w k) * J o k) o).trans h
  have hfin (o : G) (k : Finset G × Finset (EdgeOf G)) : J o k < ∞ := by
    have hh := (ENNReal.le_tsum k (f := fun k => ENNReal.ofReal (w k) * J o k)).trans (hs o)
    by_contra! ht
    rw [top_le_iff.mp ht, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (hw k)))] at hh
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)
  refine ⟨fun o P E => (J o (P, E)).toReal,
    fun o P E => jetLe_toReal T r hu o E _ (hfin o (P, E)), ?_⟩
  intro o S
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw k).le ENNReal.toReal_nonneg)]
  have he (k : Finset G × Finset (EdgeOf G)) :
      ENNReal.ofReal (w k * (J o k).toReal) = ENNReal.ofReal (w k) * J o k := by
    rw [ENNReal.ofReal_mul (hw k).le, ENNReal.ofReal_toReal (hfin o k).ne]
  change (∑ k ∈ S, ENNReal.ofReal (w k * (J o k).toReal)) ≤ _
  simp_rw [he]
  exact (ENNReal.sum_le_tsum S).trans (hs o)

omit [Nonempty (Sph n)] in
/-- Real finite-sum jet majorants bound the extended smooth norm. -/
theorem smoothNorm_le_of_normLe {T : Periods G} {r M : ℕ} {u p B : ℝ}
    (F : TermFamily ℂ n G) (hF : F.NormLe T r M u p B) :
    CountRemainder.smoothNorm T r M u p F ≤ ENNReal.ofReal B := by
  classical
  obtain ⟨N, hN, hb⟩ := hF
  unfold CountRemainder.smoothNorm
  refine iSup_le fun o => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let w (k : Finset G × Finset (EdgeOf G)) := Real.exp (p * T.load M k.1)
  let S' := S.filter (fun k => 0 ≤ N o k.1 k.2)
  calc
    _ ≤ ∑ k ∈ S, ENNReal.ofReal (w k) * ENNReal.ofReal (N o k.1 k.2) := by
      apply Finset.sum_le_sum
      intro k _
      have hj : CountRemainder.jet T r u o k.2 (F o k.1 k.2) ≤
          ENNReal.ofReal (N o k.1 k.2) := by
        unfold CountRemainder.jet
        exact iInf_le _ (⟨N o k.1 k.2, hN o k.1 k.2⟩ :
          {b : ℝ // T.JetLe r u o k.2 (F o k.1 k.2) b})
      exact mul_le_mul_right hj _
    _ = ∑ k ∈ S', ENNReal.ofReal (w k * N o k.1 k.2) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      split_ifs with hk
      · rfl
      · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hk), mul_zero]
    _ = ENNReal.ofReal (∑ k ∈ S', w k * N o k.1 k.2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k hk =>
        mul_nonneg (Real.exp_nonneg _) (Finset.mem_filter.mp hk).2]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hb o S')

end SigmaModel.CountTransfer
