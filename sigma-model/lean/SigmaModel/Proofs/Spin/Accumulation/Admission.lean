module

public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Spin.Accumulation.Depth
public import SigmaModel.Statements.Loc.Chain

/-! Admission of the longer square history at L3745. -/

public section

namespace SigmaModel.SpinAccumulation

theorem square_prefix_from_margin (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A P D H M₀ Q : ℝ) (hM₀ : 0 ≤ M₀) (hH : 2 ≤ H) (hQ : 4 < Q) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ (β : ℝ) (b B : ℕ → ℝ) (N m t : ℕ) [NeZero t],
      let s : StepScales n := ⟨L,H,P,D,N⟩
      LocChordScales s L P D H M₀ β b B → 3 ≤ L^m*t → B₀ ≤ B m →
      LocMargin L N m (L^m*t) (L^m*t) (B m) Q →
      (rectChain (towerSide L t m) (towerSide L t m)).IsAdmitted
        (fun _ => ordinaryGrid φ L) s A m := by
  obtain ⟨B₀,hB₀,Hext⟩ := LocPrefixExtension.proof n L hn hL (max 3 A)
    (le_max_left _ _) P D M₀ H hM₀ hH 1 1 zero_lt_one zero_lt_one Q (by linarith)
  refine ⟨B₀,hB₀,?_⟩
  intro β b B N m t _ s hs hR hB hm
  have hN : N = gridTop n L H β := congrArg StepScales.N hs.1
  subst N
  obtain ⟨k, hk⟩ := hm
  obtain ⟨J, hJ, hlag, hlong⟩ := Hext β hs.2.1 B b
    (fun i hi => (hs.2.2.2 i hi).2) m k (L^m*t) (L^m*t) hR hR hB hk
  have hmJ : m ≤ J := by have := hlag m le_rfl; omega
  refine ⟨hmJ.trans (hJ.trans hk.2.1), ?_, ?_⟩
  · exact rectChain_isCompatible φ L _ _ m
      (fun i hi => towerSide_eq_mul L t hi) (fun i hi => towerSide_eq_mul L t hi)
  · intro i hi
    have he : (towerSide L t m i : ℝ) = ((L^m*t : ℕ):ℝ)/(L:ℝ)^i := by
      have he' : L^m*t = L^i*towerSide L t m i := by
        unfold towerSide
        rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
      rw [he',Nat.cast_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (by positivity)]
    have h := (hlong i (hi.trans hmJ)).2.2.2.1
    rw [← he] at h
    apply Periods.long_square <;>
      exact (mul_le_mul_of_nonneg_right (le_max_right 3 A) (Nat.cast_nonneg _)).trans h

end SigmaModel.SpinAccumulation
