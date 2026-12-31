module

public import SigmaModel.Proofs.Lift.ResampleInitial.Pair
public import SigmaModel.Proofs.Lift.ResampleInitial.Moment

/-! `LiftResampleInitial.Stmt` (L3823–L3829).
The original Gibbs and forward history laws give a coupled pair. The rectangular
margin and the Section 8 chord bound control its initial maximum discrepancy. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open LiftInitial

private theorem regular_history_steps {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {K : StepRules} {C_L : ℝ}
    {σpoly : ℕ → ℕ → ℝ} (hK : LocRegularRules K φ L A C_L σpoly)
    {P D H M₀ β Pper : ℝ} (hH : 2 ≤ H) {s : StepScales n}
    {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {J m₀ : ℕ}
    {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (hist : LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y t w J m₀) :
    ∀ i < J, (K.grid i).IsRegular A ∧ 0 < b i := by
  intro i hi
  refine ⟨by rw [hK.2.1]; exact hK.1, zero_lt_one.trans_le ?_⟩
  have hs := hist.1
  exact Tools.one_le_strength (by simpa only [congrArg StepScales.L hs.1] using
      (Tools.stiffGamma_nonneg hn (show 1 ≤ L by omega)))
    (by simpa only [congrArg StepScales.H hs.1] using hH)
    (hs.2.2.2 i (hi.le.trans hist.2.1.le)).1

private theorem initial_on_level {n J l : ℕ} (hn : 3 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (A : ℕ → ℝ) (β : ℝ)
    (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (hcompat : (rectChain t w).IsCompatible g J)
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (hl : l < J) (ht : 19 ≤ t l) (S : Finset ((rectChain t w).Grp (0 + l)))
    (hS : S.card ≤ 18) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ e : EdgeOf ((rectChain t w).Grp l),
      eLpNorm (CostFixedPrediction.chordVector (n := n) g (⟨l, hl⟩ : Fin J) (.inl e)) 2
        ((rectChain t w).locHistoryLaw g b β J) ≤ ENNReal.ofReal C) :
    let X := rectChain t w
    let i : Fin J := ⟨l, hl⟩
    ∃ ν : Measure (X.LocHistory J n × X.LocHistory J n),
      LiftResamplePair X g b β ν
        (fun f => liftExteriorAvg β (X.liftResamplingSites g l S) (X.liftHat g b f)) ∧
      (∀ᵐ v ∂ν, ∀ x : X.Grp (0 + l), x ∉ S →
        v.1 i.castSucc (cast (congrArg X.Grp (Nat.zero_add l)) x) =
        v.2 i.castSucc (cast (congrArg X.Grp (Nat.zero_add l)) x)) ∧
      Integrable (maxChord i.castSucc) ν ∧
      ∫ v, maxChord i.castSucc v ∂ν ≤ 648 * C := by
  classical
  intro X i
  let D := X.liftResamplingSites g l S
  obtain ⟨ν, hν, hagree⟩ := initial_pair (n := n) (J := J) t w (by omega) g b A β hr D
    (unchanged X g D) (unchanged_zero X g D) (fun j hj Y hY k hk =>
      unchanged_children X g D j (hr j hj).1.lawful (hcompat j hj) Y hY k hk)
  have hae : ∀ᵐ v ∂ν, ∀ x : X.Grp (0 + l), x ∉ S →
      v.1 i.castSucc (cast (congrArg X.Grp (Nat.zero_add l)) x) =
      v.2 i.castSucc (cast (congrArg X.Grp (Nat.zero_add l)) x) := by
    filter_upwards [hagree] with v hv
    intro x hx
    exact hv i.castSucc _ (unchanged_level X g l S x hx)
  let e : X.Grp (0 + l) ≃ X.Grp l := Equiv.cast (congrArg X.Grp (Nat.zero_add l))
  let S' := S.map e.toEmbedding
  have hS' : S'.card ≤ 18 := by simpa [S'] using hS
  have hae' : ∀ᵐ v ∂ν, ∀ x ∉ S', v.1 i.castSucc x = v.2 i.castSucc x := by
    filter_upwards [hae] with v hv
    intro x hx
    have hy : e.symm x ∉ S := by
      intro hy
      exact hx (Finset.mem_map.mpr ⟨e.symm x, hy, e.apply_symm_apply x⟩)
    have hh := hv (e.symm x) hy
    have hcast : cast (congrArg X.Grp (Nat.zero_add l)) (e.symm x) = x :=
      e.apply_symm_apply x
    rwa [hcast] at hh
  have := (LocHistoryMarginals.proof n hn g A b β J X hcompat hr).1
  obtain ⟨hi, hb⟩ := expected_maxChord g b β i S' hS' ht ν hν.1 hν.2.1 hae' hC hM
  exact ⟨ν, hν, hae, hi, hb⟩

theorem LiftResampleInitial.proof : LiftResampleInitial.Stmt := by
  classical
  intro n hn φ A F hφ
  obtain ⟨L₀, _, hch⟩ := CostFixedPrediction.chord_bounds n hn φ A F
  refine ⟨L₀, ?_⟩
  intro L _ hL hL₀ hDy K C_L σpoly hK P D H M₀ hP hH hM₀ a ha
  by_cases htower : ∃ κ Cfree, (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧
      IsFreeTower K.grid κ Cfree
  · obtain ⟨κ₀, C₀, hf₀, hb₀, ht₀⟩ := htower
    obtain ⟨C, Pmin, hC, hPmin, hch⟩ := hch L hL₀ hDy K C_L σpoly κ₀ C₀ hK
      hf₀ hb₀ ht₀ P D M₀ H hP hM₀ hH 2 (by decide) (by norm_num)
    refine ⟨648 * C + 1, max 1 Pmin, by positivity, by positivity, ?_⟩
    intro Pper hPper
    obtain ⟨Bmin, hBmin, hch⟩ := hch Pper ((le_max_right _ _).trans hPper)
    refine ⟨max 19 Bmin, hBmin.trans_le (le_max_right _ _), ?_⟩
    intro s β b B Y κ Cfree J m₀ t w _ _ hform hbase hfree hist hB X l k hlk hkm S hS hl
    have hlJ : l < J := by
      have hm := hist.2.2.2.2.1
      omega
    have hlm : l ≤ m₀ := hlk.trans hkm
    have hreg := regular_history_steps hn hL hK hH hist
    have hcompat := hist.2.1.compatible
    obtain ⟨j, _, hj⟩ := hist.2.2.2.2.2.1
    have hB₁ : 19 ≤ B m₀ := (le_max_left _ _).trans hB
    have hside := side_large (t := t) (w := w) (φ := φ) (L := L) (J := J) (l := l)
      (by omega) (by rw [← hK.2.1]; exact hcompat) hl hlm hj hB₁
      ((le_max_left _ _).trans hPper)
    have hBl : 19 ≤ B l := hB₁.trans (SpinPredictionBounds.remaining_anti hn hL
      (hist.1.2.2.2 l (hl.trans hist.2.1.le)).2.1
      (hist.1.2.2.2 m₀ (by have := hist.2.2.2.2.1; have := hist.2.1.le; omega)).2.1 hlm)
    let i : Fin J := ⟨l, hlJ⟩
    have hMom := hch s β b B Y J m₀ t w hist ((le_max_right _ _).trans hB) l hlm i le_rfl
    have hroot : 0 < Real.sqrt (B l) := Real.sqrt_pos.mpr (by linarith)
    obtain ⟨ν, hν, hae, hi, hb⟩ := initial_on_level hn K.grid b A β t w hcompat hreg
      hlJ hside S hS (div_nonneg hC hroot.le) (fun e => by
        simpa using hMom (.inl e))
    refine ⟨ν, hν, ?_⟩
    change _ ∧ Integrable (maxChord i.castSucc) ν ∧
      ∫ v, maxChord i.castSucc v ∂ν ≤ (648 * C + 1) * (B l) ^ (-(1 / 2 : ℝ))
    refine ⟨hae, hi, hb.trans ?_⟩
    rw [Real.rpow_neg (by linarith : 0 ≤ B l), ← Real.sqrt_eq_rpow]
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hroot.le)
  · refine ⟨1, 1, by norm_num, by norm_num, fun _ _ => ⟨2, by norm_num, ?_⟩⟩
    intro s β b B Y κ Cfree J m₀ t w _ _ hform hbase hfree
    exact (htower ⟨κ, Cfree, hform, hbase, hfree⟩).elim

end SigmaModel
