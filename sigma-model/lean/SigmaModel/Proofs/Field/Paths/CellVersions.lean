module

public import SigmaModel.Proofs.Field.Paths.CellTests
public import SigmaModel.Proofs.Field.Paths.LinearTests
public import SigmaModel.Proofs.Field.Paths.CellPathMoments

/-! Continuous cell tests and their refinement identity (L8280–L8287, L8297). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev

private theorem continuous_single_profile {n : ℕ} (hn : 3 ≤ n) {h : E2 → ℝ}
    (hh : IsAnchorWeight h) {T : ℝ} (hT : 0 < T) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → Amb n}
    {W : (ℝ × E2 → ℝ) → Ω → Amb n} (hd : IsLimitData P E W)
    {f : E2 → ℝ} (hf : MemLp f 2 volume) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ∀ x, ρ < ‖x‖ → f x = 0) :
    ∃ Y : Ω → C(Icc 0 T, Amb n), AEMeasurable Y P ∧
      ∀ t : Icc 0 T, (fun o => Y o t) =ᵐ[P] limitField E W h t f := by
  obtain ⟨Y, hm, hEq⟩ := FieldProfilePaths.proof n hn h hh T hT Ω P E W hd 1 (fun _ => f)
    (fun _ => hf) ⟨ρ, hρ, fun _ => hs⟩
  let Q : C(EuclideanSpace ℝ (Fin 1 × Fin n), Amb n) :=
    ⟨fun v => WithLp.toLp 2 (fun i => v (0, i)), (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (EuclideanSpace.proj (0, i)).continuous)⟩
  refine ⟨fun o => Q.comp (Y o), Q.continuous_postcomp.measurable.comp_aemeasurable hm.snd,
    fun t => ?_⟩
  filter_upwards [hEq t] with o ho
  apply PiLp.ext
  exact ho 0

private theorem cell_increment {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    {h f : E2 → ℝ} {T B : ℝ} {l : ℕ} (hB : 0 ≤ B)
    (Y : Ω → C(Icc 0 T, Amb n)) (hY : ∀ t, (fun o => Y o t) =ᵐ[P] limitField E W h t f)
    (hl : eLpNorm f 2 volume ≤ ENNReal.ofReal ((2 : ℝ) ^ l))
    (hi : ∀ s ∈ Icc (0 : ℝ) T, ∀ d : ℝ, 0 ≤ d → s + d ≤ T →
      eLpNorm (fun o => limitField E W h (s + d) f o - limitField E W h s f o)
        (2 * m : ℝ≥0∞) P ≤ ENNReal.ofReal (B * √d) * eLpNorm f 2 volume)
    (s t : Icc 0 T) :
    eLpNorm (fun o => Y o t - Y o s) (2 * m : ℝ≥0∞) P ≤
      ENNReal.ofReal ((B * (2 : ℝ) ^ l) * √(dist s t)) := by
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · have h := this t s (le_of_not_ge hst)
    rw [dist_comm] at h
    rw [← eLpNorm_neg (f := fun o => Y o t - Y o s)]
    exact (show eLpNorm (fun o => -(Y o t - Y o s)) _ _ ≤ _ from by simpa only [neg_sub] using h)
  have hd₀ : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  have he : (s : ℝ) + ((t : ℝ) - s) = t := by ring
  have hbound := hi s s.2 ((t : ℝ) - s) hd₀ (by rw [he]; exact t.2.2)
  rw [he] at hbound
  have hae : (fun o => Y o t - Y o s) =ᵐ[P]
      (fun o => limitField E W h t f o - limitField E W h s f o) := (hY t).sub (hY s)
  rw [eLpNorm_congr_ae hae]
  refine hbound.trans ((mul_le_mul' le_rfl hl).trans_eq ?_)
  change _ = ENNReal.ofReal ((B * (2 : ℝ) ^ l) * √(dist (s : ℝ) (t : ℝ)))
  rw [dist_comm, Real.dist_eq, abs_of_nonneg hd₀, ← ENNReal.ofReal_mul (by positivity),
    mul_right_comm]

/-- Choose the bound before choosing the probability space and its cell paths. -/
theorem cell_versions {n : ℕ} (hn : 3 ≤ n) (h : E2 → ℝ) (hh : IsAnchorWeight h)
    {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (m : ℕ) (hm : 2 ≤ m)
    (a : E2) {L : ℝ} (hL : 0 < L) (χ : E2 → ℝ)
    (hχ : Continuous χ) (hχ₂ : MemLp χ 2 volume) (hb₁ : ∀ x, ‖χ x‖ ≤ 1)
    (hb₂ : ∀ x, ‖χ x‖ ≤ L) (hs : ∀ x, ρ < ‖x‖ → χ x = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n),
      IsLimitData P E W →
      ∃ Y : ∀ l, CellIndex l → Ω → C(Icc 0 T, Amb n),
        (∀ l i, AEMeasurable (Y l i) P) ∧
        (∀ l i t, (fun o => Y l i o t) =ᵐ[P] limitField E W h t (cellTest a L χ l i)) ∧
        (∀ l i, (∀ x ∈ dyadicCell a L l i, χ x = 0) → ∀ o, Y l i o = 0) ∧
        ∀ l i, eLpNorm (Y l i) 2 P ≤
          ENNReal.ofReal (M * ((2 : ℝ) ^ ((4 : ℝ) / (2 * m))) ^ l * ((l : ℝ) + 1)) := by
  classical
  let p : ℝ := 2 * m
  have hp : 4 ≤ p := by dsimp [p]; exact_mod_cast (show 4 ≤ 2 * m by omega)
  have hep : ENNReal.ofReal p = 2 * (m : ℝ≥0∞) := by
    simp only [p, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  obtain ⟨B, hB, H⟩ := FieldLimitMoments.proof n hn h hh T ρ hT hρ m (by omega)
  obtain ⟨M, hM, hsup⟩ := cell_path_sup p T B hp hT hB
  refine ⟨M, hM, ?_⟩
  intro Ω _ P _ E W hd
  have hcell (l : ℕ) (i : CellIndex l) := cellTest_memLp (a := a) (L := L) hχ₂ l i
  have hsupp (l : ℕ) (i : CellIndex l) (x : E2) (hx : ρ < ‖x‖) :
      cellTest a L χ l i x = 0 := cellTest_supported (hs x hx)
  have hchoose (l : ℕ) (i : CellIndex l) :
      ∃ Y : Ω → C(Icc 0 T, Amb n), AEMeasurable Y P ∧
        (∀ t, (fun o => Y o t) =ᵐ[P] limitField E W h t (cellTest a L χ l i)) ∧
        ((∀ x ∈ dyadicCell a L l i, χ x = 0) → ∀ o, Y o = 0) := by
    by_cases hz : ∀ x ∈ dyadicCell a L l i, χ x = 0
    · have he : cellTest a L χ l i = 0 := by
        funext x
        by_cases hx : x ∈ dyadicCell a L l i
        · exact cellTest_supported (hz x hx)
        · simp [cellTest, hx]
      refine ⟨fun _ => 0, aemeasurable_const, ?_, fun _ _ => rfl⟩
      intro t
      rw [he]
      exact (limitField_zero (h := h) (t := t) hd).symm
    · obtain ⟨Y, hY, hEq⟩ := continuous_single_profile hn hh hT hd (hcell l i) hρ (hsupp l i)
      exact ⟨Y, hY, hEq, fun h => (hz h).elim⟩
  choose Y hY hEq hz using hchoose
  refine ⟨Y, hY, hEq, hz, fun l i => ?_⟩
  obtain ⟨h1, h2⟩ := cellTest_norm hχ hL hb₁ hb₂ l i
  have htest := H Ω P E W hd (cellTest a L χ l i) (hcell l i) (hsupp l i)
  refine hsup P (Y l i) (hY l i) l ?_ ?_
  · intro t
    rw [hep, eLpNorm_congr_ae (hEq l i t)]
    refine (htest t t.2).2 ((2 : ℝ) ^ l)⁻¹ (by positivity) (inv_le_one_of_one_le₀
      (one_le_pow₀ (by norm_num))) h1 ?_
    simpa only [inv_inv] using h2
  · rw [hep]
    exact cell_increment hB.le (Y l i) (hEq l i) h2 (fun s hs => (htest s hs).1)


/-- At every time the coarse test is the volume-weighted average of the fine tests. -/
theorem cell_versions_coherent {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → Amb n}
    {W : (ℝ × E2 → ℝ) → Ω → Amb n} (hd : IsLimitData P E W)
    {h : E2 → ℝ} (hh : IsAnchorWeight h) {T ρ : ℝ} (hρ : 0 < ρ)
    {a : E2} {L : ℝ} (hL : 0 < L) {χ : E2 → ℝ} (hχ₂ : MemLp χ 2 volume)
    (hs : ∀ x, ρ < ‖x‖ → χ x = 0)
    (Y : ∀ l, CellIndex l → Ω → C(Icc 0 T, Amb n))
    (hY : ∀ l i t, (fun o => Y l i o t) =ᵐ[P] limitField E W h t (cellTest a L χ l i)) :
    ∀ᵐ o ∂P, ∀ l i t, Y l i o t = ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
      (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • Y (l + 1) j o t := by
  classical
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let : Countable D := hD.to_subtype
  have hf l (i : CellIndex l) := cellTest_memLp (a := a) (L := L) hχ₂ l i
  have hfs l (i : CellIndex l) x (hx : ρ < ‖x‖) :
      cellTest a L χ l i x = 0 := cellTest_supported (hs x hx)
  have hpoint (l : ℕ) (i : CellIndex l) (t : D) :
      ∀ᵐ o ∂P, Y l i o t = ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
        (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • Y (l + 1) j o t := by
    have hlin := limitField_finset_smul hd hh t.1.2 hρ
      (Finset.univ.filter (fun j => cellParent j = i)) (cellTest a L χ (l + 1))
      (fun _ => cellSide L (l + 1) ^ 2 / cellSide L l ^ 2)
      (fun j _ => hf _ j) (fun j _ => hfs _ j)
    rw [← cellTest_split a hL χ i] at hlin
    filter_upwards [hY l i t, hlin, ae_all_iff.mpr (fun j => hY (l + 1) j t)] with o ho hl hh'
    rw [ho, hl]
    exact Finset.sum_congr rfl fun j _ => by rw [hh' j]
  filter_upwards [ae_all_iff.mpr (fun l => ae_all_iff.mpr fun i => ae_all_iff.mpr (hpoint l i))]
    with o ho l i
  have hc : Continuous (fun t : Icc (0 : ℝ) T =>
      ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
        (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • Y (l + 1) j o t) :=
    continuous_finsetSum _ fun j _ => by
      change Continuous ((cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • ⇑(Y (l + 1) j o))
      exact (Y (l + 1) j o).continuous.const_smul _
  exact congrFun ((Y l i o).continuous.ext_on hDense hc fun t ht => ho l i ⟨t, ht⟩)

end SigmaModel.FieldPaths
