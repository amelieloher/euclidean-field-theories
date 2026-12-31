module

public import SigmaModel.Statements.Excess.Count

/-!
# Uniform excited count on the width window

`CountWidthWindow` at L7236–L7239. Compactness of the rescaled widths and the trace
limit at L7144–L7148 give a bound uniform over the integer widths at each temperature.
-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel

private theorem scaled_width_limit {U : Ultrafilter ℝ} {h w : ℝ → ℕ} {K : ℝ}
    (hh : Tendsto h (U : Filter ℝ) atTop)
    (hw : ∀ᶠ β in (U : Filter ℝ), K * h β ≤ (w β : ℝ) ∧ (w β : ℝ) ≤ 2 * K * h β) :
    ∃ Y ∈ Icc K (2 * K), Tendsto (fun β => (w β : ℝ) / h β) (U : Filter ℝ) (𝓝 Y) := by
  let ratio (β : ℝ) : ℝ := (w β : ℝ) / h β
  have hmem : Icc K (2 * K) ∈ Ultrafilter.map ratio U := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [hh.eventually_ge_atTop 1, hw] with β hβ ⟨hlo, hhi⟩
    have hpos : 0 < (h β : ℝ) := by exact_mod_cast (show 0 < h β from hβ)
    change K ≤ ratio β ∧ ratio β ≤ 2 * K
    exact ⟨(le_div_iff₀ hpos).2 hlo, (div_le_iff₀ hpos).2 hhi⟩
  obtain ⟨Y, hY, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  rw [Ultrafilter.coe_map] at hlim
  exact ⟨Y, hY, hlim⟩

private theorem quarter_trace_tendsto {F : Filter ℝ} {h w : ℝ → ℕ}
    {g : ℝ → ℝ → ℕ → ℝ} {Y v : ℝ}
    (hlim : CountConvergesAt F h g (Y / 4) Y v)
    (hw : Tendsto (fun β => (w β : ℝ) / h β) F (𝓝 Y))
    (hlegal : ∀ᶠ β in F, 8 ≤ w β) :
    Tendsto (fun β => g β ((w β : ℝ) / 4) (w β)) F (𝓝 v) := by
  have ht : Tendsto (fun β => (w β : ℝ) / 4 / h β) F (𝓝 (Y / 4)) := by
    simpa only [div_right_comm _ (4 : ℝ) _] using hw.div_const 4
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨η, hη, hclose⟩ := hlim ε hε
  filter_upwards [hclose, hlegal, Metric.tendsto_nhds.mp ht η hη,
    Metric.tendsto_nhds.mp hw η hη] with β hβ h8 htβ hwβ
  have h8real : (8 : ℝ) ≤ w β := by exact_mod_cast h8
  simp only [Real.dist_eq] at htβ hwβ ⊢
  exact hβ _ _ (by linarith) (by omega) htβ hwβ

private theorem quarter_remainder_bound {B δ K Y : ℝ}
    (hB : 0 < B) (hδ : δ < 1) (hK : 0 < K) (hY : Y ∈ Icc K (2 * K)) :
    B * Y * (Y / 4) ^ (-δ) ≤ (4 * B) * K ^ (1 - δ) := by
  obtain ⟨hlo, hhi⟩ := hY
  have hquarter : 0 < Y / 4 := by linarith
  have hquarter_le : Y / 4 ≤ K := by linarith
  calc
    B * Y * (Y / 4) ^ (-δ) = (4 * B) * (Y / 4) ^ (1 - δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hquarter, Real.rpow_one]
      ring
    _ ≤ (4 * B) * K ^ (1 - δ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hquarter.le hquarter_le (sub_nonneg.mpr hδ.le)) (by positivity)

theorem CountWidthWindow.proof : CountWidthWindow.Stmt := by
  intro h s s₀ B δ hs₀ hB _ hδ hh hlimits
  refine ⟨8 * B, by positivity, ?_⟩
  intro K hKcut hK
  let bound := (8 * B) * K ^ (1 - δ)
  apply le_principal_iff.mp
  refine le_iff_ultrafilter.mpr fun U hU => le_principal_iff.mpr ?_
  change ∀ᶠ β in (U : Filter ℝ), ∀ w : ℕ, 8 ≤ w → K * h β ≤ w →
    (w : ℝ) ≤ 2 * K * h β → Real.log (1 + s β ((w : ℝ) / 4) w) ≤ bound
  classical
  by_contra hgood
  let violates (β : ℝ) (w : ℕ) : Prop :=
    8 ≤ w ∧ K * h β ≤ w ∧ (w : ℝ) ≤ 2 * K * h β ∧
      bound < Real.log (1 + s β ((w : ℝ) / 4) w)
  have hbad : ∀ᶠ β in (U : Filter ℝ), ∃ w, violates β w := by
    simpa only [violates, not_forall, exists_prop, not_le] using
      Ultrafilter.eventually_not.mpr hgood
  have hchoose (β : ℝ) : ∃ w, (∃ n, violates β n) → violates β w := by
    by_cases hβ : ∃ n, violates β n
    · obtain ⟨w, hw⟩ := hβ
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hβ h).elim⟩
  choose w hw using hchoose
  have hviolates := hbad.mono hw
  obtain ⟨Y, hY, hwlim⟩ := scaled_width_limit (hh.mono_left hU)
    (hviolates.mono fun _ hb => ⟨hb.2.1, hb.2.2.1⟩)
  obtain ⟨G, hlim, hrem⟩ := hlimits U hU
  have hKpos : 0 < K := by linarith
  have hKY : K ≤ Y := hY.1
  have hXcut : 4 * s₀ ≤ Y / 4 := by linarith
  have hXs : s₀ < Y / 4 := by linarith
  have hYs : s₀ < Y := by linarith
  have hXY : Y / 4 ≤ Y := by linarith
  have htrace := quarter_trace_tendsto (hlim (Y / 4) hXs Y hYs) hwlim
    (hviolates.mono fun _ hb => hb.1)
  have hlower : bound ≤ countRemainder s₀ G (Y / 4) Y :=
    ge_of_tendsto htrace (hviolates.mono fun _ hb => hb.2.2.2.le)
  have hupper := (hrem (Y / 4) Y hXcut hXY).trans (quarter_remainder_bound hB hδ hKpos hY)
  have hstrict : (4 * B) * K ^ (1 - δ) < bound :=
    mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hKpos _)
  exact (not_lt_of_ge hlower) (hupper.trans_lt hstrict)

end SigmaModel
