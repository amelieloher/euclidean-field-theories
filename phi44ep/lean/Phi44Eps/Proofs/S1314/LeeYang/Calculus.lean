module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Functions of one real variable with a monotone derivative, and their limits

For paper `paper/phi44eps.tex`, lines 4637–4647. No measures occur here.

* `increment_le`: if `f' = m` does not decrease, then `(h'-h) m(h) ≤ f(h') - f(h) ≤ (h'-h) m(h')`. These bounds pass to limits.
* `continuousOn_of_mono_div_anti`: a function that does not decrease, with a quotient by `h` that does not increase, is continuous on `(0,∞)`.
* `hasDerivAt_of_increment`, `continuousOn_of_increment`: a function with these bounds for its increments has the derivative `m` where `m` is continuous.
* `tendsto_of_increment`: the converse. If the functions converge and the limit has the derivative `M`, then the monotone derivatives converge to `M`.
-/

public section

open Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.UniformLeeYang

/-- The increments of a function with a monotone derivative on `[0,∞)`. -/
theorem increment_le {f m : ℝ → ℝ} (hd : ∀ h, HasDerivAt f (m h) h) (hm : MonotoneOn m (Ici 0)) {h h' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h') :
    (h' - h) * m h ≤ f h' - f h ∧ f h' - f h ≤ (h' - h) * m h' := by
  rcases hh.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f m hlt (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x _ => hd x
  have hpos : 0 < h' - h := sub_pos.2 hlt
  rw [eq_div_iff hpos.ne', mul_comm] at he
  have hc0 : 0 ≤ c := h0.trans hc.1.le
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_left (hm h0 hc0 hc.1.le) hpos.le, mul_le_mul_of_nonneg_left (hm hc0 (hc0.trans hc.2.le) hc.2.le) hpos.le⟩

/-- A function `M` on `(0,∞)` that does not decrease, with `M(h)/h` not increasing, is continuous. -/
theorem continuousOn_of_mono_div_anti {M : ℝ → ℝ} (h1 : ∀ h h', 0 < h → h ≤ h' → M h ≤ M h' ∧ M h' / h' ≤ M h / h) : ContinuousOn M (Ioi 0) := by
  intro h hh
  have hh : 0 < h := hh
  refine ContinuousAt.continuousWithinAt ?_
  have e : Tendsto (fun s : ℝ => s / h * M h) (𝓝 h) (𝓝 (M h)) := by
    have : Tendsto (fun s : ℝ => s / h * M h) (𝓝 h) (𝓝 (h / h * M h)) := ((continuous_id.div_const h).mul_const (M h)).tendsto h
    rwa [div_self hh.ne', one_mul] at this
  have hl : Tendsto (fun s : ℝ => min (M h) (s / h * M h)) (𝓝 h) (𝓝 (M h)) := by simpa using (tendsto_const_nhds (x := M h)).min e
  have hu : Tendsto (fun s : ℝ => max (M h) (s / h * M h)) (𝓝 h) (𝓝 (M h)) := by simpa using (tendsto_const_nhds (x := M h)).max e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [lt_mem_nhds hh] with s hs
    rcases le_total h s with hle | hle
    · exact (min_le_left _ _).trans (h1 h s hh hle).1
    · refine (min_le_right _ _).trans ?_
      have := (h1 s h hs hle).2
      rw [le_div_iff₀ hs] at this
      calc s / h * M h = M h / h * s := by ring
        _ ≤ M s := this
  · filter_upwards [lt_mem_nhds hh] with s hs
    rcases le_total h s with hle | hle
    · refine le_trans ?_ (le_max_right _ _)
      have := (h1 h s hh hle).2
      rw [div_le_iff₀ hs] at this
      calc M s ≤ M h / h * s := this
        _ = s / h * M h := by ring
    · exact (h1 s h hs hle).1.trans (le_max_left _ _)

/-- A function whose increments lie between those with the slopes `M(h)` and `M(h')` has the derivative `M`. -/
theorem hasDerivAt_of_increment {P M : ℝ → ℝ} (hP : ∀ h h', 0 < h → h ≤ h' → (h' - h) * M h ≤ P h' - P h ∧ P h' - P h ≤ (h' - h) * M h')
    (hM : ContinuousOn M (Ioi 0)) {h : ℝ} (hh : 0 < h) : HasDerivAt P (M h) h := by
  have hc : Tendsto M (𝓝[≠] h) (𝓝 (M h)) := (hM.continuousAt (Ioi_mem_nhds hh)).mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun s : ℝ => min (M h) (M s)) (𝓝[≠] h) (𝓝 (M h)) := by simpa using (tendsto_const_nhds (x := M h)).min hc
  have hu : Tendsto (fun s : ℝ => max (M h) (M s)) (𝓝[≠] h) (𝓝 (M h)) := by simpa using (tendsto_const_nhds (x := M h)).max hc
  have key : ∀ᶠ s in 𝓝[≠] h, min (M h) (M s) ≤ slope P h s ∧ slope P h s ≤ max (M h) (M s) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hh)] with s hne hs
    rcases lt_or_gt_of_ne (hne : s ≠ h) with hlt | hlt
    · obtain ⟨h1, h2⟩ := hP s h hs hlt.le
      have hpos : 0 < h - s := sub_pos.2 hlt
      rw [slope_comm, slope_def_field]
      exact ⟨(min_le_right _ _).trans ((le_div_iff₀ hpos).2 (by linarith)), ((div_le_iff₀ hpos).2 (by linarith)).trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := hP h s hh hlt.le
      have hpos : 0 < s - h := sub_pos.2 hlt
      rw [slope_def_field]
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hpos).2 (by linarith)), ((div_le_iff₀ hpos).2 (by linarith)).trans (le_max_right _ _)⟩
  exact hasDerivAt_iff_tendsto_slope.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (key.mono fun _ h => h.1) (key.mono fun _ h => h.2))

/-- Such a function is continuous at `0` too, if `0 ≤ P(h) - P(0) ≤ h M(h)`. -/
theorem continuousOn_of_increment {P M : ℝ → ℝ} (hP : ∀ h h', 0 < h → h ≤ h' → (h' - h) * M h ≤ P h' - P h ∧ P h' - P h ≤ (h' - h) * M h')
    (hM : ContinuousOn M (Ioi 0)) (hmono : MonotoneOn M (Ioi 0)) (h0 : ∀ h, 0 < h → 0 ≤ P h - P 0 ∧ P h - P 0 ≤ h * M h) : ContinuousOn P (Ici 0) := by
  intro h hh
  rcases (mem_Ici.1 hh).eq_or_lt with rfl | hpos
  · have hu : Tendsto (fun s : ℝ => P 0 + s * M 1) (𝓝[≥] 0) (𝓝 (P 0)) := by
      have : Tendsto (fun s : ℝ => P 0 + s * M 1) (𝓝 0) (𝓝 (P 0 + 0 * M 1)) := (continuous_const.add (continuous_id.mul_const _)).tendsto 0
      rw [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have key : ∀ᶠ s in 𝓝[≥] (0 : ℝ), P 0 ≤ P s ∧ P s ≤ P 0 + s * M 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with s hs hs1
      rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs0
      · simp
      · obtain ⟨h1, h2⟩ := h0 s hs0
        have h3 := mul_le_mul_of_nonneg_left (hmono hs0 one_pos hs1.le) hs0.le
        constructor <;> linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)
  · exact (hasDerivAt_of_increment hP hM hpos).continuousAt.continuousWithinAt

/-- If the functions `f_i` with monotone derivatives `m_i` converge to `P`, and `P` has the increments and the continuous slope `M`, then `m_i → M`. -/
theorem tendsto_of_increment {ι : Type*} {l : Filter ι} {f m : ι → ℝ → ℝ} {P M : ℝ → ℝ}
    (hf : ∀ i h h', 0 < h → h ≤ h' → (h' - h) * m i h ≤ f i h' - f i h ∧ f i h' - f i h ≤ (h' - h) * m i h')
    (hlim : ∀ h, 0 < h → Tendsto (fun i => f i h) l (𝓝 (P h)))
    (hP : ∀ h h', 0 < h → h ≤ h' → (h' - h) * M h ≤ P h' - P h ∧ P h' - P h ≤ (h' - h) * M h')
    (hM : ContinuousOn M (Ioi 0)) {h : ℝ} (hh : 0 < h) : Tendsto (fun i => m i h) l (𝓝 (M h)) := by
  have hc : Tendsto M (𝓝 h) (𝓝 (M h)) := hM.continuousAt (Ioi_mem_nhds hh)
  have hq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Tendsto (fun i => (f i t - f i s) / (t - s)) l (𝓝 ((P t - P s) / (t - s))) :=
    ((hlim t ht).sub (hlim s hs)).div_const _
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨s, hs, hs0, hsh⟩ := (((hc.mono_left (nhdsWithin_le_nhds (s := Iio h))).eventually (lt_mem_nhds ha)).and
      (Ioo_mem_nhdsLT hh)).exists
    have hpos : 0 < h - s := sub_pos.2 hsh
    have h1 : a < (P h - P s) / (h - s) := hs.trans_le ((le_div_iff₀ hpos).2 (by linarith [(hP s h hs0 hsh.le).1]))
    filter_upwards [(hq hs0 hh).eventually (lt_mem_nhds h1)] with i hi
    exact hi.trans_le ((div_le_iff₀ hpos).2 (by linarith [(hf i s h hs0 hsh.le).2]))
  · obtain ⟨s, hs, hsh⟩ := (((hc.mono_left (nhdsWithin_le_nhds (s := Ioi h))).eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have hsh : h < s := hsh
    have hpos : 0 < s - h := sub_pos.2 hsh
    have h1 : (P s - P h) / (s - h) < a := ((div_le_iff₀ hpos).2 (by linarith [(hP h s hh hsh.le).2])).trans_lt hs
    filter_upwards [(hq hh (hh.trans hsh)).eventually (gt_mem_nhds h1)] with i hi
    exact ((le_div_iff₀ hpos).2 (by linarith [(hf i h s hh hsh.le).1])).trans_lt hi

end Phi44Eps.Proofs.UniformLeeYang
