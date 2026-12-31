module

public import KPZ.Statements.Sec11.Units
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Restriction measurability at the endpoints of a window -/

open Filter MeasureTheory Set
open scoped Topology

namespace KPZ.WindowProof

/-- Slices at times in the closure are measurable in the original restriction σ-field. -/
public theorem measurable_slice_closure {Ω : Type} (L : Ω → Landscape) (I : Set ℝ)
    {s t : ℝ} (hst : s < t) (hs : s ∈ closure I) (ht : t ∈ closure I) :
    Measurable[landscapeSigma L I] (fun ω => kernelSlice (L ω) ⟨(s,t), hst⟩) := by
  let m := landscapeSigma L I
  let _ : MeasurableSpace Ω := m
  have hbase (st : OrderedTimes) (h : st.1.1 ∈ I ∧ st.1.2 ∈ I) :
      Measurable (fun ω => kernelSlice (L ω) st) := by
    exact measurable_iff_comap_le.mpr (le_iSup (fun st : {st : OrderedTimes // st.1.1 ∈ I ∧ st.1.2 ∈ I} =>
      MeasurableSpace.comap (fun ω => kernelSlice (L ω) st.1) inferInstance) ⟨st,h⟩)
  obtain ⟨u, hu, hus⟩ := mem_closure_iff_seq_limit.mp hs
  obtain ⟨v, hv, hvt⟩ := mem_closure_iff_seq_limit.mp ht
  have he := hus.eventually_lt hvt hst
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let st : ℕ → OrderedTimes := fun n => ⟨(u (n+N), v (n+N)), hN _ (by omega)⟩
  have hst' : Tendsto st atTop (𝓝 ⟨(s,t), hst⟩) :=
    tendsto_subtype_rng.2 ((hus.prodMk_nhds hvt).comp (tendsto_add_atTop_nat N))
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  apply measurable_of_tendsto_metrizable
    (f := fun n ω => kernelSlice (L ω) (st n) x)
  · exact fun n => (ContinuousMap.measurable_eval x).comp (hbase (st n) ⟨hu _, hv _⟩)
  · apply tendsto_pi_nhds.2
    intro ω
    have hc : Continuous (fun p : OrderedTimes => L ω (p,x)) :=
      (L ω).continuous.comp (continuous_id.prodMk continuous_const)
    exact (hc.tendsto _).comp hst'

/-- The window length bound extends to its closure. -/
public theorem window_duration_closure (I : Set ℝ)
    (h : ∀ s ∈ I, ∀ t ∈ I, t - s ≤ (8 : ℝ)) :
    ∀ s ∈ closure I, ∀ t ∈ closure I, t - s ≤ (8 : ℝ) := by
  have hc : IsClosed {p : ℝ × ℝ | p.2 - p.1 ≤ (8 : ℝ)} :=
    isClosed_le (continuous_snd.sub continuous_fst) continuous_const
  have hs : I ×ˢ I ⊆ {p : ℝ × ℝ | p.2 - p.1 ≤ (8 : ℝ)} :=
    fun p hp => h p.1 hp.1 p.2 hp.2
  have hh := closure_minimal hs hc
  rw [closure_prod_eq] at hh
  exact fun s hs t ht => hh (show (s,t) ∈ closure I ×ˢ closure I from ⟨hs,ht⟩)

/-- A nontrivial order-connected bounded window fills the interval between its
infimum and supremum after taking closure. -/
public theorem window_endpoints (I : Set ℝ) (hI : OrdConnected I)
    (h : ∀ s ∈ I, ∀ t ∈ I, t - s ≤ (8 : ℝ)) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) :
    ∃ a d : ℝ, 0 < d ∧ d ≤ 8 ∧ closure I = Icc a (a + d) := by
  have hbelow : BddBelow I := ⟨s - 8, fun x hx => by linarith [h x hx s hs]⟩
  have habove : BddAbove I := ⟨s + 8, fun x hx => by linarith [h s hs x hx]⟩
  have hne : I.Nonempty := ⟨s,hs⟩
  let a := sInf I
  let b := sSup I
  have ha : a ∈ closure I := csInf_mem_closure hne hbelow
  have hb : b ∈ closure I := csSup_mem_closure hne habove
  have hab : a < b := (csInf_le hbelow hs).trans_lt (hst.trans_le (le_csSup habove ht))
  refine ⟨a, b-a, sub_pos.mpr hab, window_duration_closure I h a ha b hb, ?_⟩
  rw [show a + (b-a) = b by ring]
  refine subset_antisymm (closure_minimal (fun x hx =>
    ⟨csInf_le hbelow hx, le_csSup habove hx⟩) isClosed_Icc) ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hax | hax
  · exact hax ▸ ha
  rcases eq_or_lt_of_le hx.2 with hxb | hxb
  · exact hxb ▸ hb
  obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hax
  obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hne hxb
  exact subset_closure (hI.out hu hv ⟨hux.le, hxv.le⟩)

end KPZ.WindowProof
