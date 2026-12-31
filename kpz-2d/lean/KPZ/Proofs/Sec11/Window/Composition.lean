module

public import KPZ.Statements.Sec11.Existence
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Countable-time composition and continuous extension of its inequality -/

open Filter MeasureTheory Set
open scoped Topology

namespace KPZ.WindowProof

/-- Landscape evaluation on real time pairs, with zero used on the unordered pairs. -/
@[expose] public noncomputable def orderedValue (L : Landscape) (s t : ℝ) (x y : Plane) : ℝ :=
  if h : s < t then landscapeValue L s t h x y else 0

/-- Evaluation with the time and space arguments allowed to vary stays continuous off the diagonal. -/
public theorem continuousAt_orderedValue (L : Landscape) {s t : ℝ} (hst : s < t) (x y : Plane) :
    ContinuousAt (fun p : (ℝ × ℝ) × (Plane × Plane) =>
      orderedValue L p.1.1 p.1.2 p.2.1 p.2.2) ((s,t), (x,y)) := by
  let D : Set ((ℝ × ℝ) × (Plane × Plane)) := {p | p.1.1 < p.1.2}
  have hD : IsOpen D := isOpen_lt continuous_fst.fst continuous_fst.snd
  apply ContinuousWithinAt.continuousAt _ (hD.mem_nhds hst)
  refine (show ContinuousOn (fun p : (ℝ × ℝ) × (Plane × Plane) =>
    orderedValue L p.1.1 p.1.2 p.2.1 p.2.2) D from ?_).continuousWithinAt
      (show ((s,t), (x,y)) ∈ D from hst)
  apply continuousOn_iff_continuous_domRestrict.2
  let f : D → OrderedTimes × (Plane × Plane) := fun p => (⟨p.1.1,p.2⟩,p.1.2)
  have hc : Continuous f :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  have he : D.domRestrict (fun p => orderedValue L p.1.1 p.1.2 p.2.1 p.2.2) = L ∘ f := by
    funext p
    have hp : p.1.1.1 < p.1.1.2 := p.2
    exact dite_eq_left hp
  rw [he]
  exact L.continuous.comp hc

/-- Pass to a limit of ordered evaluations with any of the four arguments varying. -/
public theorem orderedValue_tendsto {ι : Type*} {l : Filter ι} (L : Landscape)
    {s t : ι → ℝ} {a b : ℝ} (hab : a < b)
    {x y : ι → Plane} {p q : Plane}
    (hs : Tendsto s l (𝓝 a)) (ht : Tendsto t l (𝓝 b))
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    Tendsto (fun n => orderedValue L (s n) (t n) (x n) (y n)) l
      (𝓝 (landscapeValue L a b hab p q)) := by
  have h := (continuousAt_orderedValue L hab p q).tendsto.comp
    ((hs.prodMk_nhds ht).prodMk_nhds (hx.prodMk_nhds hy))
  change Tendsto (fun n => orderedValue L (s n) (t n) (x n) (y n)) l
      (𝓝 (orderedValue L a b p q)) at h
  simpa only [orderedValue, dite_eq_left hab] using h

/-- Every time has a sequence of rational approximations. -/
public theorem rational_time_approx (t : ℝ) :
    ∃ r : ℕ → ℚ, Tendsto (fun n => (r n : ℝ)) atTop (𝓝 t) := by
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp
    (Rat.denseRange_cast t)
  choose r hr using hf
  exact ⟨r, hlim.congr fun n => (hr n).symm⟩

/-- The fixed-time result supplies composition simultaneously on any countable family of times. -/
public theorem ae_countable_composition
    (h2 : strong_limit_exists_and_fixed_time_properties.Stmt)
    {η : Mollifier} {Cw : ℝ} (hw : 1 ≤ Cw)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hZ : IsStrongLimit η Cw P Z)
    {ι : Type*} [Countable ι] (f : ι → ℝ) :
    ∀ᵐ ω ∂P, ∀ i j k : ι, ∀ hij : f i < f j, ∀ hjk : f j < f k,
      HasMaxCompositionAt (Z ω).1 (f i) (f j) (f k) hij hjk := by
  have h := ((h2 η Cw hw).2 Ω P Z hZ).2.1
  simp only [ae_all_iff]
  exact fun i j k hij hjk => h (f i) (f j) (f k) hij hjk

/-- Rational composition and continuity imply the superadditivity inequality at real times. -/
public theorem superadditivity_of_rational {L : Landscape}
    (h : ∀ i j k : ℚ, ∀ hij : (i : ℝ) < j, ∀ hjk : (j : ℝ) < k,
      HasMaxCompositionAt L i j k hij hjk)
    (s u t : ℝ) (hsu : s < u) (hut : u < t) (x z y : Plane) :
    landscapeValue L s u hsu x z + landscapeValue L u t hut z y ≤
      landscapeValue L s t (hsu.trans hut) x y := by
  obtain ⟨ss, hs⟩ := rational_time_approx s
  obtain ⟨uu, hu⟩ := rational_time_approx u
  obtain ⟨tt, ht⟩ := rational_time_approx t
  exact le_of_tendsto_of_tendsto
    ((orderedValue_tendsto L hsu hs hu tendsto_const_nhds tendsto_const_nhds).add
      (orderedValue_tendsto L hut hu ht tendsto_const_nhds tendsto_const_nhds))
    (orderedValue_tendsto L (hsu.trans hut) hs ht tendsto_const_nhds tendsto_const_nhds)
    (by
      filter_upwards [hs.eventually_lt hu hsu, hu.eventually_lt ht hut] with n hn hm
      simpa only [orderedValue, dite_eq_left hn, dite_eq_left hm, dite_eq_left (hn.trans hm)] using
        (h (ss n) (uu n) (tt n) hn hm x y).1 z)

end KPZ.WindowProof
