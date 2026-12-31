module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The three-fold splitting of a product of measures (helper of SiteRP)

For predicates `pU`, `pV`, `pW` on a finite type `E` which partition it, `glue` builds a field on `E` from
fields on the three subtypes, and the product of the three product measures is mapped onto the product
measure on `E`.
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open MeasureTheory Set

variable {E G : Type} [Fintype E] [MeasurableSpace G]

/-- The field on `E` with the values `u` on `pU`, `v` on `pV` and `w` elsewhere (on `pW`). -/
def glue (pU pV pW : E → Prop) [DecidablePred pU] [DecidablePred pV] (hW : ∀ e, ¬ pU e → ¬ pV e → pW e) (u : {e // pU e} → G)
    (v : {e // pV e} → G) (w : {e // pW e} → G) : E → G :=
  fun e => if h : pU e then u ⟨e, h⟩ else if h' : pV e then v ⟨e, h'⟩ else w ⟨e, hW e h h'⟩

omit [Fintype E] [MeasurableSpace G] in
theorem glue_U (pU pV pW : E → Prop) [DecidablePred pU] [DecidablePred pV] (hW : ∀ e, ¬ pU e → ¬ pV e → pW e)
    (u : {e // pU e} → G) (v : {e // pV e} → G) (w : {e // pW e} → G) (e : E) (h : pU e) :
    glue pU pV pW hW u v w e = u ⟨e, h⟩ := dif_pos h

omit [Fintype E] [MeasurableSpace G] in
theorem glue_V (pU pV pW : E → Prop) [DecidablePred pU] [DecidablePred pV] (hW : ∀ e, ¬ pU e → ¬ pV e → pW e)
    (u : {e // pU e} → G) (v : {e // pV e} → G) (w : {e // pW e} → G) (e : E) (h : ¬ pU e)
    (h' : pV e) : glue pU pV pW hW u v w e = v ⟨e, h'⟩ := by
  simp only [glue, dif_neg h, dif_pos h']

omit [Fintype E] [MeasurableSpace G] in
theorem glue_W (pU pV pW : E → Prop) [DecidablePred pU] [DecidablePred pV] (hW : ∀ e, ¬ pU e → ¬ pV e → pW e)
    (u : {e // pU e} → G) (v : {e // pV e} → G) (w : {e // pW e} → G) (e : E) (h : ¬ pU e)
    (h' : ¬ pV e) : glue pU pV pW hW u v w e = w ⟨e, hW e h h'⟩ := by
  simp only [glue, dif_neg h, dif_neg h']

omit [Fintype E] in
theorem measurable_glue (pU pV pW : E → Prop) [DecidablePred pU] [DecidablePred pV] (hW : ∀ e, ¬ pU e → ¬ pV e → pW e) :
    Measurable fun x : ({e // pW e} → G) × (({e // pU e} → G) × ({e // pV e} → G)) =>
      glue pU pV pW hW x.2.1 x.2.2 x.1 := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : pU e
  · simp only [glue, h, dite_true]
    exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · by_cases h' : pV e
    · simp only [glue, h, h', dite_true, dite_false]
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    · simp only [glue, h, h', dite_false]
      exact (measurable_pi_apply _).comp measurable_fst

theorem glue_map (pU pV pW : E → Prop) [DecidablePred pU] [DecidablePred pV] [DecidablePred pW] (hW : ∀ e, ¬ pU e → ¬ pV e → pW e)
    (hUV : ∀ e, pU e → ¬ pV e) (hUW : ∀ e, pU e → ¬ pW e) (hVW : ∀ e, pV e → ¬ pW e)
    (ν : Measure G) [SigmaFinite ν] :
    (((Measure.pi fun _ : {e // pW e} => ν).prod
        ((Measure.pi fun _ : {e // pU e} => ν).prod (Measure.pi fun _ : {e // pV e} => ν))).map
      fun x => glue pU pV pW hW x.2.1 x.2.2 x.1) = Measure.pi fun _ : E => ν := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_glue pU pV pW hW) (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : ({e // pW e} → G) × (({e // pU e} → G) × ({e // pV e} → G)) =>
      glue pU pV pW hW x.2.1 x.2.2 x.1) ⁻¹' (Set.pi univ s) =
      (Set.pi univ fun e : {e // pW e} => s e.1) ×ˢ
        ((Set.pi univ fun e : {e // pU e} => s e.1) ×ˢ (Set.pi univ fun e : {e // pV e} => s e.1)) := by
    ext ⟨w, u, v⟩
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have := h e.1
        simpa [glue, dif_neg (fun hu => hUW _ hu e.2), dif_neg (fun hv => hVW _ hv e.2)] using this
      · have := h e.1
        simpa [glue, dif_pos e.2] using this
      · have := h e.1
        simpa [glue, dif_neg (fun hu => hUV _ hu e.2), dif_pos e.2] using this
    · rintro ⟨h1, h2, h3⟩ e
      by_cases hu : pU e
      · simpa [glue, dif_pos hu] using h2 ⟨e, hu⟩
      · by_cases hv : pV e
        · simpa [glue, dif_neg hu, dif_pos hv] using h3 ⟨e, hv⟩
        · simpa [glue, dif_neg hu, dif_neg hv] using h1 ⟨e, hW e hu hv⟩
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have e1 := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset E) pU
    (fun e => ν (s e))
  have e2 := Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun e => ¬ pU e) pV
    (fun e => ν (s e))
  rw [← e1, ← e2]
  rw [Finset.filter_filter, Finset.filter_filter]
  have hV : (Finset.univ.filter fun e => ¬ pU e ∧ pV e) = Finset.univ.filter pV := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun hu => hUV e hu h, h⟩⟩
  have hW' : (Finset.univ.filter fun e => ¬ pU e ∧ ¬ pV e) = Finset.univ.filter pW := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hW e h.1 h.2, fun h => ⟨fun hu => hUW e hu h, fun hv => hVW e hv h⟩⟩
  rw [hV, hW']
  rw [← Finset.prod_subtype (Finset.univ.filter pU) (p := pU) (by simp) (fun e => ν (s e)),
    ← Finset.prod_subtype (Finset.univ.filter pV) (p := pV) (by simp) (fun e => ν (s e)),
    ← Finset.prod_subtype (Finset.univ.filter pW) (p := pW) (by simp) (fun e => ν (s e))]
  ring

end YMFlow.M1.SiteRP
