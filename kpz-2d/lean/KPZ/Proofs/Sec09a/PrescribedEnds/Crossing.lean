module

public import KPZ.Proofs.Sec09a.PrescribedEnds.Splice
public import KPZ.Proofs.Sec09a.PrescribedEnds.Arithmetic
import KPZ.Proofs.Sec09a.PrescribedEnds.Redraw
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct

/-!
# The crossing after redrawing and translating

At fixed cut and square indices, translate by the affine interpolation of the
negative centres, and shift the crossing to start at the first new cut.
The law of its splice has the entropy bound of the proof of Lemma 9.6.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

public abbrev EndIndices := (Fin 2 → ℤ) × (Fin 2 → ℤ)

private noncomputable def slope (i : ℕ) (a b : ℝ) (m : EndIndices) : Plane :=
  (b - a)⁻¹ • (squareCentre i m.1 - squareCentre i m.2)

private noncomputable def intercept (i : ℕ) (a b : ℝ) (m : EndIndices) : Plane :=
  -squareCentre i m.1 - a • slope i a b m

private noncomputable def centring (i : ℕ) (a b : ℝ) (m : EndIndices) : C(ℝ, Plane) :=
  affineShear (intercept i a b m) (slope i a b m)

private theorem centring_left (i : ℕ) (a b : ℝ) (m : EndIndices) :
    centring i a b m a = -squareCentre i m.1 := by
  change -squareCentre i m.1 - a • slope i a b m + a • slope i a b m = _
  exact sub_add_cancel _ _

private theorem centring_right (i : ℕ) {a b : ℝ} (hab : a < b) (m : EndIndices) :
    centring i a b m b = -squareCentre i m.2 := by
  change -squareCentre i m.1 - a • slope i a b m + b • slope i a b m = _
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul, slope, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_smul]
  abel

/-- The transformation sending the crossing to the central slab. -/
public noncomputable def crossingMap (i : ℕ) (a b u : ℝ) (m : EndIndices) :
    ℝ × Plane → ℝ × Plane :=
  spaceTimeShift ⊤ (u - a) (centring i a b m)

public theorem crossing_preserving (i : ℕ) (a b u : ℝ) (m : EndIndices) :
    MeasurePreserving (crossingMap i a b u m) (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤) := by
  have h := (spaceTimeMaps ⊤ (by simp)).1 (u - a) (centring i a b m)
    (centring i a b m).continuous.measurable
  exact ⟨h.1, h.2⟩

private theorem crossing_preimage (i : ℕ) (a b u : ℝ) (m : EndIndices) :
    crossingMap i a b u m ⁻¹' timeSlab u (u + (b - a)) = timeSlab a b := by
  ext p
  change (u ≤ p.1 + (u - a) ∧ p.1 + (u - a) ≤ u + (b - a)) ∧ p.2 ∈ univ ↔
    (a ≤ p.1 ∧ p.1 ≤ b) ∧ p.2 ∈ univ
  simp only [mem_univ, and_true]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure B} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {ξ' : NoiseSpace ⊤ → B → ℝ}

@[expose] public noncomputable def crossingSplice (i : ℕ) (a b u : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (ξ' : NoiseSpace ⊤ → B → ℝ) (m : EndIndices) :
    NoiseSpace ⊤ → (Ω × B) → ℝ :=
  splicedNoise (crossingMap i a b u m) (timeSlab u (u + (b - a))) ξ ξ'

public theorem regular_crossingSplice (i : ℕ) (a b u : ℝ) (m : EndIndices)
    (hξ : IsRegularWhiteNoise ⊤ ξ μ) (hξ' : IsRegularWhiteNoise ⊤ ξ' P) :
    IsRegularWhiteNoise ⊤ (crossingSplice i a b u ξ ξ' m) (μ.prod P) :=
  regular_splicedNoise (crossing_preserving i a b u m) (measurable_timeSlab _ _) hξ hξ'

omit [MeasurableSpace Ω] [MeasurableSpace B] in
private theorem config_crossingSplice (i : ℕ) (a b u : ℝ) (m : EndIndices) (p : Ω × B) :
    noiseConfig (crossingSplice i a b u ξ ξ' m) p =
      blendNoise (crossingMap i a b u m) (timeSlab u (u + (b - a))) ξ'
        (slabConfig ξ (timeSlab a b) p.1, p.2) := by
  have h := config_splicedNoise (crossing_preserving i a b u m) (measurable_timeSlab u (u + (b - a)))
    ξ ξ' p
  rwa [crossing_preimage] at h

public theorem measurable_crossingSplice (i : ℕ) (a b u : ℝ)
    (hξ : IsRegularWhiteNoise ⊤ ξ μ) (hξ' : IsRegularWhiteNoise ⊤ ξ' P)
    {idx : Ω → EndIndices} (hi : Measurable idx) :
    Measurable (fun p : Ω × B => noiseConfig (crossingSplice i a b u ξ ξ' (idx p.1)) p) := by
  have hpiece (m : EndIndices) :
      Measurable (noiseConfig (crossingSplice i a b u ξ ξ' m)) :=
    measurable_config (regular_crossingSplice i a b u m hξ hξ').measurable_uncurry
  let f (p : EndIndices × (Ω × B)) := noiseConfig (crossingSplice i a b u ξ ξ' p.1) p.2
  have hm : Measurable f := measurable_from_prod_countable_right (f := f) hpiece
  change Measurable (f ∘ fun p : Ω × B => (idx p.1, p))
  exact hm.comp ((hi.comp measurable_fst).prodMk measurable_id)

/-- The configuration seen with the actual indices has the entropy bound of the redraw. -/
public theorem klDiv_crossingSplice (i : ℕ) (a b u : ℝ)
    (hξ : IsRegularWhiteNoise ⊤ ξ μ) (hξ' : IsRegularWhiteNoise ⊤ ξ' P)
    {idx : Ω → EndIndices} (hi : Measurable idx) :
    klDiv ((μ.prod P).map (fun p : Ω × B => noiseConfig
      (crossingSplice i a b u ξ ξ' (idx p.1)) p)) (P.map (noiseConfig ξ')) ≤
      condMutualInfo μ idx (noiseSigma ξ (timeSlab a b)) (noiseSigma ξ (timeSlab 0 a)) := by
  let f (m : EndIndices) := blendNoise (crossingMap i a b u m) (timeSlab u (u + (b - a))) ξ'
  have hf (m : EndIndices) : Measurable (f m) :=
    measurable_blendNoise hξ'.measurable_uncurry _ _
  have law (m : EndIndices) : ((μ.map (slabConfig ξ (timeSlab a b))).prod P).map (f m) =
      P.map (noiseConfig ξ') := by
    have h := law_blendNoise (crossing_preserving i a b u m) (measurable_timeSlab u (u + (b - a)))
      hξ hξ'
    rwa [crossing_preimage] at h
  have hp := klDiv_map_redraw hi
    (measurable_slabConfig hξ.measurable_uncurry (timeSlab a b))
    (measurable_slabConfig hξ.measurable_uncurry (timeSlab 0 a))
    (indep_past_crossing hξ.toIsWhiteNoise a b) hf (P.map (noiseConfig ξ')) law
  rw [comap_slabConfig (measurable_timeSlab a b), comap_slabConfig (measurable_timeSlab 0 a)] at hp
  convert hp using 3
  funext p
  exact config_crossingSplice i a b u (idx p.1) p

/-- Middle-piece height transport holds for every endpoint pair at a fixed pair of indices. -/
public theorem ae_crossing_middle (i : ℕ) {a b : ℝ} (u : ℝ) (hab : a + 2 ≤ b) (m : EndIndices)
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsRegularWhiteNoise ⊤ ξ μ) (hξ' : IsRegularWhiteNoise ⊤ ξ' P) :
    ∀ᵐ p ∂(μ.prod P), ∀ x y, twoEndedHeight η d v (crossingSplice i a b u ξ ξ' m)
      u (u + (b - a)) (x - squareCentre i m.1) (y - squareCentre i m.2) p =
      twoEndedHeight η d v (fun h (p : Ω × B) => ξ h p.1) a b x y p := by
  let R := timeSlab u (u + (b - a))
  let χ : NoiseSpace ⊤ → (Ω × B) → ℝ := fun h p => ξ h p.1
  let χ' : NoiseSpace ⊤ → (Ω × B) → ℝ := fun h p => ξ' h p.2
  let ζ := mapNoise (l' := ⊤) (crossingMap i a b u m) 1 χ
  have hχ : IsRegularWhiteNoise ⊤ χ (μ.prod P) := hξ.comp_measurePreserving measurePreserving_fst
  have hχ' : IsRegularWhiteNoise ⊤ χ' (μ.prod P) := hξ'.comp_measurePreserving measurePreserving_snd
  have hζ := white_shear (crossing_preserving i a b u m) hχ
  have hS : Icc (u + 1) (u + (b - a) - 1) ×ˢ (univ : Set Plane) ⊆ R :=
    fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hs : ∀ f : NoiseSpace ⊤, (∀ᵐ p ∂spaceTimeMeasure ⊤, p ∉ R → f p = 0) →
      crossingSplice i a b u ξ ξ' m f =ᵐ[μ.prod P] ζ f :=
    fun _ hf => ae_resample_eq_left (χ := ζ) hχ'.toIsWhiteNoise (measurable_timeSlab _ _) hf
  have he := ae_height_eq_of_supported (η := η) (a := u) (b := u + (b - a)) hd hv le_top
    (by linarith) (regular_crossingSplice i a b u m hξ hξ').toIsWhiteNoise hζ.toIsWhiteNoise hS hs
  have hl : a + (u - a) = u := by ring
  have hr : b + (u - a) = u + (b - a) := by ring
  filter_upwards [he] with p hp x y
  rw [hp]
  have hs' := shifted_height (η := η) hd hv (by simp : (0 : ℝ≥0∞) < ⊤) hχ.toIsWhiteNoise
    (intercept i a b m) (slope i a b m) (u - a) a b (by linarith) x y p
  change twoEndedHeight η d v ζ (a + (u - a)) (b + (u - a))
    (x + centring i a b m a) (y + centring i a b m b) p = _ at hs'
  rw [hl, hr, centring_left, centring_right i (by linarith : a < b), ← sub_eq_add_neg,
    ← sub_eq_add_neg] at hs'
  exact hs'

end KPZ.PrescribedEnds
