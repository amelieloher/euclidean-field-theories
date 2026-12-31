module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Independence.Isometry
import KPZ.Proofs.Foundations.Profile.PathProfile

/-!
# Weights of split active sets

Facts about `pathProfile` and `weight` used for Chapman–Kolmogorov: the profile depends on the
path only through the times of the active set (so on `Path.clamp a b X` when the set lies in
`[a, b]`), it does not see a null set of times, and the weight of a disjoint union of active sets
is the product of the weights almost surely, for each fixed path (the noise is additive almost
surely).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.Additivity

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}

/-- The profile depends on the profile function only. -/
theorem profile_eq_of_fun_eq {A A' : Set ℝ} {X X' : Path}
    (h : KPZ.pathProfileFun η d v l A X = KPZ.pathProfileFun η d v l A' X') :
    KPZ.pathProfile η d v l A X = KPZ.pathProfile η d v l A' X' := by
  unfold KPZ.pathProfile
  rw [h]

/-- The profile function of a set of times inside `[a, b]` sees the path through its clamp. -/
theorem pathProfileFun_clamp {a b : ℝ} {A : Set ℝ} (hA : A ⊆ Set.Icc a b) (X : Path) :
    KPZ.pathProfileFun η d v l A (Path.clamp a b X) = KPZ.pathProfileFun η d v l A X := by
  funext p
  by_cases hp : p.1 ∈ A
  · have hc : Path.clamp a b X p.1 = X p.1 := by
      change X (max a (min b p.1)) = _
      rw [min_eq_right (hA hp).2, max_eq_right (hA hp).1]
    simp only [KPZ.pathProfileFun, hc]
  · simp [KPZ.pathProfileFun, hp]

/-- Weights of a set of times inside `[a, b]` only see the clamped path. -/
theorem weight_clamp {Ω : Type*} {ξ : NoiseSpace l → Ω → ℝ} {a b : ℝ} {A : Set ℝ}
    (hA : A ⊆ Set.Icc a b) (X : Path) (ω : Ω) :
    weight η d v ξ A (Path.clamp a b X) ω = weight η d v ξ A X ω := by
  unfold weight
  rw [profile_eq_of_fun_eq η (pathProfileFun_clamp η hA X)]

/-- Sets of times that agree almost everywhere have the same profile. -/
theorem profile_eq_of_ae (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {A A' : Set ℝ}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (hf : volume A < ⊤) (hf' : volume A' < ⊤)
    (h : A =ᵐ[volume] A') (X : Path) :
    KPZ.pathProfile η d v l A X = KPZ.pathProfile η d v l A' X := by
  have h1 := (_root_.KPZ.Foundations.pathProfile η d v l hd hv hl A hA hf).1 X
  have h2 := (_root_.KPZ.Foundations.pathProfile η d v l hd hv hl A' hA' hf').1 X
  have hae : KPZ.pathProfileFun η d v l A X =ᵐ[spaceTimeMeasure l]
      KPZ.pathProfileFun η d v l A' X := by
    have h3 : ∀ᵐ r ∂(volume : Measure ℝ), (r ∈ A ↔ r ∈ A') :=
      h.mono fun r hr => eq_iff_iff.1 hr
    have h4 : ∀ᵐ p ∂(volume : Measure (ℝ × Plane)), (p.1 ∈ A ↔ p.1 ∈ A') :=
      Measure.quasiMeasurePreserving_fst.ae h3
    filter_upwards [ae_restrict_of_ae (μ := volume) (s := Set.univ ×ˢ cell l) h4] with p hp
    by_cases h1 : p.1 ∈ A
    · simp [KPZ.pathProfileFun, h1, hp.1 h1]
    · have h2 : p.1 ∉ A' := fun h => h1 (hp.2 h)
      simp [KPZ.pathProfileFun, h1, h2]
  unfold KPZ.pathProfile
  simp only [h1, h2, ↓reduceDIte]
  exact MemLp.toLp_congr h1 h2 hae

/-- Weights of sets of times that agree almost everywhere agree. -/
theorem weight_eq_of_ae {Ω : Type*} {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hf : volume A < ⊤) (hf' : volume A' < ⊤) (h : A =ᵐ[volume] A') (X : Path) (ω : Ω) :
    weight η d v ξ A X ω = weight η d v ξ A' X ω := by
  unfold weight
  rw [profile_eq_of_ae η hd hv hl hA hA' hf hf' h X, measure_congr h]

/-- The weight of a disjoint union of active sets is the product of the weights, almost surely,
for each fixed path. -/
theorem weight_union_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hfA : volume A < ⊤)
    (hfB : volume B < ⊤) (hAB : Disjoint A B) (X : Path) :
    ∀ᵐ ω ∂P, weight η d v ξ (A ∪ B) X ω = weight η d v ξ A X ω * weight η d v ξ B X ω := by
  have hadd := (_root_.KPZ.Foundations.pathProfile η d v l hd hv hl A hA hfA).2.2.2.1 B hB hfB
    hAB X
  filter_upwards [NoiseGen.noise_add_ae hξ (KPZ.pathProfile η d v l A X)
    (KPZ.pathProfile η d v l B X)] with ω h
  unfold weight
  rw [hadd, h, measure_union hAB hB, ENNReal.toReal_add hfA.ne hfB.ne, ← Real.exp_add]
  congr 1
  ring

end KPZ.Foundations.Additivity
