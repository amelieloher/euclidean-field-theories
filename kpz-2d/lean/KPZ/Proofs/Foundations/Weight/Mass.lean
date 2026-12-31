module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Split.Transform
import KPZ.Proofs.Foundations.Weight.Isometry
import KPZ.Proofs.Foundations.Weight.Profile
import KPZ.Proofs.Foundations.Weight.Transport
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps

/-!
# Masses and sampled laws under the three maps

Section 8.3. `WeightTransform` (pull-back of the profile) gives the identity of the
weights, `BridgeTransform` the identity of the bridges, and `Transport` the change of variables for
masses and sampled laws.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.WeightAux

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {ξ : NoiseSpace l → Ω → ℝ} {I : Set ℝ} {s t : ℝ}

theorem measurable_shiftPath (s₀ : ℝ) (g : C(ℝ, Plane)) (a b : ℝ) :
    Measurable fun X : Path => Path.clamp a b (X.shift s₀ g) :=
  ContinuousMap.measurable_iff_eval.2 fun u => by
    change Measurable fun X : Path => X (max a (min b u) - s₀) + g (max a (min b u) - s₀)
    exact (ContinuousMap.measurable_eval _).add measurable_const

theorem measurable_reversePath : Measurable Path.reverse :=
  ContinuousMap.measurable_iff_eval.2 fun u => ContinuousMap.measurable_eval (-u)

theorem measurable_unitPath (a : ℝ) : Measurable (Path.unitChange a) :=
  ContinuousMap.measurable_iff_eval.2 fun u => by
    change Measurable fun X : Path => a⁻¹ • X (a ^ 2 * u)
    exact (measurable_const_smul a⁻¹).comp (ContinuousMap.measurable_eval (a ^ 2 * u))

theorem mass_shift (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    (hI : MeasurableSet I) (hst : s < t)
    (P : Measure Ω) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] {G : Path → ℝ≥0∞}
    (hG : Measurable G) (s₀ : ℝ) (z α : Plane) :
    let g : C(ℝ, Plane) := ⟨fun r => z + r • α, by fun_prop⟩
    let T : Path → Path := fun X => Path.clamp (s + s₀) (t + s₀) (X.shift s₀ g)
    let ξ' := mapNoise (l' := l) (spaceTimeShift l s₀ g) 1 ξ
    let I' := (fun ρ => ρ - s₀) ⁻¹' I
    let ν' := ν.map fun p : Plane × Plane => (p.1 + g s, p.2 + g t)
    pathMass η d v ξ' I' (s + s₀) (t + s₀) ν' G = pathMass η d v ξ I s t ν (G ∘ T) ∧
    pathSampledLaw η d v P ξ' I' (s + s₀) (t + s₀) ν' G =
      (pathSampledLaw η d v P ξ I s t ν (G ∘ T)).map (Prod.map id T) := by
  intro g T ξ' I' ν'
  have hmaps := (spaceTimeMaps l hl).1 s₀ g g.continuous.measurable
  have hξ' : Measurable (Function.uncurry ξ') :=
    measurable_mapNoise hmaps.1 one_ne_zero (by rw [hmaps.2]; simp) hξ
  have hI' : MeasurableSet I' := measurable_sub_const s₀ hI
  have he : Measurable fun p : Plane × Plane => (p.1 + g s, p.2 + g t) := by fun_prop
  have hT : Measurable T := measurable_shiftPath s₀ g _ _
  have hb : ∀ w : Plane × Plane, (bridge s t w.1 w.2).map T =
      bridge (s + s₀) (t + s₀) (w.1 + g s) (w.2 + g t) := by
    intro w
    rw [(bridgeTransform s t hst w.1 w.2).1 s₀ z α]
    simp only [g, ContinuousMap.coe_mk, add_assoc]
  have hw : ∀ (X : Path) (ω : Ω), weight η d v ξ' (I' ∩ Set.Icc (s + s₀) (t + s₀)) (T X) ω =
      weight η d v ξ (I ∩ Set.Icc s t) X ω := by
    intro X ω
    have hset : I' ∩ Set.Icc (s + s₀) (t + s₀) = (fun ρ => ρ - s₀) ⁻¹' (I ∩ Set.Icc s t) := by
      ext r
      simp only [I', Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, and_congr_right_iff]
      intro _
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset, weight_congr η d v ξ' (Y := X.shift s₀ g) ?_ ω]
    · exact weight_shift η ξ ω hd hv hl (hI.inter measurableSet_Icc)
        ((Metric.isBounded_Icc s t).subset Set.inter_subset_right) X s₀ g
    · intro r hr
      have hr' : r ∈ Set.Icc (s + s₀) (t + s₀) := by
        have h := (show r - s₀ ∈ Set.Icc s t from hr.2)
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [T, Path.clamp, ContinuousMap.coe_mk]
      rw [min_eq_right hr'.2, max_eq_right hr'.1]
  exact ⟨funext fun ω => pathMass_transport hd hv hl hξ' hI' he hT hb hw ν hG ω,
    pathSampledLaw_transport hd hv hl hξ' hI' he hT hb hw P ν hG⟩

theorem mass_reverse (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (hI : MeasurableSet I) (hst : s < t)
    (P : Measure Ω) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] {G : Path → ℝ≥0∞}
    (hG : Measurable G) :
    let ξ' := mapNoise (l' := l) spaceTimeReversal 1 ξ
    let ν' := ν.map Prod.swap
    pathMass η d v ξ' (Neg.neg ⁻¹' I) (-t) (-s) ν' G =
      pathMass η d v ξ I s t ν (G ∘ Path.reverse) ∧
    pathSampledLaw η d v P ξ' (Neg.neg ⁻¹' I) (-t) (-s) ν' G =
      (pathSampledLaw η d v P ξ I s t ν (G ∘ Path.reverse)).map (Prod.map id Path.reverse) := by
  intro ξ' ν'
  have hmaps := (spaceTimeMaps l hl).2.1
  have hξ' : Measurable (Function.uncurry ξ') :=
    measurable_mapNoise hmaps.1 one_ne_zero (by rw [hmaps.2]; simp) hξ
  have hI' : MeasurableSet (Neg.neg ⁻¹' I) := measurable_neg hI
  have hb : ∀ w : Plane × Plane, (bridge s t w.1 w.2).map Path.reverse =
      bridge (-t) (-s) (Prod.swap w).1 (Prod.swap w).2 :=
    fun w => (bridgeTransform s t hst w.1 w.2).2.1
  have hw : ∀ (X : Path) (ω : Ω), weight η d v ξ' (Neg.neg ⁻¹' I ∩ Set.Icc (-t) (-s))
      (Path.reverse X) ω = weight η d v ξ (I ∩ Set.Icc s t) X ω := by
    intro X ω
    have hset : Neg.neg ⁻¹' I ∩ Set.Icc (-t) (-s) = Neg.neg ⁻¹' (I ∩ Set.Icc s t) := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, and_congr_right_iff]
      intro _
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset]
    exact weight_reverse η ξ ω hd hv hl (hI.inter measurableSet_Icc)
      ((Metric.isBounded_Icc s t).subset Set.inter_subset_right) X
  exact ⟨funext fun ω => pathMass_transport hd hv hl hξ' hI' measurable_swap measurable_reversePath
      hb hw ν hG ω,
    pathSampledLaw_transport hd hv hl hξ' hI' measurable_swap measurable_reversePath hb hw P ν hG⟩

theorem mass_unit {a : ℝ} (ha : 0 < a) (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (hI : MeasurableSet I) (hst : s < t)
    (P : Measure Ω) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] {G : Path → ℝ≥0∞}
    (hG : Measurable G) :
    let ξ' := mapNoise (l' := l / ENNReal.ofReal a) (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
    let I' := (fun ρ => a ^ 2 * ρ) ⁻¹' I
    let ν' := ν.map fun p : Plane × Plane => (a⁻¹ • p.1, a⁻¹ • p.2)
    pathMass η (d / a) v ξ' I' (s / a ^ 2) (t / a ^ 2) ν' G =
      pathMass η d v ξ I s t ν (G ∘ Path.unitChange a) ∧
    pathSampledLaw η (d / a) v P ξ' I' (s / a ^ 2) (t / a ^ 2) ν' G =
      (pathSampledLaw η d v P ξ I s t ν (G ∘ Path.unitChange a)).map
        (Prod.map id (Path.unitChange a)) := by
  intro ξ' I' ν'
  have hmaps := (spaceTimeMaps l hl).2.2 a ha
  have hl' : 0 < l / ENNReal.ofReal a := ENNReal.div_pos hl.ne' ENNReal.ofReal_ne_top
  have hξ' : Measurable (Function.uncurry ξ') :=
    measurable_mapNoise hmaps.1 (by positivity) hmaps.2 hξ
  have hI' : MeasurableSet I' := (measurable_const_mul _) hI
  have he : Measurable fun p : Plane × Plane => (a⁻¹ • p.1, a⁻¹ • p.2) := by fun_prop
  have hb : ∀ w : Plane × Plane, (bridge s t w.1 w.2).map (Path.unitChange a) =
      bridge (s / a ^ 2) (t / a ^ 2) (a⁻¹ • w.1) (a⁻¹ • w.2) :=
    fun w => (bridgeTransform s t hst w.1 w.2).2.2 a ha
  have hw : ∀ (X : Path) (ω : Ω), weight η (d / a) v ξ' (I' ∩ Set.Icc (s / a ^ 2) (t / a ^ 2))
      (Path.unitChange a X) ω = weight η d v ξ (I ∩ Set.Icc s t) X ω := by
    intro X ω
    have ha2 : 0 < a ^ 2 := by positivity
    have hset : I' ∩ Set.Icc (s / a ^ 2) (t / a ^ 2) =
        (fun ρ => a ^ 2 * ρ) ⁻¹' (I ∩ Set.Icc s t) := by
      ext r
      simp only [I', Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, and_congr_right_iff]
      intro _
      rw [div_le_iff₀ ha2, le_div_iff₀ ha2, mul_comm r]
    rw [hset]
    exact weight_unit η ξ ω ha hd hv hl (hI.inter measurableSet_Icc)
      ((Metric.isBounded_Icc s t).subset Set.inter_subset_right) X
  exact ⟨funext fun ω => pathMass_transport (div_pos hd ha) hv hl' hξ' hI' he (measurable_unitPath a)
      hb hw ν hG ω,
    pathSampledLaw_transport (div_pos hd ha) hv hl' hξ' hI' he (measurable_unitPath a) hb hw P ν hG⟩

end KPZ.WeightAux
