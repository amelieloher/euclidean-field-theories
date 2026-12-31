module

public import KPZ.Statements.Foundations.Transform
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Weight

/-!
# Invariance of the two-ended field under shear translation, time shift and time reversal

Proof of `KPZ.Foundations.TwoEndedInvariance.Stmt` (Section 8.3). By `MassTransform`
with a Dirac end point law and `G = 1`, the two-ended mass of the image noise at the transformed
parameters equals the two-ended mass of the noise, at every sample point. The image noise is a white
noise (`MapNoise`, `SpaceTimeMaps`), so `TwoEndedLaw` compares the two fields.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

open Classical in
private theorem height_eq_of_mass {η : Mollifier} {d v : ℝ} {l l' : ℝ≥0∞} {Ω : Type*}
    [MeasurableSpace Ω] {ξ' : NoiseSpace l' → Ω → ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    {s' t' s t : ℝ} (e : Plane × Plane ≃ Plane × Plane)
    (h : ∀ (a b : Plane) (ω : Ω), twoEndedMass η d v ξ' s' t' (e (a, b)).1 (e (a, b)).2 ω =
      twoEndedMass η d v ξ s t a b ω) (x y : Plane) (ω : Ω) :
    twoEndedHeight η d v ξ' s' t' (e (x, y)).1 (e (x, y)).2 ω =
      twoEndedHeight η d v ξ s t x y ω := by
  have hiff : (∀ a b, twoEndedMass η d v ξ' s' t' a b ω ≠ ⊤) ↔
      ∀ a b, twoEndedMass η d v ξ s t a b ω ≠ ⊤ := by
    refine ⟨fun H a b => ?_, fun H a b => ?_⟩
    · rw [← h a b ω]
      exact H _ _
    · obtain ⟨p, hp⟩ := e.surjective (a, b)
      have := h p.1 p.2 ω
      simp only [Prod.mk.eta, hp] at this
      rw [this]
      exact H _ _
  unfold twoEndedHeight
  rw [h]
  exact if_congr hiff rfl rfl

/-- The shear translation `r ↦ z + r α`. -/
private abbrev shear (z α : Plane) : C(ℝ, Plane) := ⟨fun r => z + r • α, by fun_prop⟩

private theorem shift_mass {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : Measurable (Function.uncurry ξ)) (z α : Plane) (s₀ s t : ℝ) (hst : s < t) (a b : Plane)
    (ω : Ω) :
    twoEndedMass η d v (mapNoise (l' := l) (spaceTimeShift l s₀ (shear z α)) 1 ξ) (s + s₀) (t + s₀)
      (a + z + s • α) (b + z + t • α) ω = twoEndedMass η d v ξ s t a b ω := by
  have h1 := congrFun ((massTransform η d v l hd hv hl Ω P ξ hξ (Set.Icc (s + 1) (t - 1))
    measurableSet_Icc (Metric.isBounded_Icc _ _) s t hst (Kernel.const Ω (Measure.dirac (a, b)))
    inferInstance 1 measurable_const).1 s₀ z α).1 ω
  have hf : Measurable fun p : Plane × Plane => (p.1 + shear z α s, p.2 + shear z α t) := by
    fun_prop
  have hI : (fun ρ => ρ - s₀) ⁻¹' Set.Icc (s + 1) (t - 1) = Set.Icc (s + s₀ + 1) (t + s₀ - 1) := by
    ext r
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [Kernel.map_const _ hf, Measure.map_dirac' hf, hI] at h1
  have e : (a + z + s • α, b + z + t • α) = (a + shear z α s, b + shear z α t) := by
    simp only [add_assoc]
    rfl
  calc _ = pathMass η d v _ (Set.Icc (s + s₀ + 1) (t + s₀ - 1)) (s + s₀) (t + s₀)
        (Kernel.const Ω (Measure.dirac (a + shear z α s, b + shear z α t))) 1 ω := by
        rw [twoEndedMass, congrFun (mass_eq_pathMass _ _ _ _ _) ω, e]
    _ = _ := h1
    _ = _ := by
        rw [twoEndedMass, congrFun (mass_eq_pathMass _ _ _ _ _) ω]
        rfl

private theorem reverse_mass {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (hst : s < t) (a b : Plane) (ω : Ω) :
    twoEndedMass η d v (mapNoise (l' := l) spaceTimeReversal 1 ξ) (-t) (-s) b a ω =
      twoEndedMass η d v ξ s t a b ω := by
  have h1 := congrFun ((massTransform η d v l hd hv hl Ω P ξ hξ (Set.Icc (s + 1) (t - 1))
    measurableSet_Icc (Metric.isBounded_Icc _ _) s t hst (Kernel.const Ω (Measure.dirac (a, b)))
    inferInstance 1 measurable_const).2.1).1 ω
  have hI : Neg.neg ⁻¹' Set.Icc (s + 1) (t - 1) = Set.Icc (-t + 1) (-s - 1) := by
    ext r
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [Kernel.map_const _ measurable_swap, Measure.map_dirac' measurable_swap, hI] at h1
  calc _ = pathMass η d v _ (Set.Icc (-t + 1) (-s - 1)) (-t) (-s)
        (Kernel.const Ω (Measure.dirac (b, a))) 1 ω := by
        rw [twoEndedMass, congrFun (mass_eq_pathMass _ _ _ _ _) ω]
    _ = _ := h1
    _ = _ := by
        rw [twoEndedMass, congrFun (mass_eq_pathMass _ _ _ _ _) ω]
        rfl

/-- **Invariance of the two-ended field.** -/
public theorem twoEndedInvariance : TwoEndedInvariance.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ z α s₀ n s t x y hst
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hmt := spaceTimeMaps l hl
  constructor
  · let ξ' := mapNoise (l' := l) (spaceTimeShift l s₀ (shear z α)) 1 ξ
    have hξ' : IsWhiteNoise l ξ' P := by
      have hg : Measurable (shear z α) := (shear z α).continuous.measurable
      have h := hmt.1 s₀ (shear z α) hg
      refine (mapNoise_isWhiteNoise l l (spaceTimeShift l s₀ (shear z α)) 1 h.1 one_ne_zero
        (by simpa using h.2) Ω P ξ hξ).1
    have hpt (ω : Ω) : (fun k => twoEndedHeight η d v ξ' (s k + s₀) (t k + s₀)
        (x k + z + s k • α) (y k + z + t k • α) ω) =
        fun k => twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω := by
      funext k
      let e : Plane × Plane ≃ Plane × Plane :=
        ⟨fun p => (p.1 + z + s k • α, p.2 + z + t k • α),
         fun p => (p.1 - z - s k • α, p.2 - z - t k • α),
         fun p => Prod.ext (by dsimp only; abel) (by dsimp only; abel),
         fun p => Prod.ext (by dsimp only; abel) (by dsimp only; abel)⟩
      exact height_eq_of_mass (ξ' := ξ') (ξ := ξ) e
        (fun a b ω => shift_mass (P := P) hd hv hl hξ.measurable_uncurry z α s₀ (s k) (t k)
          (by linarith [hst k]) a b ω) (x k) (y k) ω
    have hlaw := twoEndedLaw η d v l hd hv hdl Ω P ξ hξ Ω P ξ' hξ' n (fun k => s k + s₀)
      (fun k => t k + s₀) (fun k => x k + z + s k • α) (fun k => y k + z + t k • α)
      (fun k => by linarith [hst k])
    rw [hlaw, show (fun ω k => twoEndedHeight η d v ξ' (s k + s₀) (t k + s₀)
        (x k + z + s k • α) (y k + z + t k • α) ω) = fun ω k =>
        twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω from funext hpt]
  · let ξ' := mapNoise (l' := l) spaceTimeReversal 1 ξ
    have hξ' : IsWhiteNoise l ξ' P := by
      have h := hmt.2.1
      refine (mapNoise_isWhiteNoise l l spaceTimeReversal 1 h.1 one_ne_zero
        (by simpa using h.2) Ω P ξ hξ).1
    have hpt (ω : Ω) : (fun k => twoEndedHeight η d v ξ' (-t k) (-s k) (y k) (x k) ω) =
        fun k => twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω := by
      funext k
      exact height_eq_of_mass (ξ' := ξ') (ξ := ξ) (Equiv.prodComm Plane Plane)
        (fun a b ω => reverse_mass (P := P) hd hv hl hξ.measurable_uncurry (s k) (t k)
          (by linarith [hst k]) a b ω) (x k) (y k) ω
    have hlaw := twoEndedLaw η d v l hd hv hdl Ω P ξ hξ Ω P ξ' hξ' n (fun k => -t k)
      (fun k => -s k) y x (fun k => by linarith [hst k])
    rw [hlaw, show (fun ω k => twoEndedHeight η d v ξ' (-t k) (-s k) (y k) (x k) ω) = fun ω k =>
        twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω from funext hpt]

end KPZ.Foundations
