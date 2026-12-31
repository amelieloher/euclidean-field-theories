module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
import KPZ.Proofs.Sec09a.Room.ProfileLaw
import KPZ.Proofs.Closed.VertexBound
import KPZ.Proofs.Foundations.TwoEnded

/-!
# An integrable logarithmic envelope at shifted times

The application of the vertex bound to the four exterior pieces in
Step 3 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Room

private theorem lintegral_iSup_fin {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    (∫⁻ ω, (⨆ i, F i ω) ∂P) = ⨆ n, ∫⁻ ω, (⨆ i : Fin (n + 1), F i ω) ∂P := by
  let G (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ i : Fin (n + 1), F i ω
  have he (ω : Ω) : (⨆ i, F i ω) = ⨆ n, G n ω := by
    refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun n => iSup_le fun i => le_iSup (fun i => F i ω) i.val)
    exact (le_iSup (fun j : Fin (i + 1) => F j ω) (Fin.last i)).trans (le_iSup (fun n => G n ω) i)
  simp_rw [he]
  apply lintegral_iSup (fun n => Measurable.iSup fun i : Fin (n + 1) => hF i)
  intro n m hnm ω
  exact iSup_le fun i => le_iSup (fun j : Fin (m + 1) => F j ω)
    (Fin.castLE (Nat.succ_le_succ hnm) i)

private theorem shifted_vertex_seq (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsWhiteNoise ⊤ ξ P)
    {a b : ℝ} (hab : a + 2 ≤ b) (z : ℕ → Plane × Plane)
    (L : Plane × Plane → ℝ) (A : Ω → ℝ) (hAi : Integrable A P)
    (hA₀ : ∀ ω, 0 ≤ A ω)
    (hA : ∀ᵐ ω ∂P, ∀ z : Plane × Plane,
      twoEndedHeight η d v ξ 0 (b - a) z.1 z.2 ω - L z ≤ A ω) :
    ∃ V : Ω → ℝ, Measurable V ∧ Integrable V P ∧ ∀ᵐ ω ∂P, ∀ i,
      twoEndedHeight η d v ξ a b (z i).1 (z i).2 ω ≤ V ω + L (z i) := by
  let t := b - a
  have ht : 2 ≤ t := by dsimp only [t]; linarith
  have hbt : a + t = b := by dsimp only [t]; ring
  let F (i : ℕ) (ω : Ω) := ENNReal.ofReal (twoEndedHeight η d v ξ a b (z i).1 (z i).2 ω - L (z i))
  let G (i : ℕ) (ω : Ω) := ENNReal.ofReal (twoEndedHeight η d v ξ 0 t (z i).1 (z i).2 ω - L (z i))
  have hF (i : ℕ) : Measurable (F i) := ENNReal.measurable_ofReal.comp
    (((Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
      a b hab).2.1 (z i).1 (z i).2).sub_const _)
  have hG (i : ℕ) : Measurable (G i) := ENNReal.measurable_ofReal.comp
    (((Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
      0 t (by linarith)).2.1 (z i).1 (z i).2).sub_const _)
  have he (n : ℕ) : (∫⁻ ω, (⨆ i : Fin (n + 1), F i ω) ∂P) =
      ∫⁻ ω, (⨆ i : Fin (n + 1), G i ω) ∂P := by
    have hh := height_family_shear (η := η) hξ hd hv ht a 0
      (fun i : Fin (n + 1) => (z i).1) (fun i => (z i).2)
    simp only [add_zero, hbt] at hh
    let T (f : Fin (n + 1) → ℝ) : ℝ≥0∞ := ⨆ i, ENNReal.ofReal (f i - L (z i))
    have hT : Measurable T := Measurable.iSup fun i =>
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).sub_const _)
    exact (hh.comp hT).lintegral_eq
  let W (ω : Ω) := ⨆ i, F i ω
  have hWm : Measurable W := Measurable.iSup hF
  have hW : (∫⁻ ω, W ω ∂P) ≠ ⊤ := by
    change (∫⁻ ω, (⨆ i, F i ω) ∂P) ≠ ⊤
    rw [lintegral_iSup_fin P hF]
    simp_rw [he]
    rw [← lintegral_iSup_fin P hG]
    have hle : (∫⁻ ω, (⨆ i, G i ω) ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (A ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hA] with ω hω
      exact iSup_le fun i => ENNReal.ofReal_le_ofReal (hω (z i))
    exact ne_top_of_le_ne_top ((lintegral_ofReal_ne_top_iff_integrable
      hAi.aestronglyMeasurable (ae_of_all _ hA₀)).mpr hAi) hle
  refine ⟨fun ω => (W ω).toReal, hWm.ennreal_toReal,
    (integrable_toReal_iff hWm.aemeasurable ((ae_lt_top hWm hW).mono fun _ h => h.ne)).mpr hW, ?_⟩
  filter_upwards [ae_lt_top hWm hW] with ω hω i
  have hh : F i ω ≤ W ω := le_iSup (fun i => F i ω) i
  have hl := (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hh
  change twoEndedHeight η d v ξ a b (z i).1 (z i).2 ω - L (z i) ≤ (W ω).toReal at hl
  exact sub_le_iff_le_add.mp hl

private theorem dense_le {E : Type} [TopologicalSpace E] {z : ℕ → E}
    (hz : DenseRange z) {F G : E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ i, F (z i) ≤ G (z i)) : ∀ x, F x ≤ G x := by
  let S : Set E := {x | F x ≤ G x}
  have hc : IsClosed S := isClosed_le hF hG
  have hs : range z ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact h i
  have hh : closure (range z) ⊆ S := closure_minimal hs hc
  intro x
  exact hh (hz x)

private theorem vertex_to_positive {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Mollifier} {d v t : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ} {V : Ω → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hV : ∀ᵐ ω ∂P, ∀ x y, twoEndedHeight η d v ξ 0 t x y ω ≤
      meanHeight η d v P ξ t + K * (V ω + Real.log (2 + ‖x‖ + ‖y‖))) :
    ∀ᵐ ω ∂P, ∀ z : Plane × Plane,
      twoEndedHeight η d v ξ 0 t z.1 z.2 ω - K * Real.log (2 + ‖z.1‖ + ‖z.2‖) ≤
        |meanHeight η d v P ξ t| + K * Real.exp (V ω) := by
  filter_upwards [hV] with ω hω z
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (V ω)) hK
  linarith only [hω z.1 z.2, he, le_abs_self (meanHeight η d v P ξ t), hK]

/-- The vertex bound supplies a single integrable random envelope for the
height at all endpoints of any deterministic interval. -/
public theorem shifted_vertex_envelope (η : Mollifier) {Cw : ℝ} (hCw : 1 ≤ Cw)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {d v : ℝ} (hw : TwoSidedWindow Cw d v) {a b : ℝ} (hab : a + 2 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ V : Ω → ℝ, Measurable V ∧ Integrable V P ∧
      ∀ᵐ ω ∂P, ∀ x y, twoEndedHeight η d v ξ a b x y ω ≤
        V ω + K * Real.log (2 + ‖x‖ + ‖y‖) := by
  let t := b - a
  have ht : 2 ≤ t := by dsimp only [t]; linarith
  obtain ⟨C, hC, hvtx⟩ := vertexBound η Cw hCw
  obtain ⟨V, hVm, hVi, _, hV⟩ := hvtx Ω P ξ hξ d v hw t ht
  let K := C * twoEndedGrowthSize η d v P ξ t
  have hK : 0 ≤ K := by
    dsimp only [K, twoEndedGrowthSize]
    positivity
  let L (z : Plane × Plane) : ℝ := K * Real.log (2 + ‖z.1‖ + ‖z.2‖)
  let A (ω : Ω) : ℝ := |meanHeight η d v P ξ t| + K * Real.exp (V ω)
  have hAi : Integrable A P := (integrable_const _).add (hVi.const_mul K)
  have hA₀ (ω : Ω) : 0 ≤ A ω := by dsimp only [A]; positivity
  have hA : ∀ᵐ ω ∂P, ∀ z : Plane × Plane,
      twoEndedHeight η d v ξ 0 t z.1 z.2 ω - L z ≤ A ω :=
    vertex_to_positive hK hV
  let z := denseSeq (Plane × Plane)
  obtain ⟨W, hWm, hWi, hW⟩ :=
    shifted_vertex_seq η P hw.d_pos hw.v_pos.le ξ hξ.toIsWhiteNoise hab z L A hAi hA₀ hA
  have hL : Continuous L := by
    unfold L
    apply continuous_const.mul
    exact Continuous.log (by fun_prop) (fun z => by positivity)
  refine ⟨K, hK, W, hWm, hWi, ?_⟩
  filter_upwards [hW] with ω hω
  let F : Plane × Plane → ℝ := fun q => twoEndedHeight η d v ξ a b q.1 q.2 ω
  let G : Plane × Plane → ℝ := fun q => W ω + L q
  have hc : Continuous F :=
    (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
      hξ.toIsWhiteNoise a b hab).2.2.2 ω
  have hg : Continuous G := continuous_const.add hL
  have hbound : ∀ q, F q ≤ G q := dense_le (denseRange_denseSeq _) hc hg hω
  exact fun x y => hbound (x, y)

end KPZ.Room
