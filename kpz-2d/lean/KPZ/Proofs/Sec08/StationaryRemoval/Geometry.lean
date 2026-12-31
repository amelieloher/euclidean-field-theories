module

public import KPZ.Statements.Foundations.StationaryRemoval
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The removal interval and its insertions

The middle half of the interval in Step 5 of the proof of Lemma 8.5 is the interval
removed at the stationary start. The earlier active times overlap the removed
interval at one point, which does not affect a weight.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.StationaryRemovalProof

public theorem middle_half_stationary (a : ℝ) :
    middleHalf (-a) (3 * a) = Icc 0 (2 * a) := by
  unfold middleHalf
  congr 1 <;> ring

public theorem stationarity_active_eq {J : Set ℝ} (a : ℝ) :
    ((Icc (-a) 0 ∪ J) \ Icc 0 (2 * a)) =ᵐ[volume]
      Icc (-a) 0 ∪ (J \ Icc 0 (2 * a)) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with r hr
  apply propext
  simp only [Set.mem_sdiff, mem_union, mem_Icc]
  constructor
  · rintro ⟨hl | hi, hnot⟩
    · exact Or.inl hl
    · exact Or.inr ⟨hi, hnot⟩
  · rintro (hl | ⟨hi, hnot⟩)
    · exact ⟨Or.inl hl, fun hh => hr (le_antisymm hl.2 hh.1)⟩
    · exact ⟨Or.inr hi, hnot⟩

public theorem pathMass_congr_active {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ} {J K : Set ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hJ : MeasurableSet J) (hK : MeasurableSet K) (he : J =ᵐ[volume] K)
    (s t : ℝ) (ν : Kernel Ω (Plane × Plane)) (G : Path → ℝ≥0∞) (ω : Ω) :
    pathMass η d v ξ J s t ν G ω = pathMass η d v ξ K s t ν G ω := by
  have he' : (J ∩ Icc s t) =ᵐ[volume] (K ∩ Icc s t) := he.inter Filter.EventuallyEq.rfl
  have hb (A : Set ℝ) : volume (A ∩ Icc s t) < ⊤ :=
    ((Metric.isBounded_Icc s t).subset inter_subset_right).measure_lt_top
  unfold pathMass
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro X
  rw [Additivity.weight_eq_of_ae η (ξ := ξ) hd hv hl (hJ.inter measurableSet_Icc)
    (hK.inter measurableSet_Icc) (hb J) (hb K) he' X ω]

public theorem stationary_insert {a u : ℝ} (ha : 0 < a) (hu : 0 < u) {G : Path → ℝ≥0∞}
    (hG : G = 1 ∨ ∃ (r : ℝ) (q : Plane), (r = a ∨ 3 * a ≤ r) ∧
        G = fun X => ENNReal.ofReal (Real.exp (-(‖X r - q‖ ^ 2) / 2))) :
    Measurable G ∧ (∀ X, 0 < G X) ∧ (∀ X, G X ≤ 1) ∧
    (G = 1 ∨ ∃ (r : ℝ) (q : Plane), (r = (-a + 3 * a) / 2 ∨ r ∉ Ioo (-a) (3 * a)) ∧
        G = fun X => ENNReal.ofReal (Real.exp (-(‖X r - q‖ ^ 2) / 2))) ∧
    ∀ x y, ∀ᵐ X ∂bridge (-a) u x y, G (Path.clamp 0 u X) = G X := by
  rcases hG with rfl | ⟨r, q, hr, rfl⟩
  · exact ⟨measurable_const, fun _ => zero_lt_one, fun _ => le_rfl, Or.inl rfl,
      fun _ _ => ae_of_all _ fun _ => rfl⟩
  have hr₀ : 0 ≤ r := by rcases hr with rfl | hr <;> linarith
  have hm : Measurable (fun X : Path => ENNReal.ofReal (Real.exp (-(‖X r - q‖ ^ 2) / 2))) :=
    (((ContinuousMap.measurable_eval r).sub_const q).norm.pow_const 2 |>.neg.div_const 2).exp.ennreal_ofReal
  refine ⟨hm, fun _ => ENNReal.ofReal_pos.2 (Real.exp_pos _), fun X => ?_,
    Or.inr ⟨r, q, ?_, rfl⟩, fun x y => ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  · rcases hr with rfl | hr
    · exact Or.inl (by ring)
    · exact Or.inr fun hf => (not_lt_of_ge hr) hf.2
  have hmf : Measurable (bridgePath (-a) u x y) :=
    (Measurability.measurable_bridgePath (-a) u).comp (measurable_prodMk_left (x := (x, y)))
  have heval (X : Path) : Path.clamp 0 u X r = X (min u r) := by
    change X (max 0 (min u r)) = _
    rw [max_eq_right (le_min hu.le hr₀)]
  simp_rw [heval]
  have hm' : Measurable (fun X : Path => ENNReal.ofReal
      (Real.exp (-(‖X (min u r) - q‖ ^ 2) / 2))) :=
    (((ContinuousMap.measurable_eval (min u r)).sub_const q).norm.pow_const 2 |>.neg.div_const 2).exp.ennreal_ofReal
  rw [bridge, ae_map_iff hmf.aemeasurable (measurableSet_eq_fun hm' hm)]
  apply ae_of_all
  intro b
  suffices hh : bridgePath (-a) u x y b (min u r) = bridgePath (-a) u x y b r by rw [hh]
  rcases le_or_gt r u with hru | hru
  · rw [min_eq_right hru]
  · have hpos : 0 < u - -a := by linarith
    have hc : projIcc (0 : ℝ) 1 zero_le_one ((r - -a) / (u - -a)) =
        projIcc (0 : ℝ) 1 zero_le_one ((u - -a) / (u - -a)) := by
      exact (projIcc_of_right_le zero_le_one ((le_div_iff₀ hpos).2 (by linarith))).trans
        (by rw [div_self hpos.ne', projIcc_of_right_le zero_le_one le_rfl])
    simp only [min_eq_left hru.le, bridgePath, ContinuousMap.coe_mk, hc]

public theorem pathMass_congr_factor {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ} {J : Set ℝ} {s t : ℝ}
    {ν : Kernel Ω (Plane × Plane)} {G F : Path → ℝ≥0∞}
    (he : ∀ x y, G =ᵐ[bridge s t x y] F) (ω : Ω) :
    pathMass η d v ξ J s t ν G ω = pathMass η d v ξ J s t ν F ω := by
  unfold pathMass
  exact lintegral_congr fun z =>
    lintegral_congr_ae ((he z.1 z.2).mono fun X hX => congrArg (· *
      ENNReal.ofReal (weight η d v ξ (J ∩ Icc s t) X ω)) hX)

end KPZ.Foundations.StationaryRemovalProof
