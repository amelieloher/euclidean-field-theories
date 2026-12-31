module

public import KPZ.Proofs.Sec08.RemovalRatio.State
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Sec08.RemovalRatio.Trim
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Common.Bridge

/-!
# Identifying the inner bridge under the revealed kernel

Combine the split exterior weights with the optional insertion and apply the
trim identity of Step 1 of the proof of Lemma 8.5.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- Identify the trimmed laws when the common path factor splits into exterior
factors and the optional midpoint insertion. -/
public theorem ratio_state_trim {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {s a h t : ℝ} (hsa : s < a) (hh : 0 < h) (hbt : a + 2 * h < t)
    {I : Set ℝ} (hI : MeasurableSet I) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (q : Option Plane) {G Gleft Gright : Path → ℝ≥0∞}
    (hG : Measurable G) (hGleft : Measurable Gleft) (hGright : Measurable Gright)
    (hGsplit : ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω,
      G X = Gleft (Path.clamp s a X) * Gright (Path.clamp (a + 2 * h) t X) * midpointInsertion q (a + h) X)
    (K : Kernel Ω Path)
    (hK : ∀ᵐ ω ∂P, K ω = reweightedLaw ((bridgeKernel s t ∘ₖ ν) ω) (fun X =>
      G X * ENNReal.ofReal (weight η d v ξ ((I \ Set.Icc a (a + 2 * h)) ∩ Set.Icc s t) X ω)))
    (hfin : ∀ᵐ ω ∂P, pathMass η d v ξ (I \ Set.Icc a (a + 2 * h)) s t ν G ω ≠ 0 ∧
      pathMass η d v ξ (I \ Set.Icc a (a + 2 * h)) s t ν G ω ≠ ⊤) :
    ∀ᵐ ω ∂P, (K ω).map (Path.clamp a (a + 2 * h)) =
      tiltedBridgeKernel a h q ∘ₘ (K ω).map (fun X => (X a, X (a + 2 * h))) := by
  let b := a + 2 * h
  have hab : a < b := by dsimp [b]; linarith
  have hst : s < t := hsa.trans (hab.trans hbt)
  let A := I \ Set.Icc a b
  let A₁ := (A ∩ Set.Iio a) ∩ Set.Icc s t
  let A₂ := (A \ Set.Iio a) ∩ Set.Icc s t
  have hA : MeasurableSet A := hI.diff measurableSet_Icc
  have hA₁ : MeasurableSet A₁ := (hA.inter measurableSet_Iio).inter measurableSet_Icc
  have hA₂ : MeasurableSet A₂ := (hA.diff measurableSet_Iio).inter measurableSet_Icc
  have hs₁ : A₁ ⊆ Set.Icc s a := fun x hx => ⟨hx.2.1, hx.1.2.le⟩
  have hs₂ : A₂ ⊆ Set.Icc b t := by
    intro x hx
    refine ⟨?_, hx.2.2⟩
    have ha : a ≤ x := le_of_not_gt hx.1.2
    exact (le_of_not_ge fun hb => hx.1.1.2 ⟨ha, hb⟩)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hsplit := weight_split hξ η hd hv hl hst hA (measurableSet_Iio (a := a)) ν
  filter_upwards [hGsplit, hK, hfin, hsplit] with ω hGω hKω hfinω hω
  let L (X : Path) := Gleft X * ENNReal.ofReal (weight η d v ξ A₁ X ω)
  let R (X : Path) := Gright X * ENNReal.ofReal (weight η d v ξ A₂ X ω)
  let w (X : Path) := G X * ENNReal.ofReal (weight η d v ξ (A ∩ Set.Icc s t) X ω)
  have hL : Measurable L := hGleft.mul (ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight_path η hd hv hl hξ.measurable_uncurry hA₁
      ((Metric.isBounded_Icc s a).subset hs₁) ω))
  have hR : Measurable R := hGright.mul (ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight_path η hd hv hl hξ.measurable_uncurry hA₂
      ((Metric.isBounded_Icc b t).subset hs₂) ω))
  have hW : w =ᵐ[(bridgeKernel s t ∘ₖ ν) ω] fun X =>
      L (Path.clamp s a X) * R (Path.clamp b t X) * midpointInsertion q (a + h) X := by
    filter_upwards [hGω, hω] with X hGx hx
    change ENNReal.ofReal (weight η d v ξ (A ∩ Set.Icc s t) X ω) =
      ENNReal.ofReal (weight η d v ξ A₂ X ω) * ENNReal.ofReal (weight η d v ξ A₁ X ω) at hx
    change G X = Gleft (Path.clamp s a X) * Gright (Path.clamp b t X) *
      midpointInsertion q (a + h) X at hGx
    dsimp only [w, L, R]
    rw [Foundations.Additivity.weight_clamp η hs₁, Foundations.Additivity.weight_clamp η hs₂, hx, hGx]
    ac_rfl
  change pathMass η d v ξ A s t ν G ω ≠ 0 ∧ pathMass η d v ξ A s t ν G ω ≠ ⊤ at hfinω
  rw [ratio_pathMass_eq hξ.measurable_uncurry η hd hv hl hA ν hG ω] at hfinω
  change K ω = reweightedLaw ((bridgeKernel s t ∘ₖ ν) ω) w at hKω
  rw [hKω]
  rw [Kernel.comp_apply] at hfinω hW ⊢
  exact ratio_reweighted_trim hsa hh hbt q (ν ω) hL hR hW hfinω.1 hfinω.2

private theorem bridgePath_clamp_left {s a t r : ℝ} (hst : s < t) (_hsa : s ≤ a) (hra : r ≤ a)
    (x y : Plane) (p : C(unitInterval, Plane)) :
    Path.clamp s a (bridgePath s t x y p) r = bridgePath s t x y p r := by
  by_cases hs : s ≤ r
  · exact Foundations.FeynmanKac.clamp_apply_of_mem _ hs hra
  change bridgePath s t x y p (max s (min a r)) = _
  rw [min_eq_right hra, max_eq_left (le_of_not_ge hs)]
  have he : Set.projIcc (0 : ℝ) 1 zero_le_one ((r - s) / (t - s)) =
      Set.projIcc (0 : ℝ) 1 zero_le_one ((s - s) / (t - s)) := by
    rw [sub_self, zero_div, Set.projIcc_of_le_left (a := 0) (b := 1) zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_not_ge hs)) (sub_pos.2 hst).le),
      Set.projIcc_left]
  simp only [bridgePath, ContinuousMap.coe_mk, he]

private theorem bridgePath_clamp_right {s b t r : ℝ} (hst : s < t) (hbt : b ≤ t) (hbr : b ≤ r)
    (x y : Plane) (p : C(unitInterval, Plane)) :
    Path.clamp b t (bridgePath s t x y p) r = bridgePath s t x y p r := by
  by_cases ht : r ≤ t
  · exact Foundations.FeynmanKac.clamp_apply_of_mem _ hbr ht
  change bridgePath s t x y p (max b (min t r)) = _
  rw [min_eq_left (le_of_not_ge ht), max_eq_right hbt]
  have he : Set.projIcc (0 : ℝ) 1 zero_le_one ((r - s) / (t - s)) =
      Set.projIcc (0 : ℝ) 1 zero_le_one ((t - s) / (t - s)) := by
    rw [div_self (sub_pos.2 hst).ne', Set.projIcc_of_right_le (a := 0) (b := 1) zero_le_one
      ((one_le_div (sub_pos.2 hst)).2 (sub_le_sub_right (le_of_not_ge ht) _)), Set.projIcc_right]
  simp only [bridgePath, ContinuousMap.coe_mk, he]

/-- Classify the common insertion once for all inner cuts. An insertion off
the interior stays with its corresponding exterior piece. -/
public theorem ratio_factor_insertion {s t a b : ℝ} (hst : s < t)
    {G : Path → ℝ≥0∞}
    (hG : G = 1 ∨ ∃ (r : ℝ) (q : Plane), (r = (a + b) / 2 ∨ r ∉ Set.Ioo a b) ∧
      G = fun X => ENNReal.ofReal (Real.exp (-(‖X r - q‖ ^ 2) / 2))) :
    ∃ q : Option Plane, Measurable G ∧ ∀ {u v : ℝ}, s ≤ u → v ≤ t → a ≤ u → v ≤ b →
      u + (v - u) / 2 = (a + b) / 2 →
      ∃ Gleft Gright : Path → ℝ≥0∞, Measurable Gleft ∧ Measurable Gright ∧
      ∀ ν : Measure (Plane × Plane),
        ∀ᵐ X ∂(bridgeKernel s t ∘ₘ ν), G X = Gleft (Path.clamp s u X) * Gright (Path.clamp v t X) *
          midpointInsertion q (u + (v - u) / 2) X := by
  rcases hG with rfl | ⟨r, q, hr, rfl⟩
  · refine ⟨none, measurable_const, fun _ _ _ _ _ => ?_⟩
    exact ⟨1, 1, measurable_const, measurable_const, fun _ => Eventually.of_forall fun _ => by
      simp [midpointInsertion]⟩
  · let G := midpointInsertion (some q) r
    have hm : Measurable G := measurable_midpointInsertion _ _
    rcases hr with rfl | hr
    · refine ⟨some q, hm, fun _ _ _ _ hr => ?_⟩
      exact ⟨1, 1, measurable_const, measurable_const, fun _ => Eventually.of_forall fun X => by
        simp [midpointInsertion, hr]⟩
    · have hside : r ≤ a ∨ b ≤ r := by
        by_cases ha : r ≤ a
        · exact Or.inl ha
        · exact Or.inr (le_of_not_gt fun hb => hr ⟨lt_of_not_ge ha, hb⟩)
      refine ⟨none, hm, ?_⟩
      intro u v hsu hvt hau hvb _
      have aux {F : Path → ℝ≥0∞} (hF : Measurable F)
          (he : ∀ x y p, F (bridgePath s t x y p) = G (bridgePath s t x y p))
          (ν : Measure (Plane × Plane)) :
          ∀ᵐ X ∂(bridgeKernel s t ∘ₘ ν), F X = G X := by
        have hbad : MeasurableSet {X : Path | ¬ F X = G X} := (measurableSet_eq_fun hF hm).compl
        rw [ae_iff, Measure.bind_apply hbad (bridgeKernel s t).aemeasurable]
        apply lintegral_eq_zero_of_ae_eq_zero
        refine Eventually.of_forall fun z => ?_
        change (bridgeKernel s t z) {X | ¬ F X = G X} = 0
        rw [← ae_iff]
        rw [Foundations.Measurability.bridgeKernel_apply, bridge]
        have hb : Measurable (bridgePath s t z.1 z.2) :=
          (Foundations.Measurability.measurable_bridgePath s t).comp
            (measurable_const (a := z) |>.prodMk measurable_id)
        exact (ae_map_iff hb.aemeasurable (measurableSet_eq_fun hF hm)).2
          (Eventually.of_forall (he z.1 z.2))
      rcases hside with hr | hr
      · refine ⟨G, 1, hm, measurable_const, fun ν => ?_⟩
        have hF : Measurable (fun X => G (Path.clamp s u X)) :=
          hm.comp (KPZ.measurable_clamp _ _)
        have h := aux hF (fun x y p => by
          simp only [G, midpointInsertion, bridgePath_clamp_left hst hsu (hr.trans hau)]) ν
        exact h.mono fun X hx => by simpa [midpointInsertion, G] using hx.symm
      · refine ⟨1, G, measurable_const, hm, fun ν => ?_⟩
        have hF : Measurable (fun X => G (Path.clamp v t X)) :=
          hm.comp (KPZ.measurable_clamp _ _)
        have h := aux hF (fun x y p => by
          simp only [G, midpointInsertion, bridgePath_clamp_right hst hvt (hvb.trans hr)]) ν
        exact h.mono fun X hx => by simpa [midpointInsertion, G] using hx.symm

end KPZ.Removal
