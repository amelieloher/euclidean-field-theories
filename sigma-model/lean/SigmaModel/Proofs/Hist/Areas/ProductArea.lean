module

public import SigmaModel.Proofs.Moves.Closed.CompactAreaChange

/-!
# Product area for `HistoryRuleAreas` (P2:L1724, L1839–1845)

The area change on a sum-indexed sphere product transports to the joint
fine-spin and observation measure.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.HistoryRuleAreas

variable {X Y : Type*} {n : ℕ}

/-- Split a sum-indexed spin configuration by its two site types. -/
def splitStateEquiv : Config (X ⊕ Y) n ≃ᵐ Config X n × Config Y n :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : X ⊕ Y => Sph n)

@[simp]
theorem splitStateEquiv_apply (q : Config (X ⊕ Y) n) :
    splitStateEquiv q = splitState q := by rfl

@[simp]
theorem splitStateEquiv_symm_apply (r : Config X n × Config Y n) :
    splitStateEquiv.symm r = joinState r := by rfl

/-- The same spin equivalence on the sum-indexed configuration. -/
def stateEquiv (F : Config X n × Config Y n ≃ Config X n × Config Y n) :
    Config (X ⊕ Y) n ≃ Config (X ⊕ Y) n :=
  (splitStateEquiv.toEquiv.trans F).trans splitStateEquiv.symm.toEquiv

@[simp]
theorem stateEquiv_apply (F : Config X n × Config Y n ≃ Config X n × Config Y n)
    (q : Config (X ⊕ Y) n) : stateEquiv F q = stateMap F q := by rfl

@[simp]
theorem stateEquiv_symm_apply (F : Config X n × Config Y n ≃ Config X n × Config Y n)
    (q : Config (X ⊕ Y) n) : (stateEquiv F).symm q = stateMap F.symm q := by rfl

/-- Smoothness of the normalized extension gives smoothness of the radial lift. -/
theorem contDiffOn_radialMap_of_normalized {I : Type*} [Fintype I]
    {m : WithTop ℕ∞} {F : Config I n → Config I n}
    (h : ContDiffOn ℝ m (normalizedExtension (fun q i => (F q i : Amb n)))
      (ambientChart Set.univ)) : ContDiffOn ℝ m (radialMap F) (ambientChart Set.univ) := by
  have heq : radialMap F =
      fun v i => ‖v i‖ • normalizedExtension (fun q j => (F q j : Amb n)) v i := by
    funext v i
    unfold radialMap normalizedExtension
    split_ifs <;> rfl
  rw [heq]
  refine contDiffOn_pi.mpr fun i => ?_
  have he : ContDiff ℝ m (fun v : I → Amb n => v i) := contDiff_apply ℝ (Amb n) i
  intro v hv
  exact ((he.contDiffAt.norm ℝ (hv.1 i)).contDiffWithinAt).smul
    ((contDiffOn_pi.mp h i) v hv)

/-- Continuity of the radial lift on the nonzero chart implies measurability on spins. -/
theorem measurable_of_continuousOn_radialMap {I : Type*} [Fintype I]
    {F : Config I n → Config I n}
    (h : ContinuousOn (radialMap F) (ambientChart Set.univ)) : Measurable F := by
  have ha : Continuous (Bg.ambientConfig : Config I n → I → Amb n) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hc := h.comp_continuous ha ambient_mem_chart
  refine measurable_pi_iff.mpr fun i => Measurable.subtype_mk ?_
  have he : (fun q : Config I n => (F q i : Amb n)) =
      (fun p => p i) ∘ (radialMap F ∘ Bg.ambientConfig) := by
    funext q
    rw [Function.comp_apply, Function.comp_apply, radialMap_ambient]
    rfl
  rw [he]
  exact ((continuous_apply i).comp hc).measurable

/-- Product area and inverse Jacobian for a smooth equivalence of joint spin states. -/
theorem product_area_change {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} (hn : 3 ≤ n)
    (F : Config X n × Config Y n ≃ Config X n × Config Y n)
    (hF : ContDiffOn ℝ 1 (radialMap (stateMap F)) (ambientChart Set.univ))
    (hFinv : ContDiffOn ℝ 1 (radialMap (stateMap F.symm)) (ambientChart Set.univ)) :
    let μ := (productUnif X n).prod (productUnif Y n)
    let J := fun r => areaJac (stateMap F.symm) (joinState r)
    Measurable J ∧ μ.map F = μ.withDensity (fun r => ENNReal.ofReal (J r)) ∧
      ∀ r, 0 < J r := by
  intro μ J
  let e : Config (X ⊕ Y) n ≃ᵐ Config X n × Config Y n := splitStateEquiv
  let T := stateEquiv F
  have hT : (T : Config (X ⊕ Y) n → Config (X ⊕ Y) n) = stateMap F :=
    funext (stateEquiv_apply F)
  have hTi : (T.symm : Config (X ⊕ Y) n → Config (X ⊕ Y) n) = stateMap F.symm :=
    funext (stateEquiv_symm_apply F)
  have hTm : Measurable T := hT ▸ measurable_of_continuousOn_radialMap hF.continuousOn
  have hTim : Measurable T.symm := hTi ▸ measurable_of_continuousOn_radialMap hFinv.continuousOn
  obtain ⟨hpos, -, hmeas, hmap⟩ := CompactAreaChange.proof (X ⊕ Y) n hn T hTm hTim
    (hT ▸ hF) (hTi ▸ hFinv)
  have heμ : MeasurePreserving e (productUnif (X ⊕ Y) n) μ := by
    let := isProbabilityMeasure_sphUnif (n := n) (by omega)
    exact measurePreserving_sumPiEquivProdPi (fun _ : X ⊕ Y => sphUnif n)
  have hJ : J = areaJac T.symm ∘ e.symm := by
    rw [hTi]
    exact funext fun r => congrArg (areaJac (stateMap F.symm))
      (splitStateEquiv_symm_apply r).symm
  have hJm : Measurable J := hJ ▸ hmeas.comp e.symm.measurable
  refine ⟨hJm, ?_, ?_⟩
  · have hFm : Measurable F := by
      have heq : (F : Config X n × Config Y n → Config X n × Config Y n) =
          e ∘ T ∘ e.symm := by
        funext r
        change F r = e (e.symm (F (e (e.symm r))))
        simp
      rw [heq]
      exact e.measurable.comp (hTm.comp e.symm.measurable)
    have hcomm : F ∘ e = e ∘ T := by
      funext q
      change F (e q) = e (e.symm (F (e q)))
      rw [e.apply_symm_apply]
    have hcomp : μ.map F = Measure.map e ((productUnif (X ⊕ Y) n).map T) := by
      rw [← heμ.map_eq, Measure.map_map hFm e.measurable, Measure.map_map e.measurable hTm, hcomm]
    rw [hcomp, hmap]
    ext s hs
    rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
      ← heμ.map_eq, setLIntegral_map (f := fun r => ENNReal.ofReal (J r)) hs
        (ENNReal.measurable_ofReal.comp hJm) e.measurable]
    simp only [hJ, Function.comp_apply, e.symm_apply_apply]
  · intro r
    rw [hJ]
    have hp := hpos (T.symm (e.symm r))
    rw [T.apply_symm_apply] at hp
    have hmul : 0 < areaJac T.symm (e.symm r) * areaJac T (T.symm (e.symm r)) := by
      rw [hp.2]
      exact zero_lt_one
    exact pos_of_mul_pos_left hmul hp.1.le

end SigmaModel.HistoryRuleAreas
