module

public import SigmaModel.Proofs.Euclid.VectorHeat.Regularity
public import SigmaModel.Proofs.Euclid.VectorHeat.InitialDerivative
public import SigmaModel.Proofs.Euclid.Heat.Equation

/-!
# EuclidVectorHeatEquation
P2:L2581–2584, L2616–2624, L2635.
The vector heat semigroup and its initial derivative give the right heat
equation. Continuity of the spatial jets on bounded time intervals gives
the full derivative for positive times.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SigmaModel

namespace EuclidVectorHeatTools

/-- A continuous right derivative which is continuous in time gives the
ordinary derivative at every positive time. -/
theorem derivative_of_continuous_right {F D : ℝ → ℝ}
    (hc : ∀ R ≥ 0, ContinuousOn F (Icc 0 R))
    (hD : ∀ R ≥ 0, ContinuousOn D (Icc 0 R))
    (hd : ∀ t ≥ 0, HasDerivWithinAt F (D t) (Ici t) t) :
    ∀ t ≥ 0, HasDerivWithinAt F (D t) (Ici 0) t := by
  intro t ht
  rcases ht.eq_or_lt with ht | ht
  · subst t
    exact hd 0 le_rfl
  · have hft (s : ℝ) (hs : 0 ≤ s) : F s = F 0 + ∫ r in 0..s, D r := by
      have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs (hc s hs)
        (fun r hr => (hd r hr.1.le).mono Ioi_subset_Ici_self)
        ((hD s hs).intervalIntegrable_of_Icc hs)
      linarith
    let R := t + 1
    have htR : t < R := by dsimp [R]; linarith
    have hopen : ContinuousOn D (Ioo 0 R) := (hD R (by linarith)).mono Ioo_subset_Icc_self
    have hm := hopen.stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht,htR⟩ (μ := volume)
    have hcont := (hD R (by linarith)).continuousAt (Icc_mem_nhds ht htR)
    have hint : IntervalIntegrable D volume 0 t := (hD t ht.le).intervalIntegrable_of_Icc ht.le
    have h := ((intervalIntegral.integral_hasDerivAt_right hint hm hcont).const_add (F 0))
    apply (h.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hft s hs.le

end EuclidVectorHeatTools

open EuclidVectorHeatTools

theorem EuclidVectorHeatEquation.proof : EuclidVectorHeatEquation.Stmt := by
  intro ι _ _ d γ b W f N X hb hN hW hX hf
  let _ := N.space
  intro G hG
  dsimp only
  let T := euclidVectorHeat N X G f
  obtain ⟨hs,hj,hcont⟩ := vector_heat_regular hb hN hW hX hf G hG
  refine ⟨hs,?_,hj⟩
  intro z t c ht
  apply derivative_of_continuous_right (F := fun r => T r z c)
    (D := fun r => -vectorAction b W (T r) z c)
    (fun R hR => (hcont R hR z c).2) (fun R hR => (hcont R hR z c).1.neg) _ t ht
  intro r hr
  have hsmall := vector_heat_initial_deriv EuclidHeatEquation.proof
    hb hN hW hX (hs r hr) G hG z c
  have hsmall' : HasDerivWithinAt (fun s => euclidVectorHeat N X G (T r) s z c)
      (-vectorAction b W (T r) z c) (Ici 0) (r-r) := by simpa using hsmall
  have hshift : HasDerivWithinAt (fun s : ℝ => s-r) 1 (Ici r) r :=
    ((hasDerivAt_id r).sub_const r).hasDerivWithinAt
  have h := hsmall'.comp (h := fun s : ℝ => s-r) r hshift
    (show MapsTo (fun s => s - r) (Ici r) (Ici 0) from fun s hs => sub_nonneg.mpr hs)
  simp only [mul_one] at h
  apply h.congr
  · intro s hs
    have heq := EuclidVectorHeatSemigroup.proof d γ b W f N X hb hN hW hX hf G hG
      (s-r) r (sub_nonneg.mpr hs) hr
    rw [sub_add_cancel] at heq
    exact congrFun (congrFun heq z) c
  · have heq := EuclidVectorHeatSemigroup.proof d γ b W f N X hb hN hW hX hf G hG
      0 r le_rfl hr
    simpa [T, Function.comp_def] using congrFun (congrFun heq z) c

end SigmaModel
