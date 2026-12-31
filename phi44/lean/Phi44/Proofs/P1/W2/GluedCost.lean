module

public import Phi44.Proofs.P1.W2.Glue
public import Phi44.Proofs.P1.W2.Transport
import Phi44.Proofs.P1.W2.CountableCost
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Combining the two coupling costs at paper line 3405. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

variable {s : ℝ} {Q : Set (Fin 4 → ℝ)}

private theorem rootCost_eq_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂μ) ^ (1 / 2 : ℝ) = eLpNorm (fun ω => f ω ^ (1 / 2 : ℝ)) 2 μ := by
  have hm : Measurable (fun ω => f ω ^ (1 / 2 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp hf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, enorm_eq_self, ← ENNReal.rpow_mul]
  norm_num

/-- The expected squared cost on a common probability space satisfies the
triangle inequality after taking square roots. -/
private theorem commonSpaceCosts_triangle {D Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : D → D → ℝ≥0∞}
    (htri : ∀ a b d : D, c a d ^ (1 / 2 : ℝ) ≤ c a b ^ (1 / 2 : ℝ) + c b d ^ (1 / 2 : ℝ))
    {u v w : Ω → D}
    (huv : Measurable (fun ω => c (u ω) (v ω)))
    (hvw : Measurable (fun ω => c (v ω) (w ω)))
    (huw : Measurable (fun ω => c (u ω) (w ω))) :
    (∫⁻ ω, c (u ω) (w ω) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ ω, c (u ω) (v ω) ∂μ) ^ (1 / 2 : ℝ) +
      (∫⁻ ω, c (v ω) (w ω) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [rootCost_eq_eLpNorm huw, rootCost_eq_eLpNorm huv, rootCost_eq_eLpNorm hvw]
  have he : AEStronglyMeasurable (fun ω => c (u ω) (w ω) ^ (1 / 2 : ℝ)) μ :=
    (ENNReal.continuous_rpow_const.measurable.comp huw).aestronglyMeasurable
  have hp := eLpNorm_mono_enorm (p := 2) he (g := fun ω =>
    c (u ω) (v ω) ^ (1 / 2 : ℝ) + c (v ω) (w ω) ^ (1 / 2 : ℝ))
    (fun ω => by simpa only [enorm_eq_self] using htri (u ω) (v ω) (w ω))
  exact hp.trans (eLpNorm_add_le (by norm_num))

private theorem endpointCoupling {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] {P : Measure (X × Y)} {M : Measure (Y × S)}
    {T : Measure ((Y × S) × X)} [IsProbabilityMeasure T]
    (hr : T.fst = M) (hl : T.map (fun t => (t.2, t.1.1)) = P)
    {u : X → S} (hu : Measurable u) :
    IsCoupling (T.map (fun t => (u t.2, t.1.2))) (P.fst.map u) M.snd := by
  have hL : Measurable (fun t : (Y × S) × X => (t.2, t.1.1)) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hE : Measurable (fun t : (Y × S) × X => (u t.2, t.1.2)) :=
    (hu.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hE, ← hl]
    change T.map (fun t => u t.2) = ((T.map _).map Prod.fst).map u
    rw [Measure.map_map measurable_fst hL, Measure.map_map hu (measurable_fst.comp hL)]
    rfl
  · rw [Measure.map_map measurable_snd hE, ← hr]
    change T.map (fun t => t.1.2) = (T.map Prod.fst).map Prod.snd
    exact (Measure.map_map measurable_snd measurable_fst).symm

private theorem glueCostOfReadouts {D X Y : Type*} [MeasurableSpace D]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (M : Measure (Y × D))
    [IsProbabilityMeasure P] [IsProbabilityMeasure M] (hmid : P.snd = M.fst)
    {u : X → D} {v : Y → D} (hu : Measurable u) (hv : Measurable v)
    {c : D → D → ℝ≥0∞} (hcost : Measurable (fun z : D × D => c z.1 z.2))
    (htri : ∀ a b d : D, c a d ^ (1 / 2 : ℝ) ≤ c a b ^ (1 / 2 : ℝ) + c b d ^ (1 / 2 : ℝ)) :
    ∃ π : Measure (D × D), IsCoupling π (P.fst.map u) M.snd ∧
      (∫⁻ z, c z.1 z.2 ∂π) ^ (1 / 2 : ℝ) ≤
        (∫⁻ z, c (u z.1) (v z.2) ∂P) ^ (1 / 2 : ℝ) + (∫⁻ z, c (v z.1) z.2 ∂M) ^ (1 / 2 : ℝ) := by
  obtain ⟨T, hT, hfst, hleft⟩ := glueThroughMiddle (X := X) (Y := Y) (Z := D) P M hmid
  let U (z : (Y × D) × X) := u z.2
  let V (z : (Y × D) × X) := v z.1.1
  let W (z : (Y × D) × X) := z.1.2
  let LX (z : (Y × D) × X) := (z.2, z.1.1)
  let EP (z : (Y × D) × X) := (U z, W z)
  change IsProbabilityMeasure T at hT
  have hU : Measurable U := hu.comp measurable_snd
  have hV : Measurable V := hv.comp (measurable_fst.comp measurable_fst)
  have hW : Measurable W := measurable_snd.comp measurable_fst
  have hLX : Measurable LX := measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hEP : Measurable EP := hU.prodMk hW
  have hEnd : IsCoupling (T.map EP) (P.fst.map u) M.snd := endpointCoupling (S := D) hfst hleft hu
  have h₁ : (∫⁻ z, c (U z) (V z) ∂T) =
      ∫⁻ z, c (u z.1) (v z.2) ∂P := by
    let f (z : X × Y) := c (u z.1) (v z.2)
    have hf : Measurable f := hcost.comp ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd))
    change (∫⁻ z, f (LX z) ∂T) = ∫⁻ z, f z ∂P
    calc
      _ = ∫⁻ z, f z ∂(T.map LX) := (lintegral_map hf hLX).symm
      _ = _ := congrArg (fun m => ∫⁻ z, f z ∂m) hleft
  have h₂ : (∫⁻ z, c (V z) (W z) ∂T) =
      ∫⁻ z, c (v z.1) z.2 ∂M := by
    let f (z : Y × D) := c (v z.1) z.2
    have hf : Measurable f := hcost.comp ((hv.comp measurable_fst).prodMk measurable_snd)
    change (∫⁻ z, f z.1 ∂T) = ∫⁻ z, f z ∂M
    calc
      _ = ∫⁻ z, f z ∂T.fst := (lintegral_map hf measurable_fst).symm
      _ = _ := congrArg (fun m => ∫⁻ z, f z ∂m) hfst
  have hcostT : (∫⁻ z, c (U z) (W z) ∂T) ^ (1 / 2 : ℝ) ≤ _ :=
    commonSpaceCosts_triangle (μ := T) (u := U) (v := V) (w := W) htri
      (hcost.comp (hU.prodMk hV)) (hcost.comp (hV.prodMk hW)) (hcost.comp hEP)
  have he : (∫⁻ z : D × D, c z.1 z.2 ∂T.map EP) =
      ∫⁻ z, c (U z) (W z) ∂T := lintegral_map hcost hEP
  rw [h₁, h₂, ← he] at hcostT
  exact ⟨T.map EP, hEnd, hcostT⟩


/-- Pairwise couplings can be used consecutively through their common lattice
marginal, with the sum of their readout costs as a transport upper bound. -/
theorem dualWasserstein2_le_gluedCosts {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (M : Measure (Y × SobolevDual s Q))
    [IsProbabilityMeasure P] [IsProbabilityMeasure M] (hmid : P.snd = M.fst)
    {u : X → SobolevDual s Q} {v : Y → SobolevDual s Q} (hu : Measurable u) (hv : Measurable v) :
    dualWasserstein2 (P.fst.map u) M.snd ≤
      (∫⁻ z, sobolevDualDistSq (u z.1) (v z.2) ∂P) ^ (1 / 2 : ℝ) +
      (∫⁻ z, sobolevDualDistSq (v z.1) z.2 ∂M) ^ (1 / 2 : ℝ) := by
  obtain ⟨π, hπ, hb⟩ := glueCostOfReadouts P M hmid hu hv
    (c := sobolevDualDistSq (s := s) (Q := Q)) CountableCost.measurable_sobolevDualDistSq
    (dualDist_triangle (s := s) (Q := Q))
  exact (dualWasserstein2_le_of_coupling (s := s) (Q := Q) hπ).trans hb

end Phi44.Proofs.W2
