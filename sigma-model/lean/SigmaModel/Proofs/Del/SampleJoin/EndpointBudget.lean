module

public import SigmaModel.Proofs.Del.SampleJoin.BridgeEstimate
public import SigmaModel.Proofs.Del.SampleJoin.SpatialBlend
public import SigmaModel.Statements.JoinCont.PathAssembly

/-!
# Endpoint bridge tolerances for DelSampleJoin

The permissible coarse gradient and value errors depend on the energy budget and
the radius. The mesh can then be reduced after fixing the template derivative bound,
as in P2:L4495–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del MeasureTheory

theorem endpoint_gradient_budget {ρ G κ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ (R : ℕ) [NeZero R], ∀ {h a rad B : ℝ}, 0 < h → h ≤ 1 → 10 * (ρ + 1) / h < R →
        ρ + 3 * h < rad + 2 → 0 ≤ B → B * h ≤ η →
      ∀ (o : Site R R) (q : Spins R 3) (v : JoinContField),
      JoinContRegular rad v → DerivativeBound rad B v →
      joinContEnergy v (joinContDisk ρ) ≤ G →
      gradDistanceSq ρ v (Del.affineField h o q) ≤ η →
      (∀ x, ‖nodePoint h o x‖ ≤ ρ + 3 * h → ‖v (nodePoint h o x) - q x‖ ≤ η) →
      ∀ (hnear : ∀ x, ‖nodePoint h o x‖ ≤ a → ‖v (nodePoint h o x) - q x‖ ≤ 1 / 2)
        (t : ℝ), t ∈ Set.Icc 0 1 →
        let u := Del.affineField h o q
        let w := Del.affineField h o ((radialBlend h a o q v hnear).path t)
        gradDistanceSq ρ u w ≤ κ ^ 2 ∧
          joinContEnergy w (joinContDisk ρ) ≤ κ ^ 2 + 2 * (1 + 2 * G) := by
  let V := (volume (joinContDisk ρ)).toReal
  let C := 1200 * (1 + 32 * V + 2 * (1 + 2 * G))
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 < C := by dsimp [C]; linarith
  let η := min (1 / 2 : ℝ) (κ ^ 2 / C)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 / 2 := min_le_left _ _
  have hη₂ : η * C ≤ κ ^ 2 := (le_div_iff₀ hC).mp (min_le_right _ _)
  have hηsq : η ^ 2 ≤ η := by nlinarith only [hη.le, hη₁, mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
  refine ⟨η, hη, hη₁, ?_⟩
  intro R _ h a rad B hh hh₁ hR hrad hB hBh o q v hv hv' hEv hgrad hclose hnear t ht
  let b := radialBlend h a o q v hnear
  let u := Del.affineField h o q
  let w := Del.affineField h o (b.path t)
  have hu : ∀ᵐ z ∂volume.restrict (joinContDisk ρ), ‖fderiv ℝ u z‖ ≤ 12 / h :=
    Filter.Eventually.of_forall (affineField_fderiv_norm_le hh o q)
  have hw : ∀ᵐ z ∂volume.restrict (joinContDisk ρ), ‖fderiv ℝ w z‖ ≤ 12 / h :=
    Filter.Eventually.of_forall (affineField_fderiv_norm_le hh o (b.path t))
  have hDv : ∀ᵐ z ∂volume.restrict (joinContDisk ρ), ‖fderiv ℝ v z‖ ≤ B := by
    filter_upwards [ae_restrict_mem (s := joinContDisk ρ) Metric.isClosed_closedBall.measurableSet]
      with z hz
    exact hv'.1 z (Metric.closedBall_subset_ball (by linarith) hz)
  have hsymm (u' w' : JoinContField) : gradDistanceSq ρ u' w' = gradDistanceSq ρ w' u' := by
    unfold gradDistanceSq
    congr 1
    funext z
    exact Finset.sum_congr rfl (fun _ _ => by simp only [sub_apply, norm_sub_rev])
  have hEu : joinContEnergy u (joinContDisk ρ) ≤ 1 + 2 * G := by
    have h := energy_le_of_gradDistanceSq hu hDv
    rw [hsymm] at h
    linarith only [h, hgrad, hη₁, hEv]
  have hDwu := gradDistanceSq_blend hh hh₁ hR hrad o b hv hv' hB hη₁
    (lip := 1) zero_le_one (fun _ => rfl) hclose (fun x y => by
      rw [one_mul]
      exact radialWeight_lip _ _ _) ht
  have hsum : 0 ≤ 3 * B * h + 1 * η := by positivity
  have hsum' : (3 * B * h + 1 * η) ^ 2 ≤ 16 * η := by
    calc
      _ ≤ (4 * η) ^ 2 := pow_le_pow_left₀ hsum (by linarith only [hBh]) 2
      _ ≤ _ := by nlinarith only [hηsq]
  have hbound : gradDistanceSq ρ w u ≤ κ ^ 2 := by
    refine hDwu.trans (le_trans ?_ hη₂)
    change 1200 * (gradDistanceSq ρ v u + 2 * (3 * B * h + 1 * η) ^ 2 * V +
      2 * η ^ 2 * joinContEnergy u (joinContDisk ρ)) ≤ η * C
    have hgrad' : gradDistanceSq ρ v u ≤ η := hgrad
    dsimp only [C]
    nlinarith only [hgrad', mul_le_mul_of_nonneg_right hsum' hV,
      mul_le_mul hηsq hEu (joinCont_energy_nonneg u _) (by linarith)]
  exact ⟨(hsymm u w).trans_le hbound, (energy_le_of_gradDistanceSq hw hu).trans (by
    linarith only [hbound, hEu])⟩

end SigmaModel.DelSampleJoin
