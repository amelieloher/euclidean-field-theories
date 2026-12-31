module

public import SigmaModel.Proofs.Lift.FlatScore.FieldJets
import SigmaModel.Proofs.Lift.Chart.Scales

/-!
# Chart data on the coherent domain

This collects the scaled identities of L3866–L3892 and their jets so the
individual terms of the score can be estimated at a point of the closed box.
-/

@[expose] public section

open Filter
open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

open Bg

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def coherent (e : Sph n) (p : D.CommonCoords) : Prop :=
  ∀ j : Coarse D, |scale D| * ‖parentRaw D e j p‖ < 1

theorem coherent_at {e : Sph n} {p : D.CommonCoords} (hc : coherent D e p) :
    ∀ᶠ q in nhds p, coherent D e q := by
  classical
  exact Filter.eventually_all.mpr fun j =>
    (continuous_const.mul (parentRaw D e j).continuous.norm).continuousAt.eventually_lt
      continuousAt_const (hc j)

theorem actual_readout {e : Sph n} {p : D.CommonCoords} (hs : 0 < Real.log D.strength)
    (ht : |scale D| * 2 ≤ 1) (hc : coherent D e p) (x : Fine D) :
    ((D.commonRead e p).1 x : Amb n) = (e : Amb n) + scale D • inputOffset D e x p := by
  have hsmall := (mul_le_mul_of_nonneg_left (norm_unitClip_le (inputRaw D e x p))
    (abs_nonneg (scale D))).trans ht
  have hP := modelParent_form D (hc (D.chart.parent x)).le
  rw [commonRead_model D hs (hc (D.chart.parent x)) hsmall, inputOffset]
  simp only [hP]
  module

theorem normalized_tangent_orthogonal {e : Sph n} {p : D.CommonCoords}
    (hs : 0 < Real.log D.strength) (hc : coherent D e p) (x : Fine D) :
    inner ℝ (modelParent D e (D.chart.parent x) p) (modelTangent D e x p) = 0 := by
  let V := D.chart.outputAt e p.1
  let z := D.chart.commonFrame e V *ᵥ p.2
  have hP : (V (D.chart.parent x) : Amb n) = modelParent D e (D.chart.parent x) p :=
    modelParent_eq D hs (hc _).le
  have hY : D.chart.clip V z x = radius D • modelTangent D e x p :=
    modelTangent_eq D hs (hc _)
  have horth : inner ℝ (V (D.chart.parent x) : Amb n) (D.chart.clip V z x) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (spinChartClip (Real.log D.strength ^ 3)
        (spinChartProject (V (D.chart.parent x)) z x)).property
  rw [hY, hP, real_inner_smul_right] at horth
  exact (mul_eq_zero.mp horth).resolve_left (pow_pos hs 60).ne'

theorem sites_card_bound (L : ℕ) [NeZero L] {b : ℝ} (hs : 1 ≤ Real.log b) :
    (Fintype.card ((liftAux L b).Grp 0) : ℝ) ≤ (4 * (L : ℝ) ^ 2) * Real.log b ^ 80 := by
  simpa only [LiftChart.Coord, Fintype.card_prod, Fintype.card_fin, Nat.cast_one, mul_one] using
    LiftChartBounds.aux_card_le 1 L hs

theorem blocks_card_bound (L : ℕ) [NeZero L] {b : ℝ} (hs : 1 ≤ Real.log b) :
    (Fintype.card ((liftAux L b).Grp 1) : ℝ) ≤ (4 * (L : ℝ) ^ 2) * Real.log b ^ 80 := by
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  change (Fintype.card (Site (towerSide L (liftAuxSide b) 1 1)
    (towerSide L (liftAuxSide b) 1 1)) : ℝ) ≤ _
  have he : (Fintype.card ((liftAux L b).Grp 0) : ℝ) =
      (L : ℝ) ^ 2 * (liftAuxSide b : ℝ) ^ 2 := by
    change (Fintype.card (Site (towerSide L (liftAuxSide b) 1 0)
      (towerSide L (liftAuxSide b) 1 0)) : ℝ) = _
    simp [Site, Fintype.card_prod, ZMod.card, towerSide, Nat.cast_mul, pow_two,
      mul_assoc, mul_left_comm]
  refine le_trans ?_ (sites_card_bound L hs)
  rw [he]
  simp only [Site, Fintype.card_prod, ZMod.card, towerSide, Nat.sub_self, pow_zero, one_mul,
    ← pow_two, Nat.cast_pow]
  exact le_mul_of_one_le_left (sq_nonneg (liftAuxSide b : ℝ)) (one_le_pow₀ hL)

theorem spinNoise_sq {b : ℝ} (hb : 0 < b) : spinNoise b ^ 2 = b⁻¹ := by
  unfold spinNoise
  rw [inv_pow, Real.sq_sqrt hb.le]

theorem scaled_cost_units {b R : ℝ} (hb : 0 < b) :
    b * (spinNoise b * R) ^ 4 = b⁻¹ * R ^ 4 := by
  rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, spinNoise_sq hb]
  field_simp

theorem modelOffsets_control (n : ℕ) :
    ∃ A b₀ : ℝ, 1 ≤ A ∧ Real.exp 1 < b₀ ∧
    ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), b₀ ≤ D.strength →
    ∀ (e : Sph n) (p : D.CommonCoords), ‖p.1‖ ≤ Real.log D.strength ^ 45 →
      1 ≤ Real.log D.strength ∧ 1 ≤ D.strength ∧ 0 ≤ scale D ∧ scale D ≤ 1 / 16 ∧
      (∀ j, |scale D| * ‖parentRaw D e j p‖ ≤ 1 / 8) ∧
      (∀ x, JetAt 5 (modelParent D e (D.chart.parent x)) p A ∧
        JetAt 5 (parentOffset D e (D.chart.parent x)) p A ∧
        JetAt 5 (modelTangent D e x) p A ∧ JetAt 5 (modelHeight D e x) p A ∧
        JetAt 5 (inputOffset D e x) p A ∧
        JetAt 5 (fun u => ((D.commonRead e u).1 x : Amb n)) p A) := by
  obtain ⟨C, B, hC, hB, hf⟩ := normalized_field_jets n 5
  obtain ⟨b₀, hb₀, hts⟩ := chart_threshold n
  let A := 1 + (C + C + 2 ^ (5 : ℕ) * C * C)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A, max B b₀, hA, hb₀.trans_le (le_max_right _ _), ?_⟩
  intro L _ D hb e p hp
  have h1 : 1 ≤ D.strength :=
    (Real.one_le_exp (by norm_num)).trans (hb₀.le.trans ((le_max_right _ _).trans hb))
  obtain ⟨hs, ht⟩ := hts _ ((le_max_right _ _).trans hb)
  have ht₀ : 0 ≤ scale D := by unfold scale radius spinNoise; positivity
  have ht₁ : scale D ≤ 1 / 16 := ht.le.trans (by
    calc
      (8 * (n + 2 : ℝ))⁻¹ ≤ (16 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = _ := by norm_num)
  have hp' (j : Coarse D) : |scale D| * ‖parentRaw D e j p‖ ≤ 1 / 8 := by
    rw [abs_of_nonneg ht₀]
    have h := norm_parentRaw_le D e j hs hp
    calc
      _ ≤ (8 * (n + 2 : ℝ))⁻¹ * (n + 2 : ℝ) :=
        mul_le_mul ht.le (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hc : coherent D e p := fun j => (hp' j).trans_lt (by norm_num)
  refine ⟨hs, h1, ht₀, ht₁, hp', fun x => ?_⟩
  obtain ⟨hV, hU, hY, hH⟩ := hf L D ((le_max_left _ _).trans hb) e x p hp
  have ht' : ‖scale D‖ ≤ 1 := by rw [Real.norm_of_nonneg ht₀]; linarith
  have hℓ : C ≤ A := by dsimp [A]; linarith [show 0 ≤ 2 ^ (5 : ℕ) * C * C by positivity]
  have hH' := (hH.smul (scale D)).mono (mul_le_of_le_one_left (by positivity) ht')
  have hξ : JetAt 5 (inputOffset D e x) p (C + C + 2 ^ (5 : ℕ) * C * C) := by
    change JetAt 5 (fun u => parentOffset D e (D.chart.parent x) u + modelTangent D e x u +
      (scale D * modelHeight D e x u) • modelParent D e (D.chart.parent x) u) p _
    simpa only [smul_eq_mul] using (hU.add hY).add (hH'.smul_fun hV)
  have hq : JetAt 5 (fun u => ((D.commonRead e u).1 x : Amb n)) p A := by
    have hS := (hξ.smul (scale D)).mono
      (mul_le_of_le_one_left (by positivity) ht')
    have he : JetAt 5 (fun _ : D.CommonCoords => (e : Amb n)) p 1 := by
      simpa using JetAt.const 5 (e : Amb n) p
    exact (he.add hS).congr ((coherent_at D hc).mono fun q hq =>
      actual_readout D (zero_lt_one.trans_le hs) (by rw [abs_of_nonneg ht₀]; linarith) hq x)
  exact ⟨hV.mono hℓ, hU.mono hℓ, hY.mono hℓ, hH.mono hℓ,
    hξ.mono (le_add_of_nonneg_left zero_le_one), hq⟩

end

end SigmaModel.LiftFlatScore
