module

public import Phi44.Proofs.S9.Extremal.Moments
public import Phi44.Proofs.S9.Extremal.Pressure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! The finite-box pressure comparison of phi44.tex lines 2787–2789. -/

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44.Proofs.Extremal

open GPPS GPPSExpand

private noncomputable abbrev boxLog (g m h : ℝ) (r : ℕ) := correctedLog g m h (box r) (plusBoundary r)

/-- Box pressure with positive exterior spins, after canceling exterior-only terms. -/
@[expose] public noncomputable def plusBoxPressure (g m h : ℝ) (r : ℕ) : ℝ :=
  Real.log (∫ z, Real.exp (correctedLog g m h (box r) (plusBoundary r) z)) / ((box r).card : ℝ)

private theorem zero_log_eq (g m h : ℝ) (r : ℕ) (z : box r → ℝ) :
    correctedLog g m h (box r) 0 z = -zeroBoxEnergy g m h r z := by
  simp only [correctedLog, zeroBoxEnergy, exteriorConstant, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
    zero_div, ite_self, add_zero, sum_const_zero]

private theorem zero_ghost (U : Finset Site) (h : ℝ) (x : Site) :
    latticeGhostField U 0 h x = h := by
  simp only [latticeGhostField, Pi.zero_apply, ite_self, add_zero, sum_const_zero]

private theorem ghost_field_add (U : Finset Site) (η : Field) (h : ℝ) (x : Site) :
    latticeGhostField U η h x - latticeGhostField U η 0 x = h := by
  unfold latticeGhostField
  ring

private theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 4 := by
  have h : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp only [box, Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]

private theorem box_card_pos (r : ℕ) : 0 < ((box r).card : ℝ) := by
  rw [box_card]
  positivity

private theorem box_integrable (hd : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (m h : ℝ) (U : Finset Site) (η : Field) (x : Site) :
    Integrable (fun φ => φ x) (specification g m h U η) := by
  simpa only [dataSpecification_uniform, Fin.prod_univ_one] using
    ((hd g hg).1 (SiteData.uniform m h) U η).2 1 (fun _ => x)

private theorem inside_integrable (hd : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (m h : ℝ) (U : Finset Site) (η : Field) (x : U) :
    Integrable (fun z : U → ℝ => z x) (volume.tilted (correctedLog g m h U η)) := by
  have hi := box_integrable hd hg m h U η x.val
  rw [specification_corrected_tilt hg, integrable_map_measure
    (measurable_pi_apply x.val).aestronglyMeasurable (measurable_glue U η).aemeasurable] at hi
  change Integrable (fun z => glue U z η x.val) (volume.tilted (correctedLog g m h U η)) at hi
  simpa only [glue, dite_eq_left x.property] using hi

private theorem inside_mean {g : ℝ} (hg : 0 < g)
    (m h : ℝ) (U : Finset Site) (η : Field) (x : U) :
    (∫ z, z x ∂volume.tilted (correctedLog g m h U η)) =
      ∫ φ, φ x.val ∂specification g m h U η := by
  rw [specification_corrected_tilt hg, integral_map (measurable_glue U η).aemeasurable
    (measurable_pi_apply x.val).aestronglyMeasurable]
  simp only [glue, dite_eq_left x.property]

/-- The box sum at zero field supports its positive-exterior pressure. -/
public theorem plus_box_support (hd : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (m h : ℝ) (r : ℕ) :
    h * ((∑ x ∈ box r, ∫ φ, φ x ∂specification g m 0 (box r) (plusBoundary r)) /
          ((box r).card : ℝ)) ≤ plusBoxPressure g m h r - plusBoxPressure g m 0 r := by
  let A := boxLog g m 0 r
  let B (z : box r → ℝ) := ∑ x, h * z x
  have hA := corrected_weight_integrable hg m 0 (box r) (plusBoundary r)
  have he : A + B = boxLog g m h r := by
    funext z
    exact (by
      simp only [A, B, Pi.add_apply, boxLog]
      rw [corrected_log_difference g m 0 h (box r) (plusBoundary r) (plusBoundary r) z]
      simp only [ghost_field_add])
  have hB : Integrable B (volume.tilted A) :=
    integrable_finsetSum _ fun x _ => (inside_integrable hd hg m 0 (box r) (plusBoundary r) x).const_mul h
  have hi : Integrable (fun z => Real.exp ((A + B) z)) := by
    rw [he]
    exact corrected_weight_integrable hg m h (box r) (plusBoundary r)
  have H := log_partition_support hA (integral_exp_pos hA) hi hB
  rw [he] at H
  have hE : (∫ z, B z ∂volume.tilted A) =
      h * ∑ x ∈ box r, ∫ φ, φ x ∂specification g m 0 (box r) (plusBoundary r) := by
    simp only [B, A, ← Finset.mul_sum, integral_const_mul, integral_finsetSum _
      (fun x _ => inside_integrable hd hg m 0 (box r) (plusBoundary r) x), inside_mean hg]
    exact congrArg (h * ·) (Finset.sum_coe_sort (box r)
      (fun x => ∫ φ, φ x ∂specification g m 0 (box r) (plusBoundary r)))
  rw [hE] at H
  rw [plusBoxPressure, plusBoxPressure, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right H (box_card_pos r).le

private theorem shell_subset (r : ℕ) : box r ⊆ box (r + 1) := by
  intro x hx
  rw [box, Fintype.mem_piFinset] at hx ⊢
  intro k
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hx k)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem step_in_larger_box (r : ℕ) {x : Site} (hx : x ∈ box r) (k : Fin 4) :
    x + unitVec k ∈ box (r + 1) ∧ x - unitVec k ∈ box (r + 1) := by
  have hf (i : Fin 4) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have hunit (i : Fin 4) : 0 ≤ unitVec k i ∧ unitVec k i ≤ 1 := by
    by_cases h : i = k
    · subst i; simp [unitVec]
    · simp [unitVec, Pi.single_eq_of_ne h]
  constructor <;> rw [box, Fintype.mem_piFinset] <;> intro i <;>
    apply Finset.mem_Icc.mpr <;> simp only [Pi.add_apply, Pi.sub_apply] <;>
    have h₁ := hf i <;> have h₂ := hunit i <;> omega

private theorem ghost_nonnegative (U : Finset Site) (r : ℕ) (x : Site) :
    0 ≤ latticeGhostField U (plusBoundary r) 0 x := by
  simp only [latticeGhostField, zero_add]
  apply Finset.sum_nonneg
  intro k _
  have hρ : 0 ≤ plusBoundary r 0 := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact add_nonneg (by split <;> first | exact hρ | exact le_rfl)
    (by split <;> first | exact hρ | exact le_rfl)

private theorem ghost_upper (U : Finset Site) (r : ℕ) (x : Site) :
    latticeGhostField U (plusBoundary r) 0 x ≤ 8 * plusBoundary r 0 := by
  have hρ : 0 ≤ plusBoundary r 0 := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [latticeGhostField, zero_add]
  calc
    _ ≤ ∑ _ : Fin 4, (plusBoundary r 0 + plusBoundary r 0) := by
      apply Finset.sum_le_sum
      intro k _
      exact add_le_add (by split <;> first | exact hρ | exact le_rfl)
        (by split <;> first | exact hρ | exact le_rfl)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

private theorem ghost_eq_zero {r : ℕ} {x : Site} (hx : x ∈ box r) :
    latticeGhostField (box (r + 1)) (plusBoundary (r + 1)) 0 x = 0 := by
  unfold latticeGhostField
  simp only [(step_in_larger_box r hx _).1, (step_in_larger_box r hx _).2, ite_true,
    add_zero, sum_const_zero]

private theorem shell_card_ratio (r : ℕ) :
    ((box (r + 1) \ box r).card : ℝ) / ((box (r + 1)).card : ℝ) ≤ 8 / (r + 1 : ℝ) := by
  have hc : ((box (r + 1) \ box r).card : ℝ) =
      (2 * (r : ℝ) + 3)^4 - (2 * (r : ℝ) + 1)^4 := by
    rw [Finset.card_sdiff_of_subset (shell_subset r), Nat.cast_sub (Finset.card_le_card (shell_subset r)),
      box_card, box_card]
    push_cast
    ring
  have hb : ((box (r + 1)).card : ℝ) = (2 * (r : ℝ) + 3)^4 := by
    rw [box_card]
    push_cast
    ring
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [hc, hb]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hr, sq_nonneg (r : ℝ), pow_nonneg hr 3, pow_nonneg hr 4]

private theorem zero_box_mean_nonneg (hG : GriffithsGinibre.Stmt)
    {g : ℝ} (hg : 0 < g) (m : ℝ) (r : ℕ) (x : Site) :
    0 ≤ ∫ φ, φ x ∂specification g m 0 (box r) 0 := by
  let D : SiteData Site := SiteData.uniform m 0
  have h := ((hG g hg).2 (box r) D D 1 (fun _ => x) (fun _ => le_rfl)
    (fun _ _ => zero_le_one)).1
  simpa only [Fin.prod_univ_one, D, dataSpecification_uniform] using h

/-- Adding the positive exterior raises the zero-field box pressure. -/
public theorem zero_box_pressure_le_plus (hG : GriffithsGinibre.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {g : ℝ} (hg : 0 < g) (m : ℝ) (r : ℕ) :
    zeroBoxPressure g m 0 r ≤ plusBoxPressure g m 0 r := by
  let A := correctedLog g m 0 (box r) 0
  let B (z : box r → ℝ) := ∑ x : box r, latticeGhostField (box r) (plusBoundary r) 0 x * z x
  have he : A + B = boxLog g m 0 r := by
    funext z
    simp only [A, B, Pi.add_apply, boxLog]
    rw [corrected_log_difference g m 0 0 (box r) 0 (plusBoundary r) z]
    simp only [zero_ghost, sub_zero]
  have hA := corrected_weight_integrable hg m 0 (box r) 0
  have hB : Integrable B (volume.tilted A) := integrable_finsetSum _ fun x _ =>
    (inside_integrable hd hg m 0 (box r) 0 x).const_mul _
  have hi : Integrable (fun z => Real.exp ((A + B) z)) := by
    rw [he]
    exact corrected_weight_integrable hg m 0 (box r) (plusBoundary r)
  have hl := log_partition_support hA (integral_exp_pos hA) hi hB
  rw [he] at hl
  have hn : 0 ≤ ∫ z, B z ∂volume.tilted A := by
    simp only [B, A, integral_finsetSum _ (fun x _ =>
      (inside_integrable hd hg m 0 (box r) 0 x).const_mul _), integral_const_mul, inside_mean hg]
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (ghost_nonnegative _ _ _) (zero_box_mean_nonneg hG hg m r x)
  apply div_le_div_of_nonneg_right _ (box_card_pos r).le
  apply sub_nonneg.mp
  have H := hn.trans hl
  simpa only [A, zero_log_eq] using H

private theorem boundary_sum_le (r : ℕ) (z : box (r + 1) → ℝ) :
    (∑ x : box (r + 1), latticeGhostField (box (r + 1)) (plusBoundary (r + 1)) 0 x * z x) ≤
      (∑ x ∈ box (r + 1) \ box r, glue (box (r + 1)) z 0 x ^ 2) +
        16 * (plusBoundary (r + 1) 0) ^ 2 * ((box (r + 1) \ box r).card : ℝ) := by
  let U := box (r + 1)
  let V := U \ box r
  let b := latticeGhostField U (plusBoundary (r + 1)) 0
  let ρ := plusBoundary (r + 1) 0
  have he : (∑ x : U, b x * z x) = ∑ x ∈ U, b x * glue U z 0 x := by
    calc
      _ = ∑ x : U, b x * glue U z 0 x :=
        Finset.sum_congr rfl fun x _ => by simp only [glue, dite_eq_left x.property]
      _ = _ := Finset.sum_coe_sort U (fun x => b x * glue U z 0 x)
  change (∑ x : U, b x * z x) ≤ (∑ x ∈ V, glue U z 0 x ^ 2) + 16 * ρ ^ 2 * (V.card : ℝ)
  have hsum : (∑ x ∈ V, b x * glue U z 0 x) = ∑ x ∈ U, b x * glue U z 0 x := by
    apply Finset.sum_subset (Finset.sdiff_subset : V ⊆ U)
    intro x hx hn
    have hx' : x ∈ box r := by
      by_contra h
      exact hn (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    rw [show b x = 0 from ghost_eq_zero hx', zero_mul]
  have hconst : (∑ _ ∈ V, (16 * ρ ^ 2)) = 16 * ρ ^ 2 * (V.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [he, ← hsum, ← hconst, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  let t := glue U z 0 x
  have hl : 0 ≤ b x := ghost_nonnegative U (r + 1) x
  have hu : b x ≤ 8 * ρ := ghost_upper U (r + 1) x
  calc
    b x * t ≤ b x * |t| := mul_le_mul_of_nonneg_left (le_abs_self _) hl
    _ ≤ (8 * ρ) * |t| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    _ ≤ t ^ 2 + 16 * ρ ^ 2 := by nlinarith only [sq_nonneg (|t| - 4 * ρ), sq_abs t]

private theorem plusBoundary_sq (r : ℕ) : (plusBoundary r 0)^2 = Real.sqrt r := by
  unfold plusBoundary
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
  norm_num

/-- The positive exterior changes the upper pressure bound by a vanishing surface term. -/
public theorem plus_box_pressure_upper (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (m h : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ r : ℕ,
      plusBoxPressure g m h (r + 1) ≤ zeroBoxPressure g m h (r + 1) + e r := by
  let Ω : Set (ℝ × ℝ) := {(m, h)}
  obtain ⟨C, hfin, -⟩ := hm g hg Ω isCompact_singleton
  let C₀ := max C 0
  let e (r : ℕ) := 8 * ((C₀ + 16 * Real.sqrt (r + 1 : ℝ)) / (r + 1 : ℝ))
  refine ⟨e, ?_, fun r => ?_⟩
  · have ht := tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
    have hinv := tendsto_inv_atTop_zero.comp ht
    have hs := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
    have hq : Tendsto (fun r : ℕ => Real.sqrt ((r : ℝ) + 1) / ((r : ℝ) + 1)) atTop (𝓝 0) := by
      refine hs.congr fun r => ?_
      have hr : 0 < (r : ℝ) + 1 := by positivity
      change (Real.sqrt ((r : ℝ) + 1))⁻¹ = _
      rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.2 hr).ne' hr.ne', one_mul]
      exact (Real.mul_self_sqrt hr.le).symm
    simpa only [e, add_div, ← mul_div_assoc, div_eq_mul_inv, Function.comp_apply, mul_zero, add_zero,
      mul_assoc, add_mul] using ((hinv.const_mul C₀).add (hq.const_mul 16)).const_mul 8
  · let U := box (r + 1)
    let V := U \ box r
    let η := plusBoundary (r + 1)
    let ρ := η 0
    let A := correctedLog g m h U 0
    let B (z : U → ℝ) := ∑ x : U, latticeGhostField U η 0 x * z x
    let Q (z : U → ℝ) := ∑ x ∈ V, glue U z 0 x ^ 2
    let ν : Measure (U → ℝ) := volume.tilted A
    have he : A + B = boxLog g m h (r + 1) := by
      funext z
      simp only [A, B, Pi.add_apply, boxLog]
      rw [corrected_log_difference g m h h U 0 η z]
      have hghost (x : U) : latticeGhostField U η h x - latticeGhostField U 0 h x =
          latticeGhostField U η 0 x := by
        rw [zero_ghost]
        unfold latticeGhostField
        ring
      simp only [hghost]
    have hD : (SiteData.uniform m h : SiteData Site).IsIn Ω :=
      ⟨fun _ => Set.mem_singleton _, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    have hV : V ⊆ U := Finset.sdiff_subset
    have hf := (hfin _ hD U V hV 0 0
      (fun _ _ => by simp only [Pi.zero_apply, abs_zero]; exact le_rfl)).2
    rw [dataSpecification_uniform, specification_corrected_tilt hg] at hf
    have hQm : Measurable (fun φ : Field => ENNReal.ofReal (Real.exp (∑ x ∈ V, φ x ^ 2))) := by
      fun_prop
    rw [lintegral_map hQm (measurable_glue U 0)] at hf
    change (∫⁻ z, ENNReal.ofReal (Real.exp (Q z)) ∂ν) ≤ _ at hf
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hf
    have hQ : Measurable Q :=
      Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp (measurable_glue U 0)).pow_const _
    have hiQ := integrable_exp_of_bound hQ hf
    have hvQ : (∫ z, Real.exp (Q z) ∂ν) ≤ Real.exp (C * V.card) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hiQ (ae_of_all _ fun _ => Real.exp_nonneg _)] at hf
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hf
    have hA := corrected_weight_integrable hg m h U 0
    have hAB : Integrable (fun z => Real.exp ((A + B) z)) := by
      rw [he]
      exact corrected_weight_integrable hg m h U η
    have hi : Integrable (fun z => Real.exp (B z)) ν := by
      change Integrable _ (volume.tilted A)
      rw [integrable_tilted_iff hA]
      simpa only [smul_eq_mul, ← Real.exp_add, Pi.add_apply] using hAB
    let K := 16 * ρ ^ 2 * (V.card : ℝ)
    have hK : (∫ z, Real.exp (B z) ∂ν) ≤ Real.exp ((C + 16 * ρ ^ 2) * V.card) := by
      calc
        _ ≤ ∫ z, Real.exp (Q z) * Real.exp K ∂ν := by
          refine integral_mono hi (hiQ.mul_const _) fun z => ?_
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (boundary_sum_le r z)
        _ ≤ _ := by
          rw [integral_mul_const]
          refine (mul_le_mul_of_nonneg_right hvQ (Real.exp_nonneg _)).trans_eq ?_
          rw [← Real.exp_add]
          congr 1
          unfold K
          ring
    change (∫ z, Real.exp (B z) ∂volume.tilted A) ≤ _ at hK
    rw [integral_exp_tilted] at hK
    have ha := integral_exp_pos hA
    have hab := integral_exp_pos hAB
    have hl := Real.strictMonoOn_log.monotoneOn (div_pos hab ha) (Real.exp_pos _) hK
    rw [Real.log_div hab.ne' ha.ne', Real.log_exp, he] at hl
    have hl' : plusBoxPressure g m h (r + 1) - zeroBoxPressure g m h (r + 1) ≤
        (C + 16 * ρ ^ 2) * (V.card : ℝ) / (U.card : ℝ) := by
      rw [plusBoxPressure, zeroBoxPressure, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ (box_card_pos (r + 1)).le
      simpa only [A, U, zero_log_eq] using hl
    suffices H : plusBoxPressure g m h (r + 1) - zeroBoxPressure g m h (r + 1) ≤ e r by linarith only [H]
    refine hl'.trans ?_
    have hρeq : ρ ^ 2 = Real.sqrt ((r : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using plusBoundary_sq (r + 1)
    rw [hρeq, mul_div_assoc]
    have hrat := shell_card_ratio r
    have hC₀ : 0 ≤ C₀ + 16 * Real.sqrt ((r : ℝ) + 1) := by dsimp [C₀]; positivity
    calc
      _ ≤ (C₀ + 16 * Real.sqrt ((r : ℝ) + 1)) * ((V.card : ℝ) / (U.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (add_le_add_left (le_max_left _ _) _)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ _ := (mul_le_mul_of_nonneg_left hrat hC₀).trans_eq (by dsimp only [e]; ring)

end Phi44.Proofs.Extremal
