module

public import SigmaModel.Proofs.FieldLimit.CouplingDirection.Normalize
public import SigmaModel.Proofs.FieldLimit.CouplingDirection.Energy
public import SigmaModel.Proofs.FieldLimit.CouplingDirection.Scales
public import SigmaModel.Proofs.FieldLimit.CouplingDirection.Profiles
public import SigmaModel.Proofs.FieldLimit.Increments.Stationary
public import SigmaModel.Statements.FieldLimit.Coupling

/-! The stationary endpoint and time-window estimates of L8181–L8185. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace SigmaModel.FieldCouplingDirection

private theorem normalize_scale {n : ℕ} {a : ℝ} (ha : 0 < a) (z : Amb n) :
    ‖a⁻¹ • z‖⁻¹ • (a⁻¹ • z) = ‖z‖⁻¹ • z := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le),
    mul_inv_rev, inv_inv, smul_smul]
  congr 1
  field_simp

/-- Comparison with the normalized anchor at a fixed time, from the two
value estimates in l.field.values. -/
theorem endpoint_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X e : Ω → Amb n} (hX : Measurable X) (he : Measurable e)
    {a A K m : ℝ} (ha : 1 ≤ a) (hA : 0 ≤ A) (hK : 0 ≤ K) (hm : 0 < m)
    (hunit : ∀ o, ‖e o‖ ≤ 1)
    (hval : eLpNorm (fun o => X o - a • e o) 2 P ≤ ENNReal.ofReal (A / m))
    (hdef : eLpNorm (fun o => 1 - ‖e o‖ ^ 2) 2 P ≤ ENNReal.ofReal (K / m)) :
    eLpNorm (fun o => ‖X o‖⁻¹ • X o - e o) 2 P ≤
      ENNReal.ofReal ((2 * A + K) / m) := by
  have ha0 : 0 < a := by linarith
  let z : Ω → Amb n := a⁻¹ • X
  have hz : Measurable z := hX.const_smul _
  have hzval : eLpNorm (z - e) 2 P ≤ ENNReal.ofReal (A / m) := by
    have heq : z - e = a⁻¹ • (fun o => X o - a • e o) := by
      funext o
      change a⁻¹ • X o - e o = a⁻¹ • (X o - a • e o)
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
    rw [heq, eLpNorm_const_smul]
    have hcoef : ‖a⁻¹‖ₑ ≤ (1 : ℝ≥0∞) := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ha)
    exact (mul_le_mul' hcoef hval).trans_eq (one_mul _)
  calc
    _ = eLpNorm (fun o => ‖z o‖⁻¹ • z o - e o) 2 P := by
      congr 1
      funext o
      rw [show z o = a⁻¹ • X o from rfl, normalize_scale ha0]
    _ ≤ _ := by
      refine (normalize_eLpNorm_le (by norm_num) hz he hunit).trans ?_
      calc
        _ ≤ 2 * ENNReal.ofReal (A / m) + ENNReal.ofReal (K / m) :=
          add_le_add (mul_le_mul' le_rfl hzval) hdef
        _ = _ := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          congr 1
          ring

/-- Uniform estimates for one smooth anchor, using its normalized mean and
the energy of the unnormalized field. -/
structure AnchorBounds {n R : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    (X e : Config (Site R R) n → Amb n) (G : (Site R R → Amb n) → Amb n)
    (a A K H m τ : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) G
  value : ∀ q, G (ambient q) = a • e q
  unit : ∀ q, ‖e q‖ ≤ 1
  approx : eLpNorm (fun q => X q - G (ambient q)) 2 μ ≤ ENNReal.ofReal (A / m)
  deficit : eLpNorm (fun q => 1 - ‖e q‖ ^ 2) 2 μ ≤ ENNReal.ofReal (K / m)
  energy : eLpNorm (fun q => (fieldGamma τ G G q).trace) 1 μ ≤ ENNReal.ofReal H

variable {n R : ℕ} [NeZero R] {β r : ℝ}

theorem window_estimate (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    {X e : Config (Site R R) n → Amb n} (hX : Continuous X)
    {G : (Site R R → Amb n) → Amb n} {a A K H m l s T : ℝ}
    (ha : 1 ≤ a) (hA : 0 ≤ A) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hm : 1 ≤ m) (hl : 1 ≤ l) (hmb : m ^ 2 ≤ l ^ 2 * a)
    (hs : 1 ≤ s) (hs' : s ≤ m ^ (1 / 32 : ℝ)) (hT : 0 < T)
    (bounds : AnchorBounds (torusLaw β R R n) X e G a A K H m (pointTime β r))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : IsLangevin β R P q)
    (D : ℝ) (hD : 0 < D)
    (hrev : ∀ (G : Fin n → LocalFun (Site R R) n) (t d : ℝ≥0),
      let τ := (r ^ 2 / β).toNNReal
      eLpNorm (fun o => (WithLp.toLp 2 fun i =>
        (G i).val (q ((t + d) * τ) o) - (G i).val (q (t * τ) o) :
        EuclideanSpace ℂ (Fin n))) 2 P ≤
        ENNReal.ofReal (D * Real.sqrt d) *
          (eLpNorm (fun η => (τ : ℝ) * ∑ i, ∑ x : Site R R, ‖(G i).grad η x‖ ^ 2)
            1 (torusLaw β R R n)) ^ (1 / 2 : ℝ)) :
    let time := fun u : ℝ => (u * pointTime β r).toNNReal
    let dir := fun η => ‖X η‖⁻¹ • X η
    let C := 2 * (2 * A + K) + D * Real.sqrt H * (1 + T) * l ^ 2
    eLpNorm (fun o => dir (q (time s) o) - dir (q 0 o)) 2 P ≤ ENNReal.ofReal (C / m) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) (s + T),
        eLpNorm (fun o => e (q (time u) o) - dir (q 0 o)) 2 P ≤ ENNReal.ofReal (C / m) := by
  let time := fun u : ℝ => (u * pointTime β r).toNNReal
  let dir := fun η => ‖X η‖⁻¹ • X η
  let μ := torusLaw β R R n
  let E := 2 * A + K
  let V := D * Real.sqrt H * (1 + T) * l ^ 2
  have ha0 : 0 < a := by linarith
  have hm0 : 0 < m := by linarith
  have hG : Continuous (fun η : Config (Site R R) n => G (ambient η)) :=
    bounds.smooth.continuous.comp (continuous_pi fun _ =>
      continuous_subtype_val.comp (continuous_apply _))
  have heq (η : Config (Site R R) n) : e η = a⁻¹ • G (ambient η) := by
    rw [bounds.value, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
  have he : Continuous e := by
    rw [show e = (fun η => a⁻¹ • G (ambient η)) from funext heq]
    exact hG.const_smul (a⁻¹ : ℝ)
  have hend (t : ℝ≥0) :
      eLpNorm (fun o => dir (q t o) - e (q t o)) 2 P ≤ ENNReal.ofReal (E / m) := by
    have hmap : MeasurePreserving (q t) P μ :=
      ⟨hq.measurable t, FieldIncrement.stationary_map hq hn hR hβ t⟩
    have hval := bounds.approx
    simp_rw [bounds.value] at hval
    apply endpoint_bound (hX.measurable.comp (hq.measurable t))
      (he.measurable.comp (hq.measurable t)) ha hA hK hm0 (fun o => bounds.unit (q t o))
    · change eLpNorm ((fun η => X η - a • e η) ∘ q t) 2 P ≤ _
      have hc : Continuous (fun η => X η - a • e η) := hX.sub (he.const_smul a)
      rw [eLpNorm_comp_measurePreserving hc.measurable.aestronglyMeasurable hmap]
      exact hval
    · change eLpNorm ((fun η => 1 - ‖e η‖ ^ 2) ∘ q t) 2 P ≤ _
      have hc : Continuous (fun η => 1 - ‖e η‖ ^ 2) :=
        continuous_const.sub (he.norm.pow 2)
      rw [eLpNorm_comp_measurePreserving hc.measurable.aestronglyMeasurable hmap]
      exact bounds.deficit
  have hinc (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (s + T)) :
      eLpNorm (fun o => e (q (time u) o) - e (q 0 o)) 2 P ≤ ENNReal.ofReal (V / m) := by
    have h := reverse_vector hβ hq hrev bounds.smooth hu.1
    have hrate := (window_bounds (b := a ^ 2) hm (by nlinarith) hl
      (by rwa [Real.sqrt_sq ha0.le]) hs' hT hu).2.2
    rw [Real.sqrt_sq ha0.le] at hrate
    have hnorm : eLpNorm (fun o => G (ambient (q (time u) o)) -
        G (ambient (q 0 o))) 2 P ≤ ENNReal.ofReal (D * Real.sqrt u * Real.sqrt H) := by
      apply h.trans
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * Real.sqrt u), Real.sqrt_eq_rpow H,
        ← ENNReal.ofReal_rpow_of_nonneg hH (by norm_num)]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow bounds.energy (by norm_num))
    simp_rw [heq, ← smul_sub]
    rw [show (fun o => a⁻¹ • (G (ambient (q (time u) o)) - G (ambient (q 0 o)))) =
      a⁻¹ • (fun o => G (ambient (q (time u) o)) - G (ambient (q 0 o))) from rfl,
      eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    apply (mul_le_mul' le_rfl hnorm).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = D * Real.sqrt H * (Real.sqrt u / a) := by ring
      _ ≤ D * Real.sqrt H * ((1 + T) * l ^ 2 / m) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = _ := by dsimp [V]; ring
  have hnear (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (s + T)) :
      eLpNorm (fun o => e (q (time u) o) - dir (q 0 o)) 2 P ≤
        ENNReal.ofReal (V / m + E / m) := by
    have hEq : (fun o => e (q (time u) o) - dir (q 0 o)) =
        (fun o => e (q (time u) o) - e (q 0 o)) -
          (fun o => dir (q 0 o) - e (q 0 o)) := by funext o; simp
    rw [hEq, ENNReal.ofReal_add (by dsimp [V]; positivity) (by dsimp [E]; positivity)]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add (hinc u hu) (hend 0))
  have hsum : 0 ≤ E / m := by dsimp [E]; positivity
  have hvs : 0 ≤ V / m := by dsimp [V]; positivity
  change _ ≤ ENNReal.ofReal ((2 * E + V) / m) ∧ _
  constructor
  · have heq' : (fun o => dir (q (time s) o) - dir (q 0 o)) =
        (fun o => dir (q (time s) o) - e (q (time s) o)) +
        (fun o => e (q (time s) o) - dir (q 0 o)) := by funext o; simp
    rw [heq']
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add (hend (time s)) (hnear s ⟨by linarith, by linarith⟩)).trans ?_
    rw [← ENNReal.ofReal_add hsum (add_nonneg hvs hsum)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  · intro u hu
    apply (hnear u hu).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      V / m + E / m ≤ V / m + E / m + E / m := by linarith
      _ = (2 * E + V) / m := by ring

end SigmaModel.FieldCouplingDirection
