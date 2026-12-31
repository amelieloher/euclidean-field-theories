module

public import SigmaModel.Statements.Mass.Rotation
public import SigmaModel.Proofs.Mass.TestResidual.Profile
public import SigmaModel.Proofs.Mass.TestResidual.Telescope
public import SigmaModel.Proofs.Mass.TestResidual.Graph
public import SigmaModel.Proofs.Mass.TestResidual.Scales
public import SigmaModel.Proofs.Lift.ResampleInitial.Moment

/-! MassTestResidualBound, L6303–L6306 and L6320–L6340. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel

namespace MassTestResidual

open FormCalc Bg CostTuples

noncomputable section

variable {n R : ℕ} [NeZero R] {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]

private def charge (A : Matrix (Fin n) (Fin n) ℝ) (χ : Config (Site R R) n → ℝ)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (x : Site R R) : ℝ :=
  ∫ q, χ q * ∑ i : Fin n, rotField A q x i * W q (fun _ => (x, i)) ∂μ

private def energy (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (x : Site R R) : ℝ :=
  ∫ q, ∑ i : Fin n, (W q (fun _ => (x, i))) ^ 2 ∂μ

private theorem charge_integrable (A : Matrix (Fin n) (Fin n) ℝ)
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (hW : Continuous W)
    (x : Site R R) :
    Integrable (fun q => χ q * ∑ i : Fin n, rotField A q x i * W q (fun _ => (x, i))) μ := by
  apply Integrable.bdd_mul _ hχ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hχ₁ q)
  exact Tools.integrable_continuous_config (continuous_finsetSum _ fun i _ =>
    (continuous_rot_component A x i).mul ((continuous_apply _).comp hW))

private theorem energy_integrable (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (hW : Continuous W) (x : Site R R) :
    Integrable (fun q => ∑ i : Fin n, (W q (fun _ => (x, i))) ^ 2) μ :=
  Tools.integrable_continuous_config (continuous_finsetSum _ fun _i _ =>
    ((continuous_apply _).comp hW).pow 2)

omit [IsFiniteMeasure μ] [NeZero R] in
private theorem energy_nonneg (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (x : Site R R) : 0 ≤ energy (μ := μ) W x :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sum_charge (A : Matrix (Fin n) (Fin n) ℝ)
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (hW : Continuous W)
    (Q : Finset (Site R R)) :
    ∑ x ∈ Q, charge (μ := μ) A χ W x = ∫ q, χ q * tileAction Q A W q ∂μ := by
  unfold charge tileAction
  rw [← integral_finsetSum Q (fun x _ => charge_integrable (μ := μ) A χ hχ hχ₁ W hW x)]
  simp only [Finset.mul_sum]

private theorem sum_energy (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (hW : Continuous W) (Q : Finset (Site R R)) :
    ∑ x ∈ Q, energy (μ := μ) W x = ∫ q, tileEnergy Q W q ∂μ := by
  unfold energy tileEnergy
  exact (integral_finsetSum Q (fun x _ => energy_integrable W hW x)).symm

private theorem energy_norm (V : FormSp ℝ μ 1)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (hW : Continuous W)
    (hV : IsClass V W) (Q : Finset (Site R R)) :
    √(∑ x ∈ Q, energy (μ := μ) W x) ≤ ‖V‖ := by
  rw [← Real.sqrt_sq (norm_nonneg V)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ x : Site R R, energy (μ := μ) W x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => energy_nonneg W x)
    _ = _ := by
      rw [sum_energy W hW Finset.univ, Subdivision.class_norm_sq hV]
      apply integral_congr_ae
      filter_upwards [] with q
      rw [one_norm_sq]
      simp only [tileEnergy, one_arr_apply]

private theorem weighted_sum_charge (A : Matrix (Fin n) (Fin n) ℝ)
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (hW : Continuous W)
    (V : FormSp ℝ μ 1) (hV : IsClass V W) (o : Site R R) (ℓ M : ℕ) :
    ∑ x ∈ massRotationBox o ℓ M, massRotationProfile o ℓ M x * charge (μ := μ) A χ W x =
      ∫ q, χ q * massRotationAction o ℓ M A V q ∂μ := by
  unfold charge
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun x _ => (charge_integrable A χ hχ hχ₁ W hW x).const_mul _)]
  apply integral_congr_ae
  filter_upwards [hV] with q hq
  change V.val q = arr (W q) at hq
  rw [massRotationAction, hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [one_arr_apply]
  ring

private theorem trace_mean {L j : ℕ} {β K : ℝ} {B : ℕ → ℝ} (hn : 0 < n)
    (hβ : 0 < β) (hK : 0 < K) (hB : ∀ i ≤ j, 0 < B i)
    (htrace : MassTraceControl n L j R β 2 K B) (i : ℕ) (hi : i ≤ j) (a : Site R R) :
    let F := fun η => traceCost (condLaw β (square a (L ^ i)) η) (β / (↑(L ^ i) : ℝ) ^ 2)
    let ν := torusLaw β R R n
    Integrable F ν ∧ (∫ η, F η ∂ν) ≤ K * B i / β := by
  intro F ν
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β R R
  obtain ⟨hm, hb⟩ := htrace i hi a
  change eLpNorm F (ENNReal.ofReal 2) ν ≤ ENNReal.ofReal (K * B i / β) at hb
  have hb' : eLpNorm F 2 ν ≤ ENNReal.ofReal (K * B i / β) := by
    convert hb using 1; norm_num
  have hmem : MemLp F 2 ν := lt_of_le_of_lt hb' ENNReal.ofReal_lt_top
  have hiF : Integrable F ν := hmem.integrable (by norm_num)
  have hBi := hB i hi
  refine ⟨hiF, ?_⟩
  exact (le_trans (le_abs_self _) abs_integral_le_integral_abs).trans
    (by simpa only [Real.norm_eq_abs] using
      LiftInitial.integral_norm_le_of_eLpNorm_two ν F hiF (by positivity) hb')

private theorem smooth_tile_bound (hn : 0 < n) {L j M : ℕ} (hL : 0 < L)
    {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) (B : ℕ → ℝ)
    (hB : ∀ i ≤ j, 0 < B i) (htrace : MassTraceControl n L j R β 2 K B)
    (hM : L ^ j ≤ M) (hR : M ≤ R)
    (o : Site R R) (a : Fin n × Fin n) (ha : a ∈ planes n)
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1)
    (hχX : DependsOn χ (↑(massRotationBox o (L ^ j) M) : Set (Site R R))ᶜ)
    (v : Smooth ℝ (Site R R) n 0) :
    let W := v.ext (fun _ => 1)
    let ν := torusLaw β R R n
    ∀ i ≤ j, ∀ x : Site R R, square x (L ^ i) ⊆ massRotationBox o (L ^ j) M →
      |∑ y ∈ square x (L ^ i), charge (μ := ν) (planeGen a.1 a.2) χ W y| ≤
        (L : ℝ) ^ i * √(K * B i / β) *
          √(∑ y ∈ square x (L ^ i), energy (μ := ν) W y) := by
  intro W ν i hi x hx
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β R R
  let Q := square x (L ^ i)
  have hW : Continuous W := by
    rw [show W = (v.d (fun _ => 1)).val from (v.val_d _).symm]
    exact (SmoothFormClass.proof ℝ (Site R R) n 1 (v.d (fun _ => 1)) (fun _ => 1)).2.1
  have hQ : Q.Nonempty := ⟨x, mem_square_coords.mpr
    ⟨0, pow_pos hL _, 0, pow_pos hL _, by simp [squareCorner]⟩⟩
  have hχQ : DependsOn χ (↑Q : Set (Site R R))ᶜ :=
    fun _ _ he => hχX (fun y hy => he y (fun hz => hy (hx hz)))
  have ht := trace_mean hn hβ hK hB htrace i hi x
  have hp := (tile_pair hn β (↑(L ^ i)) hβ (by positivity) Q hQ a ha χ hχ hχ₁ hχQ v
    (K * B i / β) ht.1 ht.2).2
  have hsize : L ^ i ≤ R := (Nat.pow_le_pow_right hL hi).trans (hM.trans hR)
  rw [CostTuples.square_card x hsize, Nat.cast_pow, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Nat.cast_pow] at hp
  rw [sum_charge _ χ hχ hχ₁ W hW, sum_energy W hW]
  exact hp

private theorem smooth_bound {L j k : ℕ} (hn : 0 < n) (hL : 2 ≤ L)
    {β K slope C : ℝ} (hβ : 0 < β) (hK : 0 < K) (B : ℕ → ℝ) (hBj : 1 ≤ B j)
    (hB : ∀ i ≤ j, 0 < B i ∧ B i ≤ B j + slope * (j - i : ℕ))
    (htrace : MassTraceControl n L j R β 2 K B) (hk : 64 ≤ L ^ k)
    (hR : 4 * (L ^ k * L ^ j + 2) ≤ R)
    (hC : 0 < C)
    (hs : (∑ i ∈ Finset.range j, (Real.log 8)⁻¹ / (L : ℝ) ^ j *
        (L : ℝ) ^ (i + 1) * √(K * B i / β)) + √(K * B j / β) ≤ C * √(B j / β))
    (o : Site R R) (a : Fin n × Fin n) (ha : a ∈ planes n)
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1)
    (hχX : DependsOn χ (↑(massRotationBox o (L ^ j) (L ^ k * L ^ j)) :
      Set (Site R R))ᶜ) (v : Smooth ℝ (Site R R) n 0) :
    let ν := torusLaw β R R n
    let V := cls ν (v.ext (fun _ => 1))
    |∫ q, χ q * massRotationAction o (L ^ j) (L ^ k * L ^ j) (planeGen a.1 a.2) V q ∂ν| ≤
      C * (L ^ k * L ^ j : ℕ) * √(B j / β) * ‖V‖ := by
  intro ν V
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β R R
  let ℓ := L ^ j
  let M := L ^ k * ℓ
  let X := massRotationBox o ℓ M
  let W := v.ext (fun _ => 1)
  let A := planeGen a.1 a.2
  have hℓ : 0 < ℓ := pow_pos (by omega) _
  have hM : 64 * ℓ ≤ M := Nat.mul_le_mul_right ℓ hk
  have hMR : M ≤ R := by dsimp [M, ℓ] at *; omega
  have hW : Continuous W := by
    rw [show W = (v.d (fun _ => 1)).val from (v.val_d _).symm]
    exact (SmoothFormClass.proof ℝ (Site R R) n 1 (v.d (fun _ => 1)) (fun _ => 1)).2.1
  have hV : IsClass V W := ((SmoothFormClass.proof ℝ (Site R R) n 0 v
    (fun _ => 1)).2.2 ν).2.1
  let T : TileCharges L j M X :=
    { charge := charge (μ := ν) A χ W
      energy := energy (μ := ν) W
      profile := massRotationProfile o ℓ M
      cost := fun i => √(K * B i / β)
      lip := (Real.log 8)⁻¹ / ℓ
      energy_nonneg := energy_nonneg W
      cost_nonneg := fun _ => Real.sqrt_nonneg _
      lip_nonneg := div_nonneg (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (by positivity)
      tile := smooth_tile_bound hn (by omega) hβ hK B (fun i hi => (hB i hi).1) htrace
        (by omega : ℓ ≤ M) hMR o a ha χ hχ hχ₁ hχX v
      profile_bound := fun x _ => profile_abs_le_one hℓ hM o x
      diff := fun x hx u w hu hw hy => profile_offset_diff hℓ hM hR o x hu hw hx hy }
  let d := ((M - ℓ) / 2 : ℕ)
  let z := o - ((d : ZMod R), (d : ZMod R))
  have h := T.box_profile (by omega) k rfl hMR z rfl
  change |∑ x ∈ X, massRotationProfile o ℓ M x * charge (μ := ν) A χ W x| ≤
    (M : ℝ) * (T.variation j + T.cost j) * √(∑ x ∈ X, energy (μ := ν) W x) at h
  have hv : T.variation j + T.cost j ≤ C * √(B j / β) := by
    simpa only [TileCharges.variation, T, ℓ, Nat.cast_pow] using hs
  have hnrm := energy_norm V W hW hV X
  have hnon : 0 ≤ T.variation j + T.cost j :=
    add_nonneg (T.variation_nonneg j) (T.cost_nonneg j)
  rw [weighted_sum_charge A χ hχ hχ₁ W hW V hV o ℓ M] at h
  refine h.trans ?_
  calc
    _ ≤ (M : ℝ) * (C * √(B j / β)) * ‖V‖ := by gcongr
    _ = _ := by change _ = C * (M : ℝ) * √(B j / β) * ‖V‖; ring

end

end MassTestResidual

open MassTestResidual FormCalc MeasureTheory in
theorem MassTestResidualBound.proof : MassTestResidualBound.Stmt := by
  intro n L hn hL K slope hK hslope
  obtain ⟨C, hC, hscale⟩ := scale_sum_bound L hL K slope hK hslope
  refine ⟨C, hC, ?_⟩
  intro β B j k R _ hβ hBj _ hk hR hB htrace o a ha μ X χ hχ hχ₁ hχX V
  let : IsProbabilityMeasure (torusLaw β R R n) := isProbabilityMeasure_torusLaw (by omega) β R R
  exact action_of_smooth_bound o (L ^ j) (L ^ k * L ^ j) (planeGen a.1 a.2)
    χ hχ hχ₁ (C * (L ^ k * L ^ j : ℕ) * √(B j / β))
    (smooth_bound (by omega) hL hβ hK B hBj hB htrace hk hR hC
      (hscale β B j hβ hBj hB) o a ha χ hχ hχ₁ hχX) V

end SigmaModel
