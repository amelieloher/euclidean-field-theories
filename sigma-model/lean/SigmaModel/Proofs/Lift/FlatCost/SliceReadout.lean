module

public import SigmaModel.Proofs.Lift.FlatCost.LocalSlice
public import SigmaModel.Proofs.Lift.FlatCost.Scale
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-! Transfer the normalized graph formulas to the common chart of L3881 and L3892. -/

@[expose] public section

open scoped Matrix RealInnerProductSpace Topology
open Set Filter
namespace SigmaModel.LiftFlat

open Bg (spinProj)

noncomputable section

def coordinateMap {X : Type} [Fintype X] {n : ℕ} (x : X) :
    (X × Fin n → ℝ) →L[ℝ] Amb n :=
  ({ toFun := fun z => coordinatesAt z x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : (X × Fin n → ℝ) →ₗ[ℝ] Amb n).mkContinuous
    (n + 1 : ℝ) (fun z => norm_coordinatesAt_le z x)

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev Fine := (liftAux L D.strength).Grp 0
abbrev Coarse := (liftAux L D.strength).Grp 1

def sliceMap {I : Type} [Fintype I] (R : ℝ) (X : I → Fine D) (Y : I → Coarse D) :
    D.CommonCoords →L[ℝ] Slice I n :=
  (0 : D.CommonCoords →L[ℝ] ℝ).prod ((0 : D.CommonCoords →L[ℝ] Amb n).prod
    ((ContinuousLinearMap.pi fun i => (R⁻¹ • coordinateMap (Y i)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi fun i => (R⁻¹ • coordinateMap (X i)).comp
      (ContinuousLinearMap.snd ℝ _ _))))

def sliceAt {I : Type} [Fintype I] (R : ℝ) (e : Sph n) (X : I → Fine D) (Y : I → Coarse D)
    (p : D.CommonCoords) : Slice I n :=
  ((spinNoise D.strength * R) ^ 2, (e : Amb n), 0, 0) + sliceMap D R X Y p

theorem sliceMap_apply {I : Type} [Fintype I] (R : ℝ) (X : I → Fine D) (Y : I → Coarse D)
    (p : D.CommonCoords) :
    sliceMap D R X Y p =
      (0, 0, (fun i => R⁻¹ • coordinatesAt p.1 (Y i)),
        (fun i => R⁻¹ • coordinatesAt p.2 (X i))) := by
  simp [sliceMap, coordinateMap]
  exact ⟨rfl, rfl⟩

theorem sliceMap_bound {I : Type} [Fintype I] (R : ℝ) (hR : (n + 1 : ℝ) ≤ R)
    (X : I → Fine D) (Y : I → Coarse D) : ‖sliceMap D R X Y‖ ≤ 1 := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [sliceMap_apply, one_mul]
  simp only [Prod.norm_def, norm_zero, max_le_iff]
  have hc : R⁻¹ * (n + 1 : ℝ) ≤ 1 := (inv_mul_le_iff₀ hr).mpr (by simpa using hR)
  refine ⟨norm_nonneg p, norm_nonneg p, ?_, ?_⟩
  · change _ ≤ ‖p‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr
    intro i
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ R⁻¹ * ((n + 1 : ℝ) * ‖p.1‖) :=
        mul_le_mul_of_nonneg_left (norm_coordinatesAt_le _ _) (by positivity)
      _ ≤ ‖p‖ := by
        rw [← mul_assoc]
        simpa using mul_le_mul hc (norm_fst_le p) (norm_nonneg _) zero_le_one
  · change _ ≤ ‖p‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr
    intro i
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ R⁻¹ * ((n + 1 : ℝ) * ‖p.2‖) :=
        mul_le_mul_of_nonneg_left (norm_coordinatesAt_le _ _) (by positivity)
      _ ≤ ‖p‖ := by
        rw [← mul_assoc]
        simpa using mul_le_mul hc (norm_snd_le p) (norm_nonneg _) zero_le_one

theorem sliceAt_mem {I : Type} [Fintype I] (R : ℝ) (e : Sph n) (X : I → Fine D)
    (Y : I → Coarse D) (p : D.CommonCoords) (hR : 0 < R)
    (hg : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖p.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖p.2‖ ≤ R) :
    sliceAt D R e X Y p ∈ sliceBox I n := by
  rw [sliceAt, sliceMap_apply]
  simp only [Prod.mk_add_mk, add_zero, zero_add, sliceBox, mem_prod, Metric.mem_closedBall,
    dist_zero_right]
  refine ⟨?_, e.property, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [mul_pow, ← sq_abs (spinNoise D.strength), ← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hR.le) hg 2).trans (by norm_num)
  all_goals
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR, mul_one]
  · exact (norm_coordinatesAt_le _ _).trans hw
  · exact (norm_coordinatesAt_le _ _).trans hz

private theorem graphHeight_rescale {g R : ℝ} (hR : 0 < R) (u : Amb n) :
    graphHeight (g ^ 2) (R • u) = graphHeight ((g * R) ^ 2) u := by
  unfold graphHeight
  rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow, mul_pow]
  congr 1
  ring

private theorem tangentRead_rescale {g R : ℝ} (hR : 0 < R) (u z : Amb n) :
    tangentRead (g ^ 2) (R • u) (R • z) =
      R • tangentRead ((g * R) ^ 2) u z := by
  unfold tangentRead
  simp only [graphHeight_rescale hR, real_inner_smul_left, real_inner_smul_right,
    smul_add, smul_smul]
  congr 2
  ring

theorem slice_input_read {I : Type} [Fintype I] (R : ℝ) (e : Sph n) (X : I → Fine D)
    (p : D.CommonCoords) (i : I) (hR : 0 < R) (hR' : R ≤ Real.log D.strength ^ 60)
    (hs : 0 < Real.log D.strength) (hb : 0 < D.strength)
    (hg : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖p.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖p.2‖ ≤ R) :
    let A := sliceAt D R e X (D.chart.parent ∘ X) p
    let v := sliceInput A i
    let q := (D.commonRead e p).1 (X i)
    let g := spinNoise D.strength
    (q : Amb n) = graphHeight A.1 v • (e : Amb n) + (g * R) • v ∧
      coordinatesAt (D.chart.flatCoords e p.1 p.2) (X i) = R • v := by
  intro A v q g
  let u := spinProj e (coordinatesAt p.1 (D.chart.parent (X i)))
  let z := spinProj e (coordinatesAt p.2 (X i))
  have hu : ‖u‖ ≤ R := (proj_norm_le e _).trans ((norm_coordinatesAt_le _ _).trans hw)
  have hz' : ‖z‖ ≤ R := (proj_norm_le e _).trans ((norm_coordinatesAt_le _ _).trans hz)
  have hread := common_graph D.chart e p.1 p.2 (X i) hs (hz'.trans hR')
    ((mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans (hg.trans (by norm_num)))
    ((mul_le_mul_of_nonneg_left hz' (abs_nonneg _)).trans (hg.trans (by norm_num)))
  have hv₀ : v = tangentRead ((g * R) ^ 2) (R⁻¹ • u) (R⁻¹ • z) := by
    simp only [v, sliceInput, sliceOutput, A, sliceAt, sliceMap_apply, Prod.mk_add_mk,
      add_zero, zero_add, Function.comp_apply, Bg.ZonalWeighted.proj_smul, u, z, g]
  have hv : tangentRead (g ^ 2) u z = R • v := by
    rw [hv₀, ← tangentRead_rescale hR, smul_smul, smul_smul, mul_inv_cancel₀ hR.ne',
      one_smul, one_smul]
  have hproj : spinProj e q = (g * R) • v := by
    have he : spinProj e q = g • tangentRead (g ^ 2) u z := hread.2
    rw [he, hv, smul_smul]
  have hA : A.1 = (g * R) ^ 2 := by simp [A, sliceAt, sliceMap_apply, g]
  refine ⟨?_, ?_⟩
  · rw [hA]
    exact graph_repr e q hread.1.le hproj
  change g⁻¹ • spinProj (e : Amb n) (q : Amb n) = _
  have hgn : g ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hb).ne'
  rw [hproj, smul_smul, ← mul_assoc, inv_mul_cancel₀ hgn, one_mul]

theorem slice_output_read {I : Type} [Fintype I] (R : ℝ) (e : Sph n) (X : I → Fine D)
    (Y : I → Coarse D) (p : D.CommonCoords) (i : I) (hR : 0 < R)
    (hg : |spinNoise D.strength| * R ≤ 1 / 64) (hw : (n + 1 : ℝ) * ‖p.1‖ ≤ R) :
    let A := sliceAt D R e X Y p
    let u := sliceOutput A i
    let V := (D.commonRead e p).2 (Y i)
    (V : Amb n) = graphHeight A.1 u • (e : Amb n) + (spinNoise D.strength * R) • u ∧
      spinProj e (coordinatesAt p.1 (Y i)) = R • u := by
  intro A u V
  let v := spinProj e (coordinatesAt p.1 (Y i))
  have hv : ‖v‖ ≤ R := (proj_norm_le e _).trans ((norm_coordinatesAt_le _ _).trans hw)
  have he : u = R⁻¹ • v := by
    simp only [u, A, sliceOutput, sliceAt, sliceMap_apply, Prod.mk_add_mk, add_zero, zero_add,
      Bg.ZonalWeighted.proj_smul, v]
  have hv' : v = R • u := by rw [he, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  refine ⟨?_, hv'⟩
  have h := output_graph D.chart e p.1 (Y i)
    ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans (hg.trans (by norm_num)))
  change (V : Amb n) = graphHeight (spinNoise D.strength ^ 2) v • (e : Amb n) +
    spinNoise D.strength • v at h
  rw [hv', graphHeight_rescale hR, smul_smul] at h
  have hA : A.1 = (spinNoise D.strength * R) ^ 2 := by simp [A, sliceAt, sliceMap_apply]
  rwa [hA]

def commonOpen : Set D.CommonCoords :=
  {p | ‖p.1‖ < 2 * Real.log D.strength ^ (58 : ℕ) ∧
    ‖p.2‖ < 2 * Real.log D.strength ^ (58 : ℕ)}

theorem commonOpen_isOpen : IsOpen (commonOpen D) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

theorem commonBox_subset_open (hs : 1 ≤ Real.log D.strength) :
    D.commonBox 58 ⊆ commonOpen D := by
  intro p hp
  have h1 : ‖p.1‖ ≤ Real.log D.strength ^ (45 : ℕ) := hp.1
  have h2 : ‖p.2‖ ≤ Real.log D.strength ^ (58 : ℕ) := by
    have h := hp.2
    rw [show (58 : ℝ) = (58 : ℕ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hp58 := pow_pos (zero_lt_one.trans_le hs) 58
  have hpow : Real.log D.strength ^ (45 : ℕ) ≤ Real.log D.strength ^ (58 : ℕ) :=
    pow_le_pow_right₀ hs (by decide)
  exact ⟨(h1.trans hpow).trans_lt (by linarith),
    h2.trans_lt (by linarith)⟩

theorem commonOpen_scaled {p : D.CommonCoords} (h : p ∈ commonOpen D) :
    (n + 1 : ℝ) * ‖p.1‖ ≤ (2 * (n + 1) : ℝ) * Real.log D.strength ^ 58 ∧
    (n + 1 : ℝ) * ‖p.2‖ ≤ (2 * (n + 1) : ℝ) * Real.log D.strength ^ 58 := by
  constructor
  · convert mul_le_mul_of_nonneg_left h.1.le (by positivity : 0 ≤ (n + 1 : ℝ)) using 1
    ring
  · convert mul_le_mul_of_nonneg_left h.2.le (by positivity : 0 ≤ (n + 1 : ℝ)) using 1
    ring

def anchor : D.CommonCoords →L[ℝ] D.CommonCoords :=
  (ContinuousLinearMap.fst ℝ _ _).prod 0

theorem anchor_le : ‖anchor D‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (by
    intro p
    change ‖(p.1, (0 : D.InputCoord → ℝ))‖ ≤ _
    simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), one_mul]
    exact le_max_left _ _)

theorem anchor_maps (hs : 1 ≤ Real.log D.strength) :
    MapsTo (anchor D) (D.commonBox 58) (D.commonBox 58) := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  change ‖(0 : D.InputCoord → ℝ)‖ ≤ _
  rw [norm_zero]
  exact Real.rpow_nonneg (zero_le_one.trans hs) _

end

end SigmaModel.LiftFlat
