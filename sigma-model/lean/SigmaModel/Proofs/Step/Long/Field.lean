module

public import SigmaModel.Proofs.Step.OrbitDomination.Sample
public import SigmaModel.Proofs.Step.OrbitDomination.Field
public import SigmaModel.Proofs.Step.Long.Sample
public import SigmaModel.Proofs.Step.Long.Chart

/-! Unmarked sample coordinates and their derivatives for MovedLong (L1875–L1878). -/

public section

namespace SigmaModel.MovedLongAux

open Filter GaussianCoordinates OrbitDomination LiftFlatScore
open scoped Matrix Topology

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G)

/-- Unmarked mean state before sampling. -/
@[expose] noncomputable def meanState (V : Config G' n) : StepState n G G' :=
  ⟨X.regionOf x Q, ∅, V, fun y => X.parent V y⟩

@[simp] theorem withFixed_empty (V : Config G' n) (η : Config (X.fixed (X.regionOf x Q) ∅) n) :
    X.withFixed (X.regionOf x Q) ∅ V η = fun y => X.parent V y := by
  funext y
  simp [StepOn.withFixed, StepOn.fixed, near_empty X]

/-- With no marks, changing the reference input spins does not change the mean. -/
theorem predicted_meanState_change (V U : Config G' n) (y : G) :
    X.predicted { meanState X x Q V with V := U } y =
      X.predicted (meanState X x Q U) y := by
  classical
  simp [StepOn.predicted, StepOn.mu, StepOn.affine, meanState, StepOn.fixed, near_empty X]
  rfl

private theorem mean_tangent (V : Config G' n) (y : G) :
    inner ℝ (X.parent V y : Amb n) (X.mu (meanState X x Q V) y) = 0 := by
  classical
  unfold StepOn.mu
  split_ifs with hy
  · simp only [tangentMean, inner_neg_right]
    have he : ‖(X.parent V y : Amb n)‖ = 1 := by simp
    simp [tang, inner_sub_right, inner_smul_right, he, meanState]
  · exact inner_zero_right _

theorem mean_smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {r : ℕ} {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hco : X.T.IsCoarse X.g X.T')
    (V : D → Config G' n) (hV : ∀ y, ContDiff ℝ r (fun z => (V z y : Amb n)))
    (y : angleSites X x Q) :
    ContDiff ℝ r (fun z => X.mu (meanState X x Q (V z)) y) := by
  let η : Config (X.fixed (X.regionOf x Q) ∅) n := fun y => X.parent (V 0) y
  have h := TransferSmooth.mu_smooth X hg hco _ ∅ η V hV ⟨y, angleSites_free X x Q y⟩
  simpa only [withFixed_empty, meanState] using h

/-- In the interior of the mean chart the sampled coordinate is the tangent projection of
the predicted spin plus the fixed ambient Gaussian displacement. -/
theorem coord_germ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hco : X.T.IsCoarse X.g X.T')
    (V : D → Config G' n) (hV : ∀ y, ContDiff ℝ 8 (fun z => (V z y : Amb n)))
    (a : D) (y : angleSites X x Q)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
    (hsmall : ‖X.mu (meanState X x Q (V a)) y‖ < 1) :
    let e := fun t => X.parent (V t) y
    let p := fun t => X.predicted (meanState X x Q (V t)) y
    let z := X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)
    (fun t => movedCoord X x Q (V t) Z y) =ᶠ[𝓝 a]
      fun t => tang (e t : Amb n) ((p t : Amb n) + z) := by
  dsimp only
  have hs := mean_smooth X x Q hg hco V hV y
  filter_upwards [hs.continuous.continuousAt.norm.eventually_lt continuousAt_const hsmall]
    with t ht
  let e := X.parent (V t) y
  let μ := X.mu (meanState X x Q (V t)) y
  have hi : inner ℝ (e : Amb n) μ = 0 := mean_tangent X x Q (V t) y
  have hμ : tang (e : Amb n) μ = μ := by simp [tang, hi]
  have hp : tang (e : Amb n) (X.predicted (meanState X x Q (V t)) y : Amb n) = μ := by
    rw [StepOn.predicted]
    exact (TransferSmooth.tang_chartSpin e μ (by simpa only [hμ] using ht.le)).trans hμ
  unfold movedCoord tangentSample
  simp only [withFixed_empty, meanState] at hp ⊢
  have hlin (v w : Amb n) (c : ℝ) :
      tang (e : Amb n) (v + c • w) = tang (e : Amb n) v + c • tang (e : Amb n) w := by
    change tangL (e : Amb n) (v + c • w) = _
    rw [map_add, map_smul]
    rfl
  rw [hlin, hp]
  rfl

/-- The sampled coordinate is tangent for every parameter value. -/
theorem coord_inner_zero (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) (y : angleSites X x Q) :
    inner ℝ (X.parent V y : Amb n) (movedCoord X x Q V Z y) = 0 := by
  unfold movedCoord tangentSample
  simp only [withFixed_empty]
  have hm := mean_tangent X x Q V y
  simp only [meanState] at hm
  have he : ‖(X.parent V y : Amb n)‖ = 1 := by simp
  simp [inner_add_right, inner_smul_right, hm, tang, inner_sub_right, he]

/-- At a tested angle site the literal sample is its graph-chart representative. -/
theorem sample_angle_eq (V : Config G' n) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
    (y : angleSites X x Q) :
    movedSample X x Q V Z y = chartConfig X x Q V (movedCoord X x Q V Z) y := by
  classical
  simp only [movedSample, StepOn.sample, angleSites_free X x Q y, dite_true,
    chartConfig, y.property, movedCoord]

/-- A sample at a tested site preserves the parent's derivative weight, with a polynomial
in the common field bound and the size of the ambient noise. -/
theorem sample_positive (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) {A₀ : ℕ → ℝ},
      X.g.IsRegular A₀ → X.T.IsCoarse X.g X.T' →
      (V : D → Config G' n) → (∀ y, ContDiff ℝ 8 (fun z => (V z y : Amb n))) →
      ∀ (a : D) (y : angleSites X x Q) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
        (w B J : ℝ),
      0 ≤ w → w ≤ 1 → 1 ≤ B → 1 ≤ J →
      ‖X.mu (meanState X x Q (V a)) y‖ < 1 →
      1 + ‖X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)‖ ≤ J →
      (∀ j ≤ 8, 0 < j →
        ‖iteratedFDeriv ℝ j (fun t => (X.parent (V t) y : Amb n)) a‖ ≤ B * w) →
      (ContDiffAt ℝ 8 (fun t => (X.predicted (meanState X x Q (V t)) y : Amb n)) a ∧
        ∀ j ≤ 8, 0 < j →
          ‖iteratedFDeriv ℝ j (fun t => (X.predicted (meanState X x Q (V t)) y : Amb n)) a‖ ≤
            B * w) →
      let coord := fun t => movedCoord X x Q (V t) Z y
      let q := fun t => (chartConfig X x Q (V t) (movedCoord X x Q (V t) Z) y : Amb n)
      let R := C * J ^ 9 * B ^ 81
      (ContDiffAt ℝ 8 coord a ∧
        ∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j coord a‖ ≤ R * w) ∧
      (‖coord a‖ ≤ 1 / 2 → ContDiffAt ℝ 8 q a ∧
        ∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j q a‖ ≤ R * w) := by
  obtain ⟨C₁, hC₁, hproj⟩ := projection_positive n
  obtain ⟨C₂, hC₂, hchart⟩ := graph_positive n
  refine ⟨C₂ * C₁ ^ 9, one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hC₁), ?_⟩
  intro 𝕜 G G' D _ _ _ _ _ X x Q A₀ hg hc V hV a y Z w B J hw hw' hB hJ hμ hZ he hp
    coord q R
  let e := fun t => X.parent (V t) y
  let p := fun t => X.predicted (meanState X x Q (V t)) y
  let z := X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)
  let L := C₁ * J * B ^ 9
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₁ hJ) (one_le_pow₀ hB)
  have hBL : B ≤ L := by
    dsimp [L]
    calc
      _ ≤ B ^ 9 := le_self_pow₀ hB (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hC₁ hJ)
  have hmax : max 1 (B * w) ≤ B := max_le hB
    (mul_le_of_le_one_right (zero_le_one.trans hB) hw')
  have hes : ContDiffAt ℝ 8 (fun t => (e t : Amb n)) a := (hV _).contDiffAt
  have h := hproj e p z (B * w) (by positivity) hes hp.1 he hp.2
  have hgerm := coord_germ X x Q hg hc V hV a y Z hμ
  have hcs : ContDiffAt ℝ 8 coord a := h.1.congr_of_eventuallyEq hgerm
  have hcb (j : ℕ) (hj : j ≤ 8) (hj₀ : 0 < j) :
      ‖iteratedFDeriv ℝ j coord a‖ ≤ L * w := by
    rw [(hgerm.iteratedFDeriv ℝ j).eq_of_nhds]
    calc
      _ ≤ C₁ * (1 + ‖z‖) * (B * w) * (max 1 (B * w)) ^ 8 := h.2 j hj hj₀
      _ ≤ C₁ * J * (B * w) * B ^ 8 := by gcongr
      _ = _ := by dsimp [L]; ring
  have hRL : C₂ * L ^ 9 = R := by dsimp [L, R]; simp [mul_pow]; ring
  have hLR : L ≤ R := by
    rw [← hRL]
    exact (le_self_pow₀ hL (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hC₂)
  refine ⟨⟨hcs, fun j hj hj₀ => (hcb j hj hj₀).trans
    (mul_le_mul_of_nonneg_right hLR hw)⟩, fun hsmall => ?_⟩
  have hq := hchart e coord (L * w) (by positivity) hes hcs
    (fun j hj hj₀ => (he j hj hj₀).trans (mul_le_mul_of_nonneg_right hBL hw))
    hcb (fun t => coord_inner_zero X x Q (V t) Z y) hsmall
  have heq : q = fun t => (chartSpin (e t) (coord t) : Amb n) := by
    funext t
    simp [q, chartConfig, y.property, e, coord]
  rw [heq]
  refine ⟨hq.1, fun j hj hj₀ => (hq.2 j hj hj₀).trans ?_⟩
  have hmaxL : max 1 (L * w) ≤ L := max_le hL
    (mul_le_of_le_one_right (zero_le_one.trans hL) hw')
  calc
    _ ≤ C₂ * (L * w) * L ^ 8 := by gcongr
    _ = R * w := by rw [← hRL]; ring

end SigmaModel.MovedLongAux
