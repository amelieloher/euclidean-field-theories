module

public import Phi44.Proofs.S7.Capacity.ColumnLocalization
public import Phi44.Proofs.S7.Capacity.ColumnConsequences
public import Phi44.Statements.S7.Coercivity
public import Phi44.Statements.Foundations.S7.CapacityNormalization
import Phi44.Proofs.S7.Capacity.ThetaScreened
import Phi44.Proofs.S7.Capacity.CurvatureBilinear
import Phi44.Proofs.S7.Capacity.ZeroMode
import Phi44.Proofs.S7.Capacity.Matrix
import Phi44.Proofs.S7.Coercive.Kernels
import Phi44.Proofs.S7.RefAlias
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper curvature renewal and column square bound

Choose the localization rate before the curvature parameters.
The resulting entry coefficient precedes the choice of the fine
curvature envelope size, as in paper lines 1179–1187.
-/

open Filter Matrix Finset
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem capacity_upper_eventually_pos :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

private theorem capacity_upper_eventually_Ioo {u : ℝ} (hu : 0 < u) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 u :=
  mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u, hu, Set.Subset.rfl⟩

private theorem capacity_exp_multiplier {b N : ℕ} [NeZero b] [NeZero N] {η c₀ ζ : ℝ}
    (hηc : η ≤ c₀) (hζ : 0 ≤ ζ) (ψ : TorusField N)
    (hψ : ∀ x x', |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x') :
    IsMultiplier b c₀ ζ (fun x => Real.exp (ψ x)) := by
  refine ⟨ψ, 0, 0, ?_, le_rfl, hζ, ?_⟩
  · intro x x'
    exact (hψ x x').trans ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hηc (Nat.cast_nonneg _)) (coercive_dist_nonneg _ _)).trans_eq (by ring))
  · intro x
    rw [Real.rpow_zero, mul_one]

/-- The extension bound, column comparison and entry estimate at
uniform thresholds. The positive inverses and block means are
supplied by the lower bound. -/
public theorem capacity_upper_bound_of (hCo : CoercivityWithMultiplier.Stmt)
    (hΔ : BoundsAtEveryField.deltaw.Stmt) (hR : GaussianReference.Stmt)
    (hT : GaussianReference.planeWave.Stmt) (hNorm : CapacityNormalization.Stmt)
    (hSq : CompletingSquare.Stmt) (hTT : BlockAverage.adjointPlaneWave.Stmt)
    {M : ℝ} (hM : 0 < M) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
    ∀ r ∈ Set.Ioo (0 : ℝ) ϱ, ∃ C > (0 : ℝ), ∀ᶠ (b : ℕ) in atTop,
    ∃ ε₀max > (0 : ℝ), ∀ ε₀ ∈ Set.Ioc (0 : ℝ) ε₀max,
    ∀ [NeZero b], Odd b → ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) ((1 / 2) / (b : ℝ) ^ 2),
    ∀ S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ, S.IsSymm → IsConvolution S →
    (∀ x y, |S x y - (refCov b m (b * N) ν t)⁻¹ x y| ≤ ε₀ * env r 1 ![x, y]) →
    ∀ (D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N)),
      D.IsSymm → IsWeight w → CurvatureBounds (κ * δ) δ Λ ϱ D w →
      let Θ := S + (blockAvg b N)ᵀ * blockAvg b N
      let W := capacityWeight b ϱ δ D w
      Θ.PosDef → (Θ + D).PosDef → CapacityAttained b ϱ δ D w →
      (∀ y : TorusSite N, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤ M * W y) →
      (∀ y z : TorusSite N, |renewedCurvature b S D y z| ≤ Λ / 2 * env (2 * ϱ) W ![y, z]) ∧
      (∀ y : TorusSite N, ∑ x, ∑ x', w x * Real.exp (-r * torusDist x x') *
        Real.exp (8 * ϱ * torusDist x' (scaleSite b y) / b) * columnMatrix b S D x' y ^ 2 ≤
        C * env (2 * ϱ) W ![y]) := by
  obtain ⟨c, hc, _, _, hCo⟩ := hCo
  obtain ⟨c₀, hc₀, hCo⟩ := (capacity_upper_eventually_pos.and hCo).exists
  obtain ⟨a, σ, K, ha, hσ, hK, hExt⟩ := capacity_extension_matrix_decay_of hR hT hTT
  obtain ⟨cR, hcR, CR, hCR, hRef⟩ := hR
  obtain ⟨Bθ, hBθ, hΘBound⟩ := capacity_theta_bound_of hT hΔ hcR hCR.le
    (show (0 : ℝ) ≤ 3073 by norm_num)
  obtain ⟨E, hE, hWeighted⟩ := capacity_weighted_extension_of hT hK
  have hAlias := gaussianReferenceAlias_of torusFourier torusPoissonSummation contourShiftPeriodic hT
  let η := min c₀ (min 1 (a / 4))
  have hη : 0 < η := lt_min hc₀ (lt_min zero_lt_one (div_pos ha (by norm_num)))
  have hη₁ : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηa : 2 * η ≤ a / 2 := by
    have hh : η ≤ a / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hh]
  have hηc : η ≤ c₀ := min_le_left _ _
  filter_upwards [capacity_upper_eventually_Ioo (div_pos hη (by norm_num : (0 : ℝ) < 4)), hCo] with ϱ hϱ hCo
  have hϱη : 4 * ϱ ≤ η := by
    have hh := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hϱ.2
    linarith only [hh]
  have hϱa : 4 * ϱ ≤ a / 2 := by linarith only [hϱη, hηa, hη]
  obtain ⟨BP, hBP, hPlus⟩ := capacity_compensated_envelope hϱ.1
  filter_upwards [capacity_upper_eventually_pos, hCo] with κ hκ hCo
  filter_upwards [capacity_upper_eventually_pos, hCo] with δ hδ hCo
  let γ := κ * δ
  have hγ : 0 < γ := mul_pos hκ hδ
  obtain ⟨BD, hBD, hDBound⟩ := capacity_curvature_bilinear hϱ.1 hδ.le
  let B := max Bθ BD
  have hB : 0 < B := hBθ.trans_le (le_max_left _ _)
  obtain ⟨L, hL, hLocal⟩ := capacity_column_localization_of hT hΔ (half_pos hϱ.1) ha hγ hM hc hB hK
  let Cup := (1 + 2 * B) * L
  have hCup : 0 < Cup := by dsimp only [Cup]; positivity
  filter_upwards [eventually_ge_atTop (2 * Cup), hCo] with Λ hΛ hCo
  have hΛ₀ : 0 ≤ Λ := (show 0 ≤ 2 * Cup by positivity).trans hΛ
  obtain ⟨ζ, hζ, hCo⟩ := (capacity_upper_eventually_pos.and hCo).exists
  intro r hr
  obtain ⟨K₁, hK₁, hExt⟩ := hExt r hr.1
  obtain ⟨K₂, hK₂, hZero⟩ := capacity_zero_mode_bound_of hAlias hT r hr.1
  obtain ⟨K₃, hK₃, hΘBound⟩ := hΘBound (r / 2) (half_pos hr.1)
  obtain ⟨C₁, hC₁, hCP⟩ := capacity_column_P_of hT hr.1 ha hM
  obtain ⟨C₂, hC₂, hCol⟩ := capacity_columns_of_localized hΔ hr.1 hγ
  let J := max L (C₁ * E ^ 2)
  have hJ : 0 < J := hL.trans_le (le_max_left _ _)
  let A := Λ + δ * BP
  have hA : 0 ≤ A := add_nonneg hΛ₀ (mul_nonneg hδ.le hBP.le)
  let V := coerciveExpMass (r / 2)
  have hV : 0 < V := coerciveExpMass_pos (half_pos hr.1)
  let q := min cR (r / 2) / 4
  have hq : 0 < q := div_pos (lt_min hcR (half_pos hr.1)) (by norm_num)
  refine ⟨C₂ * J, by positivity, ?_⟩
  filter_upwards [hCo r hr, hDBound Λ hΛ₀, hLocal A hA, eventually_ge_atTop 3,
    capacity_eventually_le_scaled (s := ϱ / 32) (A := 2 * a) (div_pos hϱ.1 (by norm_num)) (by decide : 1 ≠ 0),
    capacity_eventually_le_scaled (s := r / 8) (A := a) (div_pos hr.1 (by norm_num)) (by decide : 1 ≠ 0),
    capacity_eventually_le_scaled (s := q) (A := η) hq (by decide : 1 ≠ 0),
    capacity_eventually_le_scaled (s := ϱ / 4) (A := η) (div_pos hϱ.1 (by norm_num)) (by decide : 1 ≠ 0),
    capacity_eventually_le_scaled (s := r) (A := 8 * (1 / 256 : ℝ)) hr.1 (by decide : 1 ≠ 0)]
    with b hb hDBound hLocal hb₃ hbA hbP hbΘ hbD hbStrip
  obtain ⟨ε₁, hε₁, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  have hε₁pos : 0 < ε₁ := hε₁
  let εmax := min (ε₁ / 2) (min (σ / (((b : ℝ) ^ 2 + 1) * K₁))
    (min (1 / (((b : ℝ) ^ 2 + 1) * K₂)) (1 / (K₃ * V))))
  have hεmax : 0 < εmax := by dsimp only [εmax]; positivity
  refine ⟨εmax, hεmax, ?_⟩
  intro ε hε _ hOdd N _ hEven m ν hν t ht S hS hConv hPert D w hD hw hCurv Θ W hΘ hΘD hAtt hmean
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hb₁ : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)
  have hbA' : 2 * a / (b : ℝ) ≤ (ϱ / 2) / 16 := by
    apply (div_le_iff₀ hb₀).mpr
    simpa only [pow_one, show ϱ / 2 / 16 = ϱ / 32 by ring] using hbA
  have hbP' : a / (b : ℝ) ≤ r / 8 := (div_le_iff₀ hb₀).mpr (by simpa only [pow_one] using hbP)
  have hbΘ' : η / (b : ℝ) ≤ q := (div_le_iff₀ hb₀).mpr (by simpa only [pow_one] using hbΘ)
  have hbD' : η / (b : ℝ) ≤ ϱ / 4 := (div_le_iff₀ hb₀).mpr (by simpa only [pow_one] using hbD)
  have htB : (b : ℝ) ^ 2 * t ≤ 1 := by
    have h := (le_div_iff₀ (pow_pos hb₀ 2)).mp ht.2
    linarith only [h, show t * (b : ℝ) ^ 2 = (b : ℝ) ^ 2 * t by ring]
  have ht₁ : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht.1, (le_mul_of_one_le_left ht.1.le (one_le_pow₀ hb₁)).trans htB⟩
  have hε₁' : ε ∈ Set.Ioo 0 ε₁ :=
    ⟨hε.1, (hε.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)⟩
  have hε₁σ : (b : ℝ) ^ 2 * (K₁ * ε) ≤ σ := by
    have hh := (le_div_iff₀ (show 0 < (((b : ℝ) ^ 2 + 1) * K₁) by positivity)).mp
      ((hε.2.trans (min_le_right _ _)).trans (min_le_left _ _))
    nlinarith only [hh, mul_nonneg hK₁.le hε.1.le]
  have hε₂σ : (b : ℝ) ^ 2 * (K₂ * ε) ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < (((b : ℝ) ^ 2 + 1) * K₂) by positivity)).mp
      (((hε.2.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
    nlinarith only [hh, mul_nonneg hK₂.le hε.1.le]
  have hε₃σ : K₃ * (ε * V) ≤ 1 := by
    have hh := (le_div_iff₀ (mul_pos hK₃ hV)).mp
      (((hε.2.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
    linarith only [hh, show ε * (K₃ * V) = K₃ * (ε * V) by ring]
  have hRef' := (hRef b hb₃ hOdd).1 (b * N) (hEven.mul_left b) m ν hν t ht₁
  have hZero' : |∑ x, S 0 x| ≤ 3073 / (b : ℝ) ^ 2 := by
    refine (hZero b (b * N) hb₃ hOdd (hEven.mul_left b) m ν hν t ht₁ hRef'.1 S ε hε.1.le (hPert 0)).trans ?_
    apply (le_div_iff₀ (pow_pos hb₀ 2)).mpr
    nlinarith only [htB, hε₂σ]
  have hEntry (x x' : TorusSite (b * N)) : |S x x'| ≤
      CR * Real.exp (-cR * torusDist x x') + (ε * V) * Real.exp (-(r / 2) * torusDist x x') := by
    have hh := hRef'.2.2.2.2.2.1 x x'
    have h₁ : |(refCov b m (b * N) ν t)⁻¹ x x'| ≤ CR * Real.exp (-cR * torusDist x x') :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hh)
    have h₂ := (hPert x x').trans (mul_le_mul_of_nonneg_left (coercive_env_one_le hr.1 x x') hε.1.le)
    calc
      _ ≤ |S x x' - (refCov b m (b * N) ν t)⁻¹ x x'| + |(refCov b m (b * N) ν t)⁻¹ x x'| := by
        simpa only [sub_zero] using abs_sub_le (S x x') ((refCov b m (b * N) ν t)⁻¹ x x') 0
      _ ≤ _ := (add_le_add h₂ h₁).trans_eq (by dsimp only [V]; ring)
  let P := D - δ • weightedLaplacian ϱ w
  have hw₀ (x) : 0 ≤ w x := (hw x).1
  have hP : FormLE 0 P := by
    intro u
    rw [zero_mulVec, dotProduct_zero]
    exact (mul_nonneg hγ.le (sum_nonneg fun x _ => mul_nonneg (hw₀ x) (sq_nonneg _))).trans
      (capacity_compensated_form_lower hCurv u)
  have hW (y) : 0 ≤ W y := ((hNorm b hb₃ hOdd N hEven ϱ δ D w hP).2.1 y).1
  have hPe := hPlus (b * N) γ δ Λ hδ.le hΛ₀ w D hw₀ hCurv
  have hCo' := ((hb hε₁') hOdd N hEven m ν hν t ht₁ S hS hConv hPert D w hD hw hCurv).1
  have hExt' := hExt b N hb₃ hOdd hEven (by simpa only [pow_one] using hbStrip) m ν hν t ht.1 htB S hConv
    ((Matrix.isUnit_iff_isUnit_det Θ).mp hΘ.isUnit) ε hε.1.le hε₁σ (hPert 0)
  have hθ (ψ : TorusField (b * N)) (hp : ∀ x x', |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x') (u v) :
      |capacityConjugated ψ Θ u v| ≤ B * (Real.sqrt (coerciveEnergy b u) * Real.sqrt (coerciveEnergy b v)) :=
    (hΘBound b N hOdd hη.le hη₁ hbΘ' (mul_nonneg hε.1.le hV.le) hε₃σ S hS hConv hZero' hEntry ψ u v hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hDb (ψ : TorusField (b * N)) (hp : ∀ x x', |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x') (u v) :
      |capacityConjugated ψ D u v| ≤ Real.sqrt (u ⬝ᵥ (P *ᵥ u)) * Real.sqrt (v ⬝ᵥ (P *ᵥ v)) +
        B * (Real.sqrt (capacityR (ϱ / 4) w u) * Real.sqrt (capacityR (ϱ / 4) w v)) :=
    (hDBound (b * N) η γ hη.le hη₁ hbD' hγ.le w ψ u v D hw hD hp hCurv).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) _)
  let v (y : TorusSite N) (x : TorusSite (b * N)) := columnMatrix b S D x y
  let f (y : TorusSite N) (x : TorusSite (b * N)) := capacityExtensionMatrix S x y
  have hLoc (ψ : TorusField (b * N)) (hp : ∀ x x', |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x') (y : TorusSite N) :
      let ρ (u : TorusField (b * N)) := fun x => Real.exp (ψ x) * u x
      (ρ (v y) ⬝ᵥ (P *ᵥ ρ (v y))) + coerciveEnergy b (ρ (v y - f y)) +
        capacityR (ϱ / 4) w (ρ (v y)) ≤ L * Real.exp (ψ (scaleSite b y)) ^ 2 * env (a / 2) W ![y] := by
    have hc' (z : TorusField (b * N)) : c * coerciveEnergy b z + (1 / 2) * (z ⬝ᵥ (P *ᵥ z)) ≤
        capacityConjugated ψ (Θ + D) z z := by
      have hh := hCo' _ (capacity_exp_multiplier hηc hζ.le ψ hp) z
      simpa only [capacityConjugated, coerciveEnergy, coerciveQ, div_eq_mul_inv, ← Real.exp_neg, mul_comm (z _)] using hh
    have hh := hLocal N hOdd hbA' δ Λ ϱ S D w hD hw hCurv hAtt hΘ hΘD hPe hW hmean y
      (fun z s hs => ⟨(hExt' z y s hs).1, fun d hd => ((hExt' z y s hs).2 d hd).1⟩)
      η hη.le hη₁ hηa ψ hp hc' (hθ ψ hp)
      (by simpa only [show ϱ / 2 / 2 = ϱ / 4 by ring] using hDb ψ hp)
    simpa only [show ϱ / 2 / 2 = ϱ / 4 by ring] using hh
  constructor
  · intro y z
    have hh := capacity_renewal_entries_of hSq hϱ.1.le hϱη hϱa hB.le hL.le S D P w W hw₀ hW
      hP hD hΘ hΘD (fun ψ hp => ⟨hθ ψ hp, hDb ψ hp, hLoc ψ hp⟩) y z
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => mul_nonneg (hW x) (Real.exp_pos _).le))
    change Cup ≤ _
    linarith only [hΛ]
  · intro y
    let ψ (x : TorusSite (b * N)) := η * torusDist x (scaleSite b y) / b
    have hψ (x x' : TorusSite (b * N)) : |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x' := by
      rw [show ψ x - ψ x' = (η / (b : ℝ)) * (torusDist x (scaleSite b y) - torusDist x' (scaleSite b y)) by
        dsimp only [ψ]; ring, abs_mul, abs_of_nonneg (div_nonneg hη.le hb₀.le)]
      exact mul_le_mul_of_nonneg_left (capacity_abs_distance_diff x x' _) (div_nonneg hη.le hb₀.le)
    have hψ₀ : ψ (scaleSite b y) = 0 := by simp only [ψ, coercive_dist_self, mul_zero, zero_div]
    let t₀ := env (a / 2) W ![y]
    have ht₀ : 0 ≤ t₀ := sum_nonneg fun x _ => mul_nonneg (hW x) (Real.exp_pos _).le
    have hZ := hLoc ψ hψ y
    simp only [hψ₀, Real.exp_zero, one_pow, mul_one] at hZ
    let u (x : TorusSite (b * N)) := Real.exp (ψ x) * v y x
    let g (x : TorusSite (b * N)) := Real.exp (ψ x) * f y x
    have he : (fun x => Real.exp (ψ x) * (v y - f y) x) = u - g := by
      funext x
      simp only [Pi.sub_apply, mul_sub, u, g]
    have hEnergy : (u ⬝ᵥ (P *ᵥ u)) + coerciveEnergy b (u - g) ≤ J * t₀ := by
      rw [he] at hZ
      have hR₀ : 0 ≤ capacityR (ϱ / 4) w u := sum_nonneg fun x _ => sum_nonneg fun x' _ =>
        mul_nonneg (mul_nonneg (hw₀ x) (Real.exp_pos _).le) (sq_nonneg _)
      exact ((le_add_of_nonneg_right hR₀).trans hZ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht₀)
    have hgrad := (hWeighted b N hOdd a η ha hη.le hη₁ hηa y (f y) ψ hψ
      (fun z s hs => ⟨(hExt' z y s hs).1, fun d hd => ((hExt' z y s hs).2 d hd).1⟩)).1
    simp only [hψ₀, Real.exp_zero, mul_one] at hgrad
    have hPcost := hCP b N hOdd hbP' w g W hw₀ hW hmean y E hE.le hgrad
    have hbound := hCol b N ϱ δ Λ η D w hw hCurv hϱη y (v y) (f y) (J * t₀)
      hEnergy (hPcost.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht₀))
    refine hbound.trans ?_
    change C₂ * (J * t₀) ≤ C₂ * J * env (2 * ϱ) W ![y]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    apply mul_le_mul_of_nonneg_left _ (hW x)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hϱa, hϱ.1])
      (coercive_dist_nonneg x y))

end Phi44.Proofs
