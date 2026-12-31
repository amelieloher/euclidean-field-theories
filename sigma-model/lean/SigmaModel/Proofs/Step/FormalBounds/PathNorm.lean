module

public import SigmaModel.Proofs.Step.FormalBounds.UniformKernels
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for the paths in the determinant and precision (L1911, L1919–L1920, L1962)

A scalar kernel has a decaying bound between its endpoints, in addition to
the coefficient weight at its first endpoint. Composition uses the spare
exponential decay to sum an intermediate site.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {p : BoundParams}

abbrev FormalSiteKernel (p : BoundParams) := ∀ d : BoundData p, d.X → d.X → Formal d.X d.X'

/-- A bound with independent location factors at two fine endpoints. -/
@[expose] def UniformScalarPair (F : FormalSiteKernel p) : Prop :=
  ∃ K D E q : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 < q ∧
    ∀ d a, 0 ≤ a → a ≤ q → ∀ Y x y,
      TruncatedNormLe (F d x y) (anchorWeight d.I.grid d.I.fine d.I.coarse a Y)
        (K * locationFactor d.I a D Y x * locationFactor d.I a E Y y)

/-- A localized formal kernel with exponential decay between endpoints. -/
@[expose] def UniformFormalKernel (F : FormalSiteKernel p) : Prop :=
  ∃ K D r q : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ 0 < r ∧ 0 < q ∧
    ∀ d a, 0 ≤ a → a ≤ q → ∀ Y x y,
      TruncatedNormLe (F d x y) (anchorWeight d.I.grid d.I.fine d.I.coarse a Y)
        (K * locationFactor d.I a D Y x * Real.exp (-r * d.I.fine.dist x y))

private theorem anchor_nonnegative (d : BoundData p) {a : ℝ} (ha : 0 ≤ a) (Y : d.X') :
    ∀ l, 1 ≤ anchorWeight d.I.grid d.I.fine d.I.coarse a Y l :=
  anchorWeight_one_le d.I.grid d.I.fine d.I.coarse ha Y

private theorem factor_ge_one (d : BoundData p) {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (Y : d.X') (x : d.X) : 1 ≤ locationFactor d.I a D Y x :=
  Real.one_le_exp (mul_nonneg (mul_nonneg ha hD) (dist_nonneg d.I.fine _ _))

theorem uniform_pair_dot {U V : ∀ d : BoundData p, d.X → FormalVec d.X d.X'}
    (hU : UniformVector fineSite U) (hV : UniformVector fineSite V) :
    UniformScalarPair (fun d x y => formalDot (U d x) (V d y)) := by
  obtain ⟨K, D, q, hK, hD, hq, hU⟩ := hU
  obtain ⟨L, E, r, hL, hE, hr, hV⟩ := hV
  refine ⟨64 * (K * L), D, E, min q r, by positivity, hD, hE, lt_min hq hr, ?_⟩
  intro d a ha har Y x y
  convert trunc_dot (anchor_nonnegative d ha Y)
    (hU d a ha (har.trans (min_le_left _ _)) Y x)
    (hV d a ha (har.trans (min_le_right _ _)) Y y) using 1
  simp only [fineSite, id_eq]
  ring

theorem uniform_pair_chord {U : ∀ d : BoundData p, d.X → FormalVec d.X d.X'}
    (hU : UniformVector fineSite U) :
    UniformScalarPair (fun d x y => formalDot (U d x - U d y) (U d x - U d y)) := by
  obtain ⟨K, D, q, hK, hD, hq, hU⟩ := hU
  refine ⟨256 * K ^ 2, D + D, D + D, q, by positivity, by positivity, by positivity, hq, ?_⟩
  intro d a ha haq Y x y
  let f := locationFactor d.I a D Y x
  let g := locationFactor d.I a D Y y
  have hf := factor_ge_one d ha hD Y x
  have hg := factor_ge_one d ha hD Y y
  have hv := vec_sub (anchor_nonnegative d ha Y) (hU d a ha haq Y x) (hU d a ha haq Y y)
  have hle : K * f + K * g ≤ 2 * K * f * g := by
    have h1 := le_mul_of_one_le_right (mul_nonneg hK (zero_le_one.trans hf)) hg
    have h2 := le_mul_of_one_le_left (mul_nonneg hK (zero_le_one.trans hg)) hf
    dsimp [f, g] at *
    nlinarith only [h1, h2]
  have hv' := vec_mono hv (by simpa only [fineSite, id_eq] using hle)
  have h := trunc_dot (anchor_nonnegative d ha Y) hv' hv'
  rw [locationFactor_add, locationFactor_add]
  convert h using 1
  dsimp [f, g]
  ring

theorem uniform_pair_right {F : ∀ d : BoundData p, d.X → Formal d.X d.X'}
    (hF : UniformScalar fineSite F) : UniformScalarPair (fun d _ y => F d y) := by
  obtain ⟨K, D, r, hK, hD, hr, hF⟩ := hF
  refine ⟨K, 0, D, r, hK, le_rfl, hD, hr, ?_⟩
  intro d a ha har Y x y
  simpa only [locationFactor, fineSite, id_eq, mul_zero, zero_mul, Real.exp_zero, mul_one] using
    hF d a ha har Y y

theorem uniform_pair_smul {F : FormalSiteKernel p} (hF : UniformScalarPair F) (k : ℝ) :
    UniformScalarPair (fun d x y => k • F d x y) := by
  obtain ⟨K, D, E, q, hK, hD, hE, hq, hF⟩ := hF
  refine ⟨|k| * K, D, E, q, by positivity, hD, hE, hq, ?_⟩
  intro d a ha haq Y x y
  convert trunc_smul (hF d a ha haq Y x y) k using 1
  ring

private theorem kernel_entry {A : ∀ d : BoundData p, d.X → d.X → ℝ} {r R C : ℝ}
    (d : BoundData p) (hA : KernelLe d.I.fine.dist r (A d) R C) (x y : d.X) :
    |A d x y| ≤ R * Real.exp (-r * d.I.fine.dist x y) := by
  have h := ((hA.1 x).1.le_tsum y (fun z _ => by positivity)).trans (hA.1 x).2
  have hp : 0 < Real.exp (r * d.I.fine.dist x y) := Real.exp_pos _
  have he : Real.exp (-r * d.I.fine.dist x y) * Real.exp (r * d.I.fine.dist x y) = 1 := by
    rw [← Real.exp_add]
    rw [show -r * d.I.fine.dist x y + r * d.I.fine.dist x y = 0 by ring, Real.exp_zero]
  rw [Real.norm_eq_abs] at h
  apply le_of_mul_le_mul_right ?_ hp
  calc
    _ = Real.exp (r * d.I.fine.dist x y) * |A d x y| := mul_comm _ _
    _ ≤ R := h
    _ = _ := by rw [mul_assoc, he, mul_one]

/-- A decaying real kernel pays for moving the second local factor to its first endpoint. -/
theorem uniform_pair_kernel {A : ∀ d : BoundData p, d.X → d.X → ℝ}
    {F : FormalSiteKernel p} (hA : UniformKernel fineSite fineSite A) (hF : UniformScalarPair F) :
    UniformFormalKernel (fun d x y => A d x y • F d x y) := by
  obtain ⟨R, C, r, hR, _, hr, hA⟩ := hA
  obtain ⟨K, D, E, q, hK, hD, hE, hq, hF⟩ := hF
  have hE' : 0 < 2 * (E + 1) := by positivity
  refine ⟨R * K, D + E, r / 2, min q (r / (2 * (E + 1))),
    by positivity, by positivity, by positivity, lt_min hq (div_pos hr hE'), ?_⟩
  intro d a ha haq Y x y
  have hd := (le_div_iff₀ hE').mp (haq.trans (min_le_right _ _))
  have hda : a * E ≤ r / 2 := by linarith
  have hk := kernel_entry d (hA d) x y
  have h := trunc_smul (hF d a ha (haq.trans (min_le_left _ _)) Y x y) (A d x y)
  have hs := locationFactor_shift d.I ha hE Y x y
  have hx := locationFactor_nonneg d.I a D Y x
  have hy := locationFactor_nonneg d.I a E Y y
  have hx' := locationFactor_nonneg d.I a E Y x
  apply trunc_mono h
  rw [locationFactor_add]
  calc
    _ ≤ (R * Real.exp (-r * d.I.fine.dist x y)) *
        (K * locationFactor d.I a D Y x *
          (locationFactor d.I a E Y x * Real.exp (a * E * d.I.fine.dist x y))) := by
      apply mul_le_mul hk
      · exact mul_le_mul_of_nonneg_left hs (mul_nonneg hK hx)
      · positivity
      · positivity
    _ = R * K * (locationFactor d.I a D Y x * locationFactor d.I a E Y x) *
        Real.exp ((-r + a * E) * d.I.fine.dist x y) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (dist_nonneg d.I.fine x y)
      linarith

theorem formalReal_mul {X X' : Type} (a : ℝ) (F : Formal X X') :
    PowerSeries.C (MvPowerSeries.C a) * F = a • F := by
  apply PowerSeries.ext
  intro j
  apply MvPowerSeries.ext
  intro m
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_smul]

theorem uniform_realKernel {A : ∀ d : BoundData p, d.X → d.X → ℝ}
    (hA : UniformKernel fineSite fineSite A) :
    UniformFormalKernel (fun d x y => PowerSeries.C (MvPowerSeries.C (A d x y))) := by
  have h1 : UniformScalarPair (fun _ _ _ => 1 : FormalSiteKernel p) := by
    refine ⟨1, 0, 0, 1, zero_le_one, le_rfl, le_rfl, zero_lt_one, ?_⟩
    intro d a ha _ Y x y
    simpa [locationFactor] using trunc_one
      (fun l => zero_le_one.trans (anchor_nonnegative d ha Y l))
  have h := uniform_pair_kernel hA h1
  convert h using 1
  funext d x y
  rw [← formalReal_mul, mul_one]

/-- Composition of localized formal kernels, by the summable exponential majorant. -/
theorem uniform_formalKernel_comp {F H : FormalSiteKernel p}
    (hF : UniformFormalKernel F) (hH : UniformFormalKernel H) :
    UniformFormalKernel (fun d x y => formalSum fun z => F d x z * H d z y) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  obtain ⟨L, E, s, u, hL, hE, hs, hu, hH⟩ := hH
  let v := min (r / 4) (s / 2)
  have hv : 0 < v := lt_min (by positivity) (by positivity)
  let b := min q (min u (r / (2 * (E + 1))))
  have hb : 0 < b := lt_min hq (lt_min hu (by positivity))
  have hmass0 : 0 ≤ DriftHighPrediction.latticeExpSum v := tsum_nonneg (fun _ => by positivity)
  refine ⟨(8 * (K * L)) * DriftHighPrediction.latticeExpSum v, D + E, v, b,
    by positivity, by positivity, hv, hb, ?_⟩
  intro d a ha hab Y x y
  have haq : a ≤ q := hab.trans (min_le_left _ _)
  have hau : a ≤ u := hab.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha' : a ≤ r / (2 * (E + 1)) :=
    hab.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hE' : 0 < 2 * (E + 1) := by positivity
  have hda : a * E ≤ r / 2 := by linarith [(le_div_iff₀ hE').mp ha']
  let M := 8 * (K * L) * locationFactor d.I a (D + E) Y x *
    Real.exp (-v * d.I.fine.dist x y)
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (mul_nonneg (by positivity) (locationFactor_nonneg d.I a _ _ _))
      (Real.exp_nonneg _)
  have hterm (z : d.X) : TruncatedNormLe (F d x z * H d z y)
      (anchorWeight d.I.grid d.I.fine d.I.coarse a Y)
      (M * Real.exp (-v * d.I.fine.dist x z)) := by
    have ht := trunc_mul (hF d a ha haq Y x z) (hH d a ha hau Y z y)
    have hshift := locationFactor_shift d.I ha hE Y x z
    apply trunc_mono ht
    dsimp [M]
    rw [locationFactor_add]
    calc
      _ ≤ 8 * ((K * locationFactor d.I a D Y x * Real.exp (-r * d.I.fine.dist x z)) *
          (L * (locationFactor d.I a E Y x * Real.exp (a * E * d.I.fine.dist x z)) *
          Real.exp (-s * d.I.fine.dist z y))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg
          (mul_nonneg hK (locationFactor_nonneg d.I a D Y x)) (Real.exp_nonneg _))
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left hshift hL
      _ = 8 * (K * L) * (locationFactor d.I a D Y x * locationFactor d.I a E Y x) *
          Real.exp ((-r + a * E) * d.I.fine.dist x z - s * d.I.fine.dist z y) := by
        rw [sub_eq_add_neg, add_mul, Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := by
        rw [mul_assoc (8 * (K * L) * _) (Real.exp _) (Real.exp _), ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by
          exact mul_nonneg (by positivity)
            (mul_nonneg (locationFactor_nonneg d.I a D Y x)
              (locationFactor_nonneg d.I a E Y x)))
        have h1 : 0 ≤ d.I.fine.dist x z := dist_nonneg d.I.fine _ _
        have h2 : 0 ≤ d.I.fine.dist z y := dist_nonneg d.I.fine _ _
        have ht := dist_triangle d.I.fine x z y
        have hv1 : v ≤ r / 4 := min_le_left _ _
        have hv2 : v ≤ s / 2 := min_le_right _ _
        nlinarith [mul_le_mul_of_nonneg_right hda h1, mul_le_mul_of_nonneg_right hv1 h1,
          mul_le_mul_of_nonneg_right hv2 h2, mul_le_mul_of_nonneg_left ht hv.le]
  obtain ⟨hsum, hmass'⟩ := DriftHighPrediction.dist_exp_mass d.I.fine hv x
  apply trunc_mono (trunc_formalSum (anchor_nonnegative d ha Y) hterm (hsum.mul_left M))
  rw [tsum_mul_left]
  calc
    _ ≤ M * DriftHighPrediction.latticeExpSum v := mul_le_mul_of_nonneg_left hmass' hM
    _ = _ := by dsimp [M]; ring

theorem uniform_formalKernel_reduce {F : FormalSiteKernel p} (hF : UniformFormalKernel F) :
    UniformScalar fineSite (fun d x => formalSum fun y => F d x y) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  have hmass0 : 0 ≤ DriftHighPrediction.latticeExpSum r := tsum_nonneg (fun _ => by positivity)
  refine ⟨K * DriftHighPrediction.latticeExpSum r, D, q, by positivity, hD, hq, ?_⟩
  intro d a ha haq Y x
  let M := K * locationFactor d.I a D Y x
  have hM : 0 ≤ M := mul_nonneg hK (locationFactor_nonneg d.I a D Y x)
  obtain ⟨hs, hb⟩ := DriftHighPrediction.dist_exp_mass d.I.fine hr x
  apply trunc_mono (trunc_formalSum (anchor_nonnegative d ha Y) (hF d a ha haq Y x)
    (hs.mul_left M))
  rw [tsum_mul_left]
  calc
    _ ≤ M * DriftHighPrediction.latticeExpSum r := mul_le_mul_of_nonneg_left hb hM
    _ = _ := by dsimp [M]; ring

theorem uniform_formalKernel_diag {F : FormalSiteKernel p} (hF : UniformFormalKernel F) :
    UniformScalar fineSite (fun d x => F d x x) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  refine ⟨K, D, q, hK, hD, hq, ?_⟩
  intro d a ha haq Y x
  have hz : d.I.fine.dist x x = 0 := le_antisymm
    ((ObsEnergy.dist_le d.I.fine (z := 0) (by simp)).trans (by simp [euclNorm]))
    (dist_nonneg d.I.fine x x)
  simpa only [fineSite, id_eq, hz, mul_zero, Real.exp_zero, mul_one] using hF d a ha haq Y x x

theorem uniform_formalKernel_flip {F : FormalSiteKernel p} (hF : UniformFormalKernel F) :
    UniformFormalKernel (fun d x y => F d y x) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  have hD' : 0 < 2 * (D + 1) := by positivity
  refine ⟨K, D, r / 2, min q (r / (2 * (D + 1))), hK, hD, by positivity,
    lt_min hq (div_pos hr hD'), ?_⟩
  intro d a ha haq Y x y
  have hd := (le_div_iff₀ hD').mp (haq.trans (min_le_right _ _))
  have hda : a * D ≤ r / 2 := by linarith
  have h := hF d a ha (haq.trans (min_le_left _ _)) Y y x
  apply trunc_mono h
  rw [dist_symm d.I.fine y x]
  calc
    _ ≤ K * (locationFactor d.I a D Y x * Real.exp (a * D * d.I.fine.dist x y)) *
        Real.exp (-r * d.I.fine.dist x y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (locationFactor_shift d.I ha hD Y x y) hK) (Real.exp_nonneg _)
    _ = K * locationFactor d.I a D Y x * Real.exp ((a * D - r) * d.I.fine.dist x y) := by
      rw [sub_eq_add_neg, add_mul, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _)
        (mul_nonneg hK (locationFactor_nonneg d.I a D Y x))
      apply mul_le_mul_of_nonneg_right _ (dist_nonneg d.I.fine x y)
      linarith

theorem uniform_formalKernel_mul {F H : FormalSiteKernel p}
    (hF : UniformFormalKernel F) (hH : UniformFormalKernel H) :
    UniformFormalKernel (fun d x y => F d x y * H d x y) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  obtain ⟨L, E, s, u, hL, hE, hs, hu, hH⟩ := hH
  refine ⟨8 * (K * L), D + E, r + s, min q u, by positivity, by positivity,
    by positivity, lt_min hq hu, ?_⟩
  intro d a ha haq Y x y
  rw [locationFactor_add, neg_add, add_mul, Real.exp_add]
  convert trunc_mul (hF d a ha (haq.trans (min_le_left _ _)) Y x y)
    (hH d a ha (haq.trans (min_le_right _ _)) Y x y) using 1
  ring

private theorem kernel_bound_mono (d : BoundData p) {a K L D E r s : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hKL : K ≤ L) (hDE : D ≤ E) (hsr : s ≤ r)
    (Y : d.X') (x y : d.X) :
    K * locationFactor d.I a D Y x * Real.exp (-r * d.I.fine.dist x y) ≤
      L * locationFactor d.I a E Y x * Real.exp (-s * d.I.fine.dist x y) := by
  have hloc : locationFactor d.I a D Y x ≤ locationFactor d.I a E Y x := by
    unfold locationFactor
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDE ha)
      (dist_nonneg d.I.fine _ _))
  have he : Real.exp (-r * d.I.fine.dist x y) ≤ Real.exp (-s * d.I.fine.dist x y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hsr) (dist_nonneg d.I.fine _ _))
  exact mul_le_mul (mul_le_mul hKL hloc (locationFactor_nonneg d.I a D Y x) (hK.trans hKL))
    he (Real.exp_nonneg _) (mul_nonneg (hK.trans hKL) (locationFactor_nonneg d.I a E Y x))

theorem uniform_formalKernel_sub {F H : FormalSiteKernel p}
    (hF : UniformFormalKernel F) (hH : UniformFormalKernel H) :
    UniformFormalKernel (fun d x y => F d x y - H d x y) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  obtain ⟨L, E, s, u, hL, hE, hs, hu, hH⟩ := hH
  refine ⟨K + L, D + E, min r s, min q u, by positivity, by positivity,
    lt_min hr hs, lt_min hq hu, ?_⟩
  intro d a ha haq Y x y
  have h1 := trunc_mono (hF d a ha (haq.trans (min_le_left _ _)) Y x y)
    (kernel_bound_mono d ha hK le_rfl (le_add_of_nonneg_right hE) (min_le_left r s) Y x y)
  have h2 := trunc_mono (hH d a ha (haq.trans (min_le_right _ _)) Y x y)
    (kernel_bound_mono d ha hL le_rfl (le_add_of_nonneg_left hD) (min_le_right r s) Y x y)
  rw [add_mul, add_mul]
  exact trunc_sub h1 h2

theorem uniform_pair_dot_reverse {U V : ∀ d : BoundData p, d.X → FormalVec d.X d.X'}
    (hU : UniformVector fineSite U) (hV : UniformVector fineSite V) :
    UniformScalarPair (fun d x y => formalDot (V d y) (U d x)) := by
  obtain ⟨K, D, q, hK, hD, hq, hU⟩ := hU
  obtain ⟨L, E, r, hL, hE, hr, hV⟩ := hV
  refine ⟨64 * (K * L), D, E, min q r, by positivity, hD, hE, lt_min hq hr, ?_⟩
  intro d a ha har Y x y
  convert trunc_dot (anchor_nonnegative d ha Y)
    (hV d a ha (har.trans (min_le_right _ _)) Y y)
    (hU d a ha (har.trans (min_le_left _ _)) Y x) using 1
  simp only [fineSite, id_eq]
  ring

theorem uniform_formalKernel_right {F : FormalSiteKernel p}
    {H : ∀ d : BoundData p, d.X → Formal d.X d.X'}
    (hF : UniformFormalKernel F) (hH : UniformScalar fineSite H) :
    UniformFormalKernel (fun d x y => F d x y * H d y) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  obtain ⟨L, E, u, hL, hE, hu, hH⟩ := hH
  have hE' : 0 < 2 * (E + 1) := by positivity
  refine ⟨8 * (K * L), D + E, r / 2, min q (min u (r / (2 * (E + 1)))),
    by positivity, by positivity, by positivity, lt_min hq (lt_min hu (div_pos hr hE')), ?_⟩
  intro d a ha haq Y x y
  have hau := haq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have har := haq.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hda : a * E ≤ r / 2 := by linarith [(le_div_iff₀ hE').mp har]
  have h := trunc_mul (hF d a ha (haq.trans (min_le_left _ _)) Y x y) (hH d a ha hau Y y)
  apply trunc_mono h
  rw [fineSite, id_eq, locationFactor_add]
  calc
    _ ≤ 8 * ((K * locationFactor d.I a D Y x * Real.exp (-r * d.I.fine.dist x y)) *
        (L * (locationFactor d.I a E Y x * Real.exp (a * E * d.I.fine.dist x y)))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hK
        (locationFactor_nonneg d.I a D Y x)) (Real.exp_nonneg _))
      exact mul_le_mul_of_nonneg_left (locationFactor_shift d.I ha hE Y x y) hL
    _ = 8 * (K * L) * (locationFactor d.I a D Y x * locationFactor d.I a E Y x) *
        Real.exp ((-r + a * E) * d.I.fine.dist x y) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _)
        (mul_nonneg (by positivity) (mul_nonneg (locationFactor_nonneg d.I a D Y x)
          (locationFactor_nonneg d.I a E Y x)))
      apply mul_le_mul_of_nonneg_right _ (dist_nonneg d.I.fine x y)
      linarith

end SigmaModel.FormalBoundsEstimates
