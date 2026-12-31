module

public import SigmaModel.Proofs.Stiff.Convexity.Penalty
public import SigmaModel.Proofs.Stiff.Inverse.WallProfile
public import SigmaModel.Proofs.Stiff.Taylor.JetOrder
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# ConditionalWallDerivatives: the wall profile and its derivatives

P2:L2552–2562. All derivatives of order at most eight of the site profile are bounded by a
power of the smoothed wall itself, uniformly in the smoothing index.
-/

public section

namespace SigmaModel.ConditionalWallDerivatives

open Set Filter MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.ConditionalConvexity
open scoped Topology

variable {D : Tests}

/-- The second derivative of the wall has the pole formula near the end of its domain. -/
private theorem wall2_top (hD : D.Valid) :
    ∃ a < 2*D.σ^2, ∀ u ∈ Ioo a (2*D.σ^2),
      deriv (deriv D.wall) u = 2 * ((2*D.σ^2 - u)⁻¹)^3 := by
  obtain ⟨a, ha, c₁, c₂, htop⟩ := (ConditionalWallLimit.wallFacts hD).top
  refine ⟨a, ha, fun s hs => ?_⟩
  set S := 2*D.σ^2 with hS
  have h1 : ∀ t ∈ Ioo a S, deriv D.wall t = ((S-t)⁻¹)^2 + c₁ := by
    intro t ht
    have he : D.wall =ᶠ[𝓝 t] fun u => (S-u)⁻¹ + c₁*u + c₂ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact htop u hu
    rw [he.deriv_eq]
    have hd := (HasDerivAt.inv ((hasDerivAt_id t).const_sub S)
      (sub_ne_zero.mpr ht.2.ne')).add (((hasDerivAt_id t).const_mul c₁).add_const c₂)
    change HasDerivAt (fun u => (S-u)⁻¹ + (c₁*u+c₂)) (- -1 / (S-t)^2+c₁*1) t at hd
    rw [show (fun u => (S-u)⁻¹ + c₁*u + c₂) =
      (fun u => (S-u)⁻¹ + (c₁*u+c₂)) from funext (fun u => add_assoc _ _ _), hd.deriv]
    rw [neg_neg, mul_one, one_div, inv_pow]
  have he : deriv D.wall =ᶠ[𝓝 s] fun u => ((S-u)⁻¹)^2 + c₁ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact h1 u hu
  rw [he.deriv_eq]
  have hd := ((HasDerivAt.inv ((hasDerivAt_id s).const_sub S)
    (sub_ne_zero.mpr hs.2.ne')).pow 2).add_const c₁
  change HasDerivAt (fun u => ((S-u)⁻¹)^2 + c₁)
    ((2 : ℝ) * (S-s)⁻¹ ^ (2-1 : ℕ) * (- -1/(S-s)^2)) s at hd
  rw [hd.deriv]
  norm_num
  simp only [← inv_pow]
  ring

/-- The derivatives of the pole. -/
private theorem pole_jets (S : ℝ) (l : ℕ) {r : ℝ} (hr : r < S) :
    |iteratedDeriv l (fun u => 2 * ((S-u)⁻¹)^3) r| ≤
      2 * |∏ i ∈ Finset.range l, (((-3 : ℤ) : ℝ) - i)| * ((S-r)⁻¹)^(3+l) := by
  have hpos : 0 < S - r := sub_pos.mpr hr
  have he : (fun u : ℝ => 2 * ((S-u)⁻¹)^3) =
      fun u => (2 : ℝ) * (fun t : ℝ => t ^ (-3 : ℤ)) (S - u) := by
    funext u
    change _ = 2 * (S-u) ^ (-3 : ℤ)
    rw [zpow_neg, inv_pow]
    norm_cast
  have hz : (S-r) ^ (-3 - (l : ℤ)) = ((S-r)⁻¹)^(3+l) := by
    rw [show (-3 - (l : ℤ)) = -((3+l : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
  rw [he, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_sub l (fun t : ℝ => t ^ (-3 : ℤ)) S]
  dsimp only
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow, hz, smul_eq_mul]
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_two, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) _)]
  exact le_of_eq (by ring)

/-- The derivatives of the second derivative of the wall, up to the pole. -/
private theorem wall2_jets (hD : D.Valid) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ l ≤ 6, ∀ r < 2*D.σ^2,
      |iteratedDeriv l (deriv (deriv D.wall)) r| ≤ W * ((2*D.σ^2-r)⁻¹)^(3+l) := by
  have h := ConditionalWallLimit.wallFacts hD
  obtain ⟨a, ha, htop⟩ := wall2_top hD
  set S := 2*D.σ^2 with hSdef
  have hS : 0 < S := by have := h.sigma; positivity
  obtain ⟨q, hq, hqS⟩ := exists_between (show max (0 : ℝ) a < S from max_lt hS ha)
  have haq : a < q := (le_max_right _ _).trans_lt hq
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv D.wall)) (Iio S) := fun r hr =>
    (ConditionalWallLimit.wall2_contDiffAt h hr).contDiffWithinAt
  obtain ⟨M, hM, hb⟩ := ConditionalTaylor.JetData.compact_jets isOpen_Iio
    (isCompact_Icc (a := 0) (b := q)) (fun r hr => hr.2.trans_lt hqS) hsm 6
  set P : ℕ → ℝ := fun l => 2 * |∏ i ∈ Finset.range l, (((-3 : ℤ) : ℝ) - i)| with hP
  have hP0 : ∀ l, 0 ≤ P l := fun l => by positivity
  set W := ∑ l ∈ Finset.range 7, (M * S^(3+l) + P l) with hW
  have hterm : ∀ l, 0 ≤ M * S^(3+l) + P l := fun l =>
    add_nonneg (mul_nonneg hM.le (pow_nonneg hS.le _)) (hP0 l)
  refine ⟨W, Finset.sum_nonneg fun l _ => hterm l, fun l hl r hr => ?_⟩
  have hlW : M * S^(3+l) + P l ≤ W :=
    Finset.single_le_sum (f := fun l => M * S^(3+l) + P l) (fun l _ => hterm l)
      (Finset.mem_range.mpr (by omega))
  have hpos : 0 < S - r := sub_pos.mpr hr
  have hpow : 0 ≤ ((S-r)⁻¹)^(3+l) := pow_nonneg (inv_nonneg.mpr hpos.le) _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun l _ => hterm l
  rcases lt_or_ge r 0 with h0 | h0
  · have he : deriv (deriv D.wall) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h0] with u hu
      exact ConditionalWallLimit.wall2_zero h (lt_of_lt_of_le hu (by positivity))
    rw [he.iteratedDeriv_eq, iteratedDeriv_const]
    simp only [ite_self, abs_zero]
    exact mul_nonneg hW0 hpow
  rcases le_or_gt r q with hrq | hrq
  · have h1 := hb r ⟨h0, hrq⟩ l hl
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h1
    have h2 : 1 ≤ (S * (S-r)⁻¹)^(3+l) := by
      refine one_le_pow₀ ?_
      rw [← div_eq_mul_inv, one_le_div hpos]
      linarith
    calc _ ≤ M := h1
      _ ≤ M * (S * (S-r)⁻¹)^(3+l) := le_mul_of_one_le_right hM.le h2
      _ = (M * S^(3+l)) * ((S-r)⁻¹)^(3+l) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (hP0 l)).trans hlW) hpow
  · have he : deriv (deriv D.wall) =ᶠ[𝓝 r] fun u => 2 * ((S-u)⁻¹)^3 := by
      filter_upwards [Ioo_mem_nhds (haq.trans hrq) hr] with u hu
      exact htop u hu
    rw [he.iteratedDeriv_eq]
    refine (pole_jets S l hr).trans (mul_le_mul_of_nonneg_right ?_ hpow)
    exact (le_add_of_nonneg_left (mul_nonneg hM.le (pow_nonneg hS.le _))).trans hlW

/-- The derivatives of the clipping factor. -/
private theorem clip_jets (ψ : PassProfile 1 2) (S : ℝ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (N i : ℕ), i ≤ 6 → ∀ r < S,
      |iteratedDeriv i (fun r => 1 - ψ.f (N*(S-r))) r| ≤ P * ((S-r)⁻¹)^i := by
  have hzero : ∀ i, 0 < i → ∀ t, t < 1 ∨ 2 < t → iteratedDeriv i ψ.f t = 0 := by
    intro i hi t ht
    rcases ht with ht | ht
    · have he : ψ.f =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds ht] with u hu
        exact ψ.one u hu.le
      rw [he.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hi.ne']
    · have he : ψ.f =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        exact ψ.zero u hu.le
      rw [he.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hi.ne']
  have hbound : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ (0 < i → ∀ t, |iteratedDeriv i ψ.f t| ≤ B) := by
    intro i
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (ψ.smooth.continuous_iteratedDeriv i
        (by exact_mod_cast le_top (a := (i : ℕ∞)))).continuousOn
    refine ⟨max B 0, le_max_right _ _, fun hi t => ?_⟩
    by_cases ht : t ∈ Icc (1 : ℝ) 2
    · exact (hB t ht).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rw [hzero i hi t ht, abs_zero]
      exact le_max_right _ _
  choose B hB0 hB using hbound
  set P := 1 + ∑ i ∈ Finset.range 7, B i * 2^i with hP
  have hterm : ∀ i, 0 ≤ B i * 2^i := fun i => mul_nonneg (hB0 i) (by positivity)
  have hP1 : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hterm i)
  refine ⟨P, hP1, fun N i hi r hr => ?_⟩
  have hpos : 0 < S - r := sub_pos.mpr hr
  have hpow : 0 ≤ ((S-r)⁻¹)^i := pow_nonneg (inv_nonneg.mpr hpos.le) _
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [iteratedDeriv_zero, pow_zero, mul_one]
    refine le_trans ?_ hP1
    have hb := ψ.bounds (N*(S-r))
    rw [abs_le]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hsm : ContDiff ℝ i ψ.f := ψ.smooth.of_le (by exact_mod_cast le_top (a := (i : ℕ∞)))
  have he : iteratedDeriv i (fun r => 1 - ψ.f (N*(S-r))) r =
      -((-1 : ℝ)^i * ((N : ℝ)^i * iteratedDeriv i ψ.f (N*(S-r)))) := by
    rw [iteratedDeriv_const_sub hi0, iteratedDeriv_neg,
      iteratedDeriv_comp_const_sub i (fun t => ψ.f (N*t)) S]
    dsimp only
    rw [iteratedDeriv_comp_const_mul hsm, smul_eq_mul]
  rw [he, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg N) i)]
  have hBP : B i * 2^i ≤ P :=
    (Finset.single_le_sum (f := fun i => B i * 2^i) (fun i _ => hterm i)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
  by_cases ht : (N : ℝ)*(S-r) ≤ 2
  · have hN : (N : ℝ) ≤ 2 * (S-r)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      exact ht
    calc _ ≤ (2 * (S-r)⁻¹)^i * B i :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg N) hN i) (hB i hi0 _) (abs_nonneg _)
            (pow_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hpos.le)) _)
      _ = (B i * 2^i) * ((S-r)⁻¹)^i := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBP hpow
  · rw [hzero i hi0 _ (Or.inr (not_le.mp ht)), abs_zero, mul_zero]
    exact mul_nonneg (zero_le_one.trans hP1) hpow

/-- The derivatives of the wall density, uniformly in the smoothing index. -/
theorem weight_jets (hD : D.Valid) (ψ : PassProfile 1 2) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (N n : ℕ), n ≤ 6 → ∀ r < 2*D.σ^2,
      |iteratedDeriv n (wallDensity D ψ N) r| ≤ W * ((2*D.σ^2-r)⁻¹)^(3+n) := by
  obtain ⟨W, hW, h1⟩ := wall2_jets hD
  obtain ⟨P, hP, h2⟩ := clip_jets ψ (2*D.σ^2)
  have h := ConditionalWallLimit.wallFacts hD
  refine ⟨2^6 * W * P, by positivity, fun N n hn r hr => ?_⟩
  set S := 2*D.σ^2 with hS
  have hu : UniqueDiffOn ℝ (Iio S) := isOpen_Iio.uniqueDiffOn
  set f := deriv (deriv D.wall) with hf
  set c := fun r : ℝ => 1 - ψ.f (N*(S-r)) with hc
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f (Iio S) := fun r hr =>
    (ConditionalWallLimit.wall2_contDiffAt h hr).contDiffWithinAt
  have hcs : ContDiffOn ℝ (⊤ : ℕ∞) c (Iio S) :=
    (contDiff_const.sub (ψ.smooth.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))).contDiffOn
  have he : wallDensity D ψ N =ᶠ[𝓝 r] fun r => f r * c r := by
    filter_upwards [Iio_mem_nhds hr] with u hu
    unfold wallDensity
    rw [ite_eq_left (show u < 2*D.σ^2 from hu)]
  have hnorm : ∀ (i : ℕ) (g : ℝ → ℝ),
      ‖iteratedFDerivWithin ℝ i g (Iio S) r‖ = |iteratedDeriv i g r| := by
    intro i g
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Iio hr,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hl := norm_iteratedFDerivWithin_mul_le (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hfs hcs hu
    (x := r) hr (n := n) (by exact_mod_cast le_top (a := (n : ℕ∞)))
  rw [hnorm] at hl
  rw [he.iteratedDeriv_eq]
  refine hl.trans ?_
  have hpos : 0 ≤ (S-r)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
  have hterm : ∀ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f (Iio S) r‖ * ‖iteratedFDerivWithin ℝ (n-i) c (Iio S) r‖ ≤
      (n.choose i : ℝ) * (W * P * ((S-r)⁻¹)^(3+n)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hnorm, hnorm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul (h1 i (hin.trans hn) r hr) (h2 N (n-i) (by omega) r hr) (abs_nonneg _)
      (mul_nonneg hW (pow_nonneg hpos _))).trans_eq ?_
    rw [show 3+n = (3+i) + (n-i) by omega, pow_add _ (3+i)]
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have h2n : ((2^n : ℕ) : ℝ) ≤ 2^6 := by
    push_cast
    exact pow_le_pow_right₀ one_le_two hn
  refine (mul_le_mul_of_nonneg_right h2n
    (mul_nonneg (mul_nonneg hW (zero_le_one.trans hP)) (pow_nonneg hpos _))).trans_eq ?_
  ring

/-- The wall density is smooth for every index; it vanishes for the index zero. -/
theorem wallDensity_zero (D : Tests) (ψ : PassProfile 1 2) :
    wallDensity D ψ 0 = fun _ => 0 := by
  funext r
  unfold wallDensity
  rw [Nat.cast_zero, zero_mul, ψ.one 0 zero_le_one, sub_self, mul_zero, ite_self]

/-- The sum of the penalty density and the divided wall density, for every index. -/
theorem site_density (hD : D.Valid) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) (N : ℕ) {b : ℝ} (hb : 0 < b) :
    Density (fun t => penDensity D χ t + wallDensity D ψ N t / b)
      (min (D.kpen*D.δ) (D.σ^2/4)) (max (max (D.kpen*D.δ) (4*D.σ^2)) (2*D.σ^2)) := by
  have hζ : 0 < D.ζ := hD.2.2.1
  have hks : 0 < D.kpen*D.δ := mul_pos hD.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp := penDensity_density D χ hζ hks
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hσ : 0 < D.σ := (ConditionalWallLimit.wallFacts hD).sigma
    simp only [wallDensity_zero, zero_div, add_zero]
    refine ⟨hp.smooth, hp.nonneg, lt_min hp.pos (by positivity),
      (min_le_left _ _).trans (hp.le.trans (le_max_left _ _)), fun t ht => ?_, fun t ht => ?_⟩
    · exact hp.low t (ht.trans (min_le_left _ _))
    · exact hp.high t ((le_max_left _ _).trans ht)
  · exact hp.add_div (wallDensity_density D hD ψ hN) hb

/-- The smoothed wall is nonnegative. -/
theorem wall_nonneg (hD : D.Valid) (ψ : PassProfile 1 2) (N : ℕ) (s : ℝ) :
    0 ≤ wallApprox D ψ N s := by
  rw [ConditionalConvexity.wallApprox_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [wallDensity_zero, twicePrim]
  have h := wallDensity_density D hD ψ hN
  rcases le_total s (D.σ^2/4) with hs | hs
  · exact (h.twice_low hs).ge
  · exact (h.twice_low le_rfl).ge.trans (h.twice_monotone hs)

/-- The inverse distance to the pole is bounded by the smoothed wall wherever the wall
density has not been clipped. -/
theorem inv_le_wall (hD : D.Valid) (ψ : PassProfile 1 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) (s : ℝ), 0 ≤ s → 1 ≤ (N : ℝ)*(2*D.σ^2-s) →
      (2*D.σ^2-s)⁻¹ ≤ K * (1 + wallApprox D ψ N s) := by
  have h := ConditionalWallLimit.wallFacts hD
  obtain ⟨N₀, hN₀, C, hC, hv⟩ := ConditionalInverse.wall_derivs_value_bound hD ψ
  obtain ⟨a, ha, htop⟩ := wall2_top hD
  set S := 2*D.σ^2 with hSdef
  have hS : 0 < S := by have := h.sigma; positivity
  set δ₀ := min (S - a) S with hδ₀
  have hδ : 0 < δ₀ := lt_min (sub_pos.mpr ha) hS
  obtain ⟨n, hn⟩ := exists_nat_gt (2/δ₀)
  set N₁ := max N₀ n with hN₁
  set K := max (max (2 * C) (2/δ₀)) (max (N₁ : ℝ) 1) with hK
  have hK1 : 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  -- the pole points of a large index
  have hpole : ∀ N : ℕ, N₁ ≤ N → ∀ t, 0 ≤ t → a < t → 2 ≤ (N : ℝ)*(S-t) → t < S →
      (S-t)⁻¹ ≤ C * (1 + wallApprox D ψ N t) := by
    intro N hN t ht hat h2 htS
    have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN1 : 1 ≤ N := hN₀.trans hN0
    have hd := wallDensity_density D hD ψ hN1
    have he : deriv (deriv (wallApprox D ψ N)) t = wallDensity D ψ N t := by
      have h1 : deriv (wallApprox D ψ N) = prim (wallDensity D ψ N) := by
        rw [ConditionalConvexity.wallApprox_eq]
        funext r
        exact (hasDerivAt_twicePrim hd.smooth.continuous r).deriv
      rw [h1]
      exact (hasDerivAt_prim hd.smooth.continuous t).deriv
    have hw : wallDensity D ψ N t = 2 * ((S-t)⁻¹)^3 := by
      unfold wallDensity
      rw [ite_eq_left (show t < 2*D.σ^2 from htS), ψ.zero _ h2, sub_zero, mul_one]
      exact htop t ⟨hat, htS⟩
    have h3 := (le_abs_self _).trans (hv N hN0 t ht).2
    rw [he, hw] at h3
    have hg := wall_nonneg hD ψ N t
    have hu : 0 ≤ (S-t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr htS.le)
    refine le_of_pow_le_pow_left₀ three_ne_zero
      (mul_nonneg (zero_le_one.trans hC) (by linarith)) ?_
    have hu3 := pow_nonneg hu 3
    rw [mul_pow]
    have hC3 : C ≤ C^3 := le_self_pow₀ hC three_ne_zero
    have := mul_le_mul_of_nonneg_right hC3 (pow_nonneg (by linarith : 0 ≤ 1 + wallApprox D ψ N t) 3)
    linarith
  refine ⟨K, hK1, fun N s hs hN => ?_⟩
  have hg := wall_nonneg hD ψ N s
  have hone : 1 ≤ 1 + wallApprox D ψ N s := by linarith
  have hsS : s < S := by
    by_contra hc
    have : (N : ℝ) * (S-s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [not_lt.mp hc])
    linarith
  have hpos : 0 < S - s := sub_pos.mpr hsS
  have hfin : ∀ X : ℝ, X ≤ K → (S-s)⁻¹ ≤ X → (S-s)⁻¹ ≤ K * (1 + wallApprox D ψ N s) :=
    fun X hX h1 => (h1.trans hX).trans (le_mul_of_one_le_right hK0 hone)
  by_cases hNN : N < N₁
  · refine hfin N₁ ((le_max_left _ _).trans (le_max_right _ _)) ?_
    have h1 : (S-s)⁻¹ ≤ (N : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      exact hN
    exact h1.trans (by exact_mod_cast hNN.le)
  have hNN' : N₁ ≤ N := not_lt.mp hNN
  by_cases hfar : δ₀/2 ≤ S - s
  · refine hfin (2/δ₀) ((le_max_right _ _).trans (le_max_left _ _)) ?_
    calc (S-s)⁻¹ ≤ (δ₀/2)⁻¹ := inv_anti₀ (by positivity) hfar
      _ = 2/δ₀ := inv_div _ _
  have hnear : S - s < δ₀/2 := not_le.mp hfar
  have hδa : δ₀ ≤ S - a := min_le_left _ _
  have hδS : δ₀ ≤ S := min_le_right _ _
  by_cases h2 : 2 ≤ (N : ℝ)*(S-s)
  · have h1 := hpole N hNN' s hs (by linarith) h2 hsS
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hone))
    exact le_trans (by linarith) ((le_max_left (2*C) (2/δ₀)).trans (le_max_left _ _))
  have hNpos : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at hN
      exact absurd hN (by norm_num)
  set δ' := 2/(N : ℝ) with hδ'
  have hNδ : (N : ℝ) * δ' = 2 := mul_div_cancel₀ _ hNpos.ne'
  have hlt : S - s < δ' := by
    rw [hδ', lt_div_iff₀ hNpos, mul_comm]
    exact not_le.mp h2
  have hle : δ' ≤ 2*(S-s) := by
    rw [hδ', div_le_iff₀ hNpos]
    linarith
  have hsmall : δ' < δ₀ := by linarith
  have h1 := hpole N hNN' (S - δ') (by linarith) (by linarith)
    (by rw [sub_sub_cancel, hNδ]) (by have : 0 < δ' := by positivity
                                      linarith)
  rw [sub_sub_cancel] at h1
  have hmono : wallApprox D ψ N (S - δ') ≤ wallApprox D ψ N s := by
    have hN1 : 1 ≤ N := by exact_mod_cast hNpos
    rw [ConditionalConvexity.wallApprox_eq]
    exact (wallDensity_density D hD ψ hN1).twice_monotone (by linarith)
  have h3 : (S-s)⁻¹ ≤ 2 * δ'⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hpos, mul_assoc, mul_comm δ'⁻¹, ← mul_assoc, ← div_eq_mul_inv,
      one_le_div (by positivity : 0 < δ')]
    exact hle
  have hK2 : 2 * C ≤ K := (le_max_left (2*C) (2/δ₀)).trans (le_max_left _ _)
  calc (S-s)⁻¹ ≤ 2 * δ'⁻¹ := h3
    _ ≤ 2 * (C * (1 + wallApprox D ψ N (S - δ'))) := by linarith
    _ ≤ 2 * (C * (1 + wallApprox D ψ N s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
          (zero_le_one.trans hC)) zero_le_two
    _ = (2*C) * (1 + wallApprox D ψ N s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK2 (zero_le_one.trans hone)

/-- The wall density is smooth for every index. -/
theorem wall_smooth (hD : D.Valid) (ψ : PassProfile 1 2) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (wallDensity D ψ N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [wallDensity_zero]
    exact contDiff_const
  · exact (wallDensity_density D hD ψ hN).smooth

/-- The wall density vanishes to the left of the origin. -/
private theorem wall_left (hD : D.Valid) (ψ : PassProfile 1 2) (N : ℕ) {t : ℝ}
    (ht : t < D.σ^2/4) : wallDensity D ψ N t = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [wallDensity_zero]
  · exact (wallDensity_density D hD ψ hN).low t ht.le

/-- The wall density vanishes where it is clipped. -/
private theorem wall_clipped (ψ : PassProfile 1 2) (N : ℕ) {t : ℝ}
    (ht : (N : ℝ)*(2*D.σ^2-t) ≤ 1) : wallDensity D ψ N t = 0 := by
  unfold wallDensity
  rw [ψ.one _ ht, sub_self, mul_zero, ite_self]

/-- The derivatives of the wall density are bounded by powers of the smoothed wall. -/
private theorem wall_higher (hD : D.Valid) (ψ : PassProfile 1 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N n : ℕ), n ≤ 6 → ∀ s,
      |iteratedDeriv n (wallDensity D ψ N) s| ≤ A * (1 + wallApprox D ψ N s)^9 := by
  obtain ⟨W, hW, h1⟩ := weight_jets hD ψ
  obtain ⟨K, hK, h2⟩ := inv_le_wall hD ψ
  have hσ : 0 < D.σ := (ConditionalWallLimit.wallFacts hD).sigma
  refine ⟨W * K^9, mul_nonneg hW (pow_nonneg (zero_le_one.trans hK) _), fun N n hn s => ?_⟩
  have hg := wall_nonneg hD ψ N s
  have hone : 1 ≤ 1 + wallApprox D ψ N s := by linarith
  have hR : 0 ≤ W * K^9 * (1 + wallApprox D ψ N s)^9 :=
    mul_nonneg (mul_nonneg hW (pow_nonneg (zero_le_one.trans hK) _))
      (pow_nonneg (zero_le_one.trans hone) _)
  have hzero : wallDensity D ψ N =ᶠ[𝓝 s] (fun _ => 0) →
      |iteratedDeriv n (wallDensity D ψ N) s| ≤
        W * K^9 * (1 + wallApprox D ψ N s)^9 := by
    intro he
    rw [he.iteratedDeriv_eq, iteratedDeriv_const]
    simpa only [ite_self, abs_zero] using hR
  rcases lt_or_ge s 0 with hs | hs
  · refine hzero ?_
    filter_upwards [Iio_mem_nhds hs] with u hu
    exact wall_left hD ψ N (lt_of_lt_of_le hu (by positivity))
  by_cases hc : (N : ℝ)*(2*D.σ^2-s) < 1
  · refine hzero ?_
    have hcont : Continuous fun u : ℝ => (N : ℝ)*(2*D.σ^2-u) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    filter_upwards [hcont.continuousAt.eventually_lt_const hc] with u hu
    exact wall_clipped ψ N hu.le
  have hc1 := not_lt.mp hc
  have hsS : s < 2*D.σ^2 := by
    by_contra h
    have : (N : ℝ) * (2*D.σ^2-s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [not_lt.mp h])
    linarith
  have hpos : 0 ≤ (2*D.σ^2-s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hsS.le)
  have hbase : 1 ≤ K * (1 + wallApprox D ψ N s) := one_le_mul_of_one_le_of_one_le hK hone
  refine (h1 N n hn s hsS).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ hW
  exact (pow_le_pow_left₀ hpos (h2 N s hs hc1) _).trans (pow_le_pow_right₀ hbase (by omega))

/-- The first derivative of the smoothed wall, uniformly in the index. -/
theorem wall_first (hD : D.Valid) (ψ : PassProfile 1 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) (s : ℝ),
      0 ≤ prim (wallDensity D ψ N) s ∧
      prim (wallDensity D ψ N) s ≤ A * (1 + wallApprox D ψ N s)^2 := by
  obtain ⟨N₀, hN₀, C, hC, hv⟩ := ConditionalInverse.wall_derivs_value_bound hD ψ
  obtain ⟨W, hW, h1⟩ := weight_jets hD ψ
  have hσ : 0 < D.σ := (ConditionalWallLimit.wallFacts hD).sigma
  set S := 2*D.σ^2 with hS
  have hS0 : 0 < S := by positivity
  set A := max C (S * (W * (N₀ : ℝ)^3)) with hA
  have hA0 : 0 ≤ A := (zero_le_one.trans hC).trans (le_max_left _ _)
  refine ⟨A, hA0, fun N s => ?_⟩
  have hg := wall_nonneg hD ψ N s
  have hone : 1 ≤ (1 + wallApprox D ψ N s)^2 := one_le_pow₀ (by linarith)
  have hR : 0 ≤ A * (1 + wallApprox D ψ N s)^2 := mul_nonneg hA0 (zero_le_one.trans hone)
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · have : prim (wallDensity D ψ N) s = 0 := by simp [h0, wallDensity_zero, prim]
    rw [this]
    exact ⟨le_rfl, hR⟩
  have hd := wallDensity_density D hD ψ hN
  refine ⟨hd.prim_nonneg s, ?_⟩
  by_cases hNN : N₀ ≤ N
  · rcases le_total s 0 with hs | hs
    · rw [hd.prim_low (hs.trans (by positivity))]
      exact hR
    have he : deriv (wallApprox D ψ N) = prim (wallDensity D ψ N) := by
      rw [ConditionalConvexity.wallApprox_eq]
      funext r
      exact (hasDerivAt_twicePrim hd.smooth.continuous r).deriv
    have h3 := (le_abs_self _).trans (hv N hNN s hs).1
    rw [he] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hone))
  have hle : ∀ t, wallDensity D ψ N t ≤ W * (N₀ : ℝ)^3 := by
    intro t
    have hnn : 0 ≤ W * (N₀ : ℝ)^3 := mul_nonneg hW (by positivity)
    by_cases hc : (N : ℝ)*(S-t) ≤ 1
    · rw [wall_clipped ψ N hc]
      exact hnn
    have hc1 := not_le.mp hc
    have htS : t < S := by
      by_contra h
      have : (N : ℝ) * (S-t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [not_lt.mp h])
      linarith
    have hpos : 0 < S - t := sub_pos.mpr htS
    have hinv : (S-t)⁻¹ ≤ (N₀ : ℝ) := by
      have h2 : (S-t)⁻¹ ≤ (N : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        exact hc1.le
      exact h2.trans (by exact_mod_cast (not_le.mp hNN).le)
    have h3 := h1 N 0 (by norm_num) t htS
    rw [iteratedDeriv_zero] at h3
    exact ((le_abs_self _).trans h3).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 3) hW)
  have h2 := (le_abs_self _).trans (hd.abs_prim_le s)
  have h3 : prim (wallDensity D ψ N) S ≤ S * (W * (N₀ : ℝ)^3) := by
    have := intervalIntegral.integral_mono_on (μ := volume) hS0.le
      (hd.smooth.continuous.intervalIntegrable 0 S)
      (continuous_const.intervalIntegrable 0 S) (fun t _ => hle t)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    exact this
  exact (h2.trans (h3.trans (le_max_right _ _))).trans (le_mul_of_one_le_right hA0 hone)

/-- The penalty plus the divided smoothed wall. -/
@[expose] noncomputable def siteProfile (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) (N : ℕ) (b : ℝ) : ℝ → ℝ :=
  twicePrim (fun t => penDensity D χ t + wallDensity D ψ N t / b)

theorem siteProfile_eq (hD : D.Valid) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) (N : ℕ) (b s : ℝ) :
    siteProfile D χ ψ N b s = penExtension D χ s + wallApprox D ψ N s / b := by
  have hζ : 0 < D.ζ := hD.2.2.1
  have hks : 0 < D.kpen*D.δ := mul_pos hD.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [ConditionalConvexity.penExtension_eq, ConditionalConvexity.wallApprox_eq,
    twicePrim_add (penDensity_density D χ hζ hks).smooth.continuous
      (wall_smooth hD ψ N).continuous]
  rfl

/-- All derivatives of order one to eight of the site profile are bounded by a power of the
smoothed wall, uniformly in the index and in the strength. -/
theorem profile_jets (hD : D.Valid) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) (b : ℝ), 1 ≤ b → ∀ (s : ℝ) (k : ℕ), 1 ≤ k → k ≤ 8 →
      |iteratedDeriv k (siteProfile D χ ψ N b) s| ≤ A * (1 + wallApprox D ψ N s)^9 := by
  have hζ : 0 < D.ζ := hD.2.2.1
  have hks : 0 < D.kpen*D.δ := mul_pos hD.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp := penDensity_density D χ hζ hks
  obtain ⟨A₁, hA₁, hw⟩ := wall_higher hD ψ
  obtain ⟨A₂, hA₂, hf⟩ := wall_first hD ψ
  have hpen : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |iteratedDeriv n (penDensity D χ) s| ≤ B := by
    intro n
    obtain ⟨B, hB⟩ := (hp.compactSupport.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
      (hp.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top (a := (n : ℕ∞))))
    refine ⟨B, (norm_nonneg _).trans (hB 0), fun s => ?_⟩
    have := hB s
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at this
  choose B hB0 hB using hpen
  set P := prim (penDensity D χ) (max (D.kpen*D.δ) (4*D.σ^2)) with hP
  have hP0 : 0 ≤ P := hp.prim_nonneg _
  set T := ∑ n ∈ Finset.range 7, B n with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun n _ => hB0 n
  refine ⟨P + T + A₁ + A₂, by positivity, fun N b hb s k hk hk8 => ?_⟩
  have hb0 : 0 < b := one_pos.trans_le hb
  have hg := wall_nonneg hD ψ N s
  have hone : 1 ≤ 1 + wallApprox D ψ N s := by linarith
  set G := (1 + wallApprox D ψ N s)^9 with hG
  have hG1 : 1 ≤ G := one_le_pow₀ hone
  have hws := wall_smooth hD ψ N
  have hks' : Continuous fun t => penDensity D χ t + wallDensity D ψ N t / b :=
    hp.smooth.continuous.add (hws.continuous.div_const b)
  have h1 : deriv (siteProfile D χ ψ N b) =
      prim (fun t => penDensity D χ t + wallDensity D ψ N t / b) :=
    funext fun r => (hasDerivAt_twicePrim hks' r).deriv
  have hdiv : ∀ x : ℝ, 0 ≤ x → x / b ≤ x := fun x hx => div_le_self hx hb
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  rw [iteratedDeriv_succ', h1]
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    have he : prim (fun t => penDensity D χ t + wallDensity D ψ N t / b) s =
        prim (penDensity D χ) s + prim (wallDensity D ψ N) s / b := by
      unfold prim
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add]
      · exact hp.smooth.continuous.intervalIntegrable _ _
      · exact (hws.continuous.div_const b).intervalIntegrable _ _
    rw [he]
    have hpb : |prim (penDensity D χ) s| ≤ P := by
      rw [← Real.norm_eq_abs]
      exact hp.abs_prim_le s
    have hwb : |prim (wallDensity D ψ N) s / b| ≤ A₂ * G := by
      rw [abs_of_nonneg (div_nonneg (hf N s).1 hb0.le)]
      refine (hdiv _ (hf N s).1).trans ((hf N s).2.trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by norm_num)) hA₂
    refine (abs_add_le _ _).trans ((add_le_add hpb hwb).trans ?_)
    have h2 : P ≤ (P + T + A₁) * G :=
      (by linarith : P ≤ P + T + A₁).trans (le_mul_of_one_le_right (by positivity) hG1)
    exact (add_le_add h2 le_rfl).trans_eq (by ring)
  | succ n =>
    have h2 : deriv (prim (fun t => penDensity D χ t + wallDensity D ψ N t / b)) =
        fun t => penDensity D χ t + wallDensity D ψ N t / b :=
      funext fun r => (hasDerivAt_prim hks' r).deriv
    have hn : n ≤ 6 := by omega
    have hpa : ContDiffAt ℝ n (penDensity D χ) s :=
      (hp.smooth.of_le (by exact_mod_cast le_top (a := (n : ℕ∞)))).contDiffAt
    have hwa : ContDiffAt ℝ n (fun t => wallDensity D ψ N t / b) s :=
      ((hws.div_const b).of_le (by exact_mod_cast le_top (a := (n : ℕ∞)))).contDiffAt
    rw [iteratedDeriv_succ', h2, iteratedDeriv_fun_add hpa hwa]
    have hpb : |iteratedDeriv n (penDensity D χ) s| ≤ T :=
      (hB n s).trans (Finset.single_le_sum (f := B) (fun i _ => hB0 i)
        (Finset.mem_range.mpr (by omega)))
    have hwb : |iteratedDeriv n (fun t => wallDensity D ψ N t / b) s| ≤ A₁ * G := by
      rw [iteratedDeriv_div_const, abs_div, abs_of_pos hb0]
      exact (hdiv _ (abs_nonneg _)).trans (hw N n hn s)
    refine (abs_add_le _ _).trans ((add_le_add hpb hwb).trans ?_)
    have h3 : T ≤ (P + T + A₂) * G :=
      (by linarith : T ≤ P + T + A₂).trans (le_mul_of_one_le_right (by positivity) hG1)
    exact (add_le_add h3 le_rfl).trans_eq (by ring)

end SigmaModel.ConditionalWallDerivatives
