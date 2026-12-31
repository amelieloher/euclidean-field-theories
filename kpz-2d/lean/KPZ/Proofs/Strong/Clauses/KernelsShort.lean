module

public import KPZ.Proofs.Sec11.Kernels.Growth
import KPZ.Proofs.Sec11.Kernels.Short
public import KPZ.Statements.Sec10.Boxes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Paper 2, Lemma 8.2(i): the short-gain bound for every weight exponent `α ≤ δ/(2+2c_*)`

Draft 4 (`Proofs/Sec11/Kernels/{Growth,Short}.lean`) proves the short-gain bound with the weight
exponent `α = δ/(2+2c_*)`, for which the loss of the change of units, `τ^{-(1+c_*)α/2}`, is exactly
`τ^{-δ/4}`. For a smaller `α` the loss is smaller when `τ ≤ 1`, and the same proof applies. Paper 2
uses `α = δ/3 ≤ δ/(2+2c_*)` (`08-limits.tex:59–62`). The private lemmas `compare_size`, `ratios`
(of `Growth.lean`), `weight_ratio`, `weighted_bound`, `norm_bound` (of `Short.lean`) are copied
here; `weight_scale_bound` and `short_bound` are copied with the exponent as a parameter.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Strong.KernelClauses

open KernelEstimates

section Growth

variable {η : Mollifier} {Cw δ cStar G : ℝ} (S : KernelScale Cw)

private theorem compare_size (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {r t : ℝ} (hr : 2 ≤ r) (hrt : r ≤ t) :
    G⁻¹ * (t / r) ^ δ ≤ S.size η t / S.size η r ∧
      S.size η t / S.size η r ≤ G * (t / r) ^ cStar :=
  hg.2.2.2.2 S.Ωp S.Pp S.ξp S.whiteP S.d S.v S.window r t hr hrt

private theorem ratios (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {τ : ℝ} (hτ : 0 < τ) (hT : 2 ≤ S.T) (hU : 2 ≤ S.T * τ) :
    (S.size η (S.T * τ) / S.size η S.T ≤
      G * (if τ ≤ 1 then τ ^ δ else τ ^ cStar)) ∧
    (S.size η S.T / S.size η (S.T * τ) ≤
      G * (if τ ≤ 1 then τ ^ (-cStar) else 1)) := by
  have ht : 0 < S.T := by linarith
  have hG : 0 < G := zero_lt_one.trans_le hg.2.2.2.1
  have hdiv : S.T * τ / S.T = τ := by field_simp
  have hinv : S.T / (S.T * τ) = τ⁻¹ := by field_simp
  have hA := size_pos S η S.T
  have hB := size_pos S η (S.T * τ)
  by_cases h : τ ≤ 1
  · have hb := compare_size S hg hU (mul_le_of_le_one_right ht.le h)
    rw [hinv, ite_eq_left h, ite_eq_left h] at *
    refine ⟨?_, hb.2.trans_eq (by rw [Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]),⟩
    rw [Real.inv_rpow hτ.le] at hb
    have hh := (le_div_iff₀ hB).1 hb.1
    have hp : 0 < τ ^ δ := Real.rpow_pos_of_pos hτ _
    apply (div_le_iff₀ hA).2
    have he : G⁻¹ * (τ ^ δ)⁻¹ = (G * τ ^ δ)⁻¹ := by rw [mul_inv]
    rw [he, ← div_eq_inv_mul, div_le_iff₀ (mul_pos hG hp)] at hh
    simpa only [mul_comm] using hh
  · have h' : 1 ≤ τ := le_of_lt (lt_of_not_ge h)
    have hb := compare_size S hg hT (le_mul_of_one_le_right ht.le h')
    rw [hdiv] at hb
    refine ⟨by simpa only [ite_eq_right h] using hb.2, ?_⟩
    rw [ite_eq_right h, mul_one]
    have hh : G⁻¹ ≤ S.size η (S.T * τ) / S.size η S.T :=
      (le_mul_of_one_le_right (inv_nonneg.2 hG.le)
        (Real.one_le_rpow h' hg.1.le)).trans hb.1
    have hh' := (le_div_iff₀ hA).1 hh
    rw [← div_eq_inv_mul, div_le_iff₀ hG] at hh'
    exact (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hh')

/-- The factor on the box norm coming from the two changes of units, for every weight exponent
`0 < α ≤ δ/(2+2c_*)` (a copy of `KernelEstimates.weight_scale_bound`, which has
`α = δ/(2+2c_*)`). -/
theorem weight_scale_bound_le (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {α : ℝ} (hα : 0 < α) (hα' : α ≤ δ / (2 + 2 * cStar))
    {ε τ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ : 0 < τ) (hτε : τ ≤ 1 / ε)
    (hT : 2 ≤ S.T) (hU : 2 ≤ S.T * τ) :
    let r := growthRadius η S.d S.v S.Pp S.ξp (S.T * τ)
    (max 1 (S.radius η / r)) ^ α * (S.size η (S.T * τ) / S.size η S.T) ≤
      G ^ (α / 2) * G / ε * τ ^ (3 * δ / 4) := by
  dsimp only
  let r := growthRadius η S.d S.v S.Pp S.ξp (S.T * τ)
  let A := S.size η S.T
  let B := S.size η (S.T * τ)
  have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
  have hαδ : α * (2 + 2 * cStar) ≤ δ := (le_div_iff₀ (by positivity)).1 hα'
  have hG := hg.2.2.2.1
  have ht : 0 < S.T := by linarith
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (mul_pos ht hτ) (size_pos S η _))
  have hsquare : (S.radius η / r) ^ 2 = (A / B) / τ := by
    rw [div_pow, radius_sq S η ht.le, show r ^ 2 = (S.T * τ) * B from
      Real.sq_sqrt (mul_nonneg (mul_nonneg ht.le hτ.le) (size_pos S η _).le)]
    field_simp [(size_pos S η (S.T * τ)).ne', ht.ne', hτ.ne']
    rfl
  have hR : 0 ≤ S.radius η / r := (div_pos (radius_pos S η ht) hr).le
  have hpow (z : ℝ) (hz : 1 ≤ z) (hh : (A / B) / τ ≤ z) :
      max 1 (S.radius η / r) ^ α ≤ z ^ (α / 2) := by
    have hn : 0 ≤ z := zero_le_one.trans hz
    have hb : S.radius η / r ≤ Real.sqrt z := by
      exact (Real.le_sqrt hR hn).2 (hsquare.trans_le hh)
    have hb1 : 1 ≤ Real.sqrt z := by simpa using Real.sqrt_le_sqrt hz
    calc
      max 1 (S.radius η / r) ^ α ≤ (Real.sqrt z) ^ α :=
        Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) (max_le hb1 hb) hα.le
      _ = z ^ (α / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]; ring_nf
  obtain ⟨hBA, hAB⟩ := ratios S hg hτ hT hU
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hεinv : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
  by_cases h : τ ≤ 1
  · rw [ite_eq_left h] at hBA hAB
    have he : τ ^ (-cStar) / τ = τ ^ (-(1 + cStar)) := by
      calc
        τ ^ (-cStar) / τ = τ ^ (-cStar) / τ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hτ]; congr 1; ring
    have hz : 1 ≤ G * τ ^ (-(1 + cStar)) :=
      one_le_mul_of_one_le_of_one_le hG
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ h (by linarith))
    have hb := hpow _ hz (by
      calc
        A / B / τ ≤ G * τ ^ (-cStar) / τ := div_le_div_of_nonneg_right hAB hτ.le
        _ = _ := by rw [mul_div_assoc, he])
    rw [Real.mul_rpow hG0 (Real.rpow_nonneg hτ.le _),
      ← Real.rpow_mul hτ.le] at hb
    have he' : τ ^ (-(1 + cStar) * (α / 2)) ≤ τ ^ (-(δ / 4)) :=
      Real.rpow_le_rpow_of_exponent_ge hτ h (by nlinarith)
    replace hb := hb.trans (mul_le_mul_of_nonneg_left he' (by positivity))
    calc
      _ ≤ (G ^ (α / 2) * τ ^ (-(δ / 4))) * (G * τ ^ δ) :=
        mul_le_mul hb hBA (div_pos (size_pos S η _) (size_pos S η _)).le (by positivity)
      _ = (G ^ (α / 2) * G) * τ ^ (3 * δ / 4) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hτ]
        congr 2
        ring
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by rwa [← one_div])
  · rw [ite_eq_right h, mul_one] at hAB
    rw [ite_eq_right h] at hBA
    have hτ1 : 1 ≤ τ := le_of_lt (lt_of_not_ge h)
    have hb := hpow G hG ((div_le_self (div_pos (size_pos S η _) (size_pos S η _)).le
      hτ1).trans hAB)
    have he : τ ^ cStar ≤ (1 / ε) * τ ^ (3 * δ / 4) := by
      calc
        τ ^ cStar ≤ τ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith [hg.2.2.1])
        _ ≤ (1 / ε) * τ ^ (3 * δ / 4) := by
          rw [Real.rpow_one]
          exact hτε.trans (le_mul_of_one_le_right (by positivity)
            (Real.one_le_rpow hτ1 (by linarith [hg.1])))
    calc
      _ ≤ G ^ (α / 2) * (G * τ ^ cStar) :=
        mul_le_mul hb hBA (div_pos (size_pos S η _) (size_pos S η _)).le (by positivity)
      _ ≤ G ^ (α / 2) * (G * ((1 / ε) * τ ^ (3 * δ / 4))) := by gcongr
      _ = _ := by ring

end Growth

variable {η : Mollifier} {Cw δ cStar G : ℝ}

private theorem weight_ratio {α k : ℝ} (hα : 0 ≤ α) (hk : 0 ≤ k) (x y : Plane) :
    (1 + ‖k • x‖ + ‖k • y‖) ^ α ≤ (max 1 k) ^ α * (1 + ‖x‖ + ‖y‖) ^ α := by
  rw [← Real.mul_rpow (zero_le_one.trans (le_max_left _ _)) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hα
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, mul_add, mul_add, mul_one]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact le_max_right _ _

private theorem weighted_bound (W : KernelScale Cw) {α s τ : ℝ}
    (hα : 0 ≤ α) (hτ : 0 < τ) (hT : 0 < W.T) (hU : 0 < W.T * τ) (ω : W.Ω) :
    let A := W.size η W.T
    let r := growthRadius η W.d W.v W.Pp W.ξp (W.T * τ)
    let k := W.radius η / r
    let m := (max 1 k) ^ α / A
    let L := |Real.log (2 * Real.pi * (W.T * τ))| / A
    let Y := weightedGain α (fun u v =>
      twoEndedHeight η W.d W.v W.ξ (W.T * s) (W.T * s + W.T * τ) (r • u) (r • v) ω -
        velocity η W.d W.v W.Pp W.ξp * (W.T * τ))
    weightedGain α (fun x y => W.gain η s (s + τ) x y ω) ≤
      ENNReal.ofReal m * Y + ENNReal.ofReal L := by
  dsimp only
  set A := W.size η W.T
  set r := growthRadius η W.d W.v W.Pp W.ξp (W.T * τ)
  set k := W.radius η / r
  let h (u v : Plane) := twoEndedHeight η W.d W.v W.ξ (W.T * s)
    (W.T * s + W.T * τ) (r • u) (r • v) ω -
      velocity η W.d W.v W.Pp W.ξp * (W.T * τ)
  change _ ≤ ENNReal.ofReal ((max 1 k) ^ α / A) * weightedGain α h +
    ENNReal.ofReal (|Real.log (2 * Real.pi * (W.T * τ))| / A)
  have hA := size_pos W η W.T
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hU (size_pos W η _))
  have hk : 0 ≤ k := (div_pos (radius_pos W η hT) hr).le
  have hsmul (x : Plane) : r • (k • x) = W.radius η • x := by
    rw [smul_smul, show r * k = W.radius η by dsimp [k]; field_simp]
  refine iSup_le fun x => iSup_le fun y => ?_
  have hx : W.gain η s (s + τ) x y ω =
      (h (k • x) (k • y) - Real.log (2 * Real.pi * (W.T * τ))) / A := by
    rw [gain_formula W η hT (by linarith : s < s + τ)]
    dsimp only [h, A]
    rw [hsmul, hsmul, add_sub_cancel_left, mul_add]
  dsimp only
  rw [hx, abs_div, abs_of_pos hA]
  let q := (1 + ‖x‖ + ‖y‖) ^ α
  let q' := (1 + ‖k • x‖ + ‖k • y‖) ^ α
  let R := (max 1 k) ^ α
  let z := Real.log (2 * Real.pi * (W.T * τ))
  have hq : 1 ≤ q := Real.one_le_rpow
    ((le_add_of_nonneg_right (norm_nonneg x)).trans
      (le_add_of_nonneg_right (norm_nonneg y))) hα
  have hq' : 0 < q' := Real.rpow_pos_of_pos (by positivity) _
  have hR : 0 ≤ R := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hcomp : q' / q ≤ R :=
    (div_le_iff₀ (zero_lt_one.trans_le hq)).2 (weight_ratio hα hk x y)
  have hb : |h (k • x) (k • y) - z| / A / q ≤
      (R / A) * (|h (k • x) (k • y)| / q') + |z| / A := by
    calc
      _ ≤ (|h (k • x) (k • y)| + |z|) / A / q :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (abs_sub _ _) hA.le)
          (zero_le_one.trans hq)
      _ = ((q' / q) / A) * (|h (k • x) (k • y)| / q') + (|z| / A) / q := by
        field_simp [hq'.ne', (zero_lt_one.trans_le hq).ne', hA.ne']
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcomp hA.le) (by positivity))
        (div_le_self (by positivity) hq)
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact le_iSup_of_le (k • x) (le_iSup (fun y => ENNReal.ofReal
    (|h (k • x) y| / (1 + ‖k • x‖ + ‖y‖) ^ α)) (k • y))

private theorem norm_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p) {X Y : Ω → ℝ≥0∞}
    (hX : Measurable X) (hY : MemLp Y (ENNReal.ofReal p) P) {m L B : ℝ}
    (hm : 0 ≤ m) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hYB : eLpNorm Y (ENNReal.ofReal p) P ≤ ENNReal.ofReal B)
    (h : ∀ ω, X ω ≤ ENNReal.ofReal m * Y ω + ENNReal.ofReal L) :
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (m * B + L) := by
  let Z := fun ω => ENNReal.ofReal m * Y ω
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hZ : AEStronglyMeasurable Z P :=
    (aemeasurable_const.mul hY.aemeasurable).aestronglyMeasurable
  have hz : eLpNorm Z q P ≤ ENNReal.ofReal m * eLpNorm Y q P := by
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hZ (Eventually.of_forall fun _ => le_rfl)
  have hnorm := eLpNorm_mono_enorm (μ := P) (p := q) hX.aestronglyMeasurable
    (g := Z + fun _ => ENNReal.ofReal L) h
  refine (hnorm.trans (eLpNorm_add_le hq)).trans ?_
  rw [eLpNorm_const _ (zero_lt_one.trans_le hq).ne' (NeZero.ne P),
    measure_univ, ENNReal.one_rpow, mul_one, ENNReal.ofReal_add (mul_nonneg hm hB) hL,
    ENNReal.ofReal_mul hm]
  exact add_le_add (hz.trans (mul_le_mul_right hYB _)) le_rfl

/-- The short-gain bound of `KernelEstimates.short_bound` for every weight exponent
`0 < α ≤ δ/(2+2c_*)` (a copy, with `weight_scale_bound_le` in place of `weight_scale_bound`). -/
public theorem short_bound_le (hbox : PeriodicBoxBounds.Stmt) (hCw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) {α : ℝ} (hα : 0 < α)
    (hα' : α ≤ δ / (2 + 2 * cStar)) {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℕ → KernelScale Cw), IsJointScaling η S →
      ∀ s τ : ℝ, 0 < τ → τ ≤ 1 / ε →
      ∀ᶠ n in atTop,
        let X := fun ω => weightedGain α
          (fun x y => (S n).gain η s (s + τ) x y ω)
        MemLp X (ENNReal.ofReal p) (S n).P ∧
        eLpNorm X (ENNReal.ofReal p) (S n).P ≤ ENNReal.ofReal (C * τ ^ (3 * δ / 4)) := by
  have hG : 0 < G := zero_lt_one.trans_le hg.2.2.2.1
  obtain ⟨K, hK, hf⟩ := hbox η Cw hCw
  obtain ⟨B, hB, hbox'⟩ := hf α p hα hp
  let D := G ^ (α / 2) * G / ε
  refine ⟨B * D + 1, by dsimp [D]; positivity, ?_⟩
  intro S hS s τ hτ hτε
  filter_upwards [hS.1.eventually_ge_atTop 2, (hS.1.atTop_mul_const hτ).eventually_ge_atTop 2,
    eventually_rescaled_side hg hS hτ (zero_le_one.trans hK),
    eventually_log_small hg hS (a := 2 * Real.pi * τ) (by positivity)
      (Real.rpow_pos_of_pos hτ (3 * δ / 4))] with n hn hU hside hlog
  let W := S n
  let A := W.size η W.T
  let A' := W.size η (W.T * τ)
  let r := growthRadius η W.d W.v W.Pp W.ξp (W.T * τ)
  let m := (max 1 (W.radius η / r)) ^ α / A
  let L := |Real.log (2 * Real.pi * (W.T * τ))| / A
  let X := fun ω => weightedGain α (fun x y => W.gain η s (s + τ) x y ω)
  let Y := fun ω => weightedGain α (fun u v =>
      twoEndedHeight η W.d W.v W.ξ (W.T * s) (W.T * s + W.T * τ) (r • u) (r • v) ω -
        velocity η W.d W.v W.Pp W.ξp * (W.T * τ))
  have ht : 0 < W.T := by linarith [show 2 ≤ W.T from hn]
  have hXY : ∀ ω, X ω ≤ ENNReal.ofReal m * Y ω + ENNReal.ofReal L :=
    weighted_bound W hα.le hτ ht (mul_pos ht hτ)
  have hX : Measurable X := measurable_weightedGain W η α s (s + τ) (by
    rw [mul_add]
    linarith [show 2 ≤ W.T * τ from hU])
  have hm : 0 ≤ m := div_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    (size_pos W η _).le
  have hL : 0 ≤ L := div_nonneg (abs_nonneg _) (size_pos W η _).le
  have hb : MemLp Y (ENNReal.ofReal p) W.P ∧
      eLpNorm Y (ENNReal.ofReal p) W.P ≤ ENNReal.ofReal (B * A') :=
    hbox' W.side W.side_ge W.side_lt W.Ωp W.Pp W.ξp W.whiteP
      W.Ω W.P W.ξ W.white W.d W.v W.window (W.T * s) (W.T * τ) hU hside
  have hu : m * A' ≤ D * τ ^ (3 * δ / 4) := by
    dsimp only [m]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact weight_scale_bound_le W hg hα hα' hε hε1 hτ hτε hn hU
  have hL' : L ≤ τ ^ (3 * δ / 4) := by
    simpa only [L, A, W, mul_assoc, mul_comm τ ((S n).T)] using hlog
  have hbound : eLpNorm X (ENNReal.ofReal p) W.P ≤
      ENNReal.ofReal ((B * D + 1) * τ ^ (3 * δ / 4)) := by
    refine (norm_bound hp hX hb.1 hm hL (mul_nonneg hB.le (size_pos W η _).le) hb.2 hXY).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_left_comm m B, add_mul, one_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hu hB.le) hL'
  change MemLp X (ENNReal.ofReal p) W.P ∧ _
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

end KPZ.Strong.KernelClauses
