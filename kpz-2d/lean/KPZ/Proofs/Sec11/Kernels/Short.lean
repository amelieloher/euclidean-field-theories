module

public import KPZ.Proofs.Sec11.Kernels.Growth
public import KPZ.Statements.Sec10.Boxes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The short-interval gain estimate, from the torus box bound and the change of units. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {η : Mollifier} {Cw δ cStar G : ℝ}

public theorem eventually_log_small (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n in atTop, |Real.log (a * (S n).T)| / (S n).size η (S n).T ≤ b := by
  let c := b * G⁻¹ / (2 * a) ^ δ
  have hc : 0 < c := by have := hg.2.2.2.1; dsimp [c]; positivity
  have hl := ((isLittleO_log_rpow_atTop hg.1).const_mul_right hc.ne').eventuallyLE
  filter_upwards [hS.1.eventually_ge_atTop 2, (hS.1.const_mul_atTop ha).eventually hl]
    with n hn hlog
  let T := (S n).T
  have ht : 0 < T := by linarith [show 2 ≤ T from hn]
  have hL : c * (a * T) ^ δ = b * (G⁻¹ * (T / 2) ^ δ) := by
    have he : a * T = (2 * a) * (T / 2) := by ring
    rw [he, Real.mul_rpow (by positivity) (by positivity)]
    dsimp [c]
    field_simp [(Real.rpow_pos_of_pos (show 0 < 2 * a by positivity) δ).ne']
  have hh : |Real.log (a * T)| ≤ c * (a * T) ^ δ := by
    change ‖Real.log (a * T)‖ ≤ ‖c * (a * T) ^ δ‖ at hlog
    simpa only [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hc.le (Real.rpow_nonneg (mul_nonneg ha.le ht.le) _))] using hlog
  exact (div_le_iff₀ (size_pos (S n) η _)).2
    (hh.trans (hL.le.trans (mul_le_mul_of_nonneg_left (size_lower (S n) hg hn) hb.le)))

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

/-- An eventual version of the short-gain bound, allowing the logarithmic error in the constant. -/
public theorem short_bound (hbox : PeriodicBoxBounds.Stmt) (hCw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℕ → KernelScale Cw), IsJointScaling η S →
      ∀ s τ : ℝ, 0 < τ → τ ≤ 1 / ε →
      ∀ᶠ n in atTop,
        let X := fun ω => weightedGain (δ / (2 + 2 * cStar))
          (fun x y => (S n).gain η s (s + τ) x y ω)
        MemLp X (ENNReal.ofReal p) (S n).P ∧
        eLpNorm X (ENNReal.ofReal p) (S n).P ≤ ENNReal.ofReal (C * τ ^ (3 * δ / 4)) := by
  let α := δ / (2 + 2 * cStar)
  have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
  have hα : 0 < α := div_pos hg.1 (by positivity)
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
    exact weight_scale_bound W hg hε hε1 hτ hτε hn hU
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

end KPZ.KernelEstimates
