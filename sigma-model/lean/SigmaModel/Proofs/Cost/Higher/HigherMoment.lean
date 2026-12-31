module

public import SigmaModel.Statements.Cost.Higher
public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `CostHigherMoment.Stmt`

The dyadic scales, stiffness comparison and induction over all periods follow L4768–L4787.
The tile pressure estimate uses L3225 and L3240.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel


private theorem higherRemainingComparison {n : ℕ} (hn : 3 ≤ n)
    {β r u b c : ℝ} (hb : IsRemaining n β u b) (hc : IsRemaining n β r c) (hru : r ≤ u) :
    b ≤ c := by
  refine ((logLength_strictMonoOn hn).le_iff_le hb.2.2.1 hc.2.2.1).mp ?_
  rw [hb.2.2.2, hc.2.2.2]
  linarith [Real.log_le_log (zero_lt_one.trans_le hc.1) hru]

private theorem higherRemainingAtMostDouble {n : ℕ} (hn : 3 ≤ n)
    {β u r b c : ℝ} (hb : IsRemaining n β u b) (hc : IsRemaining n β r c)
    (hb1 : 1 ≤ b) (hbudget : ((n : ℝ) - 2) * (Real.log u - Real.log r) ≤ b) :
    c ≤ 2 * b := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hmono := logLength_strictMonoOn hn
  have hb' : 0 < b := zero_lt_one.trans_le hb1
  refine (hmono.le_iff_le hc.2.2.1 (hb.2.2.1.trans (by linarith))).mp ?_
  rw [hc.2.2.2, ← sub_add_cancel (logLength n β) (Real.log u), ← hb.2.2.2]
  have hdouble : logLength n b + b / ((n : ℝ) - 2) ≤ logLength n (2 * b) := by
    unfold logLength
    rw [← add_div, div_le_div_iff_of_pos_right hd, Real.log_mul (by norm_num) hb'.ne']
    have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hb'.le
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hpi, hlog, hb1]
  have hgap : Real.log u - Real.log r ≤ b / ((n : ℝ) - 2) :=
    (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hbudget)
  linarith only [hgap, hdouble]

private theorem higherLogBudget {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : ℝ, ∀ b ≥ A, 1 ≤ b → ((n : ℝ) - 2) * (20 * Real.log b) ≤ b := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 20 * ((n : ℝ) - 2) := by linarith
  obtain ⟨A, hA⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound (inv_pos.mpr hd))
  refine ⟨A, fun b hb hb1 => ?_⟩
  have h := hA b hb
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hb1), id_eq,
    abs_of_nonneg (zero_le_one.trans hb1)] at h
  rw [inv_mul_eq_div, le_div_iff₀ hd] at h
  linarith only [h]

private theorem higherChildScale {L k : ℕ} (hL : 2 ≤ L) {b : ℝ} (hb : 2 ≤ b)
    (hLb : (L : ℝ) ≤ b) (hlarge : b ^ (20 : ℕ) < (L : ℝ) ^ k) :
    ∃ l < k, (L : ℝ) ^ l * b ^ (8 : ℕ) ≤ (L : ℝ) ^ k ∧
      Real.log ((L : ℝ) ^ k) - Real.log ((L : ℝ) ^ l) ≤ 9 * Real.log b := by
  classical
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hb1 : 1 < b := by linarith
  let fits (i : ℕ) := (L : ℝ) ^ i * b ^ (8 : ℕ) ≤ (L : ℝ) ^ k
  let l := Nat.findGreatest fits k
  have hz : fits 0 := by
    simpa only [fits, pow_zero, one_mul] using
      (pow_le_pow_right₀ hb1.le (by decide : 8 ≤ 20)).trans hlarge.le
  have hf : fits l := Nat.findGreatest_spec (Nat.zero_le _) hz
  have hl : l ≤ k := Nat.findGreatest_le _
  have hnk : ¬ fits k := by
    have hp : 1 < b ^ (8 : ℕ) := by
      simpa using pow_lt_pow_right₀ hb1 (by decide : 0 < 8)
    have hkpos : 0 < (L : ℝ) ^ k := pow_pos (zero_lt_one.trans hL') _
    exact not_le.mpr (by simpa only [mul_one] using mul_lt_mul_of_pos_left hp hkpos)
  have hlk : l < k := lt_of_le_of_ne hl fun h => hnk (h ▸ hf)
  have hnext : (L : ℝ) ^ k < (L : ℝ) ^ (l + 1) * b ^ (8 : ℕ) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (Nat.lt_succ_self l) (by omega) : ¬fits (l + 1))
  have hlog := Real.log_lt_log (pow_pos (zero_lt_one.trans hL') _) hnext
  rw [pow_succ, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow b] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  exact ⟨l, hlk, hf, by linarith [Real.log_le_log (zero_lt_one.trans hL') hLb]⟩

private theorem higherTileFits {L l k W s : ℕ} (hL : 2 ≤ L) (hLd : IsDyadic L)
    (hWd : IsDyadic W) {b : ℝ} (hb : 2 ≤ b) (hs : 8 ≤ s)
    (hbs : 48 * (s : ℝ) ≤ b ^ (4 : ℕ))
    (hl : (L : ℝ) ^ l * b ^ (8 : ℕ) ≤ (L : ℝ) ^ k)
    (hW : (L : ℝ) ^ k * b ^ (-4 : ℤ) < 2 * W) :
    L ^ l ∣ W ∧ 8 * s * (L ^ l + 2) ≤ W := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hv : 1 ≤ (L : ℝ) ^ l := one_le_pow₀ hL'
  have hp : 0 < b ^ (4 : ℕ) := by positivity
  rw [zpow_neg, show b ^ (4 : ℤ) = b ^ (4 : ℕ) from zpow_natCast b 4,
    ← div_eq_mul_inv, div_lt_iff₀ hp] at hW
  have hvW : (L : ℝ) ^ l * b ^ (4 : ℕ) < 2 * W := by
    apply lt_of_mul_lt_mul_right (a := b ^ (4 : ℕ)) ?_ hp.le
    calc
      (L : ℝ) ^ l * b ^ (4 : ℕ) * b ^ (4 : ℕ) = (L : ℝ) ^ l * b ^ (8 : ℕ) := by ring
      _ ≤ (L : ℝ) ^ k := hl
      _ < 2 * W * b ^ (4 : ℕ) := hW
  have hsize : 8 * (s : ℝ) * ((L : ℝ) ^ l + 2) ≤ W := by
    have hs0 : 0 ≤ (s : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left hbs (zero_le_one.trans hv)
    nlinarith only [hvW, h, mul_nonneg hs0 (sub_nonneg.mpr hv)]
  have hsize' : 8 * s * (L ^ l + 2) ≤ W := by exact_mod_cast hsize
  have hWv : L ^ l ≤ W :=
    (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hsize')
  obtain ⟨a, rfl⟩ := hLd
  obtain ⟨w, rfl⟩ := hWd
  rw [← pow_mul] at hWv ⊢
  exact ⟨pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hWv),
    by rwa [pow_mul]⟩

private theorem higherTrivialNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) (q : ℝ≥0∞) :
    eLpNorm Z q μ ≤ 1 := by
  have h := eLpNorm_le_of_ae_bound (p := q) (μ := μ) hZ.aestronglyMeasurable
    (ae_of_all μ fun ω => (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2)
  simpa using h

private theorem higherNormOfIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) {s : ℕ} (hs : 0 < s) {A : ℝ} (hA : 0 ≤ A)
    (hi : (∫ ω, Z ω ^ s ∂μ) ≤ A ^ s) :
    eLpNorm Z (s : ℝ≥0∞) μ ≤ ENNReal.ofReal A := by
  have hnorm (ω : Ω) : ‖Z ω‖ = Z ω := Real.norm_of_nonneg (hb ω).1
  have hm : MemLp Z (s : ℝ≥0∞) μ :=
    MemLp.of_bound hZ.aestronglyMeasurable 1 (ae_of_all _ fun ω => (hnorm ω).trans_le (hb ω).2)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hi0 : 0 ≤ ∫ ω, Z ω ^ s ∂μ := integral_nonneg fun ω => pow_nonneg (hb ω).1 _
  rw [hm.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hs.ne') (by simp)]
  simp only [ENNReal.toReal_natCast, hnorm, Real.rpow_natCast]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (A ^ s) ^ (s : ℝ)⁻¹ := Real.rpow_le_rpow hi0 hi (inv_nonneg.mpr hs'.le)
    _ = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA, mul_inv_cancel₀ hs'.ne', Real.rpow_one]

private theorem higherInterpolation {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) {s : ℕ} (hs : 8 ≤ s) {θ D b P : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hθ : (4 : ℝ)⁻¹ = θ / 1 + (1 - θ) / s)
    (hD : 0 ≤ D) (hb₀ : 0 ≤ b)
    (h₁ : eLpNorm Z 1 μ ≤ ENNReal.ofReal D)
    (hₛ : eLpNorm Z (s : ℝ≥0∞) μ ≤ ENNReal.ofReal (D * b ^ P)) :
    eLpNorm Z 4 μ ≤ ENNReal.ofReal (D * b ^ (P * (1 - θ))) := by
  have hmem (q : ℝ≥0∞) : MemLp Z q μ :=
    MemLp.of_bound hZ.aestronglyMeasurable 1
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have h₁' : lpNorm Z 1 μ ≤ D := ENNReal.toReal_le_of_le_ofReal hD h₁
  have hₛ' : lpNorm Z (s : ℝ≥0∞) μ ≤ D * b ^ P :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hD (Real.rpow_nonneg hb₀ _)) hₛ
  have hs' : (4 : ℝ) ≤ s := by exact_mod_cast (show 4 ≤ s by omega)
  have hi := (Bg.LpTools.proof.1 Ω ℝ μ Z 1 4 s θ (by norm_num) (by norm_num)
    hs' hθ₀ hθ₁ hθ (hmem _) (hmem _)).2
  have hfour : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by norm_num
  rw [ENNReal.ofReal_one, ENNReal.ofReal_natCast, hfour] at hi
  have hbound : lpNorm Z 4 μ ≤ D * b ^ (P * (1 - θ)) := calc
    _ ≤ D ^ θ * (D * b ^ P) ^ (1 - θ) := hi.trans
      (mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg h₁' hθ₀)
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hₛ' (sub_nonneg.mpr hθ₁))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hD _))
    _ = _ := by
      rw [Real.mul_rpow hD (Real.rpow_nonneg hb₀ _), ← mul_assoc,
        ← Real.rpow_add' hD (by linarith : θ + (1 - θ) ≠ 0), add_sub_cancel,
        Real.rpow_one, ← Real.rpow_mul hb₀]
  have he := ENNReal.ofReal_le_ofReal hbound
  rwa [lpNorm, ENNReal.ofReal_toReal (hmem 4).eLpNorm_ne_top] at he

private theorem higherChooseExponents {s : ℕ} (hs : 8 ≤ s) {α : ℝ} (hα : 0 ≤ α) :
    ∃ θ P : ℝ, 0 < θ ∧ θ < 1 ∧ 1 ≤ P ∧
      (4 : ℝ)⁻¹ = θ / 1 + (1 - θ) / s ∧ α + P * (1 - θ) = P - 1 := by
  have hs' : (8 : ℝ) ≤ s := by exact_mod_cast hs
  let θ := ((s : ℝ) - 4) / (4 * ((s : ℝ) - 1))
  have hden : 0 < 4 * ((s : ℝ) - 1) := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hden
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  let P := (α + 1) / θ
  refine ⟨θ, P, hθ0, hθ1, (le_div_iff₀ hθ0).mpr (by linarith), ?_, ?_⟩
  · dsimp [θ]
    have hs₀ : (s : ℝ) ≠ 0 := by linarith
    have hs₁ : (s : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hs₀, hs₁]
    ring
  · have hPθ : P * θ = α + 1 := div_mul_cancel₀ _ hθ0.ne'
    linarith only [hPθ, mul_sub P 1 θ, mul_one P]

private theorem higherSmallScale {β b P : ℝ} (hβ : 0 < β) (hb : 2 ≤ b)
    (hβb : β ≤ 2 * b) (hP : 1 ≤ P) :
    1 ≤ b ^ P * (b / β) := by
  have hb0 : 0 ≤ b := by linarith
  have hp : b ≤ b ^ P := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ b) hP
  rw [← mul_div_assoc, le_div_iff₀ hβ, one_mul]
  exact hβb.trans <| (mul_le_mul_of_nonneg_right hb hb0).trans
    (mul_le_mul_of_nonneg_right hp hb0)

private theorem higherChildBounds {β b c P : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hcb : c ≤ 2 * b) (hP : 0 ≤ P) :
    2 * (c / β) ≤ (4 * 2 ^ P) * (b / β) ∧
      c ^ P * (c / β) ≤ ((4 * 2 ^ P) * (b / β)) * b ^ P := by
  have htwo : (1 : ℝ) ≤ 2 ^ P := Real.one_le_rpow (by norm_num) hP
  have hpow : c ^ P ≤ 2 ^ P * b ^ P := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hb]
    exact Real.rpow_le_rpow hc hcb hP
  have hdiv : c / β ≤ 2 * (b / β) := by
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hcb hβ.le
  have ht : 0 ≤ b / β := div_nonneg hb hβ.le
  constructor
  · calc
      _ ≤ 2 * (2 * (b / β)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ _ := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr htwo)]
  · calc
      _ ≤ (2 ^ P * b ^ P) * (2 * (b / β)) :=
        mul_le_mul hpow hdiv (div_nonneg hc hβ.le) (by positivity)
      _ ≤ _ := by
        have h := mul_nonneg (Real.rpow_nonneg hb P)
          (mul_nonneg ht (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) P))
        nlinarith only [h]

private theorem higherRecurrenceCloses {s : ℕ} (hs : 0 < s) {b C K t x F α P θ : ℝ}
    (hb : 1 ≤ b) (hC : 0 ≤ C) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hxb : x ≤ b⁻¹) (hF : 0 ≤ F) (hFb : F ≤ b ^ α)
    (he : α + P * (1 - θ) = P - 1) (hclose : 2 * (C * K ^ s) ≤ b) (hfar : 2 * K ≤ b) :
    C * x ^ 2 * ((K * t) * b ^ P) ^ s + (F * ((K * t) * b ^ (P * (1 - θ)))) ^ s
      ≤ (b ^ P * t) ^ s := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  let S := b ^ P * t
  have hS : 0 ≤ S := mul_nonneg (Real.rpow_nonneg hb0.le _) ht
  have hx1 : x ≤ 1 := hxb.trans (inv_le_one_of_one_le₀ hb)
  have hx2 : x ^ (2 : ℕ) ≤ b⁻¹ := by
    rw [pow_two]
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hx :
      x * x ≤ x).trans hxb
  have hC' : C * K ^ s * b⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hb0]
    linarith only [hclose]
  have hK' : K * b⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hb0]
    linarith only [hfar]
  have hfirst : C * x ^ 2 * ((K * t) * b ^ P) ^ s ≤ (1 / 2) * S ^ s := by
    rw [show (K * t) * b ^ P = K * S by dsimp [S]; ring, mul_pow]
    calc
      _ = (C * K ^ s * x ^ 2) * S ^ s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hx2 (mul_nonneg hC (pow_nonneg hK _))).trans hC')
        (pow_nonneg hS _)
  have hsecond : F * ((K * t) * b ^ (P * (1 - θ))) ≤ (1 / 2) * S := calc
    _ ≤ b ^ α * ((K * t) * b ^ (P * (1 - θ))) :=
      mul_le_mul_of_nonneg_right hFb (by positivity)
    _ = (K * b⁻¹) * S := by
      rw [show b ^ α * ((K * t) * b ^ (P * (1 - θ))) =
        (K * t) * (b ^ α * b ^ (P * (1 - θ))) by ring,
        ← Real.rpow_add hb0, he, Real.rpow_sub hb0, Real.rpow_one, div_eq_mul_inv]
      dsimp [S]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK' hS
  have hsecond' : (F * ((K * t) * b ^ (P * (1 - θ)))) ^ s ≤ (1 / 2) * S ^ s := calc
    _ ≤ ((1 / 2) * S) ^ s := pow_le_pow_left₀ (by positivity) hsecond _
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hS _)
      simpa only [pow_one] using pow_le_pow_of_le_one
        (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) (Nat.one_le_iff_ne_zero.mpr hs.ne')
  linarith only [hfirst, hsecond']

private theorem higherTileWeight {n W : ℕ} [NeZero (2 * W)] {β q b : ℝ}
    (hb : 0 < b)
    (hE : excess n β q (2 * W) (2 * W) ≤ (((n : ℝ) - 1) / 2 + 1) * Real.log b) :
    Real.exp (excess n β q (2 * W) (2 * W) / 4) ≤ b ^ ((((n : ℝ) - 1) / 2 + 1) / 4) := by
  rw [Real.rpow_def_of_pos hb]
  exact Real.exp_le_exp.mpr (by linarith only [hE])

/-- The higher moment induction at L4768–L4787, with the open tile and trace inputs. -/
theorem CostHigherMoment.proof_of (hrec : CostHigherSpatialRecurrence.Stmt)
    (htile : LocTileScale.Stmt) (htrace : FormCalc.TraceRatioBounds.Stmt) :
    CostHigherMoment.Stmt := by
  intro n hn p hp
  let s := ⌈4 * p⌉₊
  have hs : 8 ≤ s := by
    have h : (8 : ℝ) ≤ (s : ℝ) := (by linarith : (8 : ℝ) ≤ 4 * p).trans (Nat.le_ceil _)
    exact_mod_cast h
  let α : ℝ := (((n : ℝ) - 1) / 2 + 1) / 4
  have hα : 0 ≤ α := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [α]
    linarith
  obtain ⟨θ, P, hθ₀, hθ₁, hP, hθ, hexponents⟩ := higherChooseExponents hs hα
  refine ⟨P, by linarith, ?_⟩
  obtain ⟨C, hC, recur⟩ := hrec n s hn hs
  obtain ⟨A, hA⟩ := higherLogBudget hn
  let K : ℝ := 4 * 2 ^ P
  have hK : 0 ≤ K := by positivity
  intro L hL hLd H p₀ hH hp₀
  obtain ⟨Bt, _, tile⟩ := htile n L hn hL hLd
  let B₀ := max (max 2 (L : ℝ)) (max (max A Bt) (max (48 * (s : ℝ))
    (max (2 * (C * K ^ s)) (2 * K))))
  have hB₀ : 2 ≤ B₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨B₀, hB₀.trans' (by norm_num), ?_⟩
  intro β hβH j _ B hrem hBj hpast
  have hβ : 0 < β := (zero_lt_one.trans_le hH).trans_le hβH
  obtain ⟨q, hq⟩ := LocPressureExists.proof n hn β hβ
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₀ : 0 < L := by omega
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkj R _ hR huR a
    let b := B k
    let h := (L : ℝ) ^ k * b ^ (-p₀)
    have hbk := hrem k hkj
    have hBk : B₀ ≤ b := hBj.trans (higherRemainingComparison hn (hrem j le_rfl) hbk
      (pow_le_pow_right₀ hL' hkj))
    have hb2 : 2 ≤ b := hB₀.trans hBk
    have hb1 : 1 ≤ b := by linarith
    have hb0 : 0 < b := by linarith
    dsimp only [B₀] at hBk
    simp only [max_le_iff] at hBk
    obtain ⟨⟨_, hLb⟩, ⟨hAb, hBt⟩, hbs, hclose, hfar⟩ := hBk
    have hbudget := hA b hAb hb1
    have hu : 0 < L ^ k := pow_pos hL₀ _
    have hu' : 0 < (L : ℝ) ^ k := by positivity
    have hh : 0 < h := by dsimp [h]; positivity
    obtain ⟨hZ, hZbounds, _⟩ := (htrace n R R (by omega) β hβ a (L ^ k) hu).1 h hh
    let := isProbabilityMeasure_torusLaw (n := n) (by omega) β R R
    change eLpNorm (FormCalc.traceRatio (n := n) β h a (L ^ k))
      (s : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (b ^ P * (b / β))
    have hd : 0 ≤ (n : ℝ) - 2 := by
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    by_cases hsmall : (L : ℝ) ^ k ≤ b ^ (20 : ℕ)
    · have hlog := Real.log_le_log hu' hsmall
      rw [Real.log_pow b, Nat.cast_ofNat] at hlog
      have hβb := higherRemainingAtMostDouble hn hbk (isRemaining_one hbk.2.1) hb1
        (by
          rw [Real.log_one, sub_zero]
          exact (mul_le_mul_of_nonneg_left hlog hd).trans hbudget)
      exact (higherTrivialNorm hZ hZbounds _).trans
        (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (higherSmallScale hβ hb2 hβb hP))
    · have hlarge : b ^ (20 : ℕ) < (L : ℝ) ^ k := lt_of_not_ge hsmall
      obtain ⟨l, hl, hfit, hgap⟩ := higherChildScale hL hb2 hLb hlarge
      obtain ⟨W, hW0, hW, hWd, hWlo, hWhi, hWu, hE⟩ := tile β q hq k b hbk hBt hlarge
      let := hW0
      have : NeZero (2 * W) := ⟨by omega⟩
      have hbs' : 48 * (s : ℝ) ≤ b ^ (4 : ℕ) := hbs.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hb1 (by decide : 1 ≤ 4))
      obtain ⟨hvW, hsize⟩ := higherTileFits hL hLd hWd hb2 hs hbs' hfit hWhi
      have hv : 0 < L ^ l := pow_pos hL₀ _
      have hv2W : L ^ l ∣ 2 * W := hvW.trans (Nat.dvd_mul_left W 2)
      have hvu : L ^ l ∣ L ^ k := hv2W.trans hWu
      have h2W : 3 ≤ 2 * W := by omega
      let c := B l
      let h' := (L : ℝ) ^ l * c ^ (-p₀)
      let t := b / β
      have ht : 0 ≤ t := div_nonneg hb0.le hβ.le
      have hc := hrem l (hl.le.trans hkj)
      have hbc : b ≤ c := higherRemainingComparison hn hbk hc (pow_le_pow_right₀ hL' hl.le)
      have hc0 := hb0.trans_le hbc
      have hcb : c ≤ 2 * b := higherRemainingAtMostDouble hn hbk hc hb1
        ((mul_le_mul_of_nonneg_left (hgap.trans (by
          linarith only [Real.log_nonneg hb1])) hd).trans hbudget)
      have hh' : 0 < h' := by dsimp [h']; positivity
      have hhh' : h' ≤ h := mul_le_mul (pow_le_pow_right₀ hL' hl.le)
        (Real.rpow_le_rpow_of_nonpos hb0 hbc (by linarith)) (by positivity) (by positivity)
      have hchild := higherChildBounds hβ hb0.le hc0.le hcb (zero_le_one.trans hP)
      have hsBig (a' : Site R R) :
          eLpNorm (FormCalc.traceRatio (n := n) β h' a' (L ^ l)) (s : ℝ≥0∞)
            (torusLaw β R R n) ≤ ENNReal.ofReal ((K * t) * b ^ P) :=
        (ih l hl (hl.le.trans hkj) R hR (hvu.trans huR) a').trans
          (ENNReal.ofReal_le_ofReal hchild.2)
      have hfour (a' : Site (2 * W) (2 * W)) :
          eLpNorm (FormCalc.traceRatio (n := n) β h' a' (L ^ l)) 4
            (torusLaw β (2 * W) (2 * W) n) ≤ ENNReal.ofReal ((K * t) * b ^ (P * (1 - θ))) := by
        let := isProbabilityMeasure_torusLaw (n := n) (by omega) β (2 * W) (2 * W)
        obtain ⟨hZm, hZb, _⟩ :=
          (htrace n (2 * W) (2 * W) (by omega) β hβ a' (L ^ l) hv).1 h' hh'
        have he : 1 ≤ ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hlow := eLpNorm_le_eLpNorm_of_exponent_le
          (f := FormCalc.traceRatio (n := n) β h' a' (L ^ l))
          (μ := torusLaw β (2 * W) (2 * W) n) he
        refine higherInterpolation hZm hZb hs hθ₀.le hθ₁.le hθ (mul_nonneg hK ht) hb0.le ?_ ?_
        · exact hlow.trans (((hpast l (hl.trans_le hkj)).2 (2 * W) h2W hv2W a').trans
            (ENNReal.ofReal_le_ofReal hchild.1))
        · exact (ih l hl (hl.le.trans hkj) (2 * W) h2W hv2W a').trans
            (ENNReal.ofReal_le_ofReal hchild.2)
      have hM := recur R (L ^ k) (L ^ l) W hR hW hv hvW hWu huR hsize β q h h'
        ((K * t) * b ^ P) ((K * t) * b ^ (P * (1 - θ))) hβ hq hh' hhh'
        (by positivity) (by positivity) hsBig hfour a
      have hratio : (W : ℝ) / (L : ℝ) ^ k ≤ b⁻¹ := by
        have hratio' : (W : ℝ) / (L : ℝ) ^ k ≤ b ^ (-4 : ℤ) :=
          (div_le_iff₀ hu').mpr (by simpa only [mul_comm] using hWlo)
        rw [zpow_neg, show b ^ (4 : ℤ) = b ^ (4 : ℕ) from zpow_natCast b 4] at hratio'
        exact hratio'.trans (inv_anti₀ hb0 (by
          simpa only [pow_one] using pow_le_pow_right₀ hb1 (by decide : 1 ≤ 4)))
      refine higherNormOfIntegral hZ hZbounds (by omega) (by positivity) (hM.trans ?_)
      push_cast
      exact higherRecurrenceCloses (by omega) hb1 hC hK ht (by positivity) hratio
        (Real.exp_pos _).le (higherTileWeight hb0 hE) hexponents hclose hfar

end SigmaModel
