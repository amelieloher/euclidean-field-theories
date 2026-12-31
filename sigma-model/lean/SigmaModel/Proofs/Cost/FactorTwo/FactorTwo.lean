module

public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# `CostTraceFactorTwo.Stmt`

The interpolation and induction over all divisible periods follow L5102–L5106 and L5135–L5140.


-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private theorem remaining_antitone {n : ℕ} (hn : 3 ≤ n) {β r r' B B' : ℝ} (h : IsRemaining n β r B)
    (h' : IsRemaining n β r' B') (hr : r ≤ r') : B' ≤ B := by
  refine ((logLength_strictMonoOn hn).le_iff_le (Set.mem_Ici.mpr h'.2.2.1)
    (Set.mem_Ici.mpr h.2.2.1)).mp ?_
  rw [h.2.2.2, h'.2.2.2]
  have := Real.log_le_log (zero_lt_one.trans_le h.1) hr
  linarith

/-- The exponents of L5103-L5106. -/
private theorem chooseLowerMoment (P p s : ℝ) (hP : 0 < P) (hp : 2 ≤ p) (hs : 4 * p ≤ s) :
    ∃ θ m : ℝ, 0 < θ ∧ θ < 1 ∧ 1 < m ∧ m < p ∧ p⁻¹ = θ / m + (1 - θ) / s ∧
      1 / 4 < θ / 3 - (1 - θ) * P := by
  let K := 12 * (P + 1)
  have hK : 6 < K := by simp only [K]; linarith
  have hK0 : 0 < 1 + K := by linarith
  let θ := K / (1 + K)
  have hθ0 : 0 < θ := div_pos (by linarith) hK0
  have hθ1 : 1 - θ = 1 / (1 + K) := by simp only [θ]; field_simp; ring
  have hθ2 : 0 < 1 - θ := by rw [hθ1]; positivity
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by linarith
  have hsp : (1 - θ) / s < (1 - θ) / p := div_lt_div_of_pos_left hθ2 hp0 (by linarith)
  let x := p⁻¹ - (1 - θ) / s
  have hx1 : θ / p < x := by
    simp only [x]
    have : (1 - θ) / p = p⁻¹ - θ / p := by rw [sub_div, one_div]
    linarith
  have hx0 : 0 < x := (div_pos hθ0 hp0).trans hx1
  have hx2 : x < θ := by
    have a : p⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hp
    have b : 1 / 2 ≤ θ := by
      simp only [θ]
      rw [div_le_div_iff₀ (by norm_num) hK0]
      linarith
    have c : 0 < (1 - θ) / s := div_pos hθ2 hs0
    simp only [x]
    linarith
  refine ⟨θ, θ / x, hθ0, by linarith, (one_lt_div hx0).mpr hx2, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hx0]
    rw [div_lt_iff₀ hp0] at hx1
    linarith
  · rw [div_div_cancel₀ hθ0.ne']
    simp only [x]
    ring
  · calc
      (1 / 4 : ℝ) < (K / 3 - P) / (1 + K) := by
        rw [lt_div_iff₀ hK0]
        dsimp only [K]
        linarith
      _ = θ / 3 - (1 - θ) * P := by
        rw [hθ1]
        dsimp only [θ]
        field_simp

/-- The threshold of L5136-L5140: the interpolated bound is at most one for large stiffness. -/
private theorem chooseStiffnessCutoff (C θ P : ℝ) (hC : 0 ≤ C)
    (h : (1 - θ) * P < θ / 3) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ B ≥ B₀, (C * B ^ (-(1 / 3 : ℝ))) ^ θ * (B ^ P) ^ (1 - θ) ≤ 1 := by
  let e := θ / 3 - (1 - θ) * P
  have he : 0 < e := by simp only [e]; linarith
  refine ⟨max 1 ((C ^ θ) ^ (1 / e)), le_max_left _ _, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hB
  have hB0 : 0 < B := by linarith
  have hCθ : 0 ≤ C ^ θ := Real.rpow_nonneg hC θ
  have hpower : C ^ θ ≤ B ^ e := by
    have a := Real.rpow_le_rpow (Real.rpow_nonneg hCθ _) ((le_max_right _ _).trans hB) he.le
    rwa [← Real.rpow_mul hCθ, one_div_mul_cancel he.ne', Real.rpow_one] at a
  rw [Real.mul_rpow hC (Real.rpow_nonneg hB0.le _), ← Real.rpow_mul hB0.le,
    ← Real.rpow_mul hB0.le,
    mul_assoc, ← Real.rpow_add hB0,
    show -(1 / 3 : ℝ) * θ + P * (1 - θ) = -e by simp only [e]; ring, Real.rpow_neg hB0.le]
  rw [← div_eq_mul_inv]
  exact (div_le_one (Real.rpow_pos_of_pos hB0 e)).mpr hpower

/-- Recover the trace norm from an `Lᵖ` bound on its normalised excess, L5140. -/
private theorem traceNormLeTwoOfExcess {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z f : Ω → ℝ) (q : ℝ≥0∞) (t : ℝ)
    (hq : 1 ≤ q) (ht : 0 < t) (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hpoint : ∀ ω, Z ω / t - 1 ≤ f ω) (hfnorm : eLpNorm f q μ ≤ 1) :
    eLpNorm Z q μ ≤ ENNReal.ofReal (2 * t) := by
  have hdom : eLpNorm Z q μ ≤ eLpNorm (t • ((fun _ => (1 : ℝ)) + f)) q μ := by
    refine eLpNorm_mono hZ.aestronglyMeasurable fun ω => ?_
    have hpoint' : Z ω / t ≤ 1 + f ω := by linarith [hpoint ω]
    have hupper : Z ω ≤ t * (1 + f ω) := by
      rw [div_le_iff₀ ht] at hpoint'
      simpa only [mul_comm] using hpoint'
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [Real.norm_of_nonneg (hZ0 ω), Real.norm_of_nonneg ((hZ0 ω).trans hupper)]
    exact hupper
  refine hdom.trans ?_
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ht.le, mul_comm 2 t, ENNReal.ofReal_mul ht.le]
  refine mul_le_mul_right ((eLpNorm_add_le hq).trans ?_) _
  have hconst : eLpNorm (fun _ : Ω => (1 : ℝ)) q μ = 1 := by
    rw [eLpNorm_const _ (zero_lt_one.trans_le hq).ne' (IsProbabilityMeasure.ne_zero μ)]
    simp
  rw [hconst]
  refine (add_le_add_right hfnorm 1).trans (le_of_eq ?_)
  rw [one_add_one_eq_two]
  simp

/-- L5135-L5140: interpolation of the positive part between a low and a high moment. -/
private theorem factorTwoOfInterpolatedExcess {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z G : Ω → ℝ) (m p s θ t D S : ℝ)
    (hm : 1 ≤ m) (hmp : m ≤ p) (hps : p ≤ s) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (he : p⁻¹ = θ / m + (1 - θ) / s) (ht : 0 < t) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hDS : D ^ θ * S ^ (1 - θ) ≤ 1) (hZ : Measurable Z)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hG : ∀ᵐ ω ∂μ, 0 ≤ G ω ∧ Z ω / t - 1 ≤ G ω)
    (hGm : eLpNorm G (ENNReal.ofReal m) μ ≤ ENNReal.ofReal D)
    (hZs : eLpNorm Z (ENNReal.ofReal s) μ ≤ ENNReal.ofReal (S * t)) :
    eLpNorm Z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * t) := by
  let f : Ω → ℝ := fun ω => max (Z ω / t - 1) 0
  have hf0 (ω) : 0 ≤ f ω := le_max_right _ _
  have hfm : Measurable f := ((hZ.div_const t).sub_const 1).max measurable_const
  have hfZ (ω) : f ω ≤ Z ω / t := max_le (by linarith) (div_nonneg (hZ0 ω) ht.le)
  have hfb (ω) : ‖f ω‖ ≤ 1 / t := by
    rw [Real.norm_of_nonneg (hf0 ω)]
    exact (hfZ ω).trans (div_le_div_of_nonneg_right (hZ1 ω) ht.le)
  have hmem (q : ℝ≥0∞) : MemLp f q μ :=
    MemLp.of_bound hfm.aestronglyMeasurable (1 / t) (ae_of_all _ hfb)
  have hlow : lpNorm f (ENNReal.ofReal m) μ ≤ D := by
    refine ENNReal.toReal_le_of_le_ofReal hD
      ((eLpNorm_mono_ae hfm.aestronglyMeasurable ?_).trans hGm)
    filter_upwards [hG] with ω h
    rw [Real.norm_of_nonneg (hf0 ω), Real.norm_of_nonneg h.1]
    exact max_le h.2 h.1
  have hhigh : lpNorm f (ENNReal.ofReal s) μ ≤ S := by
    refine ENNReal.toReal_le_of_le_ofReal hS ?_
    have a : eLpNorm f (ENNReal.ofReal s) μ ≤ eLpNorm (t⁻¹ • Z) (ENNReal.ofReal s) μ := by
      refine eLpNorm_mono hfm.aestronglyMeasurable fun ω => ?_
      rw [Real.norm_of_nonneg (hf0 ω), Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (hZ0 ω)), mul_comm,
        ← div_eq_mul_inv]
      exact hfZ ω
    refine a.trans ?_
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr ht.le)]
    refine (mul_le_mul_right hZs _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
    congr 1
    field_simp
  have hinterp := (Bg.LpTools.proof.1 Ω ℝ μ f m p s θ hm hmp hps h0 h1 he (hmem _) (hmem _)).2
  have hfLp : lpNorm f (ENNReal.ofReal p) μ ≤ 1 := by
    refine hinterp.trans (le_trans ?_ hDS)
    have a0 : 0 ≤ lpNorm f (ENNReal.ofReal m) μ := ENNReal.toReal_nonneg
    have b0 : 0 ≤ lpNorm f (ENNReal.ofReal s) μ := ENNReal.toReal_nonneg
    exact mul_le_mul (Real.rpow_le_rpow a0 hlow h0) (Real.rpow_le_rpow b0 hhigh (by linarith))
      (Real.rpow_nonneg b0 _) (Real.rpow_nonneg hD _)
  have hfnorm : eLpNorm f (ENNReal.ofReal p) μ ≤ 1 := by
    have := ENNReal.ofReal_le_ofReal hfLp
    rwa [ENNReal.ofReal_one, lpNorm, ENNReal.ofReal_toReal (hmem _).ne] at this
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hm.trans hmp)
  exact traceNormLeTwoOfExcess μ Z f _ t hp1 ht hZ hZ0 (fun ω => le_max_left _ _) hfnorm

/-- Apply the two moment estimates to one square at a fixed level, L5135–L5140. -/
private theorem factorTwoAtLevel (htrace : FormCalc.TraceRatioBounds.Stmt)
    {n R ℓ : ℕ} [NeZero R] (hn : 3 ≤ n) {β B h m p θ C P : ℝ} {s : ℕ} {a : Site R R}
    (hβ : 0 < β) (hB : 0 < B) (hh : 0 < h) (hℓ : 0 < ℓ)
    (hm : 1 ≤ m) (hmp : m ≤ p) (hps : p ≤ s) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (he : p⁻¹ = θ / m + (1 - θ) / s) (hC : 0 ≤ C)
    (hcut : (C * B ^ (-(1 / 3 : ℝ))) ^ θ * (B ^ P) ^ (1 - θ) ≤ 1)
    (hlow : TraceBound (n := n) β B a ℓ h m (C * B ^ (-(1 / 3 : ℝ))))
    (hhigh : eLpNorm (FormCalc.traceRatio (n := n) β h a ℓ) (s : ℝ≥0∞)
      (torusLaw β R R n) ≤ ENNReal.ofReal (B ^ P * (B / β))) :
    eLpNorm (FormCalc.traceRatio (n := n) β h a ℓ) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal (2 * (B / β)) := by
  obtain ⟨G, _, hGnorm, hGae⟩ := hlow
  obtain ⟨hZ, hZbounds, _⟩ := (htrace n R R (by omega) β hβ a ℓ hℓ).1 h hh
  have := isProbabilityMeasure_torusLaw (n := n) (by omega) β R R
  rw [← ENNReal.ofReal_natCast] at hhigh
  refine factorTwoOfInterpolatedExcess (torusLaw β R R n) _ G m p s θ (B / β)
    (C * B ^ (-(1 / 3 : ℝ))) (B ^ P) hm hmp hps hθ0 hθ1 he
    (div_pos hB hβ) (mul_nonneg hC (Real.rpow_nonneg hB.le _))
    (Real.rpow_nonneg hB.le _) hcut hZ (fun ω => (hZbounds ω).1)
    (fun ω => (hZbounds ω).2) ?_ hGnorm hhigh
  filter_upwards [hGae] with η hG
  exact ⟨hG.1, by simpa only [FormCalc.traceRatio, div_div] using hG.2⟩

/-- Induct over all levels and all divisible periods, L5102–L5140. -/
theorem CostTraceFactorTwo.proof_of (hlow : CostTraceLowMoment.Stmt)
    (hhigh : CostHigherMoment.Stmt) (htrace : FormCalc.TraceRatioBounds.Stmt) :
    CostTraceFactorTwo.Stmt := by
  intro n hn
  obtain ⟨L₀, hL₀, hl⟩ := hlow n hn
  refine ⟨L₀, hL₀, fun L hL hdy => ?_⟩
  obtain ⟨H₀, hH₀, hl⟩ := hl L hL hdy
  refine ⟨H₀, hH₀, fun H hH p p₀ hp hp₀ => ?_⟩
  obtain ⟨P, hP, hh⟩ := hhigh n hn p hp
  have hs : 4 * p ≤ (⌈4 * p⌉₊ : ℝ) := Nat.le_ceil _
  obtain ⟨θ, m, hθ0, hθ1, hm, hmp, he, hgap⟩ := chooseLowerMoment P p _ hP hp hs
  have hL₂ : 2 ≤ L := hL₀.trans hL
  obtain ⟨C, B₁, hC, hB₁, hl⟩ := hl H hH p p₀ m hp hp₀ hm hmp
  obtain ⟨B₂, _, hh⟩ := hh L hL₂ hdy H p₀ (hH₀.trans hH) hp₀
  obtain ⟨B₃, _, hthreshold⟩ := chooseStiffnessCutoff C θ P hC (by linarith)
  refine ⟨max B₁ (max B₂ B₃), hB₁.trans (le_max_left _ _), ?_⟩
  intro β hβ j hj B hB hcut
  have hβpos : 0 < β := zero_lt_one.trans_le (hH₀.trans (hH.trans hβ))
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hmono {k : ℕ} (hk : k ≤ j) : B j ≤ B k :=
    remaining_antitone hn (hB k hk) (hB j le_rfl) (pow_le_pow_right₀ hL₁ hk)
  have hpast : ∀ k ≤ j + 1, FormCalc.IsCostPast n L β p₀ p B k := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      omega
    | succ k ih =>
      intro hk i hi
      have hkj : k ≤ j := by omega
      have hpast := ih (by omega)
      rcases Nat.lt_or_ge i k with hik | hik
      · exact hpast i hik
      obtain rfl : i = k := by omega
      refine ⟨hB i hkj, fun R _ hR hdiv a => ?_⟩
      have hBk := hcut.trans (hmono hkj)
      have hcut₁ : B₁ ≤ B i := (le_max_left _ _).trans hBk
      have hcut₂ : B₂ ≤ B i := ((le_max_left _ _).trans (le_max_right _ _)).trans hBk
      have hcut₃ : B₃ ≤ B i := ((le_max_right _ _).trans (le_max_right _ _)).trans hBk
      have hB' (k : ℕ) (hk : k ≤ i) : IsRemaining n β ((L : ℝ) ^ k) (B k) :=
        hB k (hk.trans hkj)
      have hBpos : 0 < B i := zero_lt_one.trans_le (hB₁.trans hcut₁)
      have hhpos : 0 < (L : ℝ) ^ i * B i ^ (-p₀) :=
        mul_pos (pow_pos (zero_lt_one.trans_le hL₁) _) (Real.rpow_pos_of_pos hBpos _)
      exact factorTwoAtLevel (s := ⌈4 * p⌉₊) htrace hn hβpos hBpos hhpos (Nat.pow_pos (by omega))
        hm.le hmp.le (by linarith) hθ0.le hθ1.le he hC (hthreshold _ hcut₃)
        (hl β hβ i (hkj.trans hj) B hB' hcut₁ hpast R hR hdiv a)
        (hh β hβ i (hkj.trans hj) B hB' hcut₂ hpast i le_rfl R hR hdiv a)
  exact hpast (j + 1) le_rfl

end SigmaModel
