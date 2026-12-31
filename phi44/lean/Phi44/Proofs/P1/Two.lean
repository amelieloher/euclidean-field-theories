module

public import Phi44.Statements.P1.CriticalTwoPoint
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Critical point and two-point function

The assembly of Theorem A follows paper lines 3239–3249. The estimates below
keep the annulus and the two terms in the stiffness expansion explicit.
-/

open Filter Real
open scoped Topology

namespace Phi44.Proofs

private theorem two_setup_exists {P : TunedSetup → Prop}
    (h : TunedSetup.Eventually P) : ∃ D : TunedSetup, 1 < D.b ∧ P D := by
  unfold TunedSetup.Eventually at h
  obtain ⟨κ, hκ⟩ := h.exists
  obtain ⟨n, hn⟩ := eventually_atTop.mp hκ
  let b := 2 * (n + 1) + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hb' : 1 < b := by dsimp [b]; omega
  have hnb : n ≤ b := by dsimp [b]; omega
  have hodd : Odd b := ⟨n + 1, rfl⟩
  obtain ⟨θ, hθ, hθpos⟩ := ((hn b hnb hb hodd).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  obtain ⟨q, hq⟩ := exists_nat_gt ((b : ℝ) ^ 2 / θ)
  let Q := 2 * (q + 1)
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast (show q ≤ Q by dsimp [Q]; omega)
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hratio : IsDepthRatio b θ Q :=
    ⟨hθpos, hQ, ⟨q + 1, Nat.two_mul _⟩, by nlinarith only [hq, hqQ, hQone]⟩
  obtain ⟨Cbar, hCbar⟩ := (hθ Q hQ hratio).exists
  obtain ⟨K', hK'⟩ := hCbar.exists
  exact ⟨⟨κ, b, θ, Q, Cbar, K', hb, hQ⟩, hb', hK'⟩

private theorem two_coupling_estimate {g C L y u : ℝ} {m : ℕ}
    (hg : 0 < g) (hC : 0 < C) (hL : 0 < L)
    (hypos : 0 < y) (hy : 1 ≤ log y) (hu : 0 < u)
    (hmlo : (m : ℝ) * L ≤ y) (hmhi : y ≤ ((m : ℝ) + 1) * L)
    (hupper : u ≤ C / (g⁻¹ + m))
    (hrec : |1 / u - (1 / g + (9 * L / (8 * π ^ 2)) * m)| ≤
      C * (1 + log (1 + g * m))) :
    let U := C * L * (1 + g)
    let E := C * (2 + log (1 + g / L)) + g⁻¹ + (9 / (8 * π ^ 2)) * L
    u ≤ U / y ∧
      |u / (48 * π ^ 2) - 1 / (54 * y)| ≤
        (U * E / 54) * log y / y ^ 2 := by
  dsimp only
  let a := 9 / (8 * π ^ 2)
  let U := C * L * (1 + g)
  let E := C * (2 + log (1 + g / L)) + g⁻¹ + a * L
  change u ≤ U / y ∧ _ ≤ (U * E / 54) * log y / y ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hyone : 1 ≤ y := by linarith only [hy, Real.log_le_sub_one_of_pos hypos]
  have hden : 0 < g⁻¹ + (m : ℝ) := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) hm
  have hd : (m : ℝ) + 1 ≤ (1 + g) * (g⁻¹ + m) := by
    have hgi : g * g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
    nlinarith only [hgi, inv_nonneg.mpr hg.le, mul_nonneg hg.le hm]
  have hUy : u * y ≤ U := by
    have hmul := mul_le_mul_of_nonneg_left hmhi hu.le
    have hbound := mul_le_mul_of_nonneg_left hd (show 0 ≤ u * L by positivity)
    have hbase := mul_le_mul_of_nonneg_right ((le_div_iff₀ hden).mp hupper)
      (show 0 ≤ L * (1 + g) by positivity)
    dsimp [U]
    nlinarith only [hmul, hbound, hbase]
  refine ⟨(le_div_iff₀ hypos).mpr hUy, ?_⟩
  have hgL : 0 ≤ g / L := by positivity
  have hlogconst : 0 ≤ log (1 + g / L) := Real.log_nonneg (by linarith)
  have harg : 1 + g * (m : ℝ) ≤ (1 + g / L) * y := by
    have h := mul_le_mul_of_nonneg_left hmlo hgL
    have he : g / L * L = g := div_mul_cancel₀ _ hL.ne'
    rw [mul_left_comm (g / L), he] at h
    linarith only [h, hyone]
  have hlogs := Real.log_le_log (show 0 < 1 + g * (m : ℝ) by positivity) harg
  rw [Real.log_mul (by positivity : 1 + g / L ≠ 0) hypos.ne'] at hlogs
  have hrec' : |1 / u - (g⁻¹ + a * ((m : ℝ) * L))| ≤
      C * (1 + log (1 + g * m)) := by
    convert hrec using 2 ; dsimp [a] ; ring
  have hshift : |(g⁻¹ + a * ((m : ℝ) * L)) - a * y| ≤ g⁻¹ + a * L := by
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hmhi ha.le
      linarith only [h, inv_nonneg.mpr hg.le]
    · have h := mul_le_mul_of_nonneg_left hmlo ha.le
      linarith only [h, mul_nonneg ha.le hL.le]
  have herror : |1 / u - a * y| ≤ E * log y := calc
    _ ≤ |1 / u - (g⁻¹ + a * ((m : ℝ) * L))| +
        |(g⁻¹ + a * ((m : ℝ) * L)) - a * y| := by
      convert abs_add_le (1 / u - (g⁻¹ + a * ((m : ℝ) * L)))
        ((g⁻¹ + a * ((m : ℝ) * L)) - a * y) using 2 ; ring
    _ ≤ C * (1 + log (1 + g * m)) + (g⁻¹ + a * L) := add_le_add hrec' hshift
    _ ≤ E * log y := by
      have h := mul_le_mul_of_nonneg_left hlogs hC.le
      have hE : 0 ≤ C * (1 + log (1 + g / L)) + (g⁻¹ + a * L) := by positivity
      have h' := mul_le_mul_of_nonneg_right hy hE
      dsimp [E]
      nlinarith only [h, h']
  have heq : u / (48 * π ^ 2) - 1 / (54 * y) =
      -(u * y) * (1 / u - a * y) / (54 * y ^ 2) := by
    dsimp [a]
    field_simp [hu.ne', hypos.ne', Real.pi_ne_zero]
    ring
  rw [heq, abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ u * y),
    abs_of_nonneg (by positivity : 0 ≤ 54 * y ^ 2)]
  calc
    _ ≤ (U * (E * log y)) / (54 * y ^ 2) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hUy herror (abs_nonneg _) (by dsimp [U]; positivity)) (by positivity)
    _ = _ := by ring

private theorem two_normalized_covariance
    {C B U r u v w G G₀ : ℝ} (hC : 0 ≤ C)
    (hr : 0 < r) (hu : 0 ≤ u) (huU : u ≤ U)
    (hv : 1 / 2 ≤ v) (hw : 0 < w)
    (hcov : |G - G₀ / v| ≤ B * u ^ 2 / r ^ 2)
    (hgreen : |G₀ - (4 * π ^ 2 * r ^ 2)⁻¹| ≤ B / r ^ 4)
    (hnu : |(w - v) / w - u / (48 * π ^ 2)| ≤ C * u ^ 2) :
    let A := 48 * π ^ 2
    let k := 4 * π ^ 2
    |k * w * r ^ 2 * G - (1 + u / A)| ≤
      (k * w * B + 2 * w * (C + (1 / A + C * U) / A)) * u ^ 2 +
        2 * w * k * B / r ^ 2 := by
  let A := 48 * π ^ 2
  let k := 4 * π ^ 2
  let d := (w - v) / w
  change |k * w * r ^ 2 * G - (1 + u / A)| ≤ _
  change |d - u / A| ≤ _ at hnu
  change |G₀ - (k * r ^ 2)⁻¹| ≤ _ at hgreen
  have hA : 0 < A := by dsimp [A]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hvpos : 0 < v := by linarith only [hv]
  have hwv : w / v ≤ 2 * w := (div_le_iff₀ hvpos).mpr (by nlinarith only [hv, hw])
  have hwvpos : 0 ≤ w / v := by positivity
  have hds : |d| ≤ (1 / A + C * U) * u := calc
    _ ≤ |d - u / A| + |u / A| := by
      convert abs_add_le (d - u / A) (u / A) using 2; ring
    _ ≤ C * u ^ 2 + u / A :=
      add_le_add hnu (le_of_eq (abs_of_nonneg (div_nonneg hu hA.le)))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right huU (mul_nonneg hC hu)
      linarith only [h, show (1 / A + C * U) * u = u / A + U * (C * u) by ring]
  have hnu' : |w / v - (1 + u / A)| ≤
      (2 * w * (C + (1 / A + C * U) / A)) * u ^ 2 := by
    have heq : w / v - (1 + u / A) = (w / v) * (d - u / A + d * (u / A)) := by
      dsimp [d]
      field_simp [hw.ne', hvpos.ne', hA.ne']
      ring
    have hprod : |d * (u / A)| ≤ ((1 / A + C * U) / A) * u ^ 2 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hu hA.le)]
      calc
        _ ≤ ((1 / A + C * U) * u) * (u / A) :=
          mul_le_mul_of_nonneg_right hds (div_nonneg hu hA.le)
        _ = _ := by ring
    rw [heq, abs_mul, abs_of_nonneg hwvpos]
    calc
      _ ≤ (2 * w) * (|d - u / A| + |d * (u / A)|) :=
        mul_le_mul hwv (abs_add_le ..) (abs_nonneg _) (by positivity)
      _ ≤ (2 * w) * (C * u ^ 2 + ((1 / A + C * U) / A) * u ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hnu hprod) (by positivity)
      _ = _ := by ring
  have hcov' : |k * w * r ^ 2 * (G - G₀ / v)| ≤ k * w * B * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * w * r ^ 2)]
    calc
      _ ≤ (k * w * r ^ 2) * (B * u ^ 2 / r ^ 2) :=
        mul_le_mul_of_nonneg_left hcov (by positivity)
      _ = _ := by field_simp [hr.ne']
  have hgreen' : |(w / v * k * r ^ 2) * (G₀ - (k * r ^ 2)⁻¹)| ≤
      2 * w * k * B / r ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ w / v * k * r ^ 2)]
    calc
      _ ≤ (2 * w * k * r ^ 2) * (B / r ^ 4) :=
        mul_le_mul (by gcongr) hgreen (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hr.ne']
  have heq : k * w * r ^ 2 * G - (1 + u / A) =
      k * w * r ^ 2 * (G - G₀ / v) +
      (w / v * k * r ^ 2) * (G₀ - (k * r ^ 2)⁻¹) +
      (w / v - (1 + u / A)) := by
    field_simp [hvpos.ne', hk.ne', hr.ne']
    ring
  rw [heq]
  calc
    _ ≤ (|k * w * r ^ 2 * (G - G₀ / v)| +
        |(w / v * k * r ^ 2) * (G₀ - (k * r ^ 2)⁻¹)|) + |w / v - (1 + u / A)| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ _ := by
      have h := add_le_add (add_le_add hcov' hgreen') hnu'
      change _ ≤ (k * w * B + 2 * w * (C + (1 / A + C * U) / A)) * u ^ 2 +
        2 * w * k * B / r ^ 2
      linarith only [h]

/-- Assemble the phase-transition clauses and the logarithmic correction of Theorem A. -/
public theorem criticalTwoPoint_of
    (h1 : CriticalPoint.Stmt) (h2 : CriticalFlow.Stmt) (h3 : CriticalCovariance.Stmt)
    (h4 : FlowStiffnessEq.Stmt) (h5 : LatticeGreen.asymptotics.Stmt)
    (h6 : TunedFlowExists.Stmt) : CriticalTwoPoint.Stmt := by
  obtain ⟨gPoint, hgPoint, CPoint, hCPoint, _, _, hPoint⟩ := h1
  obtain ⟨CGreen, hGreen⟩ := h5
  unfold CriticalFlow.Stmt at h2
  unfold CriticalCovariance.Stmt at h3
  unfold FlowStiffnessEq.Stmt at h4
  unfold TunedFlowExists.Stmt at h6
  have hAnd {P Q : TunedSetup → Prop}
      (hP : TunedSetup.Eventually P) (hQ : TunedSetup.Eventually Q) :
      TunedSetup.Eventually (fun D => P D ∧ Q D) := by
    unfold TunedSetup.Eventually at *
    filter_upwards [hP, hQ] with κ hPκ hQκ
    filter_upwards [hPκ, hQκ] with b hPb hQb
    intro hb hodd
    filter_upwards [hPb hb hodd, hQb hb hodd] with θ hPθ hQθ
    intro q hq hratio
    filter_upwards [hPθ q hq hratio, hQθ q hq hratio] with Cbar hPbar hQbar
    filter_upwards [hPbar, hQbar] with K' hPK hQK
    exact ⟨hPK, hQK⟩
  obtain ⟨D, hb, hFlow, hCov, hStiff, hExists⟩ :=
    two_setup_exists (hAnd h2 (hAnd h3 (hAnd h4 h6)))
  obtain ⟨c, hc, C, hC, hFlow⟩ := hFlow
  obtain ⟨CCov, hCCov, hCov⟩ := hCov
  obtain ⟨δ, hδ, hδall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hFlow.and (hCov.and (hStiff.and hExists)))
  refine ⟨min gPoint δ, lt_min hgPoint hδ, max CPoint C,
    hCPoint.trans_le (le_max_left ..), ?_⟩
  intro g hg hg₀
  obtain ⟨⟨_, hFlowG⟩, ⟨_, hCovG⟩, ⟨_, hStiffG, hStiffLimit⟩, ⟨T⟩⟩ :=
    hδall ⟨hg, hg₀.trans (min_le_right ..)⟩
  obtain ⟨_, _, hSize, _, hRec, _, _, ν, hν, hTail, hExpand⟩ := hFlowG T
  have hνeq := tendsto_nhds_unique hν (hStiffLimit T)
  subst ν
  obtain ⟨hProb, hFree, hSymbol, hMass, hUnique, hMag, hSus, _⟩ :=
    hPoint g hg (hg₀.trans (min_le_left ..))
  obtain ⟨hw, hLimit⟩ := hStiffG
  refine ⟨⟨hProb, hFree, hSus, hw, hLimit, hSymbol⟩, hUnique, hSus, hMag, hw, ?_,
    hMass.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)),
    hExpand.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩
  let L := log (D.b : ℝ)
  let U := C * L * (1 + g)
  let E := C * (2 + log (1 + g / L)) + g⁻¹ + (9 / (8 * π ^ 2)) * L
  let A := 48 * π ^ 2
  let k := 4 * π ^ 2
  let w := stiffness g
  let B := max CCov CGreen
  let M := k * w * B + 2 * w * (C + (1 / A + C * U) / A)
  let N := 2 * w * k * B
  have hbR : (1 : ℝ) < D.b := by exact_mod_cast hb
  have hL : 0 < L := Real.log_pos hbR
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hB : 0 ≤ B := hCCov.le.trans (le_max_left ..)
  have hM : 0 ≤ M := by dsimp [M, A, k, w]; positivity
  have hN : 0 ≤ N := by dsimp [N, k, w]; positivity
  refine ⟨M * U ^ 2 + N + U * E / 54, exp (exp 1), ?_⟩
  intro x hx
  let r := siteNorm x
  let y := log r
  change exp (exp 1) ≤ r at hx
  have hr : 0 < r := (exp_pos _).trans_le hx
  have hy : exp 1 ≤ y := by
    simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) hx
  have hypos : 0 < y := (exp_pos _).trans_le hy
  have hlogy : 1 ≤ log y := by
    simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) hy
  have hyr : y ≤ r := (Real.log_le_sub_one_of_pos hr).trans (sub_le_self _ zero_le_one)
  have hRadius : 1 ≤ exp (exp 1) := by
    simpa only [Real.exp_zero] using Real.exp_monotone (le_of_lt (exp_pos 1))
  have hrone : 1 ≤ r := hRadius.trans hx
  have hxzero : x ≠ 0 := by
    intro h
    subst x
    simp [r, siteNorm] at hr
  obtain ⟨m, hmlo, hmhi⟩ := exists_nat_pow_near hrone hbR
  have hlo : (m : ℝ) * L ≤ y := by
    have := Real.log_le_log (pow_pos (zero_lt_one.trans hbR) m) hmlo
    simpa only [Real.log_pow] using this
  have hhi : y ≤ ((m : ℝ) + 1) * L := by
    have := Real.log_le_log hr hmhi.le
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using this
  let u := T.critG m
  let v := T.critNu m
  obtain ⟨hlower, hupper, hv⟩ := hSize m
  have hu : 0 < u := (div_pos hc (by positivity)).trans_le hlower
  have hv' : 1 / 2 ≤ v := by
    have := (abs_le.mp hv).1
    change -(1 / 4) ≤ v - 1 at this
    linarith only [this]
  obtain ⟨huY, hCorr⟩ := two_coupling_estimate hg hC hL hypos hlogy hu hlo hhi
    hupper (by simpa only [betaStar] using hRec m)
  have hyone : 1 ≤ y := by linarith only [hlogy, Real.log_le_sub_one_of_pos hypos]
  have huU : u ≤ U := huY.trans (div_le_self hU hyone)
  have hCovX := (hCovG T).2 m x hmlo hmhi
  have hCovB : |twoPoint g x - latticeGreen x / v| ≤ B * u ^ 2 / r ^ 2 :=
    hCovX.trans (by gcongr; exact le_max_left ..)
  have hGreenB : |latticeGreen x - (k * r ^ 2)⁻¹| ≤ B / r ^ 4 :=
    (hGreen x hxzero).trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))
  have hNorm : |k * w * r ^ 2 * twoPoint g x - (1 + u / A)| ≤ M * u ^ 2 + N / r ^ 2 :=
    two_normalized_covariance hC.le hr hu.le huU hv' hw hCovB hGreenB (hTail m)
  have hScale : M * u ^ 2 + N / r ^ 2 ≤ (M * U ^ 2 + N) * log y / y ^ 2 := calc
    _ ≤ M * (U / y) ^ 2 + N / y ^ 2 := by gcongr
    _ = (M * U ^ 2 + N) / y ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hlogy) (by positivity)
  change |k * w * r ^ 2 * twoPoint g x - (1 + 1 / (54 * y))| ≤ _
  calc
    _ ≤ |k * w * r ^ 2 * twoPoint g x - (1 + u / A)| +
        |u / A - 1 / (54 * y)| := by
      convert abs_add_le (k * w * r ^ 2 * twoPoint g x - (1 + u / A))
        (u / A - 1 / (54 * y)) using 2; ring
    _ ≤ (M * U ^ 2 + N) * log y / y ^ 2 + (U * E / 54) * log y / y ^ 2 :=
      add_le_add (hNorm.trans hScale) hCorr
    _ = _ := by change _ = (M * U ^ 2 + N + U * E / 54) * log y / y ^ 2; ring

end Phi44.Proofs
