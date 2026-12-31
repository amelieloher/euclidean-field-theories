module

public import KPZ.Proofs.Sec05.ContactSquare.KernelOscillation
public import KPZ.Proofs.Sec05.ContactSquare.KernelBound
public import KPZ.Proofs.Sec05.ContactSquare.EndpointFactors
import KPZ.Proofs.Sec05.ContactSquare.HeatRatio
import KPZ.Proofs.Sec05.ContactSquare.Separation
import KPZ.Proofs.Sec05.Free.Heat
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The localized estimate away from extra contacts

The frozen value at zero differences in Step 2 of the proof of Proposition 5.13 is compared
with the weighted test by the periodized oscillation estimate, the free heat
ratio bound, and the Lipschitz bound of the test.
-/

open Filter Metric Set
open scoped ENNReal

namespace KPZ.ContactSquare

private theorem positions_displacement {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y y₀ : Fin (2 + m) → Plane) (z : Fin 2 → Plane) {R r : ℝ} (hr : 0 ≤ r)
    (hy : ∀ i, ‖y i - y₀ i‖ ≤ R) (hz : ∀ j, ‖z j‖ ≤ r) (i : Fin n) :
    ‖contactPositions e y z i - contactPositions e y₀ 0 i‖ ≤ R + r / 2 := by
  obtain ⟨i, rfl⟩ := e.surjective i
  have hnorm (j) : ‖(1 / 2 : ℝ) • z j‖ ≤ r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hz j]
  rcases i with j | (j | j)
  · simp only [contactPositions, Equiv.symm_apply_apply, Pi.zero_apply, smul_zero, add_zero]
    rw [show y (Fin.castAdd m j) + (1 / 2 : ℝ) • z j - y₀ (Fin.castAdd m j) =
      (y (Fin.castAdd m j) - y₀ (Fin.castAdd m j)) + (1 / 2 : ℝ) • z j by abel]
    exact (norm_add_le _ _).trans (add_le_add (hy _) (hnorm _))
  · simp only [contactPositions, Equiv.symm_apply_apply, Pi.zero_apply, smul_zero, sub_zero]
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hy _) (hnorm _))
  · simp only [contactPositions, Equiv.symm_apply_apply]
    linarith [hy (Fin.natAdd 2 j)]

private theorem positions_frozen_bound {m n : ℕ} (e : ContactLabels m ≃ Fin n) (l : ℝ≥0∞)
    (y : Fin (2 + m) → Plane) {R : ℝ} (hy : ∀ i, torusNorm l (y i) ≤ R) (i : Fin n) :
    torusNorm l (contactPositions e y 0 i) ≤ R := by
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with j | (j | j) <;> simpa only [contactPositions, Equiv.symm_apply_apply,
    Pi.zero_apply, smul_zero, add_zero, sub_zero] using hy _

private theorem exp_sub_bound {H x : ℝ} (hH : 0 ≤ H) (hx : |x| ≤ H) :
    |Real.exp x - 1| ≤ Real.exp H * |x| := by
  have h : x ∈ Icc (-H) H := abs_le.mp hx
  have h₀ : (0 : ℝ) ∈ Icc (-H) H := ⟨by linarith, hH⟩
  have hb (u) (hu : u ∈ Icc (-H) H) : ‖deriv Real.exp u‖ ≤ Real.exp H := by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hu.2
  have hh := (convex_Icc (-H) H).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => Real.differentiable_exp u) hb h₀ h
  simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using hh

/-- Move a common heat factor from the density to the reference quotient. -/
private theorem split_heat_ratio (g k h h₀ H p : ℝ) (hh₀ : h₀ ≠ 0) :
    g * (k * (h / H)) / p = g * (h / h₀) * (k / p * (h₀ / H)) := by
  calc
    _ = g * (h / h₀ * h₀) * (k / p) / H := by rw [div_mul_cancel₀ _ hh₀]; ring
    _ = _ := by ring

/-- On the good set, the quotient of the signed density by the two profiles
has the asserted oscillation about the configuration with zero differences. -/
public theorem far_density_oscillation
    (hK : KernelCloseFactors.Stmt) (hFK : Foundations.FeynmanKacRegularity.Stmt)
    (h₂ : TwoContacts.Stmt) (η : Mollifier) (m n : ℕ) (hn : 2 ≤ n) :
    ∃ u₀ ω C : ℝ, 0 < u₀ ∧ 0 < ω ∧ 0 ≤ C ∧
    ∀ d v, WeakCoupling η u₀ d v →
    ∀ χ, IsDiskProfile η d v χ →
      (∀ x : Plane, ‖x‖ ≤ 1 → gammaFactor η d v ‖x‖ ≤ χ x) →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ (e : ContactLabels m ≃ Fin n),
    (∀ j : Fin 2, e (.inl j) < e (.inr (.inl j))) →
    ∀ (Z : Fin n → Plane) {s T r ρ R : ℝ}, 1 ≤ s → (s ≤ 2 ∨ l = 1) →
    T ≤ 1 → r ^ 2 ≤ T / 2 → d ^ 2 ≤ T / 2 → d ≤ r →
    0 < ρ → ρ ≤ r → r ≤ 1 / 16 → 1 ≤ R → r * R ≤ 1 →
    ∀ y : Fin (2 + m) → Plane, (∀ j, torusNorm l (y j) ≤ R) →
    (∀ i j, i ≠ j → 10 * r < torusNorm l (y i - y j)) →
    ∀ (g : (Fin n → Plane) → ℝ) {L : ℝ}, 0 ≤ L →
    (∀ X, |g X| ≤ 1) → (∀ X Y, |g X - g Y| ≤ L * ‖X - Y‖) →
    ∀ z : Fin 2 → Plane, (∀ j, ‖z j‖ < ρ) →
    let X := contactPositions e y z
    let X₀ := contactPositions e y 0
    let H := fun Y : Fin n → Plane => g Y * weightedKernel η d v l (s + T) T Z Y
    |H X / (χ (z 0) * χ (z 1)) - H X₀ / (χ 0 * χ 0)| ≤
      C * T⁻¹ ^ n * endpointFactors η d v l Z * (1 + |Real.log r|) ^ (otherPairs e).card *
        ((ρ / r) ^ ω + (L + 1 + R) * ρ) := by
  obtain ⟨uK, CK, huK, hCK, hkernel⟩ := weightedKernel_bound hK η n hn
  obtain ⟨u₂, ω, C₂, hu₂, hω, hC₂, hos⟩ := contactKernel_oscillation_of hFK h₂ η m
  obtain ⟨CH, hCH, hheat⟩ := abs_log_torusHeat_ratio_le n
  let E := Real.exp (10 * CH)
  let C := CK * 2 ^ n * E ^ 2 * max (2 * C₂) (1 + 2 * CH)
  refine ⟨min (2 * Real.pi) (min uK u₂), ω, C,
    lt_min (by positivity) (lt_min huK hu₂), hω, by dsimp only [C, E]; positivity, ?_⟩
  intro d v hw χ hχ hχ' l hl hlt e he Z s T r ρ R hs hs₂ hT₁ hrT hdT hdr hρ hρr hr₁ hR hrR
    y hy hsep g L hL hg hLip z hz X X₀ H
  have hr := hρ.trans_le hρr
  have hT : 0 < T := by linarith only [sq_pos_of_pos hr, hrT]
  have hwK : WeakCoupling η uK d v :=
    { hw with coupling_le := hw.coupling_le.trans ((min_le_right _ _).trans (min_le_left _ _)) }
  have hw₂ : WeakCoupling η u₂ d v :=
    { hw with coupling_le := hw.coupling_le.trans ((min_le_right _ _).trans (min_le_right _ _)) }
  have hw' : WeakCoupling η (2 * Real.pi) d v :=
    { hw with coupling_le := hw.coupling_le.trans (min_le_left _ _) }
  let S := s + T
  have hS : 0 < S := by dsimp only [S]; linarith
  have hlR := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  have hpS : 0 < torusHeat l S Z :=
    Finset.prod_pos fun i _ => freeHeat_periodized_pos hlR hS (Z i)
  let A := torusHeat l s X₀ / torusHeat l S Z
  let F := CK * (2 * T⁻¹) ^ n * endpointFactors η d v l Z *
    (1 + |Real.log r|) ^ (otherPairs e).card
  have hF : 0 ≤ F := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCK (by positivity)) (endpointFactors_nonneg hwK l Z))
      (by positivity)
  have hy₀ (i : Fin n) := positions_frozen_bound e l y hy i
  have hrdata (q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane) (hq : q ∈ contactCylinder r y) :
      let t := q.1 + T
      let Y := contactPositions e q.2.1 ![q.2.2.1, q.2.2.2]
      T / 2 ≤ t ∧ t ≤ T ∧ 1 ≤ S - t ∧ (S - t ≤ 4 ∨ l = 1) ∧
      (∀ i, ‖Y i - X₀ i‖ ≤ 2 * r) ∧ s ≤ S - t ∧ S - t - s ≤ r ^ 2 := by
    have ht₁ := hq.1.1
    have ht₂ := hq.1.2
    have hz' (i : Fin 2) : ‖(![q.2.2.1, q.2.2.2] : Fin 2 → Plane) i‖ < r := by
      fin_cases i
      · change ‖q.2.2.1‖ < r
        simpa only [Metric.mem_ball, dist_zero_right] using hq.2.2.1
      · change ‖q.2.2.2‖ < r
        simpa only [Metric.mem_ball, dist_zero_right] using hq.2.2.2
    dsimp only [S]
    refine ⟨by linarith, by linarith, by linarith, hs₂.imp (fun h => by linarith) id, ?_,
      by linarith, by linarith⟩
    intro i
    exact (positions_displacement e q.2.1 y _ hr.le
      (fun j => (mem_ball.mp (hq.2.1 j (mem_univ j))).le)
      (fun j => (hz' j).le) i).trans (by linarith)
  have hconst : (1 + R + 2 * r) * (2 * r) + (1 + R ^ 2) * r ^ 2 ≤ 10 := by
    have h₁ := pow_le_pow_left₀ (mul_nonneg hr.le (zero_le_one.trans hR)) hrR 2
    have h₂ := pow_le_pow_left₀ hr.le hr₁ 2
    linarith only [h₁, h₂, hrR, hr₁]
  have hratio (q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane) (hq : q ∈ contactCylinder r y) :
      let t := q.1 + T
      let Y := contactPositions e q.2.1 ![q.2.2.1, q.2.2.2]
      0 < torusHeat l (S - t) Y ∧ 0 < torusHeat l s X₀ ∧
        torusHeat l s X₀ / torusHeat l (S - t) Y ≤ E := by
    let t := q.1 + T
    let Y := contactPositions e q.2.1 ![q.2.2.1, q.2.2.2]
    obtain ⟨_, _, _, hu, hdist, hst, htd⟩ := hrdata q hq
    obtain ⟨hp, hp₀, hb⟩ := hheat hl hlt hs hst hu (zero_le_one.trans hR) Y X₀ hy₀ hdist
    refine ⟨hp, hp₀, ?_⟩
    have hb' : |Real.log (torusHeat l (S - t) Y / torusHeat l s X₀)| ≤ 10 * CH := by
      refine hb.trans ?_
      rw [mul_comm 10]
      apply mul_le_mul_of_nonneg_left _ hCH
      apply le_trans _ hconst
      gcongr
    have hh := (abs_le.mp hb').1
    unfold E
    apply (Real.log_le_log_iff (div_pos hp₀ hp) (Real.exp_pos _)).1
    rw [Real.log_exp, Real.log_div hp₀.ne' hp.ne']
    rw [Real.log_div hp.ne' hp₀.ne'] at hh
    linarith
  let q₀ : ℝ × (Fin (2 + m) → Plane) × Plane × Plane := (0, y, 0, 0)
  have hq₀small : q₀ ∈ contactCylinder ρ y := by
    refine ⟨⟨neg_lt_zero.mpr (sq_pos_of_pos hρ), le_rfl⟩, ?_, ?_, ?_⟩
    · exact fun _ _ => mem_ball_self hρ
    · exact mem_ball_self hρ
    · exact mem_ball_self hρ
  have hq₀ : q₀ ∈ contactCylinder r y := by
    refine ⟨⟨neg_lt_zero.mpr (sq_pos_of_pos hr), le_rfl⟩, ?_, ?_, ?_⟩
    · exact fun _ _ => mem_ball_self hr
    · exact mem_ball_self hr
    · exact mem_ball_self hr
  have hp₀ : 0 < torusHeat l s X₀ := (hratio q₀ hq₀).2.1
  have hA : 0 < A := div_pos hp₀ hpS
  have hAeq : (A : ℝ) = torusHeat l s X₀ / torusHeat l S Z := rfl
  obtain ⟨J, hJ, hJ'⟩ := endpointFactors_bounded hwK l n
  let B := CK * (2 * T⁻¹) ^ n * endpointFactors η d v l Z * J * E / A
  let M := F * E / A
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hF (Real.exp_pos _).le) hA.le
  have hmajor (q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane) (hq : q ∈ contactCylinder r y) :
      let K := contactKernel η d v l e Z T q
      K < ⊤ ∧ K.toReal ≤ B ∧ 0 < χ q.2.2.1 * χ q.2.2.2 ∧
        K.toReal / (χ q.2.2.1 * χ q.2.2.2) ≤ M := by
    let t := q.1 + T
    let zz : Fin 2 → Plane := ![q.2.2.1, q.2.2.2]
    let Y := contactPositions e q.2.1 zz
    obtain ⟨ht₂, htT, ht₁, _, _⟩ := hrdata q hq
    obtain ⟨hp, _, hratio'⟩ := hratio q hq
    obtain ⟨hfin, hnn, hb⟩ := hkernel hwK hl hlt (hdT.trans ht₂) (htT.trans hT₁) ht₁ Z Y
    have htpos : 0 < t := (by positivity : 0 < T / 2).trans_le ht₂
    have htime : t⁻¹ ^ n ≤ (2 * T⁻¹) ^ n := by
      apply pow_le_pow_left₀ (inv_nonneg.mpr htpos.le)
      have hh := (inv_le_inv₀ htpos (by positivity : 0 < T / 2)).2 ht₂
      simpa only [div_eq_mul_inv, mul_inv, inv_inv, mul_comm T⁻¹] using hh
    have hcoeff : 0 ≤ CK * (2 * T⁻¹) ^ n * endpointFactors η d v l Z :=
      mul_nonneg (mul_nonneg hCK (by positivity)) (endpointFactors_nonneg hwK l Z)
    have hY₀ := endpointFactors_nonneg hwK l Y
    have hb' : weightedKernel η d v l S t Z Y ≤
        CK * (2 * T⁻¹) ^ n * endpointFactors η d v l Z * endpointFactors η d v l Y := by
      refine hb.trans ?_
      calc
        _ ≤ CK * (2 * T⁻¹) ^ n * (endpointFactors η d v l Z * endpointFactors η d v l Y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime hCK)
            (mul_nonneg (endpointFactors_nonneg hwK l Z) hY₀)
        _ = _ := by ring
    have hz' (j : Fin 2) : ‖zz j‖ < r := by
      fin_cases j
      · change ‖q.2.2.1‖ < r
        simpa only [Metric.mem_ball, dist_zero_right] using hq.2.2.1
      · change ‖q.2.2.2‖ < r
        simpa only [Metric.mem_ball, dist_zero_right] using hq.2.2.2
    have hy' (j) : ‖q.2.1 j - y j‖ < r := mem_ball.mp (hq.2.1 j (mem_univ j))
    have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
    obtain ⟨hpos, hZ⟩ := endpointFactors_quotient_le hw' hχ' hL e he hr hr₁ hy' hz' hsep
    have hId : (contactKernel η d v l e Z T q).toReal * A =
        weightedKernel η d v l S t Z Y * (torusHeat l s X₀ / torusHeat l (S - t) Y) := by
      change (attractedKernel η d v l t Z Y).toReal * (torusHeat l s X₀ / torusHeat l S Z) = _
      unfold weightedKernel
      have hpn : torusHeat l (S - t) Y ≠ 0 := hp.ne'
      field_simp [hpn, hpS.ne']
    refine ⟨hfin, ?_, hpos, ?_⟩
    · apply (le_div_iff₀ hA).mpr
      rw [hId]
      exact mul_le_mul (hb'.trans (mul_le_mul_of_nonneg_left (hJ' Y) hcoeff))
        hratio' (div_nonneg hp₀.le hp.le) (mul_nonneg hcoeff hJ)
    · apply (le_div_iff₀ hA).mpr
      change (contactKernel η d v l e Z T q).toReal / (χ (zz 0) * χ (zz 1)) * A ≤ F * E
      rw [div_mul_eq_mul_div, hId, ← div_mul_eq_mul_div]
      apply mul_le_mul _ hratio' (div_nonneg hp₀.le hp.le) hF
      exact (div_le_div_of_nonneg_right hb' hpos.le).trans (by
        dsimp only [F]
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hZ hcoeff)
  let q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane := (0, y, z 0, z 1)
  have hqsmall : q ∈ contactCylinder ρ y := by
    refine ⟨⟨neg_lt_zero.mpr (sq_pos_of_pos hρ), le_rfl⟩, fun _ _ => mem_ball_self hρ, ?_, ?_⟩
    · simpa only [mem_ball, dist_zero_right] using hz 0
    · simpa only [mem_ball, dist_zero_right] using hz 1
  have hzv : (![z 0, z 1] : Fin 2 → Plane) = z := by
    funext j
    fin_cases j <;> rfl
  have hq : q ∈ contactCylinder r y := by
    refine ⟨hq₀.1, hq₀.2.1, Metric.ball_subset_ball hρr hqsmall.2.2.1,
      Metric.ball_subset_ball hρr hqsmall.2.2.2⟩
  have hosc := hos d v hw₂ χ hχ hl hlt e he Z T ρ r hρ hρr hr₁ (by linarith) hdr y hsep
    B M hM hmajor q hqsmall q₀ hq₀small
  let Rₓ := torusHeat l s X / torusHeat l s X₀
  let G₁ := (contactKernel η d v l e Z T q).toReal / (χ (z 0) * χ (z 1)) * A
  let G₀ := (contactKernel η d v l e Z T q₀).toReal / (χ 0 * χ 0) * A
  have hosc' : |G₁ - G₀| ≤ C₂ * (ρ / r) ^ ω * (2 * (F * E)) := by
    unfold G₁ G₀
    rw [← sub_mul, abs_mul, abs_of_pos hA]
    have HH := mul_le_mul_of_nonneg_right hosc hA.le
    have heM : M * A = F * E := by unfold M; field_simp [hA.ne']
    rw [mul_assoc (C₂ * _) _ _, mul_assoc 2, heM] at HH
    exact HH
  have hG₀ : |G₀| ≤ F * E := by
    have hp := (hmajor q₀ hq₀).2.2.1
    rw [abs_of_nonneg (mul_nonneg (div_nonneg ENNReal.toReal_nonneg hp.le) hA.le)]
    exact (mul_le_mul_of_nonneg_right (hmajor q₀ hq₀).2.2.2 hA.le).trans_eq
      (by unfold M; field_simp [hA.ne'])
  have hdist (i) : ‖X i - X₀ i‖ ≤ ρ / 2 :=
    (zero_add (ρ / 2)) ▸ positions_displacement e y y z hρ.le (by simp)
      (fun j => (hz j).le) i
  have hnorm : ‖X - X₀‖ ≤ ρ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hdist
  obtain ⟨hpX, _, hlog⟩ := hheat hl hlt hs le_rfl (hs₂.imp (fun h => by linarith) id)
    (zero_le_one.trans hR) X X₀ hy₀ hdist
  have hlog' : |Real.log Rₓ| ≤ CH * ((1 + R + ρ / 2) * (ρ / 2)) := by
    simpa only [Rₓ, sub_self, mul_zero, add_zero] using hlog
  have hlogmax : |Real.log Rₓ| ≤ 10 * CH := by
    apply hlog'.trans
    rw [mul_comm 10]
    refine mul_le_mul_of_nonneg_left ?_ hCH
    have hsmall : (1 + R + ρ / 2) * (ρ / 2) ≤ (1 + R + 2 * r) * (2 * r) := by
      gcongr <;> linarith
    exact hsmall.trans (le_trans (le_add_of_nonneg_right (by positivity)) hconst)
  have hRₓpos : 0 < Rₓ := div_pos hpX hp₀
  have hRₓ : Rₓ ≤ E := by
    unfold E
    rw [← Real.exp_log hRₓpos]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hlogmax)
  have hRsub : |Rₓ - 1| ≤ E * (CH * ((1 + R + ρ / 2) * (ρ / 2))) := by
    have hh := exp_sub_bound (by positivity : 0 ≤ 10 * CH) hlogmax
    rw [Real.exp_log hRₓpos] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hlog' (Real.exp_pos _).le)
  have hG (w : Fin n → Plane) (a b : Plane) :
      H w / (χ a * χ b) =
        g w * (torusHeat l s w / torusHeat l s X₀) *
          ((attractedKernel η d v l T Z w).toReal / (χ a * χ b) * A) := by
    dsimp only [H, weightedKernel, S, A]
    rw [show s + T - T = s by ring]
    exact split_heat_ratio _ _ _ _ _ _ hp₀.ne'
  have heX : H X / (χ (z 0) * χ (z 1)) = g X * Rₓ * G₁ := by
    rw [hG]
    simp only [Rₓ, G₁, contactKernel, q, zero_add, hzv, X]
  have he₀ : H X₀ / (χ 0 * χ 0) = g X₀ * G₀ := by
    rw [hG, div_self hp₀.ne', mul_one]
    have hz0 : (![0, 0] : Fin 2 → Plane) = 0 := by
      funext j
      fin_cases j <;> rfl
    simp only [G₀, contactKernel, q₀, zero_add, X₀, hz0]
  rw [heX, he₀, show g X * Rₓ * G₁ - g X₀ * G₀ =
      (g X * Rₓ) * (G₁ - G₀) + (g X * Rₓ - g X₀) * G₀ by ring]
  have hgr : |g X * Rₓ| ≤ E := by
    rw [abs_mul, abs_of_pos hRₓpos]
    exact (mul_le_of_le_one_left hRₓpos.le (hg X)).trans hRₓ
  have hgvar : |g X * Rₓ - g X₀| ≤ E * (L * (ρ / 2) + CH * ((1 + R + ρ / 2) * (ρ / 2))) := by
    rw [show g X * Rₓ - g X₀ = (g X - g X₀) * Rₓ + g X₀ * (Rₓ - 1) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_pos hRₓpos, mul_add, mul_comm E (L * _)]
    exact add_le_add (mul_le_mul ((hLip X X₀).trans (mul_le_mul_of_nonneg_left hnorm hL))
      hRₓ hRₓpos.le (by positivity))
      ((mul_le_of_le_one_left (abs_nonneg _) (hg X₀)).trans hRsub)
  have hgap : L * (ρ / 2) + CH * ((1 + R + ρ / 2) * (ρ / 2)) ≤
      (1 + 2 * CH) * (L + 1 + R) * ρ := by
    have hρ₁ : ρ ≤ 1 := by linarith only [hρr, hr₁]
    have hv : (1 + R + ρ / 2) * (ρ / 2) ≤ (1 + R) * ρ := by
      have hR' : (1 + R + ρ / 2) / 2 ≤ 1 + R := by linarith only [hρ₁, hR]
      have hh := mul_le_mul_of_nonneg_right hR' hρ.le
      linarith only [hh]
    have hl := mul_le_mul_of_nonneg_left (show ρ / 2 ≤ ρ by linarith only [hρ]) hL
    have hg' := mul_le_mul_of_nonneg_left hv hCH
    have h₁ := mul_nonneg hCH (mul_nonneg hL hρ.le)
    have h₂ := mul_nonneg hCH (mul_nonneg (by positivity : 0 ≤ 1 + R) hρ.le)
    linarith only [hl, hg', h₁, h₂, mul_nonneg (show 0 ≤ 1 + R by positivity) hρ.le]
  have hmax₀ : 0 ≤ max (2 * C₂) (1 + 2 * CH) := by positivity
  have hbnd :
      (2 * C₂) * (ρ / r) ^ ω + (1 + 2 * CH) * ((L + 1 + R) * ρ) ≤
        max (2 * C₂) (1 + 2 * CH) * ((ρ / r) ^ ω + (L + 1 + R) * ρ) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  calc
    _ ≤ E * (C₂ * (ρ / r) ^ ω * (2 * (F * E))) +
        (E * ((1 + 2 * CH) * (L + 1 + R) * ρ)) * (F * E) := by
      rw [abs_mul] at hgr
      exact add_le_add (mul_le_mul hgr hosc' (abs_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul (hgvar.trans (mul_le_mul_of_nonneg_left hgap (Real.exp_pos _).le))
          hG₀ (abs_nonneg _) (by positivity))
    _ = F * E ^ 2 * ((2 * C₂) * (ρ / r) ^ ω + (1 + 2 * CH) * ((L + 1 + R) * ρ)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hbnd (by positivity)).trans_eq ?_
      unfold C F
      rw [mul_pow]
      ring

end KPZ.ContactSquare
