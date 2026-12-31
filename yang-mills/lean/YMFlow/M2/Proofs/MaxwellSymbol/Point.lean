module

public import YMFlow.M2.Proofs.MaxwellSymbol.Sing
import YMFlow.Lib.Torus.Torus03

/-!
# The derivatives of `D_m` at one point (Step 3 of l.maxwell, 06:535-539)

`D_m(k) = (IG - 𝓘 - Rper)(k)`. Near zero (`0 < ‖k₀‖ < ϱ₁`) it is the sum of the singular part
`IGs - 𝓘`, at most `C‖k₀‖²` on `B(k₀, ‖k₀‖/32)`, and of the regular part `IGr - Rper`, bounded on
`B(k₀, r₀)`; away from zero `IG - 𝓘 - Rper` is bounded on `B(k₀, r₁)` (Statement 4.11(e)). Cauchy's
estimates (`cauchy_iter`) give the derivatives.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology Matrix

namespace YMFlow.M2.Proofs.MaxwellSymbol

open YMFlow YMFlow.M2.MaxwellSymbol

/-- The hypotheses from Statement 4.11 used for the bounds, uniform in `m`: (b) near zero, (a) on
`Ω_{w₀}`, (e) away from zero. -/
def AHyp (b r : ℕ) (Cb w₀ CA ρ1 wa CE : ℝ) : Prop :=
  1 ≤ b ∧ 0 ≤ Cb ∧ 0 < w₀ ∧ 0 ≤ CA ∧ 0 < ρ1 ∧ ρ1 ≤ 1 / 4 ∧ 8 * Cb * ρ1 ^ 2 ≤ 1 ∧ 0 < wa ∧
    0 ≤ CE ∧
  ∀ m, HypB b r m Cb ∧
    (∀ z ∈ OmegaW w₀, (∀ y ∈ centredCube (b ^ m), y ≠ 0 → Dz b m y z ≠ 0) ∧
      mnorm (Greg b r m z) ≤ CA) ∧
    (∀ z ∈ awayA (ρ1 / 2) ∩ stripS wa, InDm b m z ∧ mnorm (Ghat b r m z) ≤ CE)

theorem Isym_eq (p : BlockParams) (m : ℕ) (k : Dir → ℝ) : Isym p m k = IG p.b p.r m (realK k) :=
  rfl

theorem Dsym_eq (p : BlockParams) (m : ℕ) :
    Dsym p m = fun k => IG p.b p.r m (realK k) - Iq (realK k) - Rper (realK k) := by
  funext k
  unfold Dsym
  rw [tsum_split, ← Iq_realK, Isym_eq]
  ring

/-- The constant of `Rper`. -/
def CR : ℝ := ∑' n, 6 * gw n

theorem CR_nonneg : 0 ≤ CR :=
  tsum_nonneg fun n => mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem im_le_one {k0 : Dir → ℝ} {z : Dir → ℂ} {r : ℝ} (hr : r ≤ 1)
    (hz : z ∈ ball (realK k0) r) (i : Dir) : |(z i).im| ≤ 1 :=
  ((re_im_close hz i).2.trans_le hr).le

section Cases

variable {p : BlockParams} {Cb w₀ CA ρ1 wa CE : ℝ}

/-- Near zero. -/
theorem caseA (H : AHyp p.b p.r Cb w₀ CA ρ1 wa CE) (m : ℕ) {k0 : Dir → ℝ} (hk : k0 ∈ kbox)
    (hk0 : 0 < ‖k0‖) (hkρ : ‖k0‖ < ρ1) (i : ℕ) :
    ContDiffAt ℝ i (Dsym p m) k0 ∧
      ‖iteratedFDeriv ℝ i (Dsym p m) k0‖ ≤
        2 ^ (i * i) * ((528 * Cb + 140) * ‖k0‖ ^ 2) / (‖k0‖ / 32) ^ i +
          2 ^ (i * i) * (16 * CA + CR) / (min w₀ (1 / 2)) ^ i := by
  obtain ⟨hb, hC, hw0, hCA, hρ, hρ1, h8, -, -, Hm⟩ := H
  obtain ⟨HB, HA, -⟩ := Hm m
  set n := ‖k0‖
  set r0 := min w₀ (1 / 2) with hr0
  have hr0pos : 0 < r0 := lt_min hw0 (by norm_num)
  have hr0h : r0 ≤ 1 / 2 := min_le_right _ _
  set S : (Dir → ℂ) → ℂ := fun z => IGs p.b p.r m z - Iq z
  set Rg : (Dir → ℂ) → ℂ := fun z => IGr p.b p.r m z - Rper z
  have hS_cd : ∀ j : ℕ, ContDiffOn ℂ j S (ball (realK k0) (n / 32)) := fun j z hz => by
    obtain ⟨hD, hq, -⟩ := sing_bound HB hb hρ1 h8 hk0 hkρ hz
    exact ((contDiffAt_IGs hD).sub (contDiffAt_Iq hq)).contDiffWithinAt
  have hS_b : ∀ z ∈ ball (realK k0) (n / 32), ‖S z‖ ≤ (528 * Cb + 140) * n ^ 2 := fun z hz =>
    (sing_bound HB hb hρ1 h8 hk0 hkρ hz).2.2
  have hsub : ∀ z ∈ ball (realK k0) r0, z ∈ OmegaW w₀ ∧ z ∈ ball (realK k0) (1 / 2) := by
    intro z hz
    refine ⟨⟨fun α => (re_im_close hz α).2.trans_le (min_le_left _ _), fun α => ?_⟩,
      ball_subset_ball hr0h hz⟩
    have h1 := (re_im_close hz α).1
    have h2 : |k0 α| ≤ n := norm_le_pi_norm k0 α
    have hpi := Real.pi_gt_three
    have := abs_sub_abs_le_abs_sub (z α).re (k0 α)
    show |(z α).re| < 3 * Real.pi / 2
    linarith
  have hR_cd : ∀ j : ℕ, ContDiffOn ℂ j Rg (ball (realK k0) r0) := fun j z hz => by
    obtain ⟨hO, hz2⟩ := hsub z hz
    exact ((contDiffAt_IGr (HA z hO).1).sub ((Rper_contDiffOn hk j).contDiffAt
      (isOpen_ball.mem_nhds hz2))).contDiffWithinAt
  have hR_b : ∀ z ∈ ball (realK k0) r0, ‖Rg z‖ ≤ 16 * CA + CR := fun z hz => by
    obtain ⟨hO, hz2⟩ := hsub z hz
    have h1 := norm_hG_le z (Greg p.b p.r m z) (im_le_one (by linarith) hz 0)
      (im_le_one (by linarith) hz 1)
    have h2 := Rper_le hk z hz2
    calc ‖Rg z‖ ≤ ‖IGr p.b p.r m z‖ + ‖Rper z‖ := norm_sub_le _ _
      _ ≤ 16 * mnorm (Greg p.b p.r m z) + CR := add_le_add h1 h2
      _ ≤ 16 * CA + CR := by gcongr; exact (HA z hO).2
  have e : Dsym p m = (fun k => S (realK k)) + (fun k => Rg (realK k)) := by
    rw [Dsym_eq]
    funext k
    simp only [Pi.add_apply, S, Rg, IG_eq hb]
    ring
  have hn32 : 0 < n / 32 := by positivity
  have cS : ContDiffAt ℝ i (fun k => S (realK k)) k0 :=
    real_contDiffAt ((hS_cd i).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hn32)))
  have cR : ContDiffAt ℝ i (fun k => Rg (realK k)) k0 :=
    real_contDiffAt ((hR_cd i).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr0pos)))
  refine ⟨e ▸ cS.add cR, ?_⟩
  rw [e, iteratedFDeriv_add_apply cS cR]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (real_iter_le hn32 (hS_cd i)).trans
      (cauchy_iter i S (realK k0) (n / 32) _ hn32 (hS_cd i) hS_b)
  · exact (real_iter_le hr0pos (hR_cd i)).trans
      (cauchy_iter i Rg (realK k0) r0 _ hr0pos (hR_cd i) hR_b)

private lemma away_mem {k0 : Dir → ℝ} (hk : k0 ∈ kbox) (hρ : 0 < ρ1) (hρ1 : ρ1 ≤ 1 / 4)
    (hkρ : ρ1 ≤ ‖k0‖) {z : Dir → ℂ} (hz : z ∈ ball (realK k0) (min wa (ρ1 / 32))) :
    z ∈ awayA (ρ1 / 2) ∩ stripS wa := by
  have hpi := Real.pi_gt_three
  refine ⟨?_, fun α => (re_im_close hz α).2.trans_le (min_le_left _ _)⟩
  obtain ⟨α, hα⟩ : ∃ α, ρ1 ≤ |k0 α| := by
    by_contra h
    simp only [not_exists, not_le] at h
    have : ‖k0‖ < ρ1 := (pi_norm_lt_iff hρ).2 fun α => by rw [Real.norm_eq_abs]; exact h α
    linarith
  refine ⟨α, fun j => ?_⟩
  have h1 : |(z α).re - k0 α| < ρ1 / 32 := (re_im_close hz α).1.trans_le (min_le_right _ _)
  have h2 : ρ1 ≤ |k0 α - 2 * Real.pi * j| := by
    rcases eq_or_ne j 0 with rfl | hj
    · simpa using hα
    · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
      have h3 := Lib.Torus.kbox_abs hk α
      have h4 : |2 * Real.pi * (j : ℝ)| ≤ |k0 α| + |k0 α - 2 * Real.pi * j| := by
        have := abs_sub (k0 α) (k0 α - 2 * Real.pi * j)
        simpa [abs_sub_comm] using this
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos] at h4
      nlinarith
  have := abs_sub_abs_le_abs_sub (k0 α - 2 * Real.pi * j) ((z α).re - 2 * Real.pi * j)
  rw [show k0 α - 2 * Real.pi * j - ((z α).re - 2 * Real.pi * j) = -((z α).re - k0 α) by ring,
    abs_neg] at this
  linarith

private lemma norm_Iq_far {k0 : Dir → ℝ} (hk : k0 ∈ kbox) (hn0 : 0 < ‖k0‖) {z : Dir → ℂ}
    (hz : z ∈ ball (realK k0) (‖k0‖ / 32)) : ‖Iq z‖ ≤ 6 * Real.exp 80 := by
  set n := ‖k0‖
  have hn4 : n ≤ 4 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun α => ?_
    rw [Real.norm_eq_abs]
    linarith [Lib.Torus.kbox_abs hk α, Real.pi_lt_four]
  obtain ⟨hq1, hq2⟩ := q_bounds hz
  have hzn := norm_disc_le hz
  have hqpos : 0 < ‖qform z‖ := lt_of_lt_of_le (by positivity) hq1
  have hz0 : ‖z 0‖ ≤ 33 / 32 * n := (norm_le_pi_norm z 0).trans hzn
  have hz1 : ‖z 1‖ ≤ 33 / 32 * n := (norm_le_pi_norm z 1).trans hzn
  have a0 := pow_le_pow_left₀ (norm_nonneg _) hz0 2
  have a1 := pow_le_pow_left₀ (norm_nonneg _) hz1 2
  have hs : ‖z 0 ^ 2 + z 1 ^ 2‖ ≤ 3 * n ^ 2 := by
    have h := norm_add_le (z 0 ^ 2) (z 1 ^ 2)
    rw [norm_pow, norm_pow] at h
    nlinarith
  have he : ‖Complex.exp (-qform z)‖ ≤ Real.exp 80 := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re]
    have h1 := Complex.abs_re_le_norm (qform z)
    have h2 : n ^ 2 ≤ 16 := by nlinarith
    have h3 := neg_abs_le (qform z).re
    linarith
  have hr : ‖z 0 ^ 2 + z 1 ^ 2‖ / ‖qform z‖ ≤ 6 := by
    rw [div_le_iff₀ hqpos]
    nlinarith
  unfold Iq
  rw [norm_mul, norm_div]
  calc ‖z 0 ^ 2 + z 1 ^ 2‖ / ‖qform z‖ * ‖Complex.exp (-qform z)‖ ≤ 6 * Real.exp 80 := by
        gcongr

/-- Away from zero. -/
theorem caseB (H : AHyp p.b p.r Cb w₀ CA ρ1 wa CE) (m : ℕ) {k0 : Dir → ℝ} (hk : k0 ∈ kbox)
    (hkρ : ρ1 ≤ ‖k0‖) (i : ℕ) :
    ContDiffAt ℝ i (Dsym p m) k0 ∧
      ‖iteratedFDeriv ℝ i (Dsym p m) k0‖ ≤
        2 ^ (i * i) * (16 * CE + 6 * Real.exp 80 + CR) / (min wa (ρ1 / 32)) ^ i := by
  obtain ⟨-, -, -, -, hρ, hρ1, -, hwa, hCE, Hm⟩ := H
  obtain ⟨-, -, HE⟩ := Hm m
  set n := ‖k0‖
  set r1 := min wa (ρ1 / 32)
  have hr1pos : 0 < r1 := lt_min hwa (by positivity)
  have hn0 : 0 < n := lt_of_lt_of_le hρ hkρ
  have hn4 : n ≤ 4 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun α => ?_
    rw [Real.norm_eq_abs]
    linarith [Lib.Torus.kbox_abs hk α, Real.pi_lt_four]
  have hsub : ∀ z ∈ ball (realK k0) r1,
      z ∈ ball (realK k0) (n / 32) ∧ z ∈ ball (realK k0) (1 / 2) ∧
        z ∈ awayA (ρ1 / 2) ∩ stripS wa := fun z hz =>
    ⟨ball_subset_ball ((min_le_right _ _).trans (by linarith)) hz,
      ball_subset_ball ((min_le_right _ _).trans (by linarith)) hz,
      away_mem hk hρ hρ1 hkρ hz⟩
  set T : (Dir → ℂ) → ℂ := fun z => IG p.b p.r m z - Iq z - Rper z
  have hq : ∀ z ∈ ball (realK k0) r1, qform z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (q_bounds (hsub z hz).1).1)
  have hT_cd : ∀ j : ℕ, ContDiffOn ℂ j T (ball (realK k0) r1) := fun j z hz => by
    obtain ⟨-, hz2, hz3⟩ := hsub z hz
    exact (((contDiffAt_IG (HE z hz3).1).sub (contDiffAt_Iq (hq z hz))).sub
      ((Rper_contDiffOn hk j).contDiffAt (isOpen_ball.mem_nhds hz2))).contDiffWithinAt
  have hIq : ∀ z ∈ ball (realK k0) r1, ‖Iq z‖ ≤ 6 * Real.exp 80 := fun z hz =>
    norm_Iq_far hk hn0 (hsub z hz).1
  have hT_b : ∀ z ∈ ball (realK k0) r1, ‖T z‖ ≤ 16 * CE + 6 * Real.exp 80 + CR := fun z hz => by
    obtain ⟨-, hz2, hz3⟩ := hsub z hz
    have hr1 : r1 ≤ 1 := (min_le_right _ _).trans (by linarith)
    have h1 := norm_hG_le z (Ghat p.b p.r m z) (im_le_one hr1 hz 0) (im_le_one hr1 hz 1)
    have h2 : ‖Rper z‖ ≤ CR := Rper_le hk z hz2
    have h3 : 16 * mnorm (Ghat p.b p.r m z) ≤ 16 * CE := by gcongr; exact (HE z hz3).2
    calc ‖T z‖ ≤ ‖IG p.b p.r m z‖ + ‖Iq z‖ + ‖Rper z‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ 16 * CE + 6 * Real.exp 80 + CR := by
          have := hIq z hz
          unfold IG
          linarith
  have e : Dsym p m = (fun k => T (realK k)) := Dsym_eq p m
  have cT : ContDiffAt ℝ i (fun k => T (realK k)) k0 :=
    real_contDiffAt ((hT_cd i).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr1pos)))
  refine ⟨e ▸ cT, ?_⟩
  rw [e]
  exact (real_iter_le hr1pos (hT_cd i)).trans
    (cauchy_iter i T (realK k0) r1 _ hr1pos (hT_cd i) hT_b)

end Cases

end YMFlow.M2.Proofs.MaxwellSymbol
