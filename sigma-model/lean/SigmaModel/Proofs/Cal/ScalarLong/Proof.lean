module

public import SigmaModel.Proofs.Cal.ScalarLong.Bounds
public import SigmaModel.Proofs.Cal.ScalarLong.Restart
public import SigmaModel.Statements.Cal.Assembly

/-!
# `CalScalarLong`: the long arithmetic error
Target `CalScalarLong.proof_of`, P2:L5041–5062. At the level `w0`, one long lag above the
coarse step, the conditional mean of the defect is a test to which `l.cal.cancel` applies.
The fluctuations around it are averaged over the descendants of one more long lag, where the
weighted covariance estimate makes them smaller than any power of the strength.

The inputs are the statements `CalCancel`, `CalBonds`, `CalReverseStepSupport`,
`CalWeightedAverage`, `CalPosteriorAgreement` and `CalPosteriorCovariance`.
-/

public section

namespace SigmaModel

open MeasureTheory hiding average
open ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.CalScalarLong
open scoped ENNReal NNReal

theorem CalScalarLong.proof_of (cancel : CalCancel.Stmt) (bonds : CalBonds.Stmt)
    (support : CalReverseStepSupport.Stmt) (avg : CalWeightedAverage.Stmt.{0})
    (agree : CalPosteriorAgreement.Stmt) (cov : CalPosteriorCovariance.Stmt) :
    CalScalarLong.Stmt := by
  refine Cal.forLargeRules_mono (fun r hr h => ?_) (Cal.forLargeRules_and cancel
    (Cal.forLargeRules_and bonds (Cal.forLargeRules_and agree cov)))
  obtain ⟨⟨H1, hH1, cancel⟩, ⟨H2, hH2, bonds⟩, ⟨Ca, ca, Pa, hCa, hca, H3, hH3, agree⟩,
    ⟨Cc, cc, Pc, hCc, hcc, H4, hH4, cov⟩⟩ := h
  obtain ⟨H5, hH5, support⟩ := stepSupport_of support hr
  obtain ⟨CW, hCW, fluct⟩ := fluct_lp avg hcc
  refine ⟨max H1 (max H2 (max H3 (max H4 H5))), hH1.trans (le_max_left _ _), ?_⟩
  intro b₀ Cz hb₀ hCz Cp hCp p hp N hN
  have hn : 3 ≤ r.n := hr.1
  have hL : 10 ≤ r.L := hr.2.1
  have hCL : 0 < r.CL := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hr
    exact h
  -- the moment family of the bonds at `w0` and the constants, P2:L5046
  choose CB hCB hbonds using bonds
  let Cp' : ℝ≥0 → ℝ := fun q => if h : 1 ≤ q then CB q h + r.CL * Cp q else 1
  have hCp' : ∀ q ≥ 1, 0 < Cp' q := fun q hq => by
    simp only [Cp', dite_eq_left hq]
    exact add_pos (hCB q hq) (mul_pos hCL (hCp q hq))
  obtain ⟨p', hp'⟩ : ∃ p' : ℝ≥0, p' = max p 2 := ⟨_, rfl⟩
  have hpp' : p ≤ p' := hp' ▸ le_max_left _ _
  have hp'2 : 2 ≤ p' := hp' ▸ le_max_right _ _
  have hp'1 : 1 ≤ p' := hp.trans hpp'
  have hq2 : (2:ℝ) ≤ (p' : ℝ) := by exact_mod_cast hp'2
  have hn0 : (0:ℝ) < r.n := by exact_mod_cast (by omega : 0 < r.n)
  obtain ⟨Ct, hCt⟩ : ∃ Ct : ℝ, Ct = 5/2 * (r.n * (Ca * (r.CL^2)^Pa * 2^Pa)) := ⟨_, rfl⟩
  have hCt0 : 0 < Ct := by
    rw [hCt]
    positivity
  obtain ⟨Dmin, hDmin, cancel⟩ := cancel Cp' hCp' p' hp'1 N hN 1 (5/2) Ct ca Pa (by norm_num)
    hCt0 hca
  obtain ⟨b₁, C₁, hb₁, hC₁, cancel⟩ := cancel Dmin le_rfl
  obtain ⟨b2, hb2⟩ : ∃ b2 : ℝ, b2 = max b₀ b₁ := ⟨_, rfl⟩
  have hb20 : 0 < b2 := hb2 ▸ lt_of_lt_of_le one_pos (hb₀.trans (le_max_left _ _))
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (Real.sqrt (CW * (r.n * (Cc * (r.CL^2)^Pc * 3^Pc))) *
      Real.exp ((N * ((p':ℝ)-1) + Pc)^2 / (4 * Real.log r.L)))^((1:ℝ)/((p':ℝ)-1)) :=
    ⟨_, rfl⟩
  have hW0 : 0 ≤ W :=
    hW ▸ Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) _
  have hb2N : 0 < b2^N := Real.rpow_pos_of_pos hb20 _
  refine ⟨5/2 * b2^N + 5*W + C₁, by positivity, ?_⟩
  intro s hs D hH E hE z hz w ν hν i j hij hjw hlag y
  simp only [max_le_iff] at hH
  obtain ⟨hH1', hH2', hH3', hH4', hH5'⟩ := hH
  have hsn : s.n = r.n := hE.1.1
  have hsL : s.L = r.L := hE.1.2.1
  have hb : 1 ≤ D.b (i.val+1 : ℕ) := one_le_strength hE i.succ
  have hb0 : 0 < D.b (i.val+1 : ℕ) := lt_of_lt_of_le one_pos hb
  obtain ⟨hz0, hz1, -, hzid⟩ := hz i
  have hzabs : |z i| ≤ 3/2 := by
    have h := (abs_le.mp (hz1.trans (min_le_left _ _))).1
    rw [abs_of_pos hz0]
    linarith
  have _ := hν.1.1
  have _ := restart_isProbability hE w ν
  have hbN : 0 < (D.b (i.val+1 : ℕ))^(-N) := Real.rpow_pos_of_pos hb0 _
  have hdm : Measurable (fun v : Run s true => meanDefect hs z i j v y) :=
    measurable_meanDefect i j y
  have hdb : ∀ v : Run s true, ‖meanDefect hs z i j v y‖ ≤ 5/2 :=
    fun v => norm_meanDefect i hzabs j v y
  refine ⟨MemLp.of_bound hdm.aestronglyMeasurable (5/2) (ae_of_all _ hdb), ?_⟩
  -- below the threshold the bound is the trivial one
  by_cases hsmall : D.b (i.val+1 : ℕ) < b2
  · refine (euclidLp_le_of_bound p hdm.aestronglyMeasurable (by norm_num) hdb).trans ?_
    have h1 : (D.b (i.val+1 : ℕ))^N ≤ b2^N := Real.rpow_le_rpow hb0.le hsmall.le hN.le
    have h2 : 5/2 ≤ (5/2 * b2^N) * (D.b (i.val+1 : ℕ))^(-N) := by
      rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hb0 _)]
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hbN.le)
  push Not at hsmall
  rw [hb2] at hsmall
  have hb₀b : b₀ ≤ D.b (i.val+1 : ℕ) := (le_max_left _ _).trans hsmall
  have hb₁b : b₁ ≤ D.b (i.val+1 : ℕ) := (le_max_right _ _).trans hsmall
  -- the level `w0`, P2:L5043
  obtain ⟨h, hh⟩ : ∃ h, h = longLag (D.b (i.val+1 : ℕ)) := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ Nat.ceil_pos.mpr (pow_pos (Real.log_pos (by linarith)) 2)
  have hlag' : 2*h ≤ j.val - (i.val+1) := by
    rw [hh]
    exact hlag
  have hjJ : j.val ≤ s.J := by omega
  obtain ⟨w0, hw0⟩ : ∃ w0 : Fin (s.J+1), w0.val = i.val+1+h :=
    ⟨⟨i.val+1+h, by omega⟩, rfl⟩
  have hiw0 : i.succ < w0 := by
    rw [Fin.lt_def, Fin.val_succ]
    omega
  have hw0j : w0 ≤ j := by
    rw [Fin.le_def]
    omega
  have hw0w : w0 ≤ w := hw0j.trans hjw
  have hsup : StepSupport E r := support s hs D hH5' E hE
  obtain ⟨ν', hνdef⟩ : ∃ ν' : Measure (Level s true w0),
      ν' = (E.restart w ν).map (Run.v w0) := ⟨_, rfl⟩
  have hν' : Supported ν' (levelSupport D r.t true w0) :=
    hνdef ▸ supported_restart_map hE w0 w hw0w ν hν.1
  have _ := hν'.1
  have _ := restart_isProbability hE w0 ν'
  have hpre : (E.restart w ν).map (Run.prefix w0) = (E.restart w0 ν').map (Run.prefix w0) :=
    hνdef ▸ restart_prefix hE hsup w0 w hw0w ν hν.1.2
  have hbond : ∀ q : ℝ≥0, 1 ≤ q →
      bondLp true w0 hs (E.restart w0 ν') q ≤ Cp' q * spinNoise (D.b w0.val) := by
    intro q hq
    rw [← bondLp_prefix hpre]
    simp only [Cp', dite_eq_left hq]
    exact bond_start hE hCL hw0w _ q (hCp q hq).le
      ((hbonds q hq s hs D hH2' E hE w ν hν.1).1 w0 hw0w) (hν.2 q hq)
  -- the conditional mean of the defect cancels, P2:L5044–5046
  have hFvan : ∀ (y' : s.LevelSite true w0) (e : Sph s.n),
      vecTensor s.n (testF E z i w0 y' (fun _ => e)) = 0 := fun y' e => by
    have h1 := (hzid hb₀b w0 (hh ▸ hw0) e y').2
    rw [testF_align hr hE hsup i hzabs w0 hiw0.le e y' h1, map_zero]
  have hlagw : w0.val - i.succ.val = longLag (D.b i.succ.val) := by
    change w0.val - i.succ.val = longLag (D.b (i.val+1 : ℕ))
    rw [Fin.val_succ, ← hh]
    omega
  have hag : AgreeCoord E r Ca ca Pa := agreeCoord_of hE (agree s hs D hH3' E hE)
  have hFbounds := test_bounds hE hsup hCL hsn i hzabs w0 hCa.le hag
  rw [← hCt] at hFbounds
  have hcan := cancel s hs D hH1' E hE i.succ w0 hiw0 hb₁b (Or.inr hlagw) (some false)
    (fun k a => blockLift k a) _ (test_propagation hE hsup i hzabs w0) hFbounds hFvan ν' hν'
    hbond
  have htest : ∀ x : s.LevelSite true w0,
      euclidLp (E.restart w0 ν') p' (fun v => testF E z i w0 x (v.v w0)) ≤
        C₁ * (D.b (i.val+1 : ℕ))^(-N) := fun x => by
    refine le_of_eq_of_le ?_ (hcan x).2
    unfold euclidLp
    have hm : Measurable (fun v : Run s true => testF E z i w0 x (v.v w0)) :=
      (measurable_testF E i w0 x).comp (measurable_level w0)
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hm.aestronglyMeasurable
      ((vecTensor s.n).continuous.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun v => ((vecTensor s.n).norm_map _).symm))
  -- the fluctuations are averaged over one more long lag, P2:L5048–5062
  have _ := s.levelNeZero hs true w0
  have hside : 3 ≤ s.sideAt true w0 :=
    (hE.1.2.2.2.2.2.1 true w0.val (by omega)).trans (Nat.div_le_self _ _)
  obtain ⟨π, hπ0, hπ1, hπ2, havg⟩ := descendant_weights (hs := hs) hw0j (h := h) (by omega) y
  have hfl := fluct s hs D r E hE hCL (by omega) hsn hsL Cc Pc hCc.le
    (covCoord_of hE (cov s hs D hH4' E hE)) i w0 hiw0.le hside ν' hν' p' hp'2 π hπ0 hπ1
    (hh ▸ hπ2) N hN.le
  rw [← hW] at hfl
  rw [euclidLp_meanDefect_prefix hpre z i hiw0.le]
  refine (defect_lp hE i hzabs hiw0.le hw0j y (E.restart w0 ν') hp hpp' π hπ0 hπ1 havg _ _ hfl
    htest).trans ?_
  have h2 : 0 ≤ (5/2 * b2^N) * (D.b (i.val+1 : ℕ))^(-N) :=
    mul_nonneg (mul_nonneg (by norm_num) hb2N.le) hbN.le
  linear_combination h2

end SigmaModel
