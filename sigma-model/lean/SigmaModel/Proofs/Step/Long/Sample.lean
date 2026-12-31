module

public import SigmaModel.Proofs.Step.Long.PositiveJet
public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Defs.Exp.Step

/-! Positive-order derivatives of the unmarked sample (L1875–L1878).
The graph chart has uniform derivatives on a compact set strictly inside its domain. -/

public section

namespace SigmaModel.MovedLongAux

open LiftFlatScore Filter
open scoped Topology

private theorem positive_pair {D V W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ} {a : D} {f : D → V} {g : D → W} {B : ℝ} (hB : 0 ≤ B)
    (hf : ContDiffAt ℝ r f a) (hg : ContDiffAt ℝ r g a)
    (hfb : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j f a‖ ≤ B)
    (hgb : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j g a‖ ≤ B) :
    ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j (fun z => (f z, g z)) a‖ ≤ B := by
  intro j hj hj₀
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  rw [iteratedFDeriv_prodMk (hf.of_le hj') (hg.of_le hj') le_rfl]
  exact ContinuousMultilinearMap.opNorm_le_bound hB fun v => by
    apply max_le
    · exact ((iteratedFDeriv ℝ j f a).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hfb j hj hj₀) (by positivity))
    · exact ((iteratedFDeriv ℝ j g a).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hgb j hj hj₀) (by positivity))

/-- A tangent projection of a moving spin plus a fixed displacement has positive-order
derivatives proportional to the derivative scale, with polynomial dependence on the displacement. -/
theorem projection_positive (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {a : D} (e p : D → Sph n) (z : Amb n) (B : ℝ), 0 ≤ B →
      ContDiffAt ℝ 8 (fun t => (e t : Amb n)) a →
      ContDiffAt ℝ 8 (fun t => (p t : Amb n)) a →
      (∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j (fun t => (e t : Amb n)) a‖ ≤ B) →
      (∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j (fun t => (p t : Amb n)) a‖ ≤ B) →
      let w := fun t => tang (e t : Amb n) ((p t : Amb n) + z)
      ContDiffAt ℝ 8 w a ∧
        ∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j w a‖ ≤
          C * (1 + ‖z‖) * B * (max 1 B) ^ 8 := by
  let g : Amb n × Amb n → Amb n := fun v => tang v.1 v.2
  have hg : ContDiff ℝ 8 g := by
    unfold g tang
    exact contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst)
  let S := Metric.closedBall (0 : Amb n) 1 ×ˢ Metric.closedBall (0 : Amb n) 1
  obtain ⟨J, hJ, hj⟩ := LiftFlatScore.JetAt.compact (S := S)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (fun _ _ => hg.contDiffAt)
  obtain ⟨C, hC, hc⟩ := positive_comp 8
  refine ⟨C * J, one_le_mul_of_one_le_of_one_le hC hJ, ?_⟩
  intro D _ _ a e p z B hB he hp heb hpb w
  let d := 1 + ‖z‖
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : 1 ≤ d := by dsimp [d]; linarith [norm_nonneg z]
  let v := fun t => d⁻¹ • ((p t : Amb n) + z)
  have hv : ContDiffAt ℝ 8 v a := (hp.add contDiffAt_const).const_smul _
  have hvb (j : ℕ) (hj : j ≤ 8) (hj₀ : 0 < j) : ‖iteratedFDeriv ℝ j v a‖ ≤ B := by
    let F : D → Amb n := (fun t => (p t : Amb n)) + fun _ => z
    have hF : ContDiffAt ℝ j F a := (hp.of_le (by exact_mod_cast hj)).add contDiffAt_const
    change ‖iteratedFDeriv ℝ j (d⁻¹ • F) a‖ ≤ B
    rw [iteratedFDeriv_const_smul_apply hF]
    unfold F
    rw [iteratedFDeriv_add_apply (hp.of_le (by exact_mod_cast hj)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.ne_of_gt hj₀), Pi.zero_apply, add_zero,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact (mul_le_mul_of_nonneg_left (hpb j hj hj₀) (inv_nonneg.mpr hd.le)).trans
      (mul_le_of_le_one_left hB (inv_le_one_of_one_le₀ hd₁))
  let F := fun t => ((e t : Amb n), v t)
  have hF := he.prodMk hv
  have hFv : F a ∈ S := by
    refine ⟨by simp [F], ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖d⁻¹ • ((p a : Amb n) + z)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hd.le)).trans_eq ?_
    simp [d, hd.ne']
  have hcomp := hc hB hF (positive_pair hB he hv heb hvb) (hj _ hFv)
  have heq : w = d • (g ∘ F) := by
    funext t
    dsimp [w, g, F, v]
    unfold tang
    simp only [inner_smul_right, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ hd.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [heq]
  have hsm : ContDiffAt ℝ 8 (g ∘ F) a := hg.contDiffAt.comp a hF
  refine ⟨?_, fun j hj' hj₀ => ?_⟩
  · change ContDiffAt ℝ 8 (fun t => d • (g ∘ F) t) a
    exact hsm.const_smul d
  · rw [iteratedFDeriv_const_smul_apply (hsm.of_le (by exact_mod_cast hj')),
      norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (hcomp j hj' hj₀) hd.le).trans_eq (by ring)

/-- Smooth graph chart with a varying pole and a tangent displacement. The estimate
keeps the derivative scale of both fields even when that scale exceeds one. -/
theorem graph_positive (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {a : D} (e : D → Sph n) (w : D → Amb n) (B : ℝ), 0 ≤ B →
      ContDiffAt ℝ 8 (fun t => (e t : Amb n)) a → ContDiffAt ℝ 8 w a →
      (∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j (fun t => (e t : Amb n)) a‖ ≤ B) →
      (∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j w a‖ ≤ B) →
      (∀ t, inner ℝ (e t : Amb n) (w t) = 0) → ‖w a‖ ≤ 1 / 2 →
      let q := fun t => (chartSpin (e t) (w t) : Amb n)
      ContDiffAt ℝ 8 q a ∧
        ∀ j ≤ 8, 0 < j →
          ‖iteratedFDeriv ℝ j q a‖ ≤ C * B * (max 1 B) ^ 8 := by
  let g : Amb n × Amb n → Amb n := fun v => √(1 - ‖v.2‖ ^ 2) • v.1 + v.2
  let S := Metric.closedBall (0 : Amb n) 1 ×ˢ Metric.closedBall (0 : Amb n) (1 / 2)
  have hg (v : Amb n × Amb n) (hv : v ∈ S) : ContDiffAt ℝ 8 g v := by
    have hw : ‖v.2‖ ≤ 1 / 2 := by simpa [S, Metric.mem_closedBall] using hv.2
    have h₀ : 0 < 1 - ‖v.2‖ ^ 2 := by nlinarith [norm_nonneg v.2]
    exact ((contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).sqrt h₀.ne').smul
      contDiffAt_fst |>.add contDiffAt_snd
  obtain ⟨J, hJ, hj⟩ := LiftFlatScore.JetAt.compact (S := S)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) hg
  obtain ⟨C, hC, hc⟩ := positive_comp 8
  refine ⟨C * J, one_le_mul_of_one_le_of_one_le hC hJ, ?_⟩
  intro D _ _ a e w B hB he hw heb hwb htan hwa q
  let F := fun t => ((e t : Amb n), w t)
  have hF := he.prodMk hw
  have hFa : F a ∈ S := by
    exact ⟨by simp [F, Metric.mem_closedBall], by simpa [F, Metric.mem_closedBall] using hwa⟩
  have hcomp := hc hB hF (positive_pair hB he hw heb hwb) (hj _ hFa)
  have hsm := (hg _ hFa).comp a hF
  have heq : q =ᶠ[𝓝 a] g ∘ F := by
    filter_upwards [hw.continuousAt.norm.eventually_lt continuousAt_const
      (show ‖w a‖ < 1 by linarith)] with t ht
    have ht' : tang (e t : Amb n) (w t) = w t := by simp [tang, htan]
    change (chartSpin (e t) (w t) : Amb n) = _
    rw [chartSpin, dite_eq_left (by simpa [ht'] using ht.le)]
    simp [g, F, ht']
  exact ⟨hsm.congr_of_eventuallyEq heq, fun j hjo hj₀ => by
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hcomp j hjo hj₀⟩

end SigmaModel.MovedLongAux

