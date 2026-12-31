module

public import SigmaModel.Proofs.Step.WindowTail.Restriction
public import SigmaModel.Proofs.Step.WindowTail.WickLinear
public import SigmaModel.Proofs.Step.WindowTail.Connected
public import SigmaModel.Proofs.Step.Evaluation.WickDegree
public import SigmaModel.Proofs.Step.Evaluation.DegreeBounds
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import Mathlib.Data.Finset.NatAntidiagonal

/-! LowWindowTailBound: exponential coefficient tails (L2050–L2060). -/

public section

namespace SigmaModel.WindowTail

open Classical FormalBoundsEstimates StepEvaluation ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem radius_leg_le (I : FormalInput G G') (Z : G') (m : Monomial G G')
    {s : Sym2 (Leg G G')} (hs : s ∈ m.support) {a : Leg G G'} (ha : a ∈ s) :
    legDistance I Z a ≤ monomialRadius I Z m := by
  have h1 : legDistance I Z a ≤ letterDistance I Z s := by
    induction s using Sym2.ind with
    | _ b c =>
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact le_add_of_nonneg_right (legDistance_nonneg I Z c)
      · exact le_add_of_nonneg_left (legDistance_nonneg I Z b)
  have h2 : 1 ≤ (m s : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
  exact h1.trans ((le_mul_of_one_le_left (letterDistance_nonneg I Z s) h2).trans
    (Finset.single_le_sum (fun t _ => mul_nonneg (Nat.cast_nonneg _)
      (letterDistance_nonneg I Z t)) hs))

theorem window_error_norm (I : FormalInput G G') (Y : G') {q R N : ℝ}
    (hq : 0 ≤ q) {F : Gram G G'}
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q Y) N)
    (J : Finset (Leg G G')) (hJ : ∀ a ∉ J, R ≤ legDistance I Y a) :
    (F - F.inWindow J).NormLe (anchorWeight I.grid I.fine I.coarse (q / 2) Y)
      (Real.exp (-(q / 2) * R) * N) := by
  apply norm_window_error hF J
    (fun a => zero_le_one.trans (anchorWeight_one_le I.grid I.fine I.coarse
      (by positivity : 0 ≤ q / 2) Y a)) (Real.exp_nonneg _)
  intro m hm
  obtain ⟨s, hs, a, ha, hnot⟩ := hm
  have hr := (hJ a hnot).trans (radius_leg_le I Y m hs ha)
  rw [monomialWeight_eq_exp, monomialWeight_eq_exp, ← Real.exp_add]
  have hprod := mul_le_mul_of_nonneg_left hr (show 0 ≤ q / 2 by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith only [hprod])

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem window_degree {F : Gram G G'} {d : ℕ} (hF : LetterDegree d F)
    (J : Finset (Leg G G')) : LetterDegree d (F.inWindow J) := by
  intro m hm
  rw [coeff_inWindow, hF m hm]
  split <;> rfl

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem mean_degree {F : Gram G G'} {d : ℕ} (hF : LetterDegree d F)
    (n : ℕ) (C : G → G → ℝ) : LetterDegree (2 * d) (gramMean n C F) := by
  unfold gramMean
  apply LetterDegree.gramSum
  intro m
  by_cases h : MvPowerSeries.coeff m F = 0
  · rw [h, zero_smul]
    exact LetterDegree.zero
  · have hm : m.sum (fun _ k => k) ≤ d := le_of_not_gt fun hn => h (hF m hn)
    apply LetterDegree.smul
    apply LetterDegree.of_polynomial
    exact (polyMean_degree n C _).trans (Nat.mul_le_mul_left _
      ((MvPolynomial.totalDegree_monomial_le _ _).trans hm))

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem cov_degree {F H : Gram G G'} {d : ℕ}
    (hF : LetterDegree d F) (hH : LetterDegree d H) (n : ℕ) (C : G → G → ℝ) :
    LetterDegree (4 * d) (gramCov n C F H) := by
  unfold gramCov
  have h1 := mean_degree (hF.mul hH) n C
  have h2 := (mean_degree hF n C).mul (mean_degree hH n C)
  exact (h1.mono (by omega)).sub (h2.mono (by omega))

/-- Uniform parameters for the coefficient window comparison. -/
structure TailBounds (I : FormalInput G G') (d : ℕ) (q c B N : ℝ) : Prop where
  lawful : I.grid.IsLawful
  coarse : I.fine.IsCoarse I.grid I.coarse
  q_pos : 0 < q
  c_pos : 0 < c
  B_nonneg : 0 ≤ B
  N_nonneg : 0 ≤ N
  cov : KernelLe I.fine.dist c I.ops.cov B B
  terms : ∀ Z j, j ≤ 5 →
    (I.term j Z).NormLe (anchorWeight I.grid I.fine I.coarse q Z) N
  degree : ∀ Z j, j ≤ 5 → LetterDegree d (I.term j Z)

/-- Every second origin sufficiently close to Y has the complete leg buffer. -/
structure WindowBuffer (I : FormalInput G G') (Y : G') (R : ℝ)
    (J : Finset (Leg G G')) (S : Finset G') : Prop where
  nonneg : 0 ≤ R
  near : ∀ Z, I.coarse.dist Y Z ≤ R →
    Z ∈ S ∧ ∀ a ∉ J, R ≤ legDistance I Z a

section Bounds

variable {I : FormalInput G G'} {d : ℕ} {q c B N : ℝ}
  (h : TailBounds I d q c B N)

include h in
private theorem term_half (Z : G') {j : ℕ} (hj : j ≤ 5) :
    (I.term j Z).NormLe (anchorWeight I.grid I.fine I.coarse (q / 2) Z) N := by
  have hq := h.q_pos
  apply Tools.normLe_weight_mono (h.terms Z j hj)
  · intro a
    exact zero_le_one.trans (anchorWeight_one_le I.grid I.fine I.coarse
      (by positivity : 0 ≤ q / 2) Z a)
  · intro a
    cases a <;> simp only [anchorWeight]
    all_goals
      first | exact le_rfl
            | apply Real.exp_le_exp.mpr
              apply mul_le_mul_of_nonneg_right (by linarith [h.q_pos])
              exact dist_nonneg _ _ _

include h in
private theorem connected (Y Z : G') {F H : Gram G G'} {U V : ℝ}
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse (q / 2) Y) U)
    (hH : H.NormLe (anchorWeight I.grid I.fine I.coarse (q / 2) Z) V)
    (hfd : LetterDegree d F) (hhd : LetterDegree d H) :
    F.HasCov I.n I.ops.cov H ∧
    (gramCov I.n I.ops.cov F H).NormLe (fun _ => 1)
      (connectedConstant I.n d d B * U * V *
        Real.exp (-(min (q / 2) c / 2) * I.coarse.dist Y Z)) := by
  exact connected_covariance I h.lawful h.coarse
    (show 0 ≤ q / 2 by linarith [h.q_pos]) h.c_pos.le h.B_nonneg h.cov
    Y Z hF hH hfd hhd

private theorem exp_split {a s R D : ℝ} (hs : 0 ≤ s) (ha : 2 * s ≤ a)
    (hD : R ≤ D) (hR : 0 ≤ R) :
    Real.exp (-a * D) ≤ Real.exp (-s * R) * Real.exp (-s * D) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hD hs, mul_le_mul_of_nonneg_right ha (hR.trans hD)]

include h in
private theorem pair_error {Y : G'} {R : ℝ} {J : Finset (Leg G G')}
    {S : Finset G'} (hw : WindowBuffer I Y R J S) (Z : G') {i j : ℕ}
    (hi : i ≤ 5) (hj : j ≤ 5) :
    let s := min (q / 8) (c / 4)
    ((if Z ∈ S then gramCov I.n I.ops.cov ((I.term i Y).inWindow J)
      ((I.term j Z).inWindow J) else 0) -
      gramCov I.n I.ops.cov (I.term i Y) (I.term j Z)).NormLe (fun _ => 1)
      (2 * connectedConstant I.n d d B * N ^ 2 * Real.exp (-s * R) *
        Real.exp (-s * I.coarse.dist Y Z)) := by
  classical
  have hq := h.q_pos
  have hc := h.c_pos
  have hN := h.N_nonneg
  let F := I.term i Y
  let H := I.term j Z
  let U := F.inWindow J
  let V := H.inWindow J
  let s := min (q / 8) (c / 4)
  let a := min (q / 2) c / 2
  let K := connectedConstant I.n d d B
  let D := I.coarse.dist Y Z
  have hs : 0 ≤ s := le_of_lt (lt_min (by positivity : 0 < q / 8)
    (by positivity : 0 < c / 4))
  have hsa : 2 * s ≤ a := by
    dsimp [s, a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply le_min
    · linarith [min_le_left (q / 8) (c / 4)]
    · linarith [min_le_right (q / 8) (c / 4)]
  have hsQ : s ≤ q / 2 := (min_le_left _ _).trans (by linarith [h.q_pos])
  have hK := connectedConstant_nonneg I.n d d h.B_nonneg
  have hf := term_half h Y hi
  have hh := term_half h Z hj
  have hu := norm_inWindow hf J
  have hv := norm_inWindow hh J
  have hfd := h.degree Y i hi
  have hhd := h.degree Z j hj
  have hud := window_degree hfd J
  have hvd := window_degree hhd J
  have hFH := connected h Y Z hf hh hfd hhd
  have hUV := connected h Y Z hu hv hud hvd
  change ((if Z ∈ S then gramCov I.n I.ops.cov U V else 0) -
    gramCov I.n I.ops.cov F H).NormLe _ _
  by_cases hnear : D ≤ R
  · have hYY : I.coarse.dist Y Y ≤ R := by
      have hz : I.coarse.dist Y Y ≤ 0 :=
        (ObsEnergy.dist_le I.coarse (z := 0) (by simp)).trans (by simp [euclNorm])
      exact hz.trans hw.nonneg
    obtain ⟨hZ, hZJ⟩ := hw.near Z hnear
    have heF := window_error_norm I Y h.q_pos.le (h.terms Y i hi) J (hw.near Y hYY).2
    have heH := window_error_norm I Z h.q_pos.le (h.terms Z j hj) J hZJ
    have h1 := connected h Y Z heF hh (hfd.sub hud) hhd
    have h2 := connected h Y Z hu heH hud (hhd.sub hvd)
    have ht := connected h Y Z hu hh hud hhd
    rw [ite_eq_left hZ, show gramCov I.n I.ops.cov U V - gramCov I.n I.ops.cov F H =
      -(gramCov I.n I.ops.cov (F - U) H + gramCov I.n I.ops.cov U (H - V)) by
        rw [gramCov_sub_left I.n I.ops.cov hFH.1 ht.1,
          gramCov_sub_right I.n I.ops.cov ht.1 hUV.1]
        abel]
    apply normLe_mono (normLe_neg (normLe_add h1.2 h2.2))
    have he1 : Real.exp (-(q / 2) * R) ≤ Real.exp (-s * R) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hsQ hw.nonneg])
    have hsd := mul_le_mul_of_nonneg_right (show s ≤ a by linarith)
      (dist_nonneg I.coarse Y Z)
    have he2 : Real.exp (-a * D) ≤ Real.exp (-s * D) :=
      Real.exp_le_exp.mpr (by nlinarith only [hsd])
    change K * (Real.exp (-(q / 2) * R) * N) * N * Real.exp (-a * D) +
      K * N * (Real.exp (-(q / 2) * R) * N) * Real.exp (-a * D) ≤ _
    calc
      _ = 2 * K * N ^ 2 * (Real.exp (-(q / 2) * R) * Real.exp (-a * D)) := by ring
      _ ≤ 2 * K * N ^ 2 * (Real.exp (-s * R) * Real.exp (-s * D)) := by
        gcongr
      _ = _ := by ring
  · have htail := exp_split hs hsa (le_of_not_ge hnear) hw.nonneg
    have hret : (if Z ∈ S then gramCov I.n I.ops.cov U V else 0).NormLe (fun _ => 1)
        (K * N * N * Real.exp (-a * D)) := by
      split
      · exact hUV.2
      · exact normLe_mono (normLe_zero fun _ => zero_le_one) (by positivity)
    apply normLe_mono (normLe_sub hret hFH.2)
    change K * N * N * Real.exp (-a * D) + K * N * N * Real.exp (-a * D) ≤ _
    calc
      _ = 2 * K * N ^ 2 * Real.exp (-a * D) := by ring
      _ ≤ 2 * K * N ^ 2 * (Real.exp (-s * R) * Real.exp (-s * D)) := by gcongr
      _ = _ := by ring

include h in
private theorem pair_sum_error {Y : G'} {R : ℝ} {J : Finset (Leg G G')}
    {S : Finset G'} (hw : WindowBuffer I Y R J S) {j : ℕ} (hj : j ≤ 5) :
    let s := min (q / 8) (c / 4)
    let K := connectedConstant I.n d d B
    let C := fun (Z : G') (p : ℕ × ℕ) => gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z)
    let C' := fun (Z : G') (p : ℕ × ℕ) => gramCov I.n I.ops.cov ((I.term p.1 Y).inWindow J)
      ((I.term p.2 Z).inWindow J)
    ((∑ Z ∈ S, ∑ p ∈ Finset.antidiagonal j, C' Z p) -
      gramSum (fun Z => ∑ p ∈ Finset.antidiagonal j, C Z p)).NormLe (fun _ => 1)
      (12 * K * N ^ 2 * DriftHighPrediction.latticeExpSum s * Real.exp (-s * R)) := by
  classical
  have hq := h.q_pos
  have hc := h.c_pos
  let s := min (q / 8) (c / 4)
  let a := min (q / 2) c / 2
  let K := connectedConstant I.n d d B
  have hN := h.N_nonneg
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have ha : 0 < a := by dsimp [a]; positivity
  have hK := connectedConstant_nonneg I.n d d h.B_nonneg
  let P := fun Z => ∑ p ∈ Finset.antidiagonal j,
    gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z)
  let P' := fun Z => ∑ p ∈ Finset.antidiagonal j,
    gramCov I.n I.ops.cov ((I.term p.1 Y).inWindow J) ((I.term p.2 Z).inWindow J)
  let W := fun Z => if Z ∈ S then P' Z else 0
  have hfin : gramSum W = ∑ Z ∈ S, P' Z := by
    apply MvPowerSeries.ext
    intro k
    change (∑' Z, MvPowerSeries.coeff k (W Z)) = _
    rw [tsum_eq_sum (s := S) (fun Z hz => by simp [W, hz]), map_sum]
    exact Finset.sum_congr rfl fun Z hz => by simp [W, hz]
  have hW : Gram.SummableFamily W := by
    intro k
    exact summable_of_ne_finset_zero (s := S) (fun Z hz => by simp [W, hz])
  have hcard : ((Finset.antidiagonal j).card : ℝ) ≤ 6 := by
    rw [Finset.Nat.card_antidiagonal]
    exact_mod_cast (by omega : j + 1 ≤ 6)
  have hfull (Z : G') : (P Z).NormLe (fun _ => 1)
      (6 * (K * N * N * Real.exp (-a * I.coarse.dist Y Z))) := by
    apply normLe_mono (normLe_sum (b := fun _ => K * N * N *
      Real.exp (-a * I.coarse.dist Y Z)) (fun _ => zero_le_one) _ ?_)
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    · intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      exact (connected h Y Z (term_half h Y (by omega : p.1 ≤ 5))
        (term_half h Z (by omega : p.2 ≤ 5))
        (h.degree Y p.1 (by omega)) (h.degree Z p.2 (by omega))).2
  have hdiff (Z : G') : (W Z - P Z).NormLe (fun _ => 1)
      (12 * K * N ^ 2 * Real.exp (-s * R) * Real.exp (-s * I.coarse.dist Y Z)) := by
    have he : W Z - P Z = ∑ p ∈ Finset.antidiagonal j,
        ((if Z ∈ S then gramCov I.n I.ops.cov ((I.term p.1 Y).inWindow J)
          ((I.term p.2 Z).inWindow J) else 0) -
          gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z)) := by
      by_cases hz : Z ∈ S <;> simp [W, P, P', hz, Finset.sum_sub_distrib]
    rw [he]
    apply normLe_mono (normLe_sum (b := fun _ =>
      2 * K * N ^ 2 * Real.exp (-s * R) * Real.exp (-s * I.coarse.dist Y Z))
      (fun _ => zero_le_one) _ ?_)
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ 6 * (2 * K * N ^ 2 * Real.exp (-s * R) *
          Real.exp (-s * I.coarse.dist Y Z)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    · intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      exact pair_error h hw Z (by omega : p.1 ≤ 5) (by omega : p.2 ≤ 5)
  obtain ⟨hsa, _⟩ := DriftHighPrediction.dist_exp_mass I.coarse ha Y
  obtain ⟨hss, hmass⟩ := DriftHighPrediction.dist_exp_mass I.coarse hs Y
  have hP := summable_family (fun _ => le_rfl) hfull
    (by simpa only [mul_assoc] using hsa.mul_left (6 * K * N * N))
  change ((∑ Z ∈ S, P' Z) - gramSum P).NormLe _ _
  rw [← hfin, gramSum_sub_of_summable hW hP]
  apply normLe_mono (normLe_gramSum (fun _ => le_rfl) hdiff (hss.mul_left _))
  rw [tsum_mul_left]
  calc
    _ ≤ (12 * K * N ^ 2 * Real.exp (-s * R)) * DriftHighPrediction.latticeExpSum s :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

include h in
/-- The coefficient norm of the omitted singleton and ordered-pair contributions. -/
theorem moment_error {Y : G'} {R : ℝ} {J : Finset (Leg G G')}
    {S : Finset G'} (hw : WindowBuffer I Y R J S) {j : ℕ} (hj : j ≤ 5) :
    let s := min (q / 8) (c / 4)
    ((I.windowMoment J S Y j) - I.lowCoef j Y).NormLe (fun _ => 1)
      ((wickConstant I.n d B * N + 6 * connectedConstant I.n d d B * N ^ 2 *
        DriftHighPrediction.latticeExpSum s) * Real.exp (-s * R)) := by
  classical
  have hq := h.q_pos
  have hc := h.c_pos
  let s := min (q / 8) (c / 4)
  have hYY : I.coarse.dist Y Y ≤ R := by
    have hz : I.coarse.dist Y Y ≤ 0 :=
      (ObsEnergy.dist_le I.coarse (z := 0) (by simp)).trans (by simp [euclNorm])
    exact hz.trans hw.nonneg
  have hf := term_half h Y hj
  have hu := norm_inWindow hf J
  have he := window_error_norm I Y h.q_pos.le (h.terms Y j hj) J (hw.near Y hYY).2
  have hw₁ := anchorWeight_one_le I.grid I.fine I.coarse (by positivity : 0 ≤ q / 2) Y
  have hCov := covariance_uniform_bound I.fine h.c_pos.le h.cov
  have hfd := h.degree Y j hj
  have hud := window_degree hfd J
  have hmean := gramMean_bound hw₁ h.B_nonneg hCov I.n d he (hfd.sub hud)
  have hmean' := Tools.normLe_weight_mono hmean.2 (fun _ => zero_le_one) hw₁
  rw [gramMean_sub I.n I.ops.cov
    (gramMean_bound hw₁ h.B_nonneg hCov I.n d hf hfd).1
    (gramMean_bound hw₁ h.B_nonneg hCov I.n d hu hud).1] at hmean'
  unfold FormalInput.windowMoment FormalInput.lowCoef FormalInput.avgNoise
  rw [show -gramMean I.n I.ops.cov ((I.term j Y).inWindow J) -
      (1 / 2 : ℝ) • (∑ Z ∈ S, ∑ p ∈ Finset.antidiagonal j,
        gramCov I.n I.ops.cov ((I.term p.1 Y).inWindow J) ((I.term p.2 Z).inWindow J)) -
      (-gramMean I.n I.ops.cov (I.term j Y) - (1 / 2 : ℝ) •
        gramSum (fun Z => ∑ p ∈ Finset.antidiagonal j,
          gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z))) =
      (gramMean I.n I.ops.cov (I.term j Y) -
        gramMean I.n I.ops.cov ((I.term j Y).inWindow J)) -
      (1 / 2 : ℝ) • ((∑ Z ∈ S, ∑ p ∈ Finset.antidiagonal j,
        gramCov I.n I.ops.cov ((I.term p.1 Y).inWindow J) ((I.term p.2 Z).inWindow J)) -
        gramSum (fun Z => ∑ p ∈ Finset.antidiagonal j,
          gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z))) by
    simp only [smul_sub]; abel]
  have hb := pair_sum_error h hw hj
  apply normLe_mono (normLe_sub hmean' (normLe_smul hb (1 / 2)))
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsQ : s ≤ q / 2 := (min_le_left _ _).trans (by linarith)
  have hexp : Real.exp (-(q / 2) * R) ≤ Real.exp (-s * R) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hsQ hw.nonneg])
  calc
    _ ≤ wickConstant I.n d B * (Real.exp (-s * R) * N) +
        1 / 2 * (12 * connectedConstant I.n d d B * N ^ 2 *
          DriftHighPrediction.latticeExpSum s * Real.exp (-s * R)) := by
      have := wickConstant_nonneg I.n d h.B_nonneg
      have := h.N_nonneg
      gcongr
    _ = _ := by ring

include h in
theorem moment_degree (J : Finset (Leg G G')) (S : Finset G') (Y : G')
    {j : ℕ} (hj : j ≤ 5) :
    LetterDegree (4 * d) (I.windowMoment J S Y j) ∧
      LetterDegree (4 * d) (I.lowCoef j Y) := by
  unfold FormalInput.windowMoment FormalInput.lowCoef FormalInput.avgNoise
  have hsingle := (mean_degree (h.degree Y j hj) I.n I.ops.cov).neg.mono
    (show 2 * d ≤ 4 * d by omega)
  have hret := (mean_degree (window_degree (h.degree Y j hj) J) I.n I.ops.cov).neg.mono
    (show 2 * d ≤ 4 * d by omega)
  refine ⟨hret.sub ((LetterDegree.sum S _ (fun Z _ => ?_)).smul _),
    hsingle.sub ((LetterDegree.gramSum _ (fun Z => ?_)).smul _)⟩
  · apply LetterDegree.sum
    intro p hp
    have := Finset.mem_antidiagonal.mp hp
    exact cov_degree (window_degree (h.degree Y p.1 (by omega)) J)
      (window_degree (h.degree Z p.2 (by omega)) J) I.n I.ops.cov
  · apply LetterDegree.sum
    intro p hp
    have := Finset.mem_antidiagonal.mp hp
    exact cov_degree (h.degree Y p.1 (by omega)) (h.degree Z p.2 (by omega)) I.n I.ops.cov

end Bounds

end SigmaModel.WindowTail
