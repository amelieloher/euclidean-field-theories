module

public import SigmaModel.Proofs.Lift.FlatScore.ModelJets
public import SigmaModel.Proofs.Lift.FlatScore.ScalarJets

/-!
# Jets of the normalized chart fields

The fields from L3866–L3892 have scale-independent bounds after writing each
physical spin as the common pole plus a term of order `spinNoise b * (log b)^60`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

open Bg

noncomputable section

private theorem height_jet_bounds (r : ℕ) {n : ℕ} (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : E → Amb n} {p : E} {t : ℝ}, |t| ≤ 1 → |t| * ‖f p‖ ≤ 1 / 2 →
      JetAt r f p A → JetAt r (fun q => height t (f q)) p C ∧
        JetAt r (fun q => heightCorrection t (f q)) p C := by
  obtain ⟨B, hB, hS⟩ := sqrt_jet_bound r
  obtain ⟨B', hB', hI⟩ := inv_jet_bound r
  let M := 2 ^ r * A * A
  let P := r.factorial * B * (1 + M) ^ r
  let Q := r.factorial * B' * (1 + P) ^ r
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨1 + P + 2 ^ r * M * Q, by linarith [show 0 ≤ 2 ^ r * M * Q by positivity], ?_⟩
  intro E _ _ f p t ht hf hJ
  have hsq : JetAt r (fun q => ‖f q‖ ^ 2) p M := by
    simpa only [real_inner_self_eq_norm_sq] using hJ.inner hJ
  have hts : JetAt r (fun q => t ^ 2 * ‖f q‖ ^ 2) p M :=
    (hsq.smul (t ^ 2)).mono (by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have ht' : t ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
      exact mul_le_of_le_one_left hM ht')
  have hh := (JetAt.const r (1 : ℝ) p).sub hts
  rw [norm_one] at hh
  have hhval : 1 - t ^ 2 * ‖f p‖ ^ 2 ∈ Icc (1 / 2 : ℝ) 4 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hf 2
    rw [mul_pow, sq_abs] at h
    exact ⟨by linarith, by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖f p‖)]⟩
  have hs := hS hh hhval
  rw [max_eq_right (by linarith : 1 ≤ 1 + M)] at hs
  have hsv : 0 ≤ height t (f p) ∧ height t (f p) ≤ 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    change Real.sqrt (1 - t ^ 2 * ‖f p‖ ^ 2) ≤ 1
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (by positivity))
      _ = _ := Real.sqrt_one
  have hi := hI (show JetAt r (fun q => 1 + height t (f q)) p (1 + P) by
    simpa only [norm_one, height, P] using (JetAt.const r (1 : ℝ) p).add hs)
    (show 1 + height t (f p) ∈ Icc (1 / 2 : ℝ) 4 by constructor <;> linarith [hsv.1, hsv.2])
  rw [max_eq_right (by linarith : 1 ≤ 1 + P)] at hi
  have hneg : JetAt r (fun q => -‖f q‖ ^ 2) p M := by
    simpa only [neg_smul, one_smul, norm_neg, norm_one, one_mul] using hsq.smul (-1 : ℝ)
  refine ⟨hs.mono (by linarith [show 0 ≤ 2 ^ r * M * Q by positivity]), ?_⟩
  simpa only [heightCorrection, div_eq_mul_inv] using
    (hneg.mul hi).mono (le_add_of_nonneg_left (by linarith : 0 ≤ 1 + P))

theorem normalized_field_jets (n r : ℕ) :
    ∃ C b₀ : ℝ, 1 ≤ C ∧ Real.exp 1 < b₀ ∧
    ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), b₀ ≤ D.strength →
    ∀ (e : Sph n) (x : Fine D) (p : D.CommonCoords), ‖p.1‖ ≤ Real.log D.strength ^ 45 →
      JetAt r (modelParent D e (D.chart.parent x)) p C ∧
      JetAt r (parentOffset D e (D.chart.parent x)) p C ∧
      JetAt r (modelTangent D e x) p C ∧ JetAt r (modelHeight D e x) p C := by
  obtain ⟨B, hB, hi⟩ := inputClip_jets n r
  let A := max (n : ℝ) B
  have hA : 1 ≤ A := hB.trans (le_max_right _ _)
  obtain ⟨J, hJ, hheight⟩ := height_jet_bounds r A hA
  obtain ⟨P, hP, hinv⟩ := inv_jet_bound r
  obtain ⟨b₀, hb₀, hscale⟩ := chart_threshold n
  let V := 2 ^ r * J + A
  let M := 2 ^ r * V
  let T := r.factorial * P * (max 1 (1 + M)) ^ r
  let C := 1 + V + (A + 2 ^ r * J) + J +
    (A + 2 ^ r * (2 ^ r * (2 ^ r * (1 + V) * A) * T) * (1 + V) +
      2 * (2 ^ r * (2 ^ r * A) * V))
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ A by positivity, show 0 ≤ J by positivity,
    show 0 ≤ 2 ^ r * J by positivity,
    show 0 ≤ 2 ^ r * (2 ^ r * (2 ^ r * (1 + V) * A) * T) * (1 + V) by positivity,
    show 0 ≤ 2 * (2 ^ r * (2 ^ r * A) * V) by positivity]
  refine ⟨C, b₀, hC, hb₀, ?_⟩
  intro L _ D hb e x p hp
  obtain ⟨hs, ht⟩ := hscale _ hb
  let t := scale D
  let j := D.chart.parent x
  let u := parentRaw D e j
  let y := inputClip D e x
  let v := modelParent D e j
  have ht₀ : 0 ≤ t := by unfold t scale spinNoise radius; positivity
  have ht₁ : |t| ≤ 1 := by
    rw [abs_of_nonneg ht₀]
    exact ht.le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have htprod (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n + 2 : ℝ)) : |t| * s ≤ 1 / 8 := by
    rw [abs_of_nonneg ht₀]
    refine (mul_le_mul ht.le hs₁ hs₀ (by positivity)).trans_eq ?_
    field_simp
  have hw : |t| * ‖u p‖ ≤ 1 / 8 := htprod _ (norm_nonneg _) (by
    have h := norm_parentRaw_le D e j hs hp
    dsimp [u]
    linarith)
  have hy : |t| * ‖y p‖ ≤ 1 / 8 := htprod _ (norm_nonneg _) (by
    have h := norm_unitClip_le (inputRaw D e x p)
    dsimp [y, inputClip]
    linarith)
  have hU := (parentRaw_jets D e j r hs hp).mono (le_max_left _ _ : (n : ℝ) ≤ A)
  have hY := (hi L D e x p hs).mono (le_max_right _ _ : B ≤ A)
  obtain ⟨hu, hu'⟩ := hheight ht₁ (hw.trans (by norm_num)) hU
  obtain ⟨_, hy'⟩ := hheight ht₁ (hy.trans (by norm_num)) hY
  have he : JetAt r (fun _ : D.CommonCoords => (e : Amb n)) p 1 := by
    simpa using JetAt.const r (e : Amb n) p
  have hscale {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (f : D.CommonCoords → W) {B : ℝ} (h : JetAt r f p B) :
      JetAt r (fun q => t • f q) p B :=
    (h.smul t).mono (mul_le_of_le_one_left h.nonneg (by rwa [Real.norm_eq_abs]))
  have hSp := (hu.smul_fun he).add (hscale u hU)
  have hSp' : JetAt r v p V := by
    change JetAt r (fun q => height t (u q) • (e : Amb n) + t • u q) p V
    simpa only [mul_one, V, A] using hSp
  have hOff := hU.add ((hscale _ hu').smul_fun he)
  have hOff' : JetAt r (parentOffset D e j) p (A + 2 ^ r * J) := by
    change JetAt r (fun q => u q + (t * heightCorrection t (u q)) • (e : Amb n)) p _
    simpa only [mul_one, smul_eq_mul, A, u] using hOff
  have hcol := he.inner hSp'
  have hden : JetAt r (fun q => 1 + inner ℝ (e : Amb n) (v q)) p (1 + M) := by
    simpa [norm_one, M] using (JetAt.const r (1 : ℝ) p).add hcol
  have hW : |t| * ‖u p‖ < 1 := hw.trans_lt (by norm_num)
  have hVnorm : ‖v p‖ = 1 := by
    rw [show v p = (D.chart.outputAt e p.1 j : Amb n) from
      (modelParent_eq D (zero_lt_one.trans_le hs) hW.le).symm]
    simp
  have hl : inner ℝ (e : Amb n) (v p) ≤ 1 := by
    have h := real_inner_le_norm (e : Amb n) (v p)
    simpa [hVnorm] using h
  have hden' := hinv hden (show 1 + inner ℝ (e : Amb n) (v p) ∈ Icc (1 / 2 : ℝ) 4 from by
    have h := modelParent_positive D hW
    constructor <;> linarith)
  have ha := he.add hSp'
  have hnum := ha.inner hY
  have hfirst := (hnum.mul hden').smul_fun ha
  have hsecond := (((he.inner hY).smul_fun hSp').smul (2 : ℝ))
  have hTan := (hY.sub hfirst).add hsecond
  have hTan' : JetAt r (modelTangent D e x) p
      (A + 2 ^ r * (2 ^ r * (2 ^ r * (1 + V) * A) * T) * (1 + V) +
        2 * (2 ^ r * (2 ^ r * A) * V)) := by
    convert hTan using 1
    · ext q
      simp [modelTangent, shortestRotation, v, j, inner_add_left, mul_comm, smul_smul]
    · dsimp [T, A]
      norm_num
  refine ⟨hSp'.mono ?_, hOff'.mono ?_, hTan'.mono ?_, hy'.mono ?_⟩ <;>
    dsimp [C] <;>
    linarith [show 0 ≤ A by positivity, show 0 ≤ J by positivity, show 0 ≤ 2 ^ r * J by positivity,
      show 0 ≤ 2 ^ r * (2 ^ r * (2 ^ r * (1 + V) * A) * T) * (1 + V) by positivity,
      show 0 ≤ 2 * (2 ^ r * (2 ^ r * A) * V) by positivity]

end

end SigmaModel.LiftFlatScore
