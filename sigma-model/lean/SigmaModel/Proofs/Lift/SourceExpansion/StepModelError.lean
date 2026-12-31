module

public import SigmaModel.Proofs.Lift.SourceExpansion.StepModel
import SigmaModel.Proofs.Lift.FlatCost.MeanBranch
import SigmaModel.Proofs.Tools.Chain.Scales

/-!
# Pointwise error for the polynomial source (L4028–L4035)
-/

public section

open Classical Filter MvPolynomial
open scoped Topology

namespace SigmaModel.LiftSource

open Bg LiftFlatScore

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem stepLabel_card (hs : 1 ≤ Real.log D.strength) :
    (Fintype.card (stepLabel D) : ℝ) ≤
      (4 * ((L : ℝ) ^ 2 + 1) * n) * Real.log D.strength ^ 80 := by
  obtain ⟨hf, hc⟩ := LiftFlat.auxiliary_card (L := L) hs
  change (Fintype.card ((Fine D × Fin n) ⊕ (Coarse D × Fin n)) : ℝ) ≤ _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ (4 * (L : ℝ) ^ 2 * Real.log D.strength ^ 80) * n +
        (4 * Real.log D.strength ^ 80) * n := by gcongr
    _ = _ := by ring

theorem truncate_jet {r : ℕ} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {p : E} {B : ℝ}
    (h : LiftFlatScore.JetAt r f p B) {k : ℕ} (hk : k ≤ r) :
    LiftFlatScore.JetAt k f p B :=
  ⟨h.smooth.of_le (by exact_mod_cast hk), fun j hj => h.norm_le j (hj.trans hk)⟩

private theorem model_budget_identity (Cs g R s M P T : ℝ) :
    Cs * g ^ 2 * (R * s ^ 232) ^ 8 * M * (P * s ^ 80) * ((1 + T) * s ^ 80) =
      Cs * R ^ 8 * M * P * (1 + T) * g ^ 2 * s ^ 2016 := by ring

/-- The unanchored model derivative has a uniform remainder after its
output-only term and the retained leading polynomials. -/
theorem stepModel_error (n L : ℕ) [NeZero L] (B C H : ℝ)
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hH : 1 ≤ H) :
    ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength →
        ∀ a ε, 0 ≤ a → ε ≤ spinNoise D.strength ^ 4 →
        StepKernelBounds D a B ε →
        ∀ (e : Sph n) (α : LiftLabel (Coarse D) n)
          (U : Fine D → MvPolynomial (stepLabel D) ℝ),
          (∀ x, (U x).totalDegree ≤ 4 ∧ liftPolyNorm (fun _ => 1) (U x) ≤ C) →
          ∀ p : D.CommonCoords, p ∈ D.commonBox 58 →
          (∀ x, LiftFlatScore.JetAt 2 (fun t => (stepRead D e t).1 x) p H) →
          LiftFlatScore.JetAt 2 (fun t =>
            fderiv ℝ (stepModel D e U) t (stepVelocity D e α t) -
            stepSingular D e α t -
            (rawSource₀ D e α).eval (stepLeading D e t) -
            spinNoise D.strength * (rawSource₁ D e α U).eval (stepLeading D e t)) p
            (K * spinNoise D.strength ^ 2 * Real.log D.strength ^ 2016) := by
  obtain ⟨Cf, hCf, hflat⟩ := flatRead_jets n
  obtain ⟨Cv, hCv, hvel⟩ := modelField_expansion n
  obtain ⟨Cs, hCs, hmodel⟩ := modelSource_jet
  obtain ⟨bF, hbF, hF⟩ := LiftFlat.flat_threshold n
  let N : ℝ := n + 1
  let J : ℝ := 2 * N
  let M : ℝ := N ^ 3 * B
  let T : ℝ := 4 * ((L : ℝ) ^ 2 + 1) * n
  let P : ℝ := 1 + T * B + 4 * (L : ℝ) ^ 2 * C
  let R : ℝ := 1 + Cf * J ^ 3 + Cv * B * (Cf * J) ^ 4 + H
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hB
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hB₀ := zero_le_one.trans hB
  have hCf₀ := zero_le_one.trans hCf
  have hCv₀ := zero_le_one.trans hCv
  have hJ₀ := zero_le_one.trans hJ
  have hH₀ := zero_le_one.trans hH
  have hP₁ : 0 ≤ T * B := by positivity
  have hP₂ : 0 ≤ 4 * (L : ℝ) ^ 2 * C := by positivity
  have hR₂ : 0 ≤ Cf * J ^ 3 := by positivity
  have hR₃ : 0 ≤ Cv * B * (Cf * J) ^ 4 := by positivity
  have hP : 1 ≤ P := by dsimp [P]; linarith
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hconst : 0 < N * Cf * J := by positivity
  obtain ⟨bV, _, hV⟩ := SpinLinearBounds.eventual_noise_log_pow_small 58
    (show 0 < 1 / (2 * (N * Cf * J)) by positivity)
  refine ⟨Cs * R ^ 8 * M * P * (1 + T), max bF bV, by positivity,
    hbF.trans_le (le_max_left _ _), ?_⟩
  intro D hb a ε ha hε hker e α U hU p hp hq
  let g := spinNoise D.strength
  let s := Real.log D.strength
  let r := stepCoords D e
  let r₀ := stepLeading D e
  let Q := stepQuadratic D
  let W := ∑ x, U x
  let A := planeGenerator α.2
  let ρ := sourceRho D α.1
  let B' : Coarse D → ℝ := Pi.single α.1 1
  let P' := fun x => fullPrediction D x α.1
  let Pc := fun x => cutPrediction D x α.1
  let R₀ := J * s ^ 58
  let R₁ := Cf * R₀
  obtain ⟨hs, hR₀, hscale, hgR⟩ := hF D.strength ((le_max_left _ _).trans hb)
  have hbpos : 0 < D.strength := (Real.exp_pos _).trans (hbF.trans_le
    ((le_max_left _ _).trans hb))
  have hb1 : 1 ≤ D.strength := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans
    (hbF.le.trans ((le_max_left _ _).trans hb))
  have hg : 0 < g := by dsimp [g, spinNoise]; positivity
  have hg1 : g ≤ 1 := by
    dsimp [g, spinNoise]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb1)
  have hR₀' : 1 ≤ R₀ := hN.trans hR₀
  have hR₁ : 1 ≤ R₁ := one_le_mul_of_one_le_of_one_le hCf hR₀'
  have hA := plane_norm_le α.2
  have hρ := sourceRho_bound D ha hB hker α.1
  have hP' (x : Fine D) : |P' x| ≤ B := hρ (Sum.inl x)
  have hB' (y : Coarse D) : |B' y| ≤ B := hρ (Sum.inr y)
  have hopen := LiftFlat.commonBox_subset_open D hs hp
  obtain ⟨hu, hv⟩ := small_projection D e p hs hgR hopen
  have hsmall : g * (N * R₁) ≤ 1 / 2 := by
    have h := (hV D.strength ((le_max_right _ _).trans hb)).2
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (N * Cf * J))).mp h
    dsimp [R₁, R₀]
    nlinarith only [hh]
  obtain ⟨hr, hr₀, hd⟩ := hflat e g D.chart.parent p R₀ hR₀'
    (sourceBox_norm D hs hp) (hgR.trans (by norm_num))
  have he := modelCoords_eq_flatRead e hg.ne' D.chart.parent p hu hv
  have hr' : LiftFlatScore.JetAt 2 r p R₁ := hr.congr he
  have hd' : LiftFlatScore.JetAt 2 (fun t => r t - r₀ t) p (Cf * g ^ 2 * R₀ ^ 3) :=
    hd.congr (he.mono fun t ht => by
      change r t - r₀ t = flatRead e g D.chart.parent t - r₀ t
      rw [show r t = _ from ht])
  have hvel' := hvel e g D.chart.parent A P' B' p R₁ B hg hR₁
    (zero_le_one.trans hB) hA hsmall hP' hB'
    (by simpa only [abs_of_pos (show 0 < spinNoise D.strength from hg)] using hu)
    (by simpa only [abs_of_pos (show 0 < spinNoise D.strength from hg)] using hv) hr'
  have hρeq : Sum.elim P' B' = ρ := by
    funext z
    cases z <;> simp [ρ, sourceRho, P', B', Pi.single_apply]
  have hδ : ∀ i, LiftFlatScore.JetAt 2 (fun t =>
      stepPhysical D e α Pc t i -
        (g⁻¹ * (velocity₀ e A ρ i).eval (r t) + (velocity₁ e A ρ i).eval (r t) +
          g * (velocity₂ e A ρ i).eval (r t))) p (g ^ 3 * (R * s ^ 232)) := by
    intro i
    have hc := stepPhysical_difference D e α Pc P' p H (g ^ 4) hH (by positivity)
      (fun x => (hker.cut x α.1).trans hε) hq i
    have h := hc.add (hvel' i)
    refine (h.congr (Eventually.of_forall fun t => ?_)).mono ?_
    · change _ = (stepPhysical D e α Pc t i - stepPhysical D e α P' t i) +
        (stepPhysical D e α P' t i - _)
      rw [hρeq]
      ring
    · rw [abs_of_pos (show 0 < spinNoise D.strength from hg)]
      have hcancel : g⁻¹ * g ^ 4 = g ^ 3 := by field_simp
      rw [hcancel]
      have hpow : R₁ ^ 4 = (Cf * J) ^ 4 * s ^ 232 := by dsimp [R₁, R₀]; ring
      rw [hpow]
      have h1 : H ≤ H * s ^ 232 := le_mul_of_one_le_right (zero_le_one.trans hH) (one_le_pow₀ hs)
      have h2 : H + Cv * B * (Cf * J) ^ 4 ≤ R := by dsimp [R]; linarith only [hR₂, hR₃, hH₀]
      calc
        _ ≤ g ^ 3 * ((H + Cv * B * (Cf * J) ^ 4) * s ^ 232) := by
          have hh := mul_le_mul_of_nonneg_left h1 (pow_nonneg hg.le 3)
          linarith only [hh]
        _ ≤ _ := by gcongr
  have hRbig : 1 ≤ R * s ^ 232 := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hs)
  have hrbound : R₁ ≤ R * s ^ 232 := by
    have hJ' : J ≤ J ^ 3 := le_self_pow₀ hJ (by decide)
    have hh : Cf * J ≤ R := (mul_le_mul_of_nonneg_left hJ' (zero_le_one.trans hCf)).trans
      (by dsimp [R]; linarith only [hR₂, hR₃, hH₀])
    calc
      _ = (Cf * J) * s ^ 58 := by dsimp [R₁, R₀]; ring
      _ ≤ _ := mul_le_mul hh (pow_le_pow_right₀ hs (by decide))
        (by positivity) (by positivity)
  have hdbound : Cf * g ^ 2 * R₀ ^ 3 ≤ g ^ 2 * (R * s ^ 232) := by
    have hh : Cf * J ^ 3 ≤ R := by dsimp [R]; linarith only [hR₂, hR₃, hH₀]
    calc
      _ = g ^ 2 * ((Cf * J ^ 3) * s ^ 174) := by dsimp [R₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hh (pow_le_pow_right₀ hs (by decide)) (by positivity) (by positivity))
        (sq_nonneg g)
  have hPB : 1 ≤ P * s ^ 80 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hs)
  have hcard := stepLabel_card D hs
  have hQN : liftPolyNorm (fun _ => 1) Q ≤ P * s ^ 80 := by
    refine (quadratic_unweighted D ha hker).trans ?_
    calc
      _ ≤ (T * B) * s ^ 80 := by
        rw [mul_right_comm T B]
        exact mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hB)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [P]; linarith only [hP₁, hP₂]
  have hWN : liftPolyNorm (fun _ => 1) W ≤ P * s ^ 80 := by
    refine (LiftFlat.polyNorm_sum _ (fun _ => zero_le_one) _ _).trans ?_
    have he : (∑ _ : Fine D, C) = (Fintype.card (Fine D) : ℝ) * C := by
      simp [nsmul_eq_mul]
    calc
      _ ≤ ∑ _ : Fine D, C := Finset.sum_le_sum fun x _ => (hU x).2
      _ = _ := he
      _ ≤ (4 * (L : ℝ) ^ 2 * C) * s ^ 80 := by
        rw [mul_right_comm (4 * (L : ℝ) ^ 2) C]
        exact mul_le_mul_of_nonneg_right (LiftFlat.auxiliary_card (L := L) hs).1 hC
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [P]; linarith only [hP₁, hP₂]
  have hdeg := velocityDegrees e A ρ
  have hvn (i : stepLabel D) := velocityNorms e A hA ρ (fun _ => 1)
    (fun _ => zero_le_one) i
  have hnorm (i : stepLabel D) : N ^ 3 * |ρ (labelSite i)| ≤ M :=
    mul_le_mul_of_nonneg_left (hρ _) (by positivity)
  have h := hmodel Q W (velocity₀ e A ρ) (velocity₁ e A ρ) (velocity₂ e A ρ)
    (P * s ^ 80) M (R * s ^ 232) g hPB hM hRbig hg.le hg1
    (quadraticPoly_degree _) (LiftFlat.degree_sum_le _ _ _ (fun x _ => (hU x).1))
    hQN hWN (fun i => ⟨(hdeg i).1, (hvn i).1.trans (hnorm i)⟩)
    (fun i => ⟨(hdeg i).2.1, by
      have hh := (hvn i).2.1
      simp only [Function.comp_def, mul_one] at hh
      exact hh.trans (hnorm i)⟩)
    (fun i => ⟨(hdeg i).2.2, by
      have hh := (hvn i).2.2
      simp only [Function.comp_def, one_pow, mul_one] at hh
      exact hh.trans (hnorm i)⟩)
    r r₀ (stepPhysical D e α Pc) p (hr'.mono hrbound) (hr₀.mono hrbound)
    (hd'.mono hdbound) hδ
  refine (h.congr ?_).mono ?_
  · filter_upwards [(LiftFlat.commonOpen_isOpen D).mem_nhds hopen] with t ht
    rw [stepModel_deriv D e α U t hs hg.ne' hgR ht]
    rfl
  · have h1 : 1 + (Fintype.card (stepLabel D) : ℝ) ≤ (1 + T) * s ^ 80 :=
      (add_le_add (one_le_pow₀ (n := 80) hs) hcard).trans_eq (by dsimp [T, s]; ring)
    calc
      _ ≤ Cs * g ^ 2 * (R * s ^ 232) ^ 8 * M * (P * s ^ 80) * ((1 + T) * s ^ 80) := by
        gcongr
      _ = _ := model_budget_identity Cs g R s M P T

end
end SigmaModel.LiftSource


