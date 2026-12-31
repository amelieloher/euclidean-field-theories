module

public import SigmaModel.Proofs.Drift.FiniteCoarse.Precision
public import SigmaModel.Proofs.Drift.FiniteCoarse.PolynomialAction
public import SigmaModel.Proofs.Drift.FiniteCoarse.PolynomialCoefficient

/-! # DriftFinitePinnedBounds, L2463–2470 and L2476–2483. -/

public section

open Finset
open scoped Matrix

namespace SigmaModel

open DriftFiniteCoarseAux DriftFinite DriftTorus

noncomputable section

private theorem kinetic_quadratic_bound {d s : ℕ} [NeZero s] {F : FormClass}
    {κ : Lattice → ℝ} (hκ : IsForm F κ) (u : Site s s → Amb d) {R : ℝ}
    (hR : 0 ≤ R) (hu : ∀ x, ‖u x‖ ≤ R) :
    |driftFiniteQuadratic (kinetic s κ) u| ≤ max F.upper 0 * (s:ℝ)^2 * R^2 := by
  have hrow (x : Site s s) := folded_kinetic_row_norm hκ (Periods.square s s) x
  have hsum (x : Site s s) :
      (∑ y, |kinetic s κ x y * inner ℝ (u x) (u y)|) ≤ max F.upper 0 * R^2 := by
    calc
      _ ≤ ∑ y, |kinetic s κ x y| * R^2 := by
        apply sum_le_sum
        intro y _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (by rw [pow_two]; exact mul_le_mul (hu x) (hu y) (norm_nonneg _) hR))
          (abs_nonneg _)
      _ = (∑ y, |kinetic s κ x y|) * R^2 := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hrow x).trans (le_max_left _ _)) (sq_nonneg _)
  unfold driftFiniteQuadratic
  rw [abs_div, abs_two]
  refine (div_le_self (abs_nonneg _) (by norm_num)).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : Site s s, max F.upper 0 * R^2 := by
      apply sum_le_sum
      intro x _
      exact (abs_sum_le_sum_abs _ _).trans (hsum x)
    _ = _ := by simp [Site, Fintype.card_prod, ZMod.card, nsmul_eq_mul]; ring

private theorem dilated_growth (d : ℕ) (F : FormClass) (C₀ A₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {s : ℕ} [NeZero s], 3 ≤ s →
      ∀ (κ : Lattice → ℝ) (a : PolyCoef) (σ : ℕ → ℕ → ℝ), IsForm F κ →
        CoefBound a σ C₀ → ∀ (T : DriftSeries d Lattice) (h : ℝ), 0 < h →
          IsDriftJetLocal h T → IsDriftEnergyJet univ κ a T → 0 < d →
          ∀ α ζ : ℝ, |α| + |ζ| ≤ A₀ → ∀ z : DriftFinitePin s d → ℝ,
            |driftFiniteCoeff 1 (fun t => driftFiniteDilatedAction
              ((T.eval (t / driftCoupling α ζ t)).fold (Periods.square s s))
              (driftCoupling α ζ t) t (driftFiniteUnpin z))| ≤
              M * (s:ℝ)^2 * (1+‖z‖)^6 := by
  obtain ⟨B,hB,hphase⟩ := phase_growth (d+1) F C₀ hC₀
  let M := B*(1+Real.sqrt (d:ℝ))^6 + A₀*max F.upper 0*d
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro s _ hs κ a σ hκ ha T h hh hT hjet hd α ζ hαζ z
  let P := Periods.square s s
  let u := driftFiniteUnpin z
  let e : Sph (d+1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  let K := Matrix.of ((T.eval 0).fold P).K
  have hH := pinned_leading hd hs e hκ ha hh hT hjet
  have hquad : driftFiniteQuadratic K u = driftFiniteQuadratic (kinetic s κ) u := by
    rw [unpin_quadratic e K, unpin_quadratic e (kinetic s κ), hH]
  have hn := frame_norm e z
  change ‖frameEquiv e z‖ ≤ Real.sqrt (d:ℝ)*‖z‖ at hn
  have hu (x : Site s s) : ‖u x‖ ≤ Real.sqrt (d:ℝ)*‖z‖ := by
    rw [show u = driftFiniteUnpin z from rfl, unpin_norm e]
    exact (extendTangent_norm 0 e (frameEquiv e z) x).trans hn
  have hq := kinetic_quadratic_bound hκ u (by positivity) hu
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hq
  have hq' : |driftFiniteQuadratic K u| ≤ max F.upper 0 * (s:ℝ)^2 *
      (d:ℝ) * (1+‖z‖)^6 := by
    rw [hquad]
    refine hq.trans ?_
    have hpow : ‖z‖^2 ≤ (1+‖z‖)^6 := (pow_le_pow_left₀ (norm_nonneg _)
      (by linarith : ‖z‖ ≤ 1+‖z‖) 2).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) (by decide))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hphase' := (hphase s κ hκ a σ ha e (frameEquiv e z)).1
  have hb : |phaseFirst κ a (frameEquiv e z)| ≤
      B*(1+Real.sqrt (d:ℝ))^6 * (s:ℝ)^2 * (1+‖z‖)^6 := by
    have hnorm : 1+‖frameEquiv e z‖ ≤ (1+Real.sqrt (d:ℝ))*(1+‖z‖) := by
      nlinarith only [hn, norm_nonneg z, Real.sqrt_nonneg (d:ℝ)]
    refine hphase'.trans ?_
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity : 0 ≤ 1+‖frameEquiv e z‖) hnorm 6)
      (by positivity : 0 ≤ B*(s:ℝ)^2)
    rw [mul_pow] at he
    exact he.trans_eq (by ring)
  have ha' : |α| ≤ A₀ := (le_add_of_nonneg_right (abs_nonneg ζ)).trans hαζ
  have hm := phase_matches_action e hκ ha hh hT hjet hs z 1
  have hc := (phaseRay_coeff e κ a z).1
  change driftFiniteCoeff 1 (phaseRay e κ a z) =
    -(driftFiniteCoeff 1 (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) +
      driftFiniteCoeff 1 (fun t => driftFiniteAreaAction t u)) at hm
  rw [hc, area_coeff_one] at hm
  rw [first_dilated_eq_reference hh hT]
  change |driftFiniteCoeff 1 (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) -
    (∑ x, ‖u x‖^2)/2 + α*driftFiniteQuadratic K u| ≤ _
  rw [show driftFiniteCoeff 1 (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) -
      (∑ x, ‖u x‖^2)/2 = -phaseFirst κ a (frameEquiv e z) by linarith only [hm]]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  refine (add_le_add hb (mul_le_mul ha' hq' (abs_nonneg _) hA₀)).trans_eq ?_
  unfold M
  ring

theorem DriftFinitePinnedBounds.proof : DriftFinitePinnedBounds.Stmt := by
  intro d hd F σ C₀ A₀ h hC₀ hA₀ hh
  obtain ⟨M,hM,hgrowth⟩ := dilated_growth d F C₀ A₀ hC₀.le hA₀.le
  obtain ⟨B,hB,hbound⟩ := coefficient_bound_from_growth 4 6
  let C := (4 * F.lower)⁻¹
  let K := 5 * (1+(d:ℝ))^4 * B * M
  have hC : 0 < C := inv_pos.mpr (mul_pos (by norm_num) F.lower_pos)
  refine ⟨C,K,hC,by dsimp [K]; positivity,10,?_⟩
  intro κ a T α ζ hκ ha hT hjet hαζ s _ hs
  let P := Periods.square s s
  let H := Bg.pinnedMatrix (Matrix.of ((T.eval 0).fold P).K) 0
  let e : Sph (d+1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hH := pinned_leading (by omega : 0 < d) hs e hκ ha hh hT hjet
  obtain ⟨hpos,hdiag⟩ := pinned_form_covariance (s := s) hκ
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hdiag' (x : {x : Site s s // x ≠ 0}) :
      (Bg.pinnedMatrix (kinetic s κ) 0)⁻¹ x x ≤ C*(s:ℝ)^4 :=
    (hdiag x).trans (by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs₁ (by decide)) hC.le)
  refine ⟨hH ▸ hpos, fun x => hH ▸ hdiag' x, ?_⟩
  obtain ⟨A,hdegree,hA⟩ := dilated_polynomial hh hT ha hjet hs α ζ
  refine ⟨A,hdegree.trans (by decide),?_ ,hA⟩
  have hcoeff := hbound A hdegree (M*(s:ℝ)^2) (by positivity)
    (fun z => hA z ▸ hgrowth hs κ a σ hκ ha T h hh hT hjet (by omega) α ζ hαζ z)
  have hcard : (Fintype.card (DriftFinitePin s d):ℝ) ≤ (d:ℝ)*(s:ℝ)^2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm (d:ℝ), ← Nat.cast_pow]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    simp [Site, pow_two]
  have hcard' : (1+(Fintype.card (DriftFinitePin s d):ℝ)) ≤ (1+(d:ℝ))*(s:ℝ)^2 := by
    have hs₂ := one_le_pow₀ hs₁ (n := 2)
    nlinarith only [hcard, hs₂]
  have hsupport := support_card_bound A 4 hdegree
  unfold driftPolynomialNorm
  calc
    _ ≤ ∑ w ∈ A.support, B*(M*(s:ℝ)^2) := sum_le_sum fun w _ => hcoeff w
    _ = (A.support.card:ℝ)*(B*(M*(s:ℝ)^2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (5*(1+(Fintype.card (DriftFinitePin s d):ℝ))^4)*(B*(M*(s:ℝ)^2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hsupport
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard' 4)
          (by norm_num : (0:ℝ) ≤ 5)) (by positivity : 0 ≤ B*(M*(s:ℝ)^2))).trans_eq ?_
      unfold K
      ring

end

end SigmaModel
