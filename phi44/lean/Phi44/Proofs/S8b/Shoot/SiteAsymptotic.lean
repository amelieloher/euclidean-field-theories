module

public import Phi44.Proofs.S8b.Shoot.SiteExpansion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Phi44.Proofs.S8b.Shoot.SiteJets
import Phi44.Proofs.S8b.Shoot.SiteMarked
import Phi44.Proofs.S8b.Shoot.GaussianMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

/-! The field-jet part of the one-site expansion in Step 1, paper
lines 2280–2289. -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ContDiff

private theorem shooting_site_gaussian_parameters (hs : FirstObservationPosterior.site.Stmt)
    {mass u : ℝ} (hmass : -1 ≤ mass) :
    let θ := (1 + mass / 64)⁻¹
    0 < θ ∧ singleSiteFirstPosterior mass 0 u =
      gaussianReal (θ * u) (Real.toNNReal (θ / 64)) := by
  intro θ
  have hd : 0 < 1 + mass / 64 := by linarith only [hmass]
  have hD : 0 < 64 + mass := by linarith only [hmass]
  have hθ : 0 < θ := inv_pos.mpr hd
  refine ⟨hθ, ?_⟩
  rw [(hs.2 mass u (by linarith only [hmass])).2]
  congr 1
  · dsimp [θ]
    field_simp [hd.ne', hD.ne']
  · congr 1
    dsimp [θ]
    field_simp [hd.ne', hD.ne']

private theorem shooting_site_gaussian_baseline (hs : FirstObservationPosterior.site.Stmt)
    (hc : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass : ℝ} (hmass : -1 ≤ mass) (k : ℕ) (hk : 2 ≤ k) (u : ℝ) :
    iteratedDeriv k (singleSitePotential mass 0) u =
      if k = 2 then (1 + mass / 64)⁻¹ * mass else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let θ := (1 + mass / 64)⁻¹
  have he (t : ℝ) : (∫ s, (1 : ℝ) * s ^ 1 ∂singleSiteFirstPosterior mass 0 t) = θ * t := by
    obtain ⟨_, hh⟩ := shooting_site_gaussian_parameters hs hmass (u := t)
    rw [hh]
    simpa only [one_mul, pow_one] using
      (integral_id_gaussianReal (μ := θ * t) (v := Real.toNNReal (θ / 64)))
  have hc' := shooting_site_marked_deriv hc hmass (le_refl 0) 1 1 j u
  rw [funext he] at hc'
  have hF : Fin.snoc (fun _ : Fin j => id) (fun s : ℝ => 1 * s ^ 1) = fun _ => id := by
    funext i s
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [Fin.snoc_last, one_mul, pow_one, id_eq]
    · simp only [Fin.snoc_castSucc]
  rw [hF] at hc'
  have hpow := (shooting_site_jets hmass (le_refl 0)).2 (j + 1) u hk
  rw [hpow.2, pow_succ, mul_right_comm, ← hc', iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_id]
  have hj : j ≠ 0 := by omega
  by_cases hj₁ : j = 1
  · subst j
    simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    have hd : 0 < 1 + mass / 64 := by linarith only [hmass]
    dsimp [θ]
    have hD : 64 + mass ≠ 0 := by linarith only [hmass]
    field_simp [hd.ne', hD]
    ring
  · have hj₂ : j + 1 ≠ 2 := by omega
    simp only [ite_eq_right hj₂, ite_eq_right hj, ite_eq_right hj₁, mul_zero, zero_mul, sub_zero]

private theorem shooting_site_quartic_mean (hs : FirstObservationPosterior.site.Stmt)
    {mass u : ℝ} (hmass : -1 ≤ mass) :
    let θ := (1 + mass / 64)⁻¹
    let V := θ / 64
    (∫ s, s ^ 4 / 4 ∂singleSiteFirstPosterior mass 0 u) =
      3 * V ^ 2 / 4 + (6 * V * θ ^ 2 / 4 * u ^ 2 + θ ^ 4 / 4 * u ^ 4) := by
  intro θ V
  obtain ⟨hθ, he⟩ := shooting_site_gaussian_parameters hs hmass (u := u)
  have hv : 0 ≤ V := by exact div_nonneg hθ.le (by norm_num)
  rw [he, integral_div, (shooting_gaussian_moments (θ * u) (Real.toNNReal V)).2,
    Real.coe_toNNReal _ hv]
  ring

private theorem shooting_site_taylor_jets (hs : FirstObservationPosterior.site.Stmt)
    (hc : JointCumulant.hasDerivWithinAt_family.Stmt) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C ≥ 0, ∀ {mass g u : ℝ}, -1 ≤ mass → 0 < g → g ≤ 1 →
      let θ := (1 + mass / 64)⁻¹
      let V := θ / 64
      |iteratedDeriv k (singleSitePotential mass g) u -
        (if k = 2 then θ * mass else 0) -
        g * iteratedDeriv k (fun t => 3 * V ^ 2 / 4 +
          (6 * V * θ ^ 2 / 4 * t ^ 2 + θ ^ 4 / 4 * t ^ 4)) u| ≤
        C * g ^ 2 * (1 + |u|) ^ 8 := by
  obtain ⟨C, hC, hbound⟩ := shooting_site_cumulant_expansion hs hc (l := k)
    (by omega) (fun _ => 1) (fun _ => 1)
  refine ⟨64 ^ k * C, by positivity, ?_⟩
  intro mass g u hmass hg hg₁ θ V
  let F : Fin k → ℝ → ℝ := fun _ s => s
  let W (s : ℝ) := s ^ 4 / 4
  let P (t : ℝ) := singleSiteFirstPosterior mass t u
  have hM : HasJointMoments (P 0) (Fin.cons W F) := by
    have hh := (shooting_site_coupling_deriv hc hmass (le_refl 0) (l := k)
      (by omega) (fun _ => 1) (fun _ => 1) (u := u)).1
    simpa only [P, F, W, pow_one, one_mul, id_eq] using hh
  have hpoly := shooting_site_marked_zero hs hc hmass (1 / 4) 4 k u
    (show HasJointMoments (P 0) (Fin.cons (fun s : ℝ => 1 / 4 * s ^ 4) F) by
      convert hM using 2
      funext s
      dsimp [W]
      ring)
  have hW : (fun s : ℝ => 1 / 4 * s ^ 4) = W := funext fun _ => by dsimp [W]; ring
  rw [hW, funext fun t => shooting_site_quartic_mean hs (u := t) hmass] at hpoly
  have h0 := shooting_site_gaussian_baseline hs hc hmass k hk u
  have hzero := ((shooting_site_jets hmass (le_refl 0)).2 k u hk).2
  have hpos := ((shooting_site_jets hmass hg.le).2 k u hk).2
  have hb : |jointCumulant (P g) F - jointCumulant (P 0) F +
      g * jointCumulant (P 0) (Fin.cons W F)| ≤ C * g ^ 2 * (1 + |u|) ^ 8 := by
    simpa only [P, F, W, pow_one, one_mul, ite_eq_left rfl, ite_true, sum_const_zero, add_zero, id_eq]
      using hbound hmass hg hg₁ (u := u)
  rw [← h0, hpos, hzero, hpoly]
  change |((if k = 2 then 64 else 0) - 64 ^ k * jointCumulant (P g) F) -
    ((if k = 2 then 64 else 0) - 64 ^ k * jointCumulant (P 0) F) -
    g * (64 ^ k * jointCumulant (P 0) (Fin.cons W F))| ≤ _
  rw [show ∀ x a b c : ℝ, (x - 64 ^ k * a) - (x - 64 ^ k * b) - g * (64 ^ k * c) =
    -(64 ^ k * (a - b + g * c)) from fun x a b c => by ring,
    abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (64 : ℝ) ^ k)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

private theorem shooting_quartic_polynomial_deriv (A B D u : ℝ) (k : ℕ) (hk : 0 < k) :
    iteratedDeriv k (fun t => D + (A * t ^ 2 + B * t ^ 4)) u =
      A * ((2 : ℕ).descFactorial k * u ^ (2 - k)) +
        B * ((4 : ℕ).descFactorial k * u ^ (4 - k)) := by
  rw [iteratedDeriv_const_add hk]
  change iteratedDeriv k ((fun t : ℝ => A * t ^ 2) + fun t : ℝ => B * t ^ 4) u = _
  have hA : ContDiffAt ℝ k (fun t : ℝ => A * t ^ 2) u :=
    (contDiff_const.mul (contDiff_id.pow _)).contDiffAt
  have hB : ContDiffAt ℝ k (fun t : ℝ => B * t ^ 4) u :=
    (contDiff_const.mul (contDiff_id.pow _)).contDiffAt
  rw [iteratedDeriv_add hA hB]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow]

private theorem shooting_eighth_weight (u : ℝ) : (1 + |u|) ^ 8 ≤ 2 ^ 8 * (1 + u ^ 8) := by
  by_cases hu : |u| ≤ 1
  · have hh : (1 + |u|) ^ 8 ≤ (2 : ℝ) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hu]) _
    exact hh.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hh : (1 + |u|) ^ 8 ≤ (2 * |u|) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [lt_of_not_ge hu]) _
    rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ u ^ 8)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

/-- The expansion (e.site) and the fourth, sixth and eighth field jets
in lines 2287–2288, with remainders uniform in the bare mass and field. -/
public theorem shooting_site_field_expansions (hs : FirstObservationPosterior.site.Stmt)
    (hc : JointCumulant.hasDerivWithinAt_family.Stmt) :
    ∃ C ≥ 0, ∀ {mass g u : ℝ}, -1 ≤ mass → 0 < g → g ≤ 1 →
      let θ := (1 + mass / 64)⁻¹
      let v := singleSitePotential mass g
      |iteratedDeriv 2 v u - θ * mass - 3 * g * (θ ^ 4 * u ^ 2 + θ ^ 3 / 64)| ≤
        C * g ^ 2 * (1 + u ^ 8) ∧
      |iteratedDeriv 4 v u - 6 * g * θ ^ 4| ≤ C * g ^ 2 * (1 + u ^ 8) ∧
      |iteratedDeriv 6 v u| ≤ C * g ^ 2 * (1 + u ^ 8) ∧
      |iteratedDeriv 8 v u| ≤ C * g ^ 2 * (1 + u ^ 8) := by
  obtain ⟨C₂, hC₂, he₂⟩ := shooting_site_taylor_jets hs hc 2 (by decide)
  obtain ⟨C₄, hC₄, he₄⟩ := shooting_site_taylor_jets hs hc 4 (by decide)
  obtain ⟨C₆, hC₆, he₆⟩ := shooting_site_taylor_jets hs hc 6 (by decide)
  obtain ⟨C₈, hC₈, he₈⟩ := shooting_site_taylor_jets hs hc 8 (by decide)
  let C := C₂ + C₄ + C₆ + C₈
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C * 2 ^ 8, by positivity, ?_⟩
  intro mass g u hm hg hg₁ θ v
  let V := θ / 64
  let A := 6 * V * θ ^ 2 / 4
  let B := θ ^ 4 / 4
  let D := 3 * V ^ 2 / 4
  let P (t : ℝ) := D + (A * t ^ 2 + B * t ^ 4)
  have he (k : ℕ) (hk : 0 < k) := shooting_quartic_polynomial_deriv A B D u k hk
  have hp₂ : iteratedDeriv 2 P u = 3 * (θ ^ 4 * u ^ 2 + θ ^ 3 / 64) := by
    change iteratedDeriv 2 (fun t => D + (A * t ^ 2 + B * t ^ 4)) u = _
    rw [he 2 (by decide)]
    norm_num [Nat.descFactorial, A, B, V]
    ring
  have hp₄ : iteratedDeriv 4 P u = 6 * θ ^ 4 := by
    change iteratedDeriv 4 (fun t => D + (A * t ^ 2 + B * t ^ 4)) u = _
    rw [he 4 (by decide)]
    norm_num [Nat.descFactorial, B]
    ring
  have hp₆ : iteratedDeriv 6 P u = 0 := by
    change iteratedDeriv 6 (fun t => D + (A * t ^ 2 + B * t ^ 4)) u = _
    rw [he 6 (by decide)]
    norm_num [Nat.descFactorial]
  have hp₈ : iteratedDeriv 8 P u = 0 := by
    change iteratedDeriv 8 (fun t => D + (A * t ^ 2 + B * t ^ 4)) u = _
    rw [he 8 (by decide)]
    norm_num [Nat.descFactorial]
  have hfinish {x K : ℝ} (hK : K ≤ C) (hx : x ≤ K * g ^ 2 * (1 + |u|) ^ 8) :
      x ≤ C * 2 ^ 8 * g ^ 2 * (1 + u ^ 8) := by
    calc
      _ ≤ C * g ^ 2 * (1 + |u|) ^ 8 :=
        hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (sq_nonneg _)) (by positivity))
      _ ≤ C * g ^ 2 * (2 ^ 8 * (1 + u ^ 8)) :=
        mul_le_mul_of_nonneg_left (shooting_eighth_weight u) (by positivity)
      _ = _ := by ring
  have H₂ := he₂ hm hg hg₁ (u := u)
  have H₄ := he₄ hm hg hg₁ (u := u)
  have H₆ := he₆ hm hg hg₁ (u := u)
  have H₈ := he₈ hm hg hg₁ (u := u)
  change |iteratedDeriv 2 v u - θ * mass - g * iteratedDeriv 2 P u| ≤ _ at H₂
  change |iteratedDeriv 4 v u - 0 - g * iteratedDeriv 4 P u| ≤ _ at H₄
  change |iteratedDeriv 6 v u - 0 - g * iteratedDeriv 6 P u| ≤ _ at H₆
  change |iteratedDeriv 8 v u - 0 - g * iteratedDeriv 8 P u| ≤ _ at H₈
  rw [hp₂, ← mul_assoc, mul_comm g 3] at H₂
  rw [hp₄, sub_zero, ← mul_assoc, mul_comm g 6] at H₄
  simp only [hp₆, mul_zero, sub_zero] at H₆
  simp only [hp₈, mul_zero, sub_zero] at H₈
  exact ⟨hfinish (by dsimp [C]; linarith only [hC₄, hC₆, hC₈]) H₂,
    hfinish (by dsimp [C]; linarith only [hC₂, hC₆, hC₈]) H₄,
    hfinish (by dsimp [C]; linarith only [hC₂, hC₄, hC₈]) H₆,
    hfinish (by dsimp [C]; linarith only [hC₂, hC₄, hC₆]) H₈⟩

end Phi44.Proofs
