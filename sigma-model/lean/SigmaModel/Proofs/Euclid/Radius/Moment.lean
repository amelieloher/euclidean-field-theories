module

public import SigmaModel.Proofs.Euclid.Radius.WeightedGradient
public import SigmaModel.Proofs.Euclid.Gibbs.IBP
public import SigmaModel.Proofs.Euclid.Inverse.Conjugation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# EuclidRadiusMoment
Weighted polynomial integration by parts, P2:L2542–2549.
-/

public section

open MeasureTheory Finset
open SigmaModel.Bg.Homotopy SigmaModel.EuclidRadius

namespace SigmaModel.EuclidRadius

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
private theorem radial_test_jets (m : ι → ℝ) (z0 : EuclidCoords ι d)
    (k : ℕ) (c : EuclidCoord ι d) :
    Bg.HasPolynomialJets (fun z => m c.1 * (z c-z0 c) * euclidRadiusSq m z z0 ^ k) :=
  jets_mul (jets_mul (jets_const _) (jets_sub (jets_proj c) (jets_const _)))
    (jets_pow (radius_jets m z0) k)

private theorem radial_divergence (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1)
    (z z0 : EuclidCoords ι d) (k : ℕ) :
    let R := fun z => euclidRadiusSq m z z0
    (∑ c : EuclidCoord ι d,
      Bg.coordDeriv c (fun z => m c.1 * (z c-z0 c) * R z ^ k) z) ≤
        ((d : ℝ) * (∑ x, m x) + 2*k) * R z ^ k := by
  dsimp only
  let R := fun z => euclidRadiusSq m z z0
  have hR : 0 ≤ R z := radius_nonneg m (fun x => (hm x).1) z z0
  have hdiff := (radius_jets m z0).1.differentiable (by simp)
  have hderiv (c : EuclidCoord ι d) :
      Bg.coordDeriv c (fun z => m c.1 * (z c-z0 c) * R z ^ k) z =
        m c.1 * R z ^ k + 2*k * R z ^ (k-1) * (m c.1 ^ 2 * (z c-z0 c)^2) := by
    have hd : Differentiable ℝ (fun z : EuclidCoords ι d => z c-z0 c) :=
      (jets_sub (jets_proj c) (jets_const _)).1.differentiable (by simp)
    have hd1 : Differentiable ℝ (fun z : EuclidCoords ι d => m c.1 * (z c-z0 c)) :=
      hd.const_mul _
    have hd2 : Differentiable ℝ (fun z => R z ^ k) := hdiff.pow k
    rw [coord_mul hd1 hd2, coord_pow hdiff, coord_const_mul hd, coord_shift, ite_eq_left rfl]
    change _ * (_ * _ * Bg.coordDeriv c (fun z => euclidRadiusSq m z z0) z) + _ = _
    rw [coord_radius]
    ring
  have hsum : (∑ c : EuclidCoord ι d, m c.1 ^ 2 * (z c-z0 c)^2) ≤ R z := by
    rw [show R z = _ from radius_eq m z z0]
    refine sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith [(hm c.1).1, (hm c.1).2, mul_nonneg (hm c.1).1
        (sub_nonneg.mpr (hm c.1).2)]
  have hdim : (∑ c : EuclidCoord ι d, m c.1) = (d : ℝ) * ∑ x, m x := by
    rw [Fintype.sum_prod_type]
    simp [nsmul_eq_mul, ← mul_sum]
  change (∑ c : EuclidCoord ι d, Bg.coordDeriv c
      (fun z => m c.1 * (z c-z0 c) * R z ^ k) z) ≤ _
  simp only [hderiv, sum_add_distrib, ← sum_mul, ← mul_sum, hdim, add_mul]
  apply add_le_add (le_refl _)
  calc
    _ ≤ (2 * (k : ℝ) * R z^(k-1)) * R z :=
      mul_le_mul_of_nonneg_left hsum
        (by positivity : 0 ≤ 2 * (k : ℝ) * R z^(k-1))
    _ = 2 * (k : ℝ) * R z^k := by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring

private theorem ibp_sum (hi : EuclidIBP.Stmt) (γ b : ℝ)
    (W : EuclidCoords ι d → ℝ) (hb : 0 < b) (hW : EuclidPotential W γ)
    (F : EuclidCoord ι d → EuclidCoords ι d → ℝ)
    (hF : ∀ c, Bg.HasPolynomialJets (F c)) :
    let μ := euclidLaw b W
    let Q := fun z => ∑ c, Bg.coordDeriv c (F c) z
    let T := fun z => ∑ c, F c z * euclidGrad W z c
    Integrable Q μ ∧ Integrable T μ ∧ (∫ z, Q z ∂μ) = b * ∫ z, T z ∂μ := by
  dsimp only
  have h c := hi d γ b W (F c) hb hW (hF c) c
  have hQ c := (h c).1
  have hT c := (h c).2.1
  refine ⟨integrable_finsetSum _ (fun c _ => hQ c),
    integrable_finsetSum _ (fun c _ => hT c), ?_⟩
  rw [integral_finsetSum _ (fun c _ => hQ c), integral_finsetSum _ (fun c _ => hT c),
    mul_sum]
  exact sum_congr rfl (fun c _ => (h c).2.2)

end SigmaModel.EuclidRadius

namespace SigmaModel

theorem EuclidRadiusMoment.proof : EuclidRadiusMoment.Stmt := by
  have hn : EuclidNormalize.Stmt := EuclidNormalize.proof
  have hi : EuclidIBP.Stmt := EuclidIBP.proof
  have hc : EuclidConjugation.Stmt := EuclidConjugation.proof
  intro ι _ _ _ d γ a M b W B hb hW hB y z0 D S hD hgrad
  dsimp only
  intro hsum k hk
  let r := euclidRate γ a M
  let m := fun x : ι => Real.exp (-r * dist x y)
  let R := fun z => euclidRadiusSq m z z0
  let μ := euclidLaw b W
  have hγ := hW.1
  have hr : 0 ≤ r := le_min hB.1.le (Real.sqrt_nonneg _)
  have hm (x) : 0 ≤ m x ∧ m x ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg hr (dist_nonneg (x := x) (y := y))])⟩
  have hR z : 0 ≤ R z := radius_nonneg m (fun x => (hm x).1) z z0
  have hJ := radius_jets m z0
  have hInt (k : ℕ) : Integrable (fun z => R z ^ k) μ :=
    memLp_one_iff_integrable.mp (by
      simpa using (hn d γ b W hb hW).2.2.2 _ (jets_pow hJ k) 1)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let F := fun (c : EuclidCoord ι d) z => m c.1 * (z c-z0 c) * R z ^ l
  let Q := fun z => ∑ c, Bg.coordDeriv c (F c) z
  let T := fun z => ∑ c, F c z * euclidGrad W z c
  obtain ⟨hQI, hTI, hIBP⟩ := ibp_sum hi γ b W hb hW F (radial_test_jets m z0 l)
  have hDiv (z) : Q z ≤ ((d : ℝ)*S + 2*(l+1 : ℕ)) * R z^l := by
    refine (radial_divergence m hm z z0 l).trans ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hR z) _)
    have h := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) d)
    change (d : ℝ) * (∑ x, m x) ≤ _ at h
    push_cast
    linarith
  have hLo (z) : γ/4 * R z ^ (l+1) - S*D^2/γ * R z^l ≤ T z := by
    have h := mul_le_mul_of_nonneg_right
      (weighted_radial_gradient hc γ a M W B hW hB y z z0 D S hgrad hsum)
      (pow_nonneg (hR z) l)
    have heq : T z =
        (∑ c, m c.1 * (z c-z0 c) * euclidGrad W z c) * R z^l := by
      rw [sum_mul]
      exact sum_congr rfl (fun c _ => by dsimp [T, F]; ring)
    rw [heq, pow_succ]
    change (γ / 4 * R z - S*D^2/γ) * R z^l ≤ _ at h
    linarith only [h]
  have h1 := integral_mono ((hInt (l+1)).const_mul (γ/4) |>.sub
    ((hInt l).const_mul (S*D^2/γ))) hTI hLo
  change (∫ z, γ/4 * R z^(l+1) - S*D^2/γ * R z^l ∂μ) ≤ _ at h1
  rw [integral_sub ((hInt (l+1)).const_mul _) ((hInt l).const_mul _),
    integral_const_mul, integral_const_mul] at h1
  have h2 := integral_mono hQI ((hInt l).const_mul ((d : ℝ)*S + 2*(l+1 : ℕ))) hDiv
  rw [integral_const_mul] at h2
  change (∫ z, Q z ∂μ) = b * ∫ z, T z ∂μ at hIBP
  change _ ≤ ∫ z, T z ∂μ at h1
  change (∫ z, Q z ∂μ) ≤ _ at h2
  have h3 : (∫ z, T z ∂μ) ≤ (((d : ℝ)*S + 2*(l+1 : ℕ)) *
      (∫ z, R z^l ∂μ)) / b :=
    (le_div_iff₀ hb).mpr (by rw [mul_comm, ← hIBP]; exact h2)
  refine ⟨hInt (l+1), ?_⟩
  change (∫ z, R z ^ (l+1) ∂μ) ≤ _
  simp only [Nat.succ_sub_one]
  change _ ≤ 4/γ * (S*D^2/γ + ((d : ℝ)*S + 2*(l+1 : ℕ))/b) * ∫ z, R z^l ∂μ
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < γ/4)).mp
  -- Multiply by the coercivity coefficient, using the two integral inequalities.
  rw [show γ/4 * (4/γ * (S*D^2/γ + ((d : ℝ)*S + 2*(l+1 : ℕ))/b) *
      (∫ z, R z^l ∂μ)) =
      (S*D^2/γ + ((d : ℝ)*S + 2*(l+1 : ℕ))/b) * (∫ z, R z^l ∂μ) by
        field_simp]
  rw [mul_comm ((d : ℝ)*S + 2*(l+1 : ℕ)), mul_div_assoc, mul_comm] at h3
  rw [add_mul]
  linarith only [h1, h3]

end SigmaModel
