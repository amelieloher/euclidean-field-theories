module

public import Phi44.Proofs.S7.Entry.Scalar
public import Phi44.Proofs.S7.Entry.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform derivatives of the centered integral along the rescaled field.
Differentiation in the field gives the curvature estimates after the exact
mode expansion in paper lines 920–926. -/

open scoped ContDiff

namespace Phi44.Proofs.Entry

public structure Parameters where
  mass : ℝ
  lower : -1 ≤ mass
  g : ℝ
  gpos : 0 < g
  gle : g ≤ 1

public theorem Parameters.mass_gt (p : Parameters) : -64 < p.mass := by linarith [p.lower]

private noncomputable def σ (p : Parameters) := inverseScale p.mass p.mass_gt
private noncomputable def q (p : Parameters) := scaledMode p.mass p.mass_gt

private theorem scaleJets (n : ℕ) : BoundedDerivatives n σ ∧ BoundedDerivatives n q := by
  have hh (p : Parameters) (u : ℝ) := scale_le_one p.mass p.mass_gt p.lower u
  have hs (p : Parameters) (u : ℝ) : HasDerivAt (σ p) (-192 * q p u * σ p u ^ 4) u :=
    hasDerivAt_inverseScale p.mass p.mass_gt u
  have hq (p : Parameters) (u : ℝ) :
      HasDerivAt (q p) (64 * (1 - 3 * q p u ^ 2) * σ p u ^ 3) u :=
    hasDerivAt_scaledMode p.mass p.mass_gt u
  have hσ₀ (p : Parameters) (u : ℝ) : |σ p u| ≤ 1 := by
    change |inverseScale p.mass p.mass_gt u| ≤ 1
    rw [abs_of_pos (hh p u).1]
    exact (hh p u).2.1
  have hq₀ (p : Parameters) (u : ℝ) : |q p u| ≤ 1 := (hh p u).2.2
  induction n with
  | zero =>
      exact ⟨BoundedDerivatives.zero (fun p => continuous_iff_continuousAt.mpr
        fun u => (hs p u).continuousAt) 1 zero_le_one hσ₀,
        BoundedDerivatives.zero (fun p => continuous_iff_continuousAt.mpr
        fun u => (hq p u).continuousAt) 1 zero_le_one hq₀⟩
  | succ n ih =>
      have hOne := BoundedDerivatives.const (n := n) (c := fun _ : Parameters => 1)
        1 zero_le_one (fun _ => by rw [abs_one])
      exact ⟨BoundedDerivatives.succ 1 zero_le_one hσ₀ hs
        ((ih.2.const_mul (-192)).mul (ih.1.pow 4)),
        BoundedDerivatives.succ 1 zero_le_one hq₀ hq
          (((hOne.sub ((ih.2.pow 2).const_mul 3)).const_mul 64).mul (ih.1.pow 3))⟩

private noncomputable def A (p : Parameters) := cubic p.mass p.g p.mass_gt
private noncomputable def B (p : Parameters) := quartic p.mass p.g p.mass_gt

private theorem sqrt_le_one (p : Parameters) : √p.g ≤ 1 := by
  have hs := Real.sq_sqrt p.gpos.le
  nlinarith only [hs, p.gle, Real.sqrt_nonneg p.g]

private theorem A_eq : A = fun p u => √p.g * (q p u * σ p u ^ 2) := by
  funext p u
  unfold A cubic q σ scaledMode
  ring

private theorem coefficientJets (n : ℕ) : BoundedDerivatives n A ∧ BoundedDerivatives n B := by
  obtain ⟨hs, hq⟩ := scaleJets n
  have hr := BoundedDerivatives.const (n := n) (c := fun p : Parameters => √p.g) 1 zero_le_one
    fun p => by simpa only [abs_of_nonneg (Real.sqrt_nonneg p.g)] using sqrt_le_one p
  have hg := BoundedDerivatives.const (n := n) (c := fun p : Parameters => p.g / 4) 1 zero_le_one
    fun p => by rw [abs_of_pos (div_pos p.gpos (by norm_num))]; linarith only [p.gle]
  refine ⟨A_eq ▸ hr.mul (hq.mul (hs.pow 2)), ?_⟩
  have he : B = fun p u => (p.g / 4) * σ p u ^ 4 := by
    funext p u
    unfold B quartic σ
    ring
  exact he ▸ hg.mul (hs.pow 4)

private theorem domination (p : Parameters) (u z : ℝ) :
    z ^ 2 / 6 ≤ z ^ 2 / 2 + A p u * z ^ 3 + B p u * z ^ 4 := by
  have he := centeredQuartic_identity p.mass p.g (u / √p.g) p.gpos p.mass_gt
  dsimp only at he
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr p.gpos).ne'] at he
  exact centeredQuartic_lower he.2.1.le he.2.2.1 z

private noncomputable def J (k : ℕ) (p : Parameters) (u : ℝ) :=
  centeredMoment k (A p u) (B p u)

private theorem J_lower (p : Parameters) (u : ℝ) : 2 * Real.exp (-3) ≤ J 0 p u := by
  have hh := scale_le_one p.mass p.mass_gt p.lower u
  have hσ : 0 < σ p u := hh.1
  have hσ₁ : σ p u ≤ 1 := hh.2.1
  have hq : |q p u| ≤ 1 := hh.2.2
  have hA : |A p u| ≤ 1 := by
    rw [A_eq, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg p.g),
      abs_of_nonneg (sq_nonneg (σ p u))]
    have hb := mul_le_mul hq (pow_le_one₀ hσ.le hσ₁ (n := 2)) (sq_nonneg _) zero_le_one
    exact (mul_le_mul (sqrt_le_one p) hb (by positivity) zero_le_one).trans (by norm_num)
  have hB : |B p u| ≤ 1 := by
    change |p.g * σ p u ^ 4 / 4| ≤ 1
    rw [abs_of_nonneg (div_nonneg (mul_nonneg p.gpos.le (pow_nonneg hσ.le 4))
      (by norm_num))]
    have hh := mul_le_mul p.gle (pow_le_one₀ hσ.le hσ₁ (n := 4)) (pow_nonneg hσ.le _) zero_le_one
    linarith only [hh]
  exact centeredMoment_zero_lower hA hB (domination p u)

private theorem hasDerivAt_J (k : ℕ) (p : Parameters) (u : ℝ) :
    HasDerivAt (J k p)
      (-deriv (A p) u * J (k + 3) p u - deriv (B p) u * J (k + 4) p u) u := by
  obtain ⟨hA, hB⟩ := coefficientJets 1
  have hAd (i : Parameters) : Differentiable ℝ (A i) := (hA.1 i).differentiable (by simp)
  have hBd (i : Parameters) : Differentiable ℝ (B i) := (hB.1 i).differentiable (by simp)
  obtain ⟨C, hC, hc⟩ := hA.derivative.2 0 (Nat.le_refl _)
  obtain ⟨D, hD, hd⟩ := hB.derivative.2 0 (Nat.le_refl _)
  exact hasDerivAt_centeredMoment k (fun v => (hAd p v).hasDerivAt)
    (fun v => (hBd p v).hasDerivAt)
    (fun v => ⟨(hc p v).trans (le_add_of_nonneg_right hD), (hd p v).trans (le_add_of_nonneg_left hC)⟩)
    (domination p) u

private theorem momentJets (n : ℕ) : ∀ k, BoundedDerivatives n (J k) := by
  induction n with
  | zero =>
      intro k
      obtain ⟨C, hC, hc⟩ := centeredMoment_bound k
      exact BoundedDerivatives.zero (fun p => continuous_iff_continuousAt.mpr fun u =>
        (hasDerivAt_J k p u).continuousAt) C hC (fun p u => hc (domination p u))
  | succ n ih =>
      intro k
      obtain ⟨C, hC, hc⟩ := centeredMoment_bound k
      obtain ⟨hA, hB⟩ := coefficientJets (n + 1)
      have hd := ((hA.derivative.const_mul (-1)).mul (ih (k + 3))).sub
        (hB.derivative.mul (ih (k + 4)))
      refine BoundedDerivatives.succ C hC (fun p u => hc (domination p u)) ?_ hd
      intro p u
      simpa only [neg_one_mul] using hasDerivAt_J k p u

@[expose] public noncomputable def correction (p : Parameters) (u : ℝ) :=
  -Real.log (inverseScale p.mass p.mass_gt u) -
    Real.log (centeredMoment 0 (cubic p.mass p.g p.mass_gt u) (quartic p.mass p.g p.mass_gt u))

private theorem correction_derivative (n : ℕ) :
    BoundedDerivatives n (fun p => deriv (correction p)) := by
  have hσ (p : Parameters) (u : ℝ) : 0 < σ p u :=
    (scale_le_one p.mass p.mass_gt p.lower u).1
  have hJ (p : Parameters) (u : ℝ) : 0 < J 0 p u :=
    (show 0 < 2 * Real.exp (-3) by positivity).trans_le (J_lower p u)
  have hderiv (p : Parameters) (u : ℝ) : HasDerivAt (correction p)
      (192 * q p u * σ p u ^ 3 - deriv (J 0 p) u * (J 0 p u)⁻¹) u := by
    have hs := (hasDerivAt_inverseScale p.mass p.mass_gt u).log (hσ p u).ne'
    have hJd : HasDerivAt (J 0 p) (deriv (J 0 p) u) u :=
      (hasDerivAt_J 0 p u).differentiableAt.hasDerivAt
    have hj := hJd.log (hJ p u).ne'
    have he := hs.neg.sub hj
    convert he using 1
    · ext v
      simp only [correction, Pi.sub_apply, Pi.neg_apply, J, A, B]
    change 192 * q p u * σ p u ^ 3 - deriv (J 0 p) u * (J 0 p u)⁻¹ =
      -(-192 * q p u * σ p u ^ 4 / σ p u) - deriv (J 0 p) u / J 0 p u
    rw [div_eq_mul_inv (deriv (J 0 p) u)]
    have hn := (hσ p u).ne'
    field_simp [hn]
  have he : (fun p => deriv (correction p)) = fun p u =>
      192 * q p u * σ p u ^ 3 - deriv (J 0 p) u * (J 0 p u)⁻¹ := by
    funext p u
    exact (hderiv p u).deriv
  rw [he]
  obtain ⟨hs, hq⟩ := scaleJets n
  exact ((hq.const_mul 192).mul (hs.pow 3)).sub
    ((momentJets (n + 1) 0).derivative.mul
      ((momentJets n 0).inv (show 0 < 2 * Real.exp (-3) by positivity) J_lower))

public theorem correction_contDiff (p : Parameters) : ContDiff ℝ ∞ (correction p) := by
  have hσ (u : ℝ) : 0 < σ p u := (scale_le_one p.mass p.mass_gt p.lower u).1
  have hJ (u : ℝ) : 0 < J 0 p u :=
    (show 0 < 2 * Real.exp (-3) by positivity).trans_le (J_lower p u)
  have hd : Differentiable ℝ (correction p) := fun u => by
    have hs := (hasDerivAt_inverseScale p.mass p.mass_gt u).log (hσ u).ne'
    have hz := (hasDerivAt_J 0 p u).log (hJ u).ne'
    exact (hs.neg.sub hz).differentiableAt
  rw [contDiff_infty_iff_deriv, contDiff_infty]
  exact ⟨hd, fun n => (correction_derivative n).1 p⟩

public theorem correction_deriv_bound (k : ℕ) :
    ∃ C ≥ 0, ∀ p u, |iteratedDeriv (k + 1) (correction p) u| ≤ C := by
  simpa only [iteratedDeriv_succ'] using (correction_derivative k).2 k (Nat.le_refl _)

public theorem leadingCurvature_bound (k : ℕ) :
    ∃ C ≥ 0, ∀ (p : Parameters) u, |iteratedDeriv k
      (fun v => 64 - 4096 * inverseScale p.mass p.mass_gt v ^ 2) u| ≤ C := by
  have hC := BoundedDerivatives.const (n := k) (c := fun _ : Parameters => 64) 64
    (by norm_num) (fun _ => by norm_num)
  exact (hC.sub (((scaleJets k).1.pow 2).const_mul 4096)).2 k (Nat.le_refl _)

public theorem sitePotential_eq_saddle_add (p : Parameters) (u : ℝ) :
    singleSitePotential p.mass p.g (u / √p.g) =
      saddleEnergy p.mass p.mass_gt u / p.g + correction p u := by
  rw [sitePotential_decomposition p.mass p.g p.gpos p.gle p.mass_gt p.lower]
  unfold correction
  ring

end Phi44.Proofs.Entry
