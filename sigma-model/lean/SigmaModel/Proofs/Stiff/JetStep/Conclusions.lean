module

public import SigmaModel.Proofs.Stiff.JetStep.Instance
public import SigmaModel.Proofs.Pred.ShortestLift.Moment
public import SigmaModel.Proofs.Pred.ShortestLift.Geometry

/-!
# The lifted remainder, the ratio and the scalar conclusions

For `ReferenceJetStep` (P2:L2995–3007). The finite remainder of the output precision is
lifted to the plane, the coupling ratio is compared with the reference one, and the two
scalar strip estimates follow.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Compact

theorem planeFold_conv_translate {s : ℕ} [NeZero s] (f : Lattice → ℝ) (x y z : Site s s) :
    planeFold s (convKer f) (x + z) (y + z) = planeFold s (convKer f) x y := by
  change foldKernel (Periods.square s s).lift (Periods.square s s).proj (convKer f) _ _ =
    foldKernel (Periods.square s s).lift (Periods.square s s).proj (convKer f) _ _
  rw [LiftChartBounds.fold_conv_displacement, LiftChartBounds.fold_conv_displacement,
    add_sub_add_right_eq_sub]

/-- The shortest lift of a translation invariant matrix is a convolution. -/
theorem shortestLift_conv {s : ℕ} [NeZero s] {D : Matrix (Site s s) (Site s s) ℝ}
    (hD : ∀ x y z, D (x + z) (y + z) = D x y) :
    shortestLift s D = convKer (shortestLift s D 0) := by
  funext x y
  change _ = shortestLift s D 0 (y - x)
  unfold shortestLift
  simp only [sub_zero, map_zero]
  have h : D ((Periods.square s s).proj x) ((Periods.square s s).proj y) =
      D 0 ((Periods.square s s).proj (y - x)) := by
    have := hD 0 ((Periods.square s s).proj (y - x)) ((Periods.square s s).proj x)
    rwa [zero_add, ← map_add, sub_add_cancel] at this
  rw [h]

/-- A small translation invariant matrix is the fold of a localized plane kernel. -/
theorem lift_remainder {ρ h : ℝ} (hh : 0 < h) (hhρ : h < ρ) {s : ℕ} [NeZero s]
    (hs : 3 ≤ s) {D : Matrix (Site s s) (Site s s) ℝ}
    (hT : ∀ x y z, D (x + z) (y + z) = D x y) {M : ℝ} (hM : 0 ≤ M) (hD : MatrixLe D ρ M) :
    ∃ ℓ : Lattice → ℝ, shortestLift s D 0 = ℓ ∧ planeFold s (convKer ℓ) = D ∧
      Summable (fun x => |ℓ x|) ∧ StripLe h ℓ (M * latticeMass (ρ - h)) ∧
      Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * ℓ x) ∧
      |driftAffine ℓ| ≤ M * affineMass ρ := by
  have hρ : 0 < ρ := hh.trans hhρ
  obtain ⟨C, _, hmom⟩ := CutShortestLiftMoment.proof (ρ / 2) ρ (half_pos hρ) (half_lt_self hρ)
  have he := (hmom s hs M D hM hD).1
  have hentry (y : Lattice) : |shortestLift s D 0 y| ≤ M * Real.exp (-ρ * stepNorm y) := by
    have h := he 0 y
    have hn : stepNorm (0 - y) = stepNorm y := by simp [stepNorm]
    rwa [hn] at h
  have hstrip := stripLe_of_entries hhρ hM hentry
  have haff := abs_driftAffine_le hρ hentry
  refine ⟨_, rfl, ?_, hstrip.abs_summable hh.le, hstrip, haff.1, haff.2⟩
  rw [← shortestLift_conv hT]
  exact (CutShortestLift.proof s hs D).2.2.1

namespace Instance

variable {φ : ℝ → ℝ} {F : FormClass} {d L : ℕ} [NeZero L] {E : Setting φ F d L}
  (I : Instance E)

/-- The constant of the comparison of ratios. -/
@[expose] def Kr (E : Setting φ F d L) : ℝ :=
  K₂ E * affineMass E.ρ + E.B * affineMass (E.h / 2)

/-- The strip constant of the lifted remainder. -/
@[expose] def Kl (E : Setting φ F d L) : ℝ := K₂ E * latticeMass (E.ρ - E.h)

/-- The constant of the first strip estimate. -/
@[expose] def C₃ (E : Setting φ F d L) : ℝ :=
  E.B ^ 2 + 3 * E.B + 2 * E.AS * E.B + 4 * Kl E

/-- The constant which the contraction of the second strip estimate absorbs. -/
@[expose] def K₄ (E : Setting φ F d L) : ℝ := 4 * Kr E * E.B + 2 * Kl E

theorem Kr_nonneg (E : Setting φ F d L) : 0 ≤ Kr E :=
  add_nonneg (mul_nonneg (K₂_nonneg E) (affineMass_nonneg _))
    (mul_nonneg E.hB.le (affineMass_nonneg _))

theorem Kl_nonneg (E : Setting φ F d L) : 0 ≤ Kl E :=
  mul_nonneg (K₂_nonneg E) (latticeMass_nonneg _)

theorem K₄_nonneg (E : Setting φ F d L) : 0 ≤ K₄ E :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Kr_nonneg E)) E.hB.le)
    (mul_nonneg (by norm_num) (Kl_nonneg E))

theorem err_le : I.err ≤ 4 * I.t := by
  have ht := I.ht.le
  have htt : I.t ^ 2 ≤ I.t := by nlinarith [I.ht, I.t_le_one]
  have a := mul_le_mul_of_nonneg_left I.e₂1 ht
  have b := mul_le_mul_of_nonneg_left I.e₄1 ht
  have c := mul_le_mul_of_nonneg_left I.e₆1 (sq_nonneg I.t)
  have d' := I.t52_le
  unfold err
  linarith

private theorem affine_even {h M : ℝ} {f : Lattice → ℝ} (hf : StripLe h f M) (hh : 0 < h)
    (he : ∀ x, f (-x) = f x) :
    Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * f x) ∧
      |driftAffine f| ≤ M * affineMass (h / 2) :=
  abs_driftAffine_le (half_pos hh) (hf.entry hh he)

/-- The Schur kernel of the reference is close to the next reference. -/
theorem next_ref (hd : 0 < d) :
    StripLe E.h ((ordinaryGrid φ L).nextForm I.Cstar - I.S'.k 0)
      (E.AS * (2 * E.B * I.t)) := by
  have h0 : IsDriftScalar F E.h E.ε (I.κ₀ I.i) := by
    have hz : I.S.at_ 0 = I.κ₀ I.i := by
      rw [← I.S_zero]
      funext x
      simp [ScalarSeries.at_]
    rw [← hz]
    have hε : 0 ≤ E.ε := by
      have h1 := I.t_ts.2.1
      have := E.hB
      have := abs_nonneg I.t
      exact le_trans (by positivity) h1
    exact I.S.isScalar (I.S_zero ▸ I.form I.i) E.hh.le E.h_le_H (by simp) (by simpa using hε)
  obtain ⟨C₀, hC₀, hs, heven, _⟩ := E.fold _ h0
  have hN : Summable fun x => |(ordinaryGrid φ L).nextForm C₀ x| := by
    refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two E.hcF) (Real.sqrt_nonneg _)))
  have hz : (ordinaryGrid φ L).nextForm C₀ = I.S'.k 0 := by
    rw [I.S'_zero]
    exact next_zero hd E.regular I.traj I.i (DriftMapFold.scalar_abs_summable E.hh.le h0) hC₀
      heven hN
  have hdiff : StripLe E.h (I.S.at_ I.t - I.κ₀ I.i) (2 * E.B * I.t) := by
    have h := (I.S.strip_change I.abs_t_le).rate E.h_le_H
    rwa [I.S_zero, I.abs_t] at h
  rw [← hz]
  exact (E.next_strip I.scalar_ref h0 I.covstar hC₀ hdiff).1

/-- The difference of the two Schur kernels, contracted when the affine parts agree. -/
theorem next_input :
    StripLe E.h ((ordinaryGrid φ L).nextForm I.C - (ordinaryGrid φ L).nextForm I.Cstar)
      (I.e₂ / 16 + E.AS * E.B * I.t ^ (5 / 2 : ℝ)) := by
  have h := E.next_strip (I.scalar_input E.hh.le le_rfl) I.scalar_ref I.cov I.covstar I.close
  have h1 := mul_nonneg (mul_nonneg E.hAS.le E.hB.le) I.t52_pos.le
  rcases I.affine with haff | hsmall
  · refine (h.2 (haff.trans (I.S.affine_at E.H_pos I.t).symm)).mono ?_
    have := mul_le_mul_of_nonneg_right E.smallS I.e₂0
    linarith
  · refine h.1.mono ?_
    have := mul_le_mul_of_nonneg_left hsmall E.hAS.le
    have := I.e₂0
    rw [mul_assoc]
    linarith

theorem abs_affine_input : |driftAffine I.κ - 1| ≤ E.B * affineMass (E.h / 2) * I.err := by
  have hE : I.t ^ (5 / 2 : ℝ) ≤ I.err := by
    have ht := I.ht.le
    have a := mul_nonneg ht I.e₂0
    have b := mul_nonneg ht I.e₄0
    have c := mul_nonneg (sq_nonneg I.t) I.e₆0
    unfold err
    linarith
  have hm := affineMass_nonneg (E.h / 2)
  rcases I.affine with haff | hsmall
  · rw [haff, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg E.hB.le hm) I.err_nonneg
  have h1 := affine_even I.close E.hh I.even_diff
  have h2 := affine_even ((I.S.strip_at I.abs_t_le).rate E.h_le_H) E.hh I.even_ref
  have h3 : I.κ = I.S.at_ I.t + (I.κ - I.S.at_ I.t) := by abel
  have h4 : driftAffine I.κ - 1 = driftAffine (I.κ - I.S.at_ I.t) := by
    conv_lhs => rw [h3]
    rw [driftAffine_add h2.1 h1.1, I.S.affine_at E.H_pos]
    ring
  rw [h4]
  refine h1.2.trans ?_
  have := mul_le_mul_of_nonneg_right (hsmall.trans (mul_le_mul_of_nonneg_left hE E.hB.le)) hm
  linarith

/-- The scalar conclusions of the step. -/
theorem scalar_conclusions (hd : 0 < d) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    {K' : Matrix (Site I.s I.s) (Site I.s I.s) ℝ}
    (hT : ∀ x y z, K' (x + z) (y + z) = K' x y)
    (hJ : TensorLe ((fun J w => (θ • K') (J 0) (J 1) * inner ℝ (w 0) (w 1)) -
      driftFiniteMap (stepAverage φ L I.s) I.V I.t 2) E.ρ (E.Creg * I.t ^ (5 / 2 : ℝ)))
    {kplus : Lattice → ℝ}
    (hk : kplus = fun y => I.W y +
      shortestLift I.s (θ • K' - planeFold I.s (convKer I.W)) 0 y)
    (hθk : θ = driftAffine kplus) (hsmall : K₄ E * I.t ≤ 1 / 8) :
    |I.r - θ| ≤ Kr E * I.err ∧
    driftAffine (fun y => kplus y / θ) = 1 ∧
    K' = planeFold I.s (convKer fun y => kplus y / θ) ∧
    StripLe E.h (fun y => θ * (kplus y / θ) - (ordinaryGrid φ L).nextForm I.C y)
      (C₃ E * I.t) ∧
    StripLe E.h (fun y => kplus y / θ - I.S'.at_ (I.t / θ) y)
      (I.e₂ / 4 + (K₄ E + 2 * E.AS * E.B) *
        (I.t * I.e₄ + I.t ^ 2 * I.e₆ + I.t ^ (5 / 2 : ℝ))) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) hθ
  have hD := I.order_two_bound hd hJ
  set D := θ • K' - planeFold I.s (convKer I.W) with hDdef
  have hDT : ∀ x y z, D (x + z) (y + z) = D x y := by
    intro x y z
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, hT, planeFold_conv_translate]
  have hM : 0 ≤ K₂ E * I.err := mul_nonneg (K₂_nonneg E) I.err_nonneg
  obtain ⟨ℓ, hℓ, hfold, hℓs, hℓstrip, hℓ2, hℓaff⟩ :=
    lift_remainder (h := E.h) E.hh E.h_lt_ρ.1 I.hs hDT hM hD
  -- the two Schur kernels and the next reference
  have hn₀ := I.next_ref hd
  have hn₂ := I.next_input
  set N := (ordinaryGrid φ L).nextForm I.C with hNdef
  set N' := (ordinaryGrid φ L).nextForm I.Cstar with hN'def
  have hk0 : StripLe E.h (I.S'.k 0) E.B := (I.S'.strip 0).rate E.h_le_H
  have hN'strip : StripLe E.h N' (E.B + E.AS * (2 * E.B * I.t)) := by
    have h : N' = I.S'.k 0 + (N' - I.S'.k 0) := by abel
    rw [h]
    exact hk0.add hn₀
  have hNstrip : StripLe E.h N (E.B + E.AS * (2 * E.B * I.t) +
      (I.e₂ / 16 + E.AS * E.B * I.t ^ (5 / 2 : ℝ))) := by
    have h : N = N' + (N - N') := by abel
    rw [h]
    exact hN'strip.add hn₂
  -- summability of the pieces
  have hW : I.W = (fun y => I.r * I.S'.at_ (I.t / I.r) y) + N - N' := rfl
  have hκs := (I.S'.strip_at I.abs_t_div).rate E.h_le_H
  have hrs : Summable (fun x => |I.r * I.S'.at_ (I.t / I.r) x|) := by
    simp_rw [abs_mul]
    exact (hκs.abs_summable E.hh.le).mul_left _
  have hNs : Summable (fun x => |N x|) := hNstrip.abs_summable E.hh.le
  have hN's : Summable (fun x => |N' x|) := hN'strip.abs_summable E.hh.le
  have hsumA : Summable (fun x => |((fun y => I.r * I.S'.at_ (I.t / I.r) y) + N) x|) :=
    (hrs.add hNs).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => abs_add_le _ _
  have hWs : Summable (fun x => |I.W x|) := by
    rw [hW]
    exact (hsumA.add hN's).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => abs_sub _ _
  have hkp : kplus = I.W + ℓ := by
    rw [hk, hℓ]
    rfl
  have hfk : planeFold I.s (convKer kplus) = θ • K' := by
    rw [hkp, planeFold_conv_add hWs hℓs, hfold, hDdef]
    abel
  -- the ratio
  have hκ2 := (hκs.affine E.hh fun x => (I.S'.turn_at _ x).1).1
  have hr2 : Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * (I.r * I.S'.at_ (I.t / I.r) x)) :=
    (hκ2.mul_left I.r).congr fun x => by ring
  have hNeven (x : Lattice) : N (-x) = N x := I.schur_input.even x
  have hN'even (x : Lattice) : N' (-x) = N' x := I.schur_ref.even x
  have hN2 := (affine_even hNstrip E.hh hNeven).1
  have hN'2 := (affine_even hN'strip E.hh hN'even).1
  have hNaff : driftAffine N = driftAffine I.κ :=
    (E.next_data (I.scalar_input E.hh.le le_rfl) I.cov).1
  have hN'aff : driftAffine N' = 1 :=
    (E.next_data I.scalar_ref I.covstar).1.trans (I.S.affine_at E.H_pos I.t)
  have hWaff : Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * I.W x) ∧
      driftAffine I.W = I.r + driftAffine I.κ - 1 := by
    have hA : Summable (fun x : Lattice =>
        (x 0 : ℝ) ^ 2 * ((fun y => I.r * I.S'.at_ (I.t / I.r) y) + N) x) :=
      (hr2.add hN2).congr fun x => by rw [Pi.add_apply, mul_add]
    have hB : Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * (fun y => -1 * N' y) x) :=
      (hN'2.mul_left (-1)).congr fun x => by ring
    have he : I.W = ((fun y => I.r * I.S'.at_ (I.t / I.r) y) + N) + fun y => -1 * N' y := by
      rw [hW]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    constructor
    · rw [he]
      exact (hA.add hB).congr fun x => by simp only [Pi.add_apply]; ring
    · rw [he, driftAffine_add hA hB, driftAffine_add hr2 hN2, driftAffine_const_mul,
        driftAffine_const_mul, hNaff, hN'aff, I.S'.affine_at E.H_pos]
      ring
  have hθeq : θ = I.r + driftAffine I.κ - 1 + driftAffine ℓ := by
    rw [← hWaff.2, ← driftAffine_add hWaff.1 hℓ2, ← hkp]
    exact hθk
  have hrθ : |I.r - θ| ≤ Kr E * I.err := by
    have h : I.r - θ = -((driftAffine I.κ - 1) + driftAffine ℓ) := by
      rw [hθeq]
      ring
    rw [h, abs_neg]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add I.abs_affine_input hℓaff).trans_eq ?_
    unfold Kr
    ring
  refine ⟨hrθ, ?_, ?_, ?_⟩
  · have h : (fun y => kplus y / θ) = fun y => θ⁻¹ * kplus y := by
      funext y
      rw [div_eq_inv_mul]
    rw [h, driftAffine_const_mul, ← hθk, inv_mul_cancel₀ hθ0.ne']
  · have h : (fun y => kplus y / θ) = fun y => θ⁻¹ * kplus y := by
      funext y
      rw [div_eq_inv_mul]
    rw [h, planeFold_conv_smul, hfk, smul_smul, inv_mul_cancel₀ hθ0.ne', one_smul]
  have hr12 : 1 / 2 ≤ I.r := le_trans (by norm_num) I.r_bounds.1
  have hs := scalar_strips (h := E.h) (t := I.t) (r := I.r) (θ := θ) (k₀ := I.S'.k 0)
    (k₁ := I.S'.k 1) (k₂ := I.S'.k 2) (N := N) (N' := N') (ℓ := ℓ)
    hk0 ((I.S'.strip 1).rate E.h_le_H) ((I.S'.strip 2).rate E.h_le_H) hn₀ hn₂ hℓstrip
    hr12 hθ I.ht.le hrθ
  have hWk : ((fun y => I.r * (I.S'.k 0 y + I.t / I.r * I.S'.k 1 y +
      (I.t / I.r) ^ 2 * I.S'.k 2 y)) + N - N') = I.W := rfl
  simp only [hWk] at hs
  have htt : I.t ^ 2 ≤ I.t := by nlinarith [I.ht, I.t_le_one]
  have hB := E.hB.le
  have hAS := E.hAS.le
  have herr := I.err_nonneg
  have hKl := Kl_nonneg E
  have hKr := Kr_nonneg E
  have hlam : K₂ E * I.err * latticeMass (E.ρ - E.h) = Kl E * I.err := by
    unfold Kl
    ring
  constructor
  · have h : (fun y => θ * (kplus y / θ) - N y) = I.W + ℓ - N := by
      funext y
      rw [mul_div_cancel₀ _ hθ0.ne', hkp]
      rfl
    rw [h]
    refine hs.1.mono ?_
    rw [hlam]
    have a := mul_le_mul_of_nonneg_right I.abs_r_sub_one hB
    have b := mul_le_mul_of_nonneg_right htt hB
    have c := mul_le_mul_of_nonneg_left I.err_le hKl
    unfold C₃
    nlinarith
  · have h : (fun y => kplus y / θ - I.S'.at_ (I.t / θ) y) = fun y => (I.W y + ℓ y) / θ -
        (I.S'.k 0 y + I.t / θ * I.S'.k 1 y + (I.t / θ) ^ 2 * I.S'.k 2 y) := by
      funext y
      rw [hkp]
      rfl
    rw [h]
    refine hs.2.mono ?_
    rw [hlam]
    have h4t : 4 * I.t ^ 2 ≤ 1 := by
      have h1 := I.ht_le.trans E.ts_eighth
      nlinarith [I.ht]
    have a : 4 * I.t ^ 2 * (Kr E * I.err) * E.B ≤ Kr E * I.err * E.B := by
      have h1 := mul_le_mul_of_nonneg_right h4t
        (mul_nonneg (mul_nonneg hKr herr) hB)
      linarith
    have b : K₄ E * (I.t * I.e₂) ≤ I.e₂ / 8 := by
      have h1 := mul_le_mul_of_nonneg_right hsmall I.e₂0
      linarith
    have hsplit : K₄ E * I.err = K₄ E * (I.t * I.e₂) +
        K₄ E * (I.t * I.e₄ + I.t ^ 2 * I.e₆ + I.t ^ (5 / 2 : ℝ)) := by
      unfold err
      ring
    have c : 0 ≤ 2 * E.AS * E.B * (I.t * I.e₄ + I.t ^ 2 * I.e₆) := by
      have h1 := mul_nonneg I.ht.le I.e₄0
      have h2 := mul_nonneg (sq_nonneg I.t) I.e₆0
      have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hAS) hB
      exact mul_nonneg h3 (add_nonneg h1 h2)
    have hK4 : 4 * (Kr E * I.err) * E.B + 2 * (Kl E * I.err) = K₄ E * I.err := by
      unfold K₄
      ring
    have e2 := I.e₂0
    linarith

end Instance

end

end SigmaModel.ReferenceJetStep
