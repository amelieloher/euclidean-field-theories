module

public import SigmaModel.Proofs.Stiff.ClockRatios.Estimates

/-!
# The parts of one level for `ClockRatios`

P2:L2995–3032. The smallness of the coupling, the error of the incoming kernel, the weight and
the symmetries of the reference trial and of the kernel of its fixed ratio, the estimates of the
next level and the closeness to the Schur complement.
-/

public section

namespace SigmaModel.ClockRatios

open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact SigmaModel.ReferenceJetStep
open scoped ENNReal Matrix

/-- All the smallness conditions on the coupling which one level uses. -/
theorem exists_smallness {B E ε CLr CLj tr tj tR : ℝ} (htr : 0 < tr) (htj : 0 < tj)
    (htR : 0 < tR) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ → t ≤ tr ∧ t ≤ tj ∧ t ≤ tR ∧ t ≤ 1 / 2 ∧
      E ^ 2 * t ≤ 1 ∧ (2 * B + 1) * t ≤ ε ∧ (2 * B + 4 * CLr) * t ≤ 1 / 2 ∧
      2 * E * (1 + 4 * CLj) * t ≤ 1 := by
  obtain ⟨M, m2, mE, mε, mr, mj⟩ : ∃ M : ℝ, 2 ≤ M ∧ E ^ 2 ≤ M ∧ (2 * B + 1) / ε ≤ M ∧
      2 * (2 * B + 4 * CLr) ≤ M ∧ 2 * E * (1 + 4 * CLj) ≤ M :=
    ⟨max 2 (max (E ^ 2) (max ((2 * B + 1) / ε) (max (2 * (2 * B + 4 * CLr))
      (2 * E * (1 + 4 * CLj))))), le_max_left _ _,
      le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  have hM : 0 < M := by linarith
  refine ⟨min tr (min tj (min tR (1 / M))),
    lt_min htr (lt_min htj (lt_min htR (one_div_pos.2 hM))), fun t ht hle => ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  have small {X : ℝ} (hX : X ≤ M) : X * t ≤ 1 := by
    refine (mul_le_mul hX h4 ht.le hM.le).trans_eq ?_
    rw [mul_one_div, div_self hM.ne']
  refine ⟨h1, h2, h3, ?_, small mE, ?_, ?_, small mj⟩
  · have := small m2
    linarith
  · have h5 := small mε
    rwa [div_mul_eq_mul_div, div_le_one hε] at h5
  · have := small mr
    linarith

/-- The error of the incoming kernel: at level zero it is the hypothesis on the first kernel, and
later it is the jet of order two. -/
theorem incoming_error {d : ℕ} {T : DriftSeries d Lattice} {h B E w t : ℝ}
    (S : ScalarSeries T h B) (ht : 0 < t) (hB : 1 ≤ B) (hE : 1 ≤ E) (hw : 1 ≤ w) (hwE : w ≤ E)
    {k : ℕ} {κ : Lattice → ℝ} (haff : 0 < k → driftAffine κ = 1)
    (hzero : k = 0 → ∀ y, (T.eval t).K 0 y = laplaceForm y)
    (hfirst : k = 0 → driftStripNorm (κ - laplaceForm) h ≤ ENNReal.ofReal (t ^ (5 / 2 : ℝ)))
    (hjet : driftStripNorm (fun y => κ y - (T.eval t).K 0 y) h ≤
      ENNReal.ofReal (w * t ^ (5 / 2 : ℝ))) :
    ∃ u₂ : ℝ, 0 ≤ u₂ ∧ u₂ ≤ E * t ^ (5 / 2 : ℝ) ∧ u₂ ≤ w * t ^ (5 / 2 : ℝ) ∧
      (driftAffine κ = 1 ∨ u₂ ≤ B * t ^ (5 / 2 : ℝ)) ∧
      driftStripNorm (fun y => κ y - S.at_ t y) h ≤ ENNReal.ofReal u₂ := by
  have p5 : 0 ≤ t ^ (5 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine ⟨t ^ (5 / 2 : ℝ), p5, le_mul_of_one_le_left p5 hE, le_mul_of_one_le_left p5 hw,
      Or.inr (le_mul_of_one_le_left p5 hB), ?_⟩
    have h2 : S.at_ t = laplaceForm := by
      funext y
      have h3 := hzero hk y
      rwa [S.eval_origin] at h3
    rw [h2]
    exact hfirst hk
  · refine ⟨w * t ^ (5 / 2 : ℝ), mul_nonneg (zero_le_one.trans hw) p5,
      mul_le_mul_of_nonneg_right hwE p5, le_rfl, Or.inl (haff hk), ?_⟩
    rw [← S.eval_origin]
    exact hjet

theorem abs_driftCoupling_sub_one {α ζ B t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (h : |α| + |ζ| ≤ B) : |driftCoupling α ζ t - 1| ≤ B * t := by
  have h1 : driftCoupling α ζ t - 1 = α * t + ζ * t ^ 2 := by
    rw [driftCoupling]
    ring
  have h2 : t ^ 2 ≤ t := by
    rw [sq]
    exact mul_le_of_le_one_left ht.le ht1
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg (sq_nonneg t)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h ht.le

/-- The weight and the symmetries of the form of the reference trial. -/
theorem trial_form {d : ℕ} {T : DriftSeries d Lattice} {h B c ρ u : ℝ}
    (S : ScalarSeries T h B) (hh : 0 ≤ h) (hc : h ≤ c) (hu : |u| ≤ 1) {N N' : Lattice → ℝ}
    (hN : Summable fun x => |N x| * Real.exp (2 * c * euclNorm x))
    (hN' : Summable fun x => |N' x| * Real.exp (2 * c * euclNorm x))
    (sN : ∀ x, N (quarterTurn x) = N x ∧ N (swapAxes x) = N x)
    (sN' : ∀ x, N' (quarterTurn x) = N' x ∧ N' (swapAxes x) = N' x)
    {W : Lattice → ℝ} (hW : W = fun y => ρ * S.at_ u y + N y - N' y) :
    (Summable fun x => |W x| * Real.exp (h * stepNorm x)) ∧
      ∀ x, W (quarterTurn x) = W x ∧ W (swapAxes x) = W x := by
  subst W
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · have h1 := (S.strip_at hu).summable.mul_left |ρ|
    have h2 := weighted_predicted hh hc hN
    have h3 := weighted_predicted hh hc hN'
    refine ((h1.add h2).add h3).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← mul_assoc, ← abs_mul, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  · simp only [(S.turn_at _ x).1, (sN x).1, (sN' x).1]
  · simp only [(S.turn_at _ x).2, (sN x).2, (sN' x).2]

/-- The weight, the total and the symmetries of the kernel of the fixed ratio. -/
theorem lifted_kernel {d : ℕ} (hd : 0 < d) {g' : Grid} (hg : g'.Legal) (D : ConditionalData g' d)
    {h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 < θ)
    (hsym : ReferenceSymmetry D.tests.τ (D.output θ))
    {K : Matrix (Site g'.coarse g'.coarse) (Site g'.coarse g'.coarse) ℝ}
    (hK : IsScalarHessian (n := d + 1) (X := Site g'.coarse g'.coarse) (D.output θ) K)
    (hrow : ∀ Y, ∑ Z, K Y Z = 0) {W κ : Lattice → ℝ}
    (hW : Summable fun x => |W x| * Real.exp (h * stepNorm x))
    (hWs : ∀ x, W (quarterTurn x) = W x ∧ W (swapAxes x) = W x)
    (hκ : ∀ y, referenceLift g'.coarse W (θ • K) y / θ = κ y)
    (hfold : K = planeFold g'.coarse (convKer κ)) :
    (Summable fun x => |κ x| * Real.exp (h * stepNorm x)) ∧ ∑' x, κ x = 0 ∧
      ∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x := by
  have hs3 : 3 ≤ g'.coarse := hg.1
  have : NeZero g'.coarse := ⟨by omega⟩
  have hsum : Summable fun x => |κ x| * Real.exp (h * stepNorm x) := by
    refine ((summable_referenceLift hW (θ • K)).div_const θ).congr fun x => ?_
    rw [← hκ, abs_div, abs_of_pos hθ, div_mul_eq_mul_div]
  refine ⟨hsum, ?_, fun x => ?_⟩
  · have habs : Summable κ := by
      refine Summable.of_abs (hsum.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_)
      exact le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg hh (Nat.cast_nonneg _)))
    rw [← sum_planeFold (s := g'.coarse) habs, ← hfold]
    exact hrow 0
  · obtain ⟨o1, o2⟩ := output_symmetric hd D θ hsym hK
    have h1 := referenceLift_sym hs3 hWs (D := θ • K)
      (fun x y => congrArg (θ * ·) (o1 x y)) (fun x y => congrArg (θ * ·) (o2 x y)) x
    simp only [← hκ, h1.1, h1.2, and_self]

/-- The reference bound and the jet errors of the next level, from the estimates of the jet step
and the recurrence of the weights. -/
theorem next_level {d : ℕ} (r : ClockRules d) {R : ℕ} [NeZero R]
    {U : Config (Site R R) (d + 1) → ℝ} {k : ℕ} {B C CL t θ b u₂ : ℝ}
    (S : ScalarSeries (r.T (k + 1)) r.h B) (hS : S.k 0 = r.κ₀ (k + 1))
    (hF : IsForm r.F (r.κ₀ (k + 1))) (hh₁ : r.h₁ = r.h) (he : ∀ m, 1 ≤ r.e m)
    (ht : 0 < t) (hθ : 0 < θ) (hu : t / θ = (θ * b)⁻¹) (hlow : t / 2 ≤ t / θ)
    (hup : t / θ ≤ 1) (hu₂ : 0 ≤ u₂) (hCL : 0 ≤ CL) (hCLC : CL ≤ C)
    (hCLr : 2 * B + 1 ≤ r.CL)
    (hsmall : u₂ / 4 + CL * (t * (r.e 4 * t ^ (3 / 2 : ℝ)) +
      t ^ 2 * (r.e 6 * t ^ (1 / 2 : ℝ)) + t ^ (5 / 2 : ℝ)) ≤ t / 2)
    (r2 : u₂ / 4 + C * (t * (r.e 4 * t ^ (3 / 2 : ℝ)) + t ^ 2 * (r.e 6 * t ^ (1 / 2 : ℝ)) +
      t ^ (5 / 2 : ℝ)) ≤ r.e 2 * (t / θ) ^ (5 / 2 : ℝ))
    (r4 : r.e 4 * t ^ (3 / 2 : ℝ) / 4 + C * (u₂ + t * (r.e 6 * t ^ (1 / 2 : ℝ)) +
      t ^ (3 / 2 : ℝ)) ≤ r.e 4 * (t / θ) ^ (3 / 2 : ℝ))
    (r6 : r.e 6 * t ^ (1 / 2 : ℝ) / 4 + C * (u₂ + r.e 4 * t ^ (3 / 2 : ℝ) +
      t ^ (1 / 2 : ℝ)) ≤ r.e 6 * (t / θ) ^ (1 / 2 : ℝ))
    {κ : Lattice → ℝ} (hsum : Summable fun x => |κ x| * Real.exp (r.h * stepNorm x))
    (hz : ∑' x, κ x = 0) (hsym : ∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x)
    (h2 : driftStripNorm (fun y => κ y - ((r.T (k + 1)).eval (t / θ)).K 0 y) r.h ≤
      ENNReal.ofReal (u₂ / 4 + CL * (t * (r.e 4 * t ^ (3 / 2 : ℝ)) +
        t ^ 2 * (r.e 6 * t ^ (1 / 2 : ℝ)) + t ^ (5 / 2 : ℝ))))
    (h4 : driftTensorNorm (fun x y => siteDist x y) r.h
      (poleJet U - (((r.T (k + 1)).eval (t / θ)).fold (Periods.square R R)).F) ≤
      ENNReal.ofReal (r.e 4 * t ^ (3 / 2 : ℝ) / 4 +
        CL * (u₂ + t * (r.e 6 * t ^ (1 / 2 : ℝ)) + t ^ (3 / 2 : ℝ))))
    (h6 : driftTensorNorm (fun x y => siteDist x y) r.h
      (poleJet U - (((r.T (k + 1)).eval (t / θ)).fold (Periods.square R R)).G) ≤
      ENNReal.ofReal (r.e 6 * t ^ (1 / 2 : ℝ) / 4 +
        CL * (u₂ + r.e 4 * t ^ (3 / 2 : ℝ) + t ^ (1 / 2 : ℝ)))) :
    ReferenceBound r.F r.h r.CL (θ * b) κ (r.κ₀ (k + 1)) ∧ r.Jets (k + 1) (θ * b) U κ := by
  have hu0 : 0 < t / θ := div_pos ht hθ
  have p3 : 0 ≤ t ^ (3 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have p1 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have p5 : 0 ≤ t ^ (5 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have h40 : 0 ≤ r.e 4 * t ^ (3 / 2 : ℝ) := mul_nonneg (zero_le_one.trans (he 4)) p3
  have h60 : 0 ≤ r.e 6 * t ^ (1 / 2 : ℝ) := mul_nonneg (zero_le_one.trans (he 6)) p1
  have s2 : 0 ≤ t * (r.e 4 * t ^ (3 / 2 : ℝ)) + t ^ 2 * (r.e 6 * t ^ (1 / 2 : ℝ)) +
      t ^ (5 / 2 : ℝ) :=
    add_nonneg (add_nonneg (mul_nonneg ht.le h40) (mul_nonneg (sq_nonneg _) h60)) p5
  have mono {X : ℝ} (hX : 0 ≤ X) : CL * X ≤ C * X := mul_le_mul_of_nonneg_right hCLC hX
  constructor
  · refine reference_bound S (by rw [abs_of_pos hu0]; exact hup) hS hF hsum hz hsym
      (add_nonneg (div_nonneg hu₂ zero_le_four) (mul_nonneg hCL s2))
      (by rwa [← S.eval_origin]) ?_
    rw [abs_of_pos hu0, div_eq_mul_inv r.CL, ← hu]
    have := mul_le_mul_of_nonneg_right hCLr hu0.le
    linarith
  · unfold ClockRules.Jets
    rw [hh₁, ← hu]
    refine ⟨?_, ?_, ?_⟩
    · exact h2.trans (ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (mono s2)).trans r2))
    · refine h4.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ r4))
      exact add_le_add le_rfl (mono (add_nonneg (add_nonneg hu₂ (mul_nonneg ht.le h60)) p3))
    · refine h6.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ r6))
      exact add_le_add le_rfl (mono (add_nonneg (add_nonneg hu₂ h40) p1))

/-- The new form is near the Schur complement along every decaying inverse, since the inverse of
the incoming form on the ordinary grid is unique. -/
theorem schurClose_of {d : ℕ} (r : ClockRules d) (hφ : IsBump r.φ) (hh : 0 < r.h) {g' : Grid}
    (hg : g'.Legal) (hr : g'.remainder = 0) (hL : 8 ≤ g'.L) {L : ℕ} [NeZero L] (hgL : g'.L = L)
    {κ κ' : Lattice → ℝ} (hκ : Summable fun x => |κ x| * Real.exp (r.h * stepNorm x))
    {C : Lattice → Lattice → ℝ} (hC : (ordinaryGrid r.φ L).IsCovariance κ C) {b θ : ℝ}
    (hn : driftStripNorm (fun y => θ * κ' y - (ordinaryGrid r.φ L).nextForm C y) r.h ≤
      ENNReal.ofReal (r.CL / b)) :
    r.SchurClose g' b θ κ κ' := by
  subst L
  intro Cl a Bc ha hi hbd
  have hsabs : Summable fun x => |κ x| :=
    hκ.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg _)))
  have hschur (y : Lattice) :
      LiftSchur g' r.φ Cl 0 y = (ordinaryGrid r.φ g'.L).nextForm C y :=
    liftSchur_eq hφ hg hr hL hsabs hC ha hi hbd y
  simp only [hschur]
  exact hn

end SigmaModel.ClockRatios
