module

public import SigmaModel.Proofs.Lift.Edge.Chart
public import SigmaModel.Proofs.Lift.Edge.Polynomial
public import SigmaModel.Proofs.Lift.Edge.Radial
public import SigmaModel.Proofs.Lift.Velocity.Polynomial
public import SigmaModel.Proofs.Lift.FlatCost.MeanBranch

/-! Correction coefficient estimates from L4022–L4048 for LiftOneEdge. -/

public section

open scoped Matrix

namespace SigmaModel.LiftEdge

open LiftOneProof Tools LiftFlat

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    {H : Patch D X i} (R : Receiver H)

theorem Receiver.source_dist (j : AuxCoarse D) :
    L * H.B.dist 0 j ≤ (liftAux L D.strength).liftParentDist D.grid 0
      (auxAnchor D X i R.x) j + L := by
  have h := LiftChordProof.parentDist_lower (liftAux L D.strength) H.lawful 0 H.auxCoarse
    (auxAnchor D X i R.x) j
  rw [H.side_eq] at h
  change H.B.dist (D.chart.parent (auxAnchor D X i R.x)) j * L ≤ _ at h
  rw [H.aux_parent] at h
  linarith

/-- The leading coefficient has the clipped chord factor and exponential receiving distance. -/
theorem Receiver.leading_bound (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (j : AuxCoarse D) (P : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
    (hd : P.totalDegree ≤ 1)
    (hP : Real.exp (4 * a * (liftAux L D.strength).liftParentDist D.grid 0
      (auxAnchor D X i R.x) j) * liftPolyNorm (D.polyWeight (4 * a) j) P ≤ M) :
    |D.evalCommon P R.coords| ≤
      M * coordConstant a L * Real.exp (6 * a * L) * R.weight a *
        Real.exp (-2 * a * H.B.dist 0 j) := by
  let d := H.B.dist 0 j
  let r := (liftAux L D.strength).liftParentDist D.grid 0 (auxAnchor D X i R.x) j
  let C := coordConstant a L * Real.exp (2 * a * L) * R.weight a *
    Real.exp (2 * a * L * d)
  have hd0 : 0 ≤ d := dist_nonneg _ _ _
  have hr : 0 ≤ r := parentDist_nonneg _ _ _ _ _
  have hz := R.weight_one a
  have hC : 1 ≤ C := by
    unfold C
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (coordConstant_one ha L)
          (Real.one_le_exp (by positivity))) hz) (Real.one_le_exp (by positivity))
  have he := eval_bound P (Sum.elim R.coords.2 R.coords.1) (D.polyWeight (4 * a) j)
    hC (fun k => zero_le_one.trans (LiftVelocity.weight_one_le D _ (by positivity) j k))
    (R.coords_weight a ha j) 1 hd
  rw [pow_one] at he
  have hp : liftPolyNorm (D.polyWeight (4 * a) j) P ≤ M * Real.exp (-4 * a * r) := by
    have h := mul_le_mul_of_nonneg_right hP (Real.exp_nonneg (-4 * a * r))
    rw [mul_comm (Real.exp (4 * a * r)) _, mul_assoc, ← Real.exp_add,
      show 4 * a * r + -4 * a * r = 0 by ring, Real.exp_zero, mul_one] at h
    exact h
  have hdist := R.source_dist j
  have hL : 1 ≤ (L : ℝ) := H.side
  have hrate : 2 * a * L * d - 4 * a * r ≤ 4 * a * L - 2 * a * d := by
    nlinarith [mul_le_mul_of_nonneg_left hdist (show 0 ≤ 4 * a by positivity),
      mul_nonneg (mul_nonneg ha.le hd0) (sub_nonneg.mpr hL)]
  calc
    _ ≤ C * liftPolyNorm (D.polyWeight (4 * a) j) P := he
    _ ≤ C * (M * Real.exp (-4 * a * r)) :=
      mul_le_mul_of_nonneg_left hp (zero_le_one.trans hC)
    _ = M * coordConstant a L * Real.exp (2 * a * L) * R.weight a *
        Real.exp (2 * a * L * d - 4 * a * r) := by
      unfold C
      rw [sub_eq_add_neg, Real.exp_add, show -(4 * a * r) = -4 * a * r by ring]
      ring
    _ ≤ M * coordConstant a L * Real.exp (2 * a * L) * R.weight a *
        Real.exp (4 * a * L - 2 * a * d) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate)
        (by have := coordConstant_one ha L; positivity)
    _ = _ := by
      change _ = M * coordConstant a L * Real.exp (6 * a * L) * R.weight a *
        Real.exp (-2 * a * d)
      rw [sub_eq_add_neg, Real.exp_add,
        show 6 * a * L = 2 * a * L + 4 * a * L by ring, Real.exp_add,
        show -(2 * a * d) = -2 * a * d by ring]
      ring

theorem Receiver.quadratic_bound (a M : ℝ) (ha : 0 < a) (j : AuxCoarse D)
    (P : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ) (hd : P.totalDegree ≤ 2)
    (hP : Real.exp (4 * a * (liftAux L D.strength).liftParentDist D.grid 0
      (auxAnchor D X i R.x) j) * liftPolyNorm (D.polyWeight (4 * a) j) P ≤ M) :
    |D.evalCommon P R.coords| ≤ M * H.s ^ 110 := by
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hw k := LiftVelocity.weight_one_le D (4 * a) (by positivity) j k
  have hp := R.coords_box
  change ‖R.coords.1‖ ≤ H.s ^ 45 ∧ ‖R.coords.2‖ ≤ H.s ^ (55 : ℝ) at hp
  rw [show (55 : ℝ) = (55 : ℕ) by norm_num, Real.rpow_natCast] at hp
  have hv (k : D.InputCoord ⊕ D.OutputCoord) :
      |Sum.elim R.coords.2 R.coords.1 k| ≤ H.s ^ 55 * D.polyWeight (4 * a) j k := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (hw k))
    cases k with
    | inl k => exact (norm_le_pi_norm _ k).trans hp.2
    | inr k => exact (norm_le_pi_norm _ k).trans (hp.1.trans
        (pow_le_pow_right₀ hs (by decide)))
  have he := eval_bound P _ _ (one_le_pow₀ hs) (fun k => zero_le_one.trans (hw k)) hv 2 hd
  have hnorm := LiftFlat.polyNorm_nonneg _ (fun k => zero_le_one.trans (hw k)) P
  have hle : liftPolyNorm (D.polyWeight (4 * a) j) P ≤ M := by
    exact (le_mul_of_one_le_left hnorm (Real.one_le_exp
      (mul_nonneg (by positivity) (parentDist_nonneg _ _ _ _ _)))).trans hP
  exact he.trans (by rw [← pow_mul]; simpa [mul_comm] using
    mul_le_mul_of_nonneg_left hle (pow_nonneg (by positivity : 0 ≤ H.s) 110))

/-- The higher powers of the noise are retained separately from the leading coefficient. -/
theorem Receiver.entry_bound (a M K : ℝ) (e : ℕ) (ha : 0 < a) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hg : spinNoise D.strength ≤ 1) (τ : Bg.RotPlane n)
    (α : LiftLabel (AuxCoarse D) n)
    (P₁ P₂ : LiftLabel (AuxFine D) n → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
    (hd : ∀ x, (P₁ x).totalDegree ≤ 1 ∧ (P₂ x).totalDegree ≤ 2)
    (hP : (∑ x, Real.exp (4 * a * (liftAux L D.strength).liftParentDist D.grid 0 x.1 α.1) *
      (liftPolyNorm (D.polyWeight (4 * a) α.1) (P₁ x) +
        liftPolyNorm (D.polyWeight (4 * a) α.1) (P₂ x))) ≤ M)
    (hj : ∀ x, LiftJetLe 2 (D.commonBox 55) (K * spinNoise D.strength ^ 3 * H.s ^ e)
      (fun p => let v := D.commonRead R.pole p
        D.uncutCorrection v.1 v.2 x α - spinNoise D.strength * D.evalCommon (P₁ x) p -
          spinNoise D.strength ^ 2 * D.evalCommon (P₂ x) p)) :
    |D.uncutCorrection R.Q R.W (auxAnchor D X i R.x, τ) α| ≤
      spinNoise D.strength * (M * coordConstant a L * Real.exp (6 * a * L)) *
        R.weight a * Real.exp (-2 * a * H.B.dist 0 α.1) +
      spinNoise D.strength ^ 2 * ((M + K) * H.s ^ max 110 e) := by
  let x : LiftLabel (AuxFine D) n := (auxAnchor D X i R.x, τ)
  let w := D.polyWeight (4 * a) α.1
  let g := spinNoise D.strength
  have hg0 : 0 ≤ g := by unfold g spinNoise; positivity
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hw (k) : 0 ≤ w k := zero_le_one.trans
    (LiftVelocity.weight_one_le D _ (by positivity) α.1 k)
  have hnn (P : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ) :=
    LiftFlat.polyNorm_nonneg w hw P
  have hterm := (Finset.single_le_sum
    (f := fun x : LiftLabel (AuxFine D) n =>
      Real.exp (4 * a * (liftAux L D.strength).liftParentDist D.grid 0 x.1 α.1) *
        (liftPolyNorm w (P₁ x) + liftPolyNorm w (P₂ x)))
    (fun y _ => mul_nonneg (Real.exp_nonneg _) (add_nonneg (hnn _) (hnn _)))
    (Finset.mem_univ x)).trans hP
  have hp₁ := R.leading_bound a M ha hM α.1 (P₁ x) (hd x).1
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hnn (P₂ x)))
      (Real.exp_nonneg _)).trans hterm)
  have hp₂ := R.quadratic_bound a M ha α.1 (P₂ x) (hd x).2
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hnn (P₁ x)))
      (Real.exp_nonneg _)).trans hterm)
  have he := (hj x).2 0 (by decide) R.coords R.coords_box
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, R.common_read] at he
  change |D.uncutCorrection R.Q R.W x α - g * D.evalCommon (P₁ x) R.coords -
    g ^ 2 * D.evalCommon (P₂ x) R.coords| ≤ K * g ^ 3 * H.s ^ e at he
  have hn₁ : |g * D.evalCommon (P₁ x) R.coords| ≤
      g * (M * coordConstant a L * Real.exp (6 * a * L) * R.weight a *
        Real.exp (-2 * a * H.B.dist 0 α.1)) := by
    rw [abs_mul, abs_of_nonneg hg0]
    exact mul_le_mul_of_nonneg_left hp₁ hg0
  have hn₂ : |g ^ 2 * D.evalCommon (P₂ x) R.coords| ≤ g ^ 2 * (M * H.s ^ 110) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
    exact mul_le_mul_of_nonneg_left hp₂ (sq_nonneg _)
  have hE : K * g ^ 3 * H.s ^ e ≤ g ^ 2 * (K * H.s ^ max 110 e) := by
    calc
      _ = g ^ 2 * (K * g * H.s ^ e) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg g)
        have hh := pow_le_pow_right₀ hs (le_max_right 110 e)
        calc
          _ ≤ K * 1 * H.s ^ e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hK) (by positivity)
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hh hK
  have hM' : g ^ 2 * (M * H.s ^ 110) ≤ g ^ 2 * (M * H.s ^ max 110 e) := by
    gcongr
    exact le_max_left _ _
  change |D.uncutCorrection R.Q R.W x α| ≤ _
  calc
    _ ≤ |D.uncutCorrection R.Q R.W x α - g * D.evalCommon (P₁ x) R.coords -
        g ^ 2 * D.evalCommon (P₂ x) R.coords| +
        |g ^ 2 * D.evalCommon (P₂ x) R.coords| + |g * D.evalCommon (P₁ x) R.coords| := by
      calc
        _ ≤ |D.uncutCorrection R.Q R.W x α - g * D.evalCommon (P₁ x) R.coords| +
            |g * D.evalCommon (P₁ x) R.coords| := by
          simpa only [sub_add_cancel] using abs_add_le
            (D.uncutCorrection R.Q R.W x α - g * D.evalCommon (P₁ x) R.coords)
            (g * D.evalCommon (P₁ x) R.coords)
        _ ≤ _ := by
          gcongr
          have h := abs_add_le
            (D.uncutCorrection R.Q R.W x α - g * D.evalCommon (P₁ x) R.coords -
              g ^ 2 * D.evalCommon (P₂ x) R.coords)
            (g ^ 2 * D.evalCommon (P₂ x) R.coords)
          rw [sub_add_cancel] at h
          exact h
    _ ≤ _ := by
      nlinarith only [he, hn₁, hn₂, hE, hM']

/-- Polynomial diameter bound for the auxiliary coarse torus. -/
theorem aux_dist_bound (b : ℝ) (hs : 1 ≤ Real.log b) (j : (liftAux L b).Grp 1) :
    ((liftAux L b).per 1).dist 0 j ≤ 4 * Real.log b ^ 40 := by
  let U := (liftAux L b).per 1
  let v := U.lift j
  let m := liftAuxSide b
  have hside : (m : ℝ) ≤ 2 * Real.log b ^ 40 := by
    have h := (Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hs) 40)).le
    have h' := one_le_pow₀ hs (n := 40)
    unfold m liftAuxSide
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith)
  have hc (k : Fin 2) : |v k| ≤ m := by
    fin_cases k
    · have hh := ZMod.valMinAbs_mem_Ioc j.1
      have h₁ : -(m : ℤ) < j.1.valMinAbs * 2 := by simpa [towerSide, m] using hh.1
      have h₂ : j.1.valMinAbs * 2 ≤ (m : ℤ) := by simpa [towerSide, m] using hh.2
      change |j.1.valMinAbs| ≤ (m : ℤ)
      rw [abs_le]
      omega
    · have hh := ZMod.valMinAbs_mem_Ioc j.2
      have h₁ : -(m : ℤ) < j.2.valMinAbs * 2 := by simpa [towerSide, m] using hh.1
      have h₂ : j.2.valMinAbs * 2 ≤ (m : ℤ) := by simpa [towerSide, m] using hh.2
      change |j.2.valMinAbs| ≤ (m : ℤ)
      rw [abs_le]
      omega
  have hnorm : (stepNorm v : ℝ) ≤ 2 * m := by
    simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    have h₀ : |(v 0 : ℝ)| ≤ m := by exact_mod_cast hc 0
    have h₁ : |(v 1 : ℝ)| ≤ m := by exact_mod_cast hc 1
    linarith
  calc
    _ ≤ euclNorm v := ObsTorus.dist_le U (by simp [v, U.proj_lift])
    _ ≤ stepNorm v := ObsLoads.euclNorm_le_stepNorm _
    _ ≤ _ := by linarith

/-- The auxiliary torus has polynomially bounded unweighted moments. -/
theorem aux_moment (b : ℝ) (hs : 1 ≤ Real.log b) :
    ∑ j : (liftAux L b).Grp 1, (1 + ((liftAux L b).per 1).dist 0 j) ^ 11 ≤
      (4 * 5 ^ (11 : ℕ) : ℝ) * Real.log b ^ 520 := by
  let s := Real.log b
  have hs40 : 1 ≤ s ^ 40 := one_le_pow₀ hs
  have hcard := (LiftFlat.auxiliary_card (L := L) hs).2
  calc
    _ ≤ ∑ _ : (liftAux L b).Grp 1, (5 * s ^ 40) ^ 11 := by
      apply Finset.sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (by linarith [dist_nonneg ((liftAux L b).per 1) 0 j])
      linarith [aux_dist_bound (L := L) b hs j]
    _ = (Fintype.card ((liftAux L b).Grp 1) : ℝ) * (5 * s ^ 40) ^ 11 := by simp
    _ ≤ (4 * s ^ 80) * (5 * s ^ 40) ^ 11 :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul]
      change 4 * s ^ 80 * (5 ^ 11 * s ^ 440) = (4 * 5 ^ 11 : ℝ) * s ^ 520
      rw [show 520 = 80 + 440 by decide, pow_add]
      ring

/-- Sum of the weighted entries of a correction row. The accuracy-dependent
error is absorbed at the threshold, while the leading constant is fixed. -/
theorem Receiver.row_moment (a M K C : ℝ) (e : ℕ) (ha : 0 < a) (hM : 0 ≤ M)
    (hK : 0 ≤ K)
    (hmass : ∑ j : AuxCoarse D, Real.exp (-2 * a * H.B.dist 0 j) *
      (1 + H.B.dist 0 j) ^ 11 ≤ C)
    (hsmall : spinNoise D.strength * ((M + K) * (4 * 5 ^ (11 : ℕ))) *
      H.s ^ (max 110 e + 520) ≤ 1)
    (τ : Bg.RotPlane n)
    (hentry : ∀ α : LiftLabel (AuxCoarse D) n,
      |D.uncutCorrection R.Q R.W (auxAnchor D X i R.x, τ) α| ≤
        spinNoise D.strength * (M * coordConstant a L * Real.exp (6 * a * L)) *
          R.weight a * Real.exp (-2 * a * H.B.dist 0 α.1) +
        spinNoise D.strength ^ 2 * ((M + K) * H.s ^ max 110 e)) :
    ∑ α : LiftLabel (AuxCoarse D) n,
        |D.uncutCorrection R.Q R.W (auxAnchor D X i R.x, τ) α| *
          (1 + H.B.dist 0 α.1) ^ 11 ≤
      (Fintype.card (Bg.RotPlane n) : ℝ) *
        (spinNoise D.strength * R.weight a *
          (M * coordConstant a L * Real.exp (6 * a * L) * C + 1)) := by
  let g := spinNoise D.strength
  let B := M * coordConstant a L * Real.exp (6 * a * L)
  let E := g ^ 2 * ((M + K) * H.s ^ max 110 e)
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hg : 0 ≤ g := by dsimp [g, spinNoise]; positivity
  have hz : 1 ≤ R.weight a := R.weight_one a
  have hB : 0 ≤ B := by dsimp [B]; have := coordConstant_one ha L; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have he : E * ((4 * 5 ^ (11 : ℕ) : ℝ) * H.s ^ 520) ≤ g * R.weight a := by
    calc
      _ = g * (g * ((M + K) * (4 * 5 ^ (11 : ℕ))) * H.s ^ (max 110 e + 520)) := by
        dsimp [E]
        rw [pow_add]
        ring
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left hsmall hg
      _ ≤ _ := mul_le_mul_of_nonneg_left hz hg
  have hsum : ∑ j : AuxCoarse D, (g * B * R.weight a *
      Real.exp (-2 * a * H.B.dist 0 j) + E) * (1 + H.B.dist 0 j) ^ 11 ≤
      g * R.weight a * (B * C + 1) := by
    simp_rw [add_mul, mul_assoc (g * B * R.weight a), Finset.sum_add_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left hmass
      (mul_nonneg (mul_nonneg hg hB) (zero_le_one.trans hz))
    have h₂ := mul_le_mul_of_nonneg_left (aux_moment (L := L) D.strength hs) hE
    change E * (∑ j : AuxCoarse D, (1 + H.B.dist 0 j) ^ 11) ≤
      E * ((4 * 5 ^ (11 : ℕ) : ℝ) * H.s ^ 520) at h₂
    nlinarith only [h₁, h₂, he]
  calc
    _ ≤ ∑ α : LiftLabel (AuxCoarse D) n,
        (g * B * R.weight a * Real.exp (-2 * a * H.B.dist 0 α.1) + E) *
          (1 + H.B.dist 0 α.1) ^ 11 :=
      Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (hentry α)
        (pow_nonneg (by linarith [dist_nonneg H.B 0 α.1]) _)
    _ = (Fintype.card (Bg.RotPlane n) : ℝ) * ∑ j : AuxCoarse D,
        (g * B * R.weight a * Real.exp (-2 * a * H.B.dist 0 j) + E) *
          (1 + H.B.dist 0 j) ^ 11 := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

end SigmaModel.LiftEdge
