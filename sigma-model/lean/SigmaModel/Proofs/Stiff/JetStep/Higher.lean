module

public import SigmaModel.Proofs.Stiff.JetStep.Conclusions

/-!
# Orders four and six

For `ReferenceJetStep` (P2:L3009–3023). The higher coefficients of the next reference are
bounded at the output rate by the period estimate at two fixed couplings. The errors of the
two higher tensors then follow from the finite Ward identity, the contraction of the
diagonal term and the correction bounds.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Compact

namespace Instance

variable {φ : ℝ → ℝ} {F : FormClass} {d L : ℕ} [NeZero L] {E : Setting φ F d L}
  (I : Instance E)

/-- The bound for the higher coefficients of the next reference. -/
@[expose] def N₀ (E : Setting φ F d L) : ℝ :=
  2 * (2 * E.CL + 2 * E.CP) * (1 + 2 / (E.ts / 8))

theorem N₀_nonneg (E : Setting φ F d L) : 0 ≤ N₀ E := by
  have := E.hCL
  have := E.hCP
  have := E.ts_pos
  unfold N₀
  positivity

/-- The two equations for the next higher coefficients at one small coupling. -/
private theorem at_coupling {t : ℝ} (ht : 0 < t) (hts : t ≤ E.ts) :
    let r := driftCoupling (I.α I.i) (I.ζ I.i) t
    let R := ((I.T I.i).eval t).fold (Periods.square (L * I.s) (L * I.s))
    let P := Periods.square I.s I.s
    let G₀ := driftFoldTensor P ((I.T (I.i + 1)).F 0)
    let G₁ := driftFoldTensor P ((I.T (I.i + 1)).F 1)
    (7 / 8 ≤ r ∧ r ≤ 9 / 8) ∧
    TensorLe (driftFiniteMap (stepAverage φ L I.s) R t 4) E.ρ (2 * E.CL) ∧
    TensorLe (driftFiniteMap (stepAverage φ L I.s) R t 6) E.ρ E.CL ∧
    TensorLe (driftFiniteMap (stepAverage φ L I.s) R t 4 -
      fun J w => r * (G₀ J w + t / r * G₁ J w)) E.ρ (2 * E.CP) ∧
    TensorLe (driftFiniteMap (stepAverage φ L I.s) R t 6 -
      fun J w => r * driftFoldTensor P (I.T (I.i + 1)).G J w) E.ρ (2 * E.CP) := by
  intro r R P G₀ G₁
  have hB := E.hB
  have ht1 : t ≤ 1 := hts.trans (E.ts_eighth.trans (by norm_num))
  have habs : |t| = t := abs_of_pos ht
  have habs1 : |t| ≤ 1 := habs.trans_le ht1
  have hr : |r - 1| ≤ 1 / 8 := by
    have h2 : r - 1 = I.α I.i * t + I.ζ I.i * t ^ 2 := by
      unfold r driftCoupling
      ring
    have h3 : t ^ 2 ≤ t := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (I.ζ I.i))
    have h5 := mul_le_mul_of_nonneg_right (I.coef I.i) ht.le
    have h6 := mul_le_mul_of_nonneg_left hts (show (0 : ℝ) ≤ E.B + 1 by linarith)
    have h7 := E.ts_coupling
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, habs, abs_of_nonneg (sq_nonneg t)]
    linarith
  have hr' : 7 / 8 ≤ r ∧ r ≤ 9 / 8 := by
    have := abs_le.mp hr
    constructor <;> linarith [this.1, this.2]
  have hε : 2 * E.B * |t| ≤ E.ε := by
    rw [habs]
    exact (mul_le_mul_of_nonneg_left hts (by linarith)).trans E.ts_B
  have hsc : IsDriftScalar F E.h E.ε (I.S.at_ t) :=
    I.S.isScalar (I.S_zero ▸ I.form I.i) E.hh.le E.h_le_H habs1 hε
  have hR : FiniteInput R E.h' (refMass E.H E.B + 1) := by
    have h := ref_input (s := L * I.s) E.H_pos hB.le (I.loc I.i) (I.size I.i) E.h'_le_H habs1
    have hM := refMass_nonneg E.H hB.le
    exact ⟨h.boundF.mono hM le_rfl (by linarith), h.boundG.mono hM le_rfl (by linarith),
      h.multiF, h.multiG, h.transF, h.transG⟩
  have hRK : R.K = planeFold (L * I.s) (convKer (I.S.at_ t)) := by
    change planeFold (L * I.s) ((I.T I.i).eval t).K = _
    rw [I.S.eval_eq]
  have zeroK : MatrixLe (Matrix.of R.K - Matrix.of R.K) E.h' 0 := by
    intro x y
    simp
  have zero {m : ℕ} (A : DriftTensor d (Site (L * I.s) (L * I.s)) m) :
      TensorLe (A - A) E.h' 0 := by
    intro J w _
    simp
  have hsize (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) :
      TensorLe (driftFiniteCorrections (stepAverage φ L I.s) R m).1 E.ρ E.CL ∧
      TensorLe (driftFiniteCorrections (stepAverage φ L I.s) R m).2 E.ρ E.CL := by
    have h := correction_bounds (Q := stepAverage φ L I.s) (h := E.h) (h' := E.h')
      (B := refMass E.H E.B + 1) (c := E.cL) (C := E.CL) E.h'_pos E.h'_le_h E.cL_nonneg
      E.hCL.le (E.lip _ _ hsc hsc I.s I.hs) hRK hRK hR hR le_rfl le_rfl le_rfl zeroK
      (zero R.F) (zero R.G) m hm
    exact ⟨h.size₁.mono E.hCL.le E.ρ_le_cL le_rfl, h.size₂.mono E.hCL.le E.ρ_le_cL le_rfl⟩
  have hf := finiteMap_high (stepAverage φ L I.s) R t I.row_ne hR.multiF hR.multiG
  have h4 := hsize 4 (Or.inr (Or.inl rfl))
  have h6 := hsize 6 (Or.inr (Or.inr rfl))
  have hper (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) :
      TensorLe (fun J w => driftFiniteMap (stepAverage φ L I.s) R t m J w -
        r * (((I.T (I.i + 1)).eval (t / r)).fold P).entry m J w) E.ρ (2 * E.CP) := by
    have h := (E.period I.κ₀ I.polys I.T I.M I.α I.ζ
      (fun i => ⟨I.form i, I.size i, I.coef i, I.loc i⟩) I.traj I.i I.s I.hs m hm t ht
      (hts.trans E.ts_P)).2
    have h0 : 0 ≤ 2 * E.CP := by
      have := E.hCP
      positivity
    refine (tensorLe_of_periods E.cP_nonneg h0 (h.trans (ENNReal.ofReal_le_ofReal ?_))).mono h0
      E.ρ_le_cP le_rfl
    have h1 : t ^ (4 - m / 2) ≤ 1 := pow_le_one₀ ht.le ht1
    have h2 : t * Real.exp (-E.cP * I.s) ≤ 1 := by
      have h3 : Real.exp (-E.cP * I.s) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg E.cP_nonneg (Nat.cast_nonneg _))
      exact (mul_le_mul ht1 h3 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) E.hCP.le
  refine ⟨hr', ?_, ?_, ?_, ?_⟩
  · have h : driftFiniteMap (stepAverage φ L I.s) R t 4 =
        (driftFiniteCorrections (stepAverage φ L I.s) R 4).1 +
          fun J w => t * (driftFiniteCorrections (stepAverage φ L I.s) R 4).2 J w := by
      funext J w
      exact hf.1 J w
    rw [h]
    refine (h4.1.add (h4.2.smul t)).mono ?_ le_rfl ?_
    · exact add_nonneg E.hCL.le (mul_nonneg (abs_nonneg _) E.hCL.le)
    · have := mul_le_mul_of_nonneg_right habs1 E.hCL.le
      linarith
  · have h : driftFiniteMap (stepAverage φ L I.s) R t 6 =
        (driftFiniteCorrections (stepAverage φ L I.s) R 6).2 := by
      funext J w
      exact hf.2 J w
    rw [h]
    exact h6.2
  · intro J w hw
    have h := hper 4 (Or.inr (Or.inl rfl)) J w hw
    have he : (((I.T (I.i + 1)).eval (t / r)).fold P).F J w =
        G₀ J w + t / r * G₁ J w :=
      congrFun (congrFun (eval_fold_F E.H_pos (I.loc (I.i + 1)) (t / r)) J) w
    simp only [DriftTensors.entry, he] at h
    exact h
  · intro J w hw
    exact hper 6 (Or.inr (Or.inr rfl)) J w hw

/-- The higher coefficients of the next reference, folded on the coarse square. -/
theorem next_bounds :
    TensorLe (driftFoldTensor (Periods.square I.s I.s) ((I.T (I.i + 1)).F 0)) E.ρ (N₀ E) ∧
    TensorLe (driftFoldTensor (Periods.square I.s I.s) (I.T (I.i + 1)).G) E.ρ (N₀ E) := by
  have hts := E.ts_pos
  have hts8 := E.ts_eighth
  have h2 : 0 < E.ts / 2 := by positivity
  obtain ⟨r₁, a₄, a₆, p₄, p₆⟩ := I.at_coupling hts le_rfl
  obtain ⟨r₂, b₄, _, q₄, _⟩ := I.at_coupling h2 (half_le_self hts.le)
  set ρ₁ := driftCoupling (I.α I.i) (I.ζ I.i) E.ts with hρ₁
  set ρ₂ := driftCoupling (I.α I.i) (I.ζ I.i) (E.ts / 2) with hρ₂
  have hρ₁0 : 0 < ρ₁ := by linarith [r₁.1]
  have hρ₂0 : 0 < ρ₂ := by linarith [r₂.1]
  have hτ : E.ts / 8 ≤ E.ts / ρ₁ - E.ts / 2 / ρ₂ := by
    have a : E.ts * (8 / 9) ≤ E.ts / ρ₁ := by
      rw [le_div_iff₀ hρ₁0]
      nlinarith [r₁.2]
    have b : E.ts / 2 / ρ₂ ≤ E.ts * (4 / 7) := by
      rw [div_le_iff₀ hρ₂0]
      nlinarith [r₂.1]
    linarith
  have hτ1 : |E.ts / ρ₁| ≤ 1 := by
    rw [abs_of_pos (div_pos hts hρ₁0), div_le_one hρ₁0]
    linarith [r₁.1]
  have h78 : (1 : ℝ) / 2 ≤ 7 / 8 := by norm_num
  have h := solve_two (h78.trans r₁.1) (h78.trans r₂.1) (by positivity : 0 < E.ts / 8) hτ hτ1
    p₄ q₄ a₄ b₄
  refine ⟨h, ?_⟩
  have h6 := solve_one (h78.trans r₁.1) p₆ a₆
  refine h6.mono ?_ le_rfl ?_
  · have := E.hCL
    have := E.hCP
    positivity
  · have hC := E.hCL
    have hP := E.hCP
    have h1 : 1 ≤ 1 + 2 / (E.ts / 8) := le_add_of_nonneg_right (by positivity)
    unfold N₀
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
    linarith

/-- The constant which the contraction of the fourth order absorbs. -/
@[expose] def K₅ (E : Setting φ F d L) : ℝ := 2 * E.CL + 2 * Kr E * N₀ E

/-- The constant of the fourth order. -/
@[expose] def C₅ (E : Setting φ F d L) : ℝ :=
  2 * E.BH * E.mK * (E.B + 1) + 4 * E.CL * E.mK + 2 * E.CL + 2 * E.Creg + 4 * E.CP +
    2 * Kr E * N₀ E

/-- The constant of the sixth order. -/
@[expose] def C₆ (E : Setting φ F d L) : ℝ :=
  2 * E.BH * E.mK + 4 * E.BH * E.mK * E.B + 2 * E.BH + 2 * E.BH * E.B * foldMass E.H 3 +
    2 * E.CL * E.mK + 2 * E.CL + 2 * E.Creg + 4 * E.CP + 4 * Kr E * N₀ E

theorem K₅_nonneg (E : Setting φ F d L) : 0 ≤ K₅ E := by
  have := E.hCL
  have := Kr_nonneg E
  have := N₀_nonneg E
  unfold K₅
  positivity

theorem C₅_nonneg (E : Setting φ F d L) : 0 ≤ C₅ E := by
  have := E.hCL
  have := E.hCP
  have := E.hBH
  have := E.hB
  have := E.hCreg
  have := E.mK_nonneg
  have := Kr_nonneg E
  have := N₀_nonneg E
  unfold C₅
  positivity

theorem C₆_nonneg (E : Setting φ F d L) : 0 ≤ C₆ E := by
  have := E.hCL
  have := E.hCP
  have := E.hBH
  have := E.hB
  have := E.hCreg
  have := E.mK_nonneg
  have := Kr_nonneg E
  have := N₀_nonneg E
  have := foldMass_nonneg E.H 3
  unfold C₆
  positivity

/-- The folded scalar difference in the graph norm of the fine square. -/
private theorem scalar_norm {f : Lattice → ℝ} {M : ℝ} (hf : StripLe E.h f M)
    (he : ∀ x, f (-x) = f x) {D : Matrix (Site (L * I.s) (L * I.s)) (Site (L * I.s) (L * I.s)) ℝ}
    (hD : D = planeFold (L * I.s) (convKer f)) :
    driftTensorNorm (Periods.square (L * I.s) (L * I.s)).dist E.h'
      (fun (J : Fin 2 → Site (L * I.s) (L * I.s)) (w : Fin 2 → Amb d) =>
        D (J 0) (J 1) * inner ℝ (w 0) (w 1)) ≤ ENNReal.ofReal (M * E.mK) := by
  subst hD
  exact norm_periods_of_tensorLe E.h'_pos.le le_rfl
    (tensorLe_scalar (mul_nonneg hf.nonneg E.mK_nonneg) (E.matrix_of_strip hf he))

/-- A prediction bound read in the graph distance at the output rate. -/
private theorem pred_tensorLe {m : ℕ} {P : DriftTensor d (Site I.s I.s) m} {M : ℝ} (hM : 0 ≤ M)
    (h : driftTensorNorm (Periods.square I.s I.s).dist E.cH P ≤ ENNReal.ofReal M) :
    TensorLe P E.ρ M :=
  (tensorLe_of_periods E.cH_nonneg hM h).mono hM E.ρ_le_cH le_rfl

/-- The errors of the two higher tensors of the output. -/
theorem higher_conclusions (hd : 2 ≤ d) (hW : HasDriftWard I.V)
    (hsF : ∀ J w (σ : Equiv.Perm (Fin 4)), I.V.F (J ∘ σ) (w ∘ σ) = I.V.F J w)
    (hsG : ∀ J w (σ : Equiv.Perm (Fin 6)), I.V.G (J ∘ σ) (w ∘ σ) = I.V.G J w)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hrθ : |I.r - θ| ≤ Kr E * I.err)
    {P₄ : DriftTensor d (Site I.s I.s) 4} {P₆ : DriftTensor d (Site I.s I.s) 6}
    (hJ₄ : TensorLe ((fun J w => θ * P₄ J w) -
      driftFiniteMap (stepAverage φ L I.s) I.V I.t 4) E.ρ (E.Creg * I.t ^ (3 / 2 : ℝ)))
    (hJ₆ : TensorLe ((fun J w => θ * P₆ J w) -
      driftFiniteMap (stepAverage φ L I.s) I.V I.t 6) E.ρ (E.Creg * I.t ^ (1 / 2 : ℝ)))
    (hsmall : K₅ E * I.t ≤ 1 / 8) :
    let N := ((I.T (I.i + 1)).eval (I.t / θ)).fold (Periods.square I.s I.s)
    TensorLe (P₄ - N.F) E.ρ
      (I.e₄ / 4 + C₅ E * (I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ))) ∧
    TensorLe (P₆ - N.G) E.ρ
      (I.e₆ / 4 + C₆ E * (I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ))) := by
  intro N
  set Q := stepAverage φ L I.s with hQ
  set fine := Periods.square (L * I.s) (L * I.s) with hfine
  set P := Periods.square I.s I.s with hP
  have ht := I.ht
  have ht0 := I.ht.le
  have ht1 := I.t_le_one
  have hB := E.hB.le
  have hn : 3 ≤ L * I.s := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    exact I.hs.trans (Nat.le_mul_of_pos_left _ this)
  have hr0 : I.r ≠ 0 := by
    have := I.r_bounds.1
    linarith
  have hr' := E.h'_pos
  -- the Ward identities of the reference
  let A : DriftTensors d Lattice := ⟨(I.T I.i).K 0, (I.T I.i).F 0, (I.T I.i).G⟩
  let B : DriftTensors d Lattice := ⟨(I.T I.i).K 1, (I.T I.i).F 1, 0⟩
  have hAB := DriftMapOneStepBounds.trajectory_square_ward (s := L * I.s) hd hn E.H_pos I.traj
    I.form I.loc I.i
  have hA : HasDriftWard (A.fold fine) := hAB.1
  have hBw : HasDriftWardAt (B.fold fine) 3 := hAB.2
  have hT₄ := DriftMapOneStepBounds.ward_difference I.V _ hW.1
    (DriftMapOneStepBounds.ward_difference _ _ hA.1 (ward_smul (-I.t) _ hBw))
  have hT₆ := DriftMapOneStepBounds.ward_difference I.V _ hW.2 hA.2
  have hF4 : I.V.F - ((A.fold fine).F - (-I.t) • (B.fold fine).F) = I.V.F - I.R.F := by
    have h := eval_fold_F (s := L * I.s) E.H_pos (I.loc I.i) I.t
    funext J w
    have h' := congrFun (congrFun h J) w
    change I.V.F J w - (driftFoldTensor fine ((I.T I.i).F 0) J w -
      (-I.t) * driftFoldTensor fine ((I.T I.i).F 1) J w) = I.V.F J w - I.R.F J w
    rw [neg_mul, sub_neg_eq_add]
    exact congrArg (I.V.F J w - ·) h'.symm
  have hG6 : I.V.G - (A.fold fine).G = I.V.G - I.R.G := rfl
  -- the scalar differences
  have hsum (f : Lattice → ℝ) {M : ℝ} (hf : StripLe E.h f M) : Summable (fun x => |f x|) :=
    hf.abs_summable E.hh.le
  have hk (j : Fin 3) : StripLe E.h (I.S.k j) E.B := (I.S.strip j).rate E.h_le_H
  have hkeven (j : Fin 3) (x : Lattice) : I.S.k j (-x) = I.S.k j x :=
    FreeStep.even_of_turn (fun x => (I.S.turn j x).1) x
  have hKfold (j : Fin 3) : foldKernel fine.lift fine.proj ((I.T I.i).K j) =
      planeFold (L * I.s) (convKer (I.S.k j)) := by
    rw [I.S.eq]
    rfl
  have hκs := hsum I.κ I.strip_kappa
  have hks (j : Fin 3) := hsum _ (hk j)
  have htks : Summable (fun x => |I.t * I.S.k 1 x|) := by
    simp_rw [abs_mul]
    exact (hks 1).mul_left _
  -- the scalar difference of order four
  let f₄ : Lattice → ℝ := I.κ - (I.S.k 0 + fun x => I.t * I.S.k 1 x)
  have hf₄ : StripLe E.h f₄ (I.e₂ + I.t ^ 2 * E.B) := by
    have h : f₄ = (I.κ - I.S.at_ I.t) + fun x => I.t ^ 2 * I.S.k 2 x := by
      funext x
      simp only [f₄, ScalarSeries.at_, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    have h2 := (hk 2).smul (I.t ^ 2)
    rw [abs_of_nonneg (sq_nonneg I.t)] at h2
    exact I.close.add h2
  have hf₄even (x : Lattice) : f₄ (-x) = f₄ x := by
    simp only [f₄, Pi.sub_apply, Pi.add_apply, I.even_kappa, hkeven]
  have hK4 : I.V.K - ((A.fold fine).K - (-I.t) • (B.fold fine).K) =
      planeFold (L * I.s) (convKer f₄) := by
    have h01 : Summable (fun x => |(I.S.k 0 + fun x => I.t * I.S.k 1 x) x|) :=
      ((hks 0).add htks).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => abs_add_le _ _
    have hfold : planeFold (L * I.s) (convKer f₄) = planeFold (L * I.s) (convKer I.κ) -
        (planeFold (L * I.s) (convKer (I.S.k 0)) +
          I.t • planeFold (L * I.s) (convKer (I.S.k 1))) := by
      unfold f₄
      rw [planeFold_conv_sub hκs h01, planeFold_conv_add (hks 0) htks, planeFold_conv_smul]
    funext x y
    have h := congrFun (congrFun hfold x) y
    have h0 := congrFun (congrFun (hKfold 0) x) y
    have h1 := congrFun (congrFun (hKfold 1) x) y
    have hv := congrFun (congrFun I.V_K x) y
    change I.V.K x y - (foldKernel fine.lift fine.proj ((I.T I.i).K 0) x y -
      (-I.t) * foldKernel fine.lift fine.proj ((I.T I.i).K 1) x y) = _
    rw [h, hv, h0, h1]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let f₆ : Lattice → ℝ := I.κ - I.S.k 0
  have hf₆ : StripLe E.h f₆ (I.e₂ + 2 * E.B * I.t) := by
    have h : f₆ = (I.κ - I.S.at_ I.t) + (I.S.at_ I.t - I.S.k 0) := by
      simp only [f₆]
      abel
    rw [h]
    have h2 := (I.S.strip_change I.abs_t_le).rate E.h_le_H
    rw [I.abs_t] at h2
    exact I.close.add h2
  have hf₆even (x : Lattice) : f₆ (-x) = f₆ x := by
    simp only [f₆, Pi.sub_apply, I.even_kappa, hkeven]
  have hK6 : I.V.K - (A.fold fine).K = planeFold (L * I.s) (convKer f₆) := by
    have hfold : planeFold (L * I.s) (convKer f₆) = planeFold (L * I.s) (convKer I.κ) -
        planeFold (L * I.s) (convKer (I.S.k 0)) := planeFold_conv_sub hκs (hks 0)
    funext x y
    have h := congrFun (congrFun hfold x) y
    have h0 := congrFun (congrFun (hKfold 0) x) y
    have hv := congrFun (congrFun I.V_K x) y
    change I.V.K x y - foldKernel fine.lift fine.proj ((I.T I.i).K 0) x y = _
    rw [h, hv, h0]
    rfl
  -- the prediction bounds
  have hκ' := I.scalar_input E.h'_pos.le E.h'_le_h
  have hmult₄ (J) : ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, (I.V.F - I.R.F) J w = T w := by
    obtain ⟨X, hX⟩ := I.V_multiF J
    obtain ⟨Y, hY⟩ := I.input_R.multiF J
    exact ⟨X - Y, fun w => by simp only [Pi.sub_apply, hX, hY, sub_apply]⟩
  have hmult₆ (J) : ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, (I.V.G - I.R.G) J w = T w := by
    obtain ⟨X, hX⟩ := I.V_multiG J
    obtain ⟨Y, hY⟩ := I.input_R.multiG J
    exact ⟨X - Y, fun w => by simp only [Pi.sub_apply, hX, hY, sub_apply]⟩
  obtain ⟨σb, U, hbound⟩ := (I.traj I.i).2.2.2.2.2.2.2.1
  have hsymR := DriftMapOneStepBounds.folded_higher_input_symmetry (d := d) (s := L * I.s)
    E.H_pos hbound (I.loc I.i) (I.traj I.i).1 hn
  have hRF : I.R.F = fun J w => driftFoldTensor fine ((I.T I.i).F 0) J w +
      I.t * driftFoldTensor fine ((I.T I.i).F 1) J w :=
    eval_fold_F E.H_pos (I.loc I.i) I.t
  have hs₄ (J w) (σ : Equiv.Perm (Fin 4)) :
      (I.V.F - I.R.F) (J ∘ σ) (w ∘ σ) = (I.V.F - I.R.F) J w := by
    simp only [Pi.sub_apply, hsF, hRF]
    rw [hsymR.1 0 J w σ, hsymR.1 1 J w σ]
  have hs₆ (J w) (σ : Equiv.Perm (Fin 6)) :
      (I.V.G - I.R.G) (J ∘ σ) (w ∘ σ) = (I.V.G - I.R.G) J w := by
    simp only [Pi.sub_apply, hsG]
    exact congrArg (I.V.G J w - ·) (hsymR.2 J w σ)
  have hdiag := diagonal_terms (s := I.s) E.regular I.V ⟨I.V.K, I.R.F, I.V.G⟩ rfl I.V_multiF
    I.input_R.multiF I.V_multiG I.V_multiG
  have hdiag' := diagonal_terms (s := I.s) E.regular I.V ⟨I.V.K, I.V.F, I.R.G⟩ rfl I.V_multiF
    I.V_multiF I.V_multiG I.input_R.multiG
  have hCQ : (Matrix.of I.V.K + Qᵀ * Q)⁻¹ * Qᵀ = (foldKernel fine.lift P.proj
      ((ordinaryGrid φ L).pred I.C) : Matrix (Site (L * I.s) (L * I.s)) (Site I.s I.s) ℝ) := by
    rw [I.V_K]
    exact I.schur_input.pred
  have hpred₄ : (driftFiniteCorrections Q I.V 4).1 -
      (driftFiniteCorrections Q ⟨I.V.K, I.R.F, I.V.G⟩ 4).1 =
      driftTensorPrediction (foldKernel fine.lift P.proj ((ordinaryGrid φ L).pred I.C))
        (I.V.F - I.R.F) := by
    refine (hdiag.1 hs₄).trans ?_
    rw [← hQ, hCQ]
  have hpred₆ : (driftFiniteCorrections Q I.V 6).2 -
      (driftFiniteCorrections Q ⟨I.V.K, I.V.F, I.R.G⟩ 6).2 =
      driftTensorPrediction (foldKernel fine.lift P.proj ((ordinaryGrid φ L).pred I.C))
        (I.V.G - I.R.G) := by
    refine (hdiag'.2 rfl hs₆).trans ?_
    rw [← hQ, hCQ]
  have hBS := foldMass_nonneg E.H 3
  have hAHL : E.AH / (L : ℝ) ^ 3 ≤ 1 / 16 := by
    have hL1 : (1 : ℝ) ≤ L := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    refine le_trans (div_le_div_of_nonneg_left E.hAH (by positivity) ?_) E.smallH
    exact le_self_pow₀ hL1 (by norm_num)
  have hAH0 (k : ℕ) : 0 ≤ E.AH / (L : ℝ) ^ k := div_nonneg E.hAH (by positivity)
  have htt : I.t ^ 2 ≤ I.t := by nlinarith
  have he2 := I.e₂0
  have he4 := I.e₄0
  have he6 := I.e₆0
  have hm := E.mK_nonneg
  have hBH := E.hBH.le
  have n4 : 0 ≤ (I.e₂ + I.t ^ 2 * E.B) * E.mK := mul_nonneg hf₄.nonneg hm
  have n6 : 0 ≤ (I.e₂ + 2 * E.B * I.t) * E.mK := mul_nonneg hf₆.nonneg hm
  set π₄ := E.AH / (L : ℝ) * I.e₄ + E.BH * ((I.e₂ + I.t ^ 2 * E.B) * E.mK) with hπ₄
  set π₆ := E.AH / (L : ℝ) ^ 3 * I.e₆ + E.BH * ((I.e₂ + 2 * E.B * I.t) * E.mK +
    (I.e₄ + I.t * (E.B * foldMass E.H 3))) with hπ₆
  have hAH1 : 0 ≤ E.AH / (L : ℝ) := by simpa using hAH0 1
  have hπ₄0 : 0 ≤ π₄ := add_nonneg (mul_nonneg hAH1 he4) (mul_nonneg hBH n4)
  have he4t : 0 ≤ I.e₄ + I.t * (E.B * foldMass E.H 3) :=
    add_nonneg he4 (mul_nonneg ht0 (mul_nonneg hB hBS))
  have hπ₆0 : 0 ≤ π₆ :=
    add_nonneg (mul_nonneg (hAH0 3) he6) (mul_nonneg hBH (add_nonneg n6 he4t))
  have hp₄ : TensorLe ((driftFiniteCorrections Q I.V 4).1 -
      (driftFiniteCorrections Q ⟨I.V.K, I.R.F, I.V.G⟩ 4).1) E.ρ π₄ := by
    rw [hpred₄]
    refine I.pred_tensorLe hπ₄0 ?_
    have h := E.high I.κ I.C hκ' I.cov I.s
      ⟨I.V.K - ((A.fold fine).K - (-I.t) • (B.fold fine).K),
        I.V.F - ((A.fold fine).F - (-I.t) • (B.fold fine).F),
        I.V.G - ((A.fold fine).G - (-I.t) • (B.fold fine).G)⟩ 4 (Or.inl rfl) hT₄
      (by simpa only [DriftTensors.entry, hF4] using hmult₄)
      (by simpa only [DriftTensors.entry, hF4] using hs₄)
    simp only [show ¬(4 : ℕ) = 6 by norm_num, ite_false, add_zero] at h
    have e4 : ∀ T : DriftTensors d (Site (L * I.s) (L * I.s)), T.entry 4 = T.F := fun _ => rfl
    simp only [e4, hF4, show (4 : ℕ) - 3 = 1 by norm_num, pow_one] at h
    refine h.trans ?_
    rw [hπ₄, ENNReal.ofReal_add (mul_nonneg hAH1 he4) (mul_nonneg hBH n4),
      ENNReal.ofReal_mul hAH1, ENNReal.ofReal_mul hBH]
    refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_)
    · exact norm_periods_of_tensorLe hr'.le le_rfl I.closeF
    · exact I.scalar_norm hf₄ hf₄even hK4
  have hp₆ : TensorLe ((driftFiniteCorrections Q I.V 6).2 -
      (driftFiniteCorrections Q ⟨I.V.K, I.V.F, I.R.G⟩ 6).2) E.ρ π₆ := by
    rw [hpred₆]
    refine I.pred_tensorLe hπ₆0 ?_
    have h := E.high I.κ I.C hκ' I.cov I.s
      ⟨I.V.K - (A.fold fine).K, I.V.F - (A.fold fine).F, I.V.G - (A.fold fine).G⟩ 6
      (Or.inr rfl) hT₆
      (by simpa only [DriftTensors.entry, hG6] using hmult₆)
      (by simpa only [DriftTensors.entry, hG6] using hs₆)
    simp only [ite_true] at h
    have e6 : ∀ T : DriftTensors d (Site (L * I.s) (L * I.s)), T.entry 6 = T.G := fun _ => rfl
    have e4 : ∀ T : DriftTensors d (Site (L * I.s) (L * I.s)), T.entry 4 = T.F := fun _ => rfl
    simp only [e6, e4, hG6, show (6 : ℕ) - 3 = 3 by norm_num] at h
    refine h.trans ?_
    rw [hπ₆, ENNReal.ofReal_add (mul_nonneg (hAH0 3) he6)
      (mul_nonneg hBH (add_nonneg n6 he4t)), ENNReal.ofReal_mul (hAH0 3),
      ENNReal.ofReal_mul hBH, ENNReal.ofReal_add n6 he4t]
    refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl (add_le_add ?_ ?_))
    · exact norm_periods_of_tensorLe hr'.le le_rfl I.closeG
    · exact I.scalar_norm hf₆ hf₆even hK6
    · refine norm_periods_of_tensorLe hr'.le le_rfl ?_
      have h1 := (fold_F (s := L * I.s) E.H_pos hB (I.size I.i) E.h'_le_H 1).smul I.t
      rw [I.abs_t] at h1
      have h2 := I.closeF.add h1
      have he : I.V.F - (A.fold fine).F =
          (I.V.F - I.R.F) + fun J w => I.t * driftFoldTensor fine ((I.T I.i).F 1) J w := by
        funext J w
        have h := congrFun (congrFun hRF J) w
        change I.V.F J w - driftFoldTensor fine ((I.T I.i).F 0) J w =
          I.V.F J w - I.R.F J w + I.t * driftFoldTensor fine ((I.T I.i).F 1) J w
        rw [h]
        ring
      rw [he]
      exact h2
  -- the correction bounds
  have zero {m : ℕ} (X : DriftTensor d (Site (L * I.s) (L * I.s)) m) :
      TensorLe (X - X) E.h' 0 := by
    intro J w _
    simp
  have h4 : TensorLe (I.R.F - I.V.F) E.h' I.e₄ := I.swap_close I.closeF
  have h6 : TensorLe (I.R.G - I.V.G) E.h' I.e₆ := I.swap_close I.closeG
  have cK := I.corrections (A := ⟨I.V.K, I.R.F, I.R.G⟩) rfl
    ⟨I.input_R'.boundF, I.input_R'.boundG, I.input_R.multiF, I.input_R.multiG,
      I.input_R.transF, I.input_R.transG⟩ le_rfl le_rfl (zero I.R.F) (zero I.R.G) 4
    (Or.inr (Or.inl rfl))
  have cV := I.corrections (A := I.V) rfl I.input_V I.e₄0 I.e₆0 h4 h6 4 (Or.inr (Or.inl rfl))
  have cF := I.corrections (A := ⟨I.V.K, I.V.F, I.R.G⟩) rfl
    ⟨I.input_V.boundF, I.input_R'.boundG, I.V_multiF, I.input_R.multiG, I.V_transF,
      I.input_R.transG⟩ I.e₄0 le_rfl h4 (zero I.R.G) 6 (Or.inr (Or.inr rfl))
  have hfV := finiteMap_high Q I.V I.t I.row_ne I.V_multiF I.V_multiG
  have hfR := finiteMap_high Q I.R I.t I.row_ne I.input_R.multiF I.input_R.multiG
  have hnext := I.next_bounds
  have herr := I.err_nonneg
  have hKr := Kr_nonneg E
  have hN := N₀_nonneg E
  have hrN : |I.r - θ| * N₀ E ≤ Kr E * N₀ E * I.err := by
    refine (mul_le_mul_of_nonneg_right hrθ hN).trans_eq ?_
    ring
  have t32 : I.t ^ (3 / 2 : ℝ) ≤ I.t := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    rwa [Real.rpow_one] at h
  have t2_32 : I.t ^ 2 ≤ I.t ^ (3 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht ht1
      (show (3 / 2 : ℝ) ≤ (2 : ℕ) by norm_num)
    rwa [Real.rpow_natCast] at h
  have t52_32 : I.t ^ (5 / 2 : ℝ) ≤ I.t ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have t_12 : I.t ≤ I.t ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have t32_0 : 0 ≤ I.t ^ (3 / 2 : ℝ) := Real.rpow_nonneg ht0 _
  have t12_0 : 0 ≤ I.t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0 _
  have hCL := E.hCL.le
  have hCP := E.hCP.le
  have hCreg := E.hCreg.le
  constructor
  · have hNF : N.F = fun J w => driftFoldTensor P ((I.T (I.i + 1)).F 0) J w +
        I.t / θ * driftFoldTensor P ((I.T (I.i + 1)).F 1) J w :=
      eval_fold_F E.H_pos (I.loc (I.i + 1)) _
    have h₃ : TensorLe (driftFiniteMap Q I.R I.t 4 - fun J w => I.r *
        (driftFoldTensor P ((I.T (I.i + 1)).F 0) J w +
          I.t / I.r * driftFoldTensor P ((I.T (I.i + 1)).F 1) J w)) E.ρ
        (E.CP * (I.t ^ 2 + I.t ^ 3)) := by
      intro J w hw
      have h := I.period_at 4 (Or.inr (Or.inl rfl)) J w hw
      have he := congrFun (congrFun (eval_fold_F (s := I.s) E.H_pos (I.loc (I.i + 1))
        (I.t / I.r)) J) w
      simp only [DriftTensors.entry, show (4 : ℕ) - 4 / 2 = 2 by norm_num] at h
      exact (le_of_eq (congrArg (fun z => |driftFiniteMap Q I.R I.t 4 J w - I.r * z|)
        he.symm)).trans h
    have hdiff : TensorLe (driftFiniteMap Q I.V I.t 4 - driftFiniteMap Q I.R I.t 4 -
        ((driftFiniteCorrections Q I.V 4).1 -
          (driftFiniteCorrections Q ⟨I.V.K, I.R.F, I.V.G⟩ 4).1)) E.ρ
        (E.CL * (I.e₂ * E.mK + 0 + 0) + I.t * (E.CL * (I.e₂ * E.mK + I.e₄ + I.e₆))) := by
      have h := cK.change₁.add (cV.change₂.smul I.t)
      rw [I.abs_t] at h
      intro J w hw
      have h' := h J w hw
      have e1 := hfV.1 J w
      have e2 := hfR.1 J w
      have e3 : (driftFiniteCorrections Q ⟨I.V.K, I.R.F, I.V.G⟩ 4).1 J w =
          (driftFiniteCorrections Q ⟨I.V.K, I.R.F, I.R.G⟩ 4).1 J w := rfl
      simp only [Pi.sub_apply, Pi.add_apply] at h' ⊢
      rw [e1, e2, e3]
      refine le_trans (le_of_eq (congrArg abs ?_)) h'
      ring
    have h := order_high (F₀ := driftFoldTensor P ((I.T (I.i + 1)).F 0))
      (F₁ := driftFoldTensor P ((I.T (I.i + 1)).F 1)) (t := I.t) hθ hr0 (fun _ _ => rfl) hJ₄
      h₃ hdiff hp₄ hnext.1
    rw [hNF]
    refine h.mono ?_ le_rfl ?_
    · have a : 0 ≤ E.CL * (I.e₂ * E.mK + 0 + 0) := by
        have := mul_nonneg he2 hm
        positivity
      have b : 0 ≤ I.t * (E.CL * (I.e₂ * E.mK + I.e₄ + I.e₆)) :=
        mul_nonneg ht0 (mul_nonneg hCL (add_nonneg (add_nonneg (mul_nonneg he2 hm) he4) he6))
      have c : 0 ≤ E.Creg * I.t ^ (3 / 2 : ℝ) := mul_nonneg hCreg t32_0
      have e : 0 ≤ E.CP * (I.t ^ 2 + I.t ^ 3) :=
        mul_nonneg hCP (add_nonneg (sq_nonneg _) (pow_nonneg ht0 3))
      have f := mul_nonneg (abs_nonneg (I.r - θ)) hN
      positivity
    have herr' : I.err ≤ I.t * I.e₄ + (I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ)) := by
      have a := mul_le_mul_of_nonneg_right ht1 he2
      have b := mul_le_mul_of_nonneg_right htt he6
      unfold err
      linarith
    have hX : 0 ≤ I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ) :=
      add_nonneg (add_nonneg he2 (mul_nonneg ht0 he6)) t32_0
    have a1 : 2 * π₄ ≤ I.e₄ / 8 +
        2 * E.BH * E.mK * (E.B + 1) * (I.e₂ + I.t ^ (3 / 2 : ℝ)) := by
      have b := mul_le_mul_of_nonneg_right E.smallH he4
      have c : I.e₂ + I.t ^ 2 * E.B ≤ (E.B + 1) * (I.e₂ + I.t ^ (3 / 2 : ℝ)) := by
        have d1 := mul_le_mul_of_nonneg_right t2_32 hB
        have d2 := mul_nonneg hB he2
        linarith
      have d := mul_le_mul_of_nonneg_left c (mul_nonneg hBH hm)
      rw [hπ₄]
      linarith
    have a2 : E.CL * (I.e₂ * E.mK + 0 + 0) + I.t * (E.CL * (I.e₂ * E.mK + I.e₄ + I.e₆)) ≤
        2 * E.CL * E.mK * I.e₂ + E.CL * (I.t * I.e₄) + E.CL * (I.t * I.e₆) := by
      have b := mul_le_mul_of_nonneg_right ht1 (mul_nonneg (mul_nonneg hCL hm) he2)
      linarith
    have a3 : E.CP * (I.t ^ 2 + I.t ^ 3) ≤ 2 * E.CP * I.t ^ (3 / 2 : ℝ) := by
      have b : I.t ^ 3 ≤ I.t ^ (3 / 2 : ℝ) := I.t3_le.trans t52_32
      have c := mul_le_mul_of_nonneg_left (add_le_add t2_32 b) hCP
      linarith
    have a4 := hrN.trans (mul_le_mul_of_nonneg_left herr' (mul_nonneg hKr hN))
    have a5 : K₅ E * (I.t * I.e₄) ≤ I.e₄ / 8 := by
      have b := mul_le_mul_of_nonneg_right hsmall he4
      linarith
    have a6 : 2 * E.BH * E.mK * (E.B + 1) * (I.e₂ + I.t ^ (3 / 2 : ℝ)) +
        4 * E.CL * E.mK * I.e₂ + 2 * E.CL * (I.t * I.e₆) + 2 * E.Creg * I.t ^ (3 / 2 : ℝ) +
        4 * E.CP * I.t ^ (3 / 2 : ℝ) +
        2 * Kr E * N₀ E * (I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ)) ≤
        C₅ E * (I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ)) := by
      have p : 0 ≤ 2 * E.BH * E.mK * (E.B + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hBH) hm) (add_nonneg hB zero_le_one)
      have q : 0 ≤ 4 * E.CL * E.mK := mul_nonneg (mul_nonneg (by norm_num) hCL) hm
      have te := mul_nonneg ht0 he6
      have h1 := mul_le_mul_of_nonneg_left
        (show I.e₂ + I.t ^ (3 / 2 : ℝ) ≤ I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ) by linarith) p
      have h2 := mul_le_mul_of_nonneg_left
        (show I.e₂ ≤ I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ) by linarith) q
      have h3 := mul_le_mul_of_nonneg_left
        (show I.t * I.e₆ ≤ I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ) by linarith)
        (mul_nonneg zero_le_two hCL)
      have h4 := mul_le_mul_of_nonneg_left
        (show I.t ^ (3 / 2 : ℝ) ≤ I.e₂ + I.t * I.e₆ + I.t ^ (3 / 2 : ℝ) by linarith)
        (show (0 : ℝ) ≤ 2 * E.Creg + 4 * E.CP from
          add_nonneg (mul_nonneg zero_le_two hCreg) (mul_nonneg (by norm_num) hCP))
      unfold C₅
      linarith
    unfold K₅ at a5
    linarith
  · have hNG : N.G = driftFoldTensor P (I.T (I.i + 1)).G := rfl
    have h₃ : TensorLe (driftFiniteMap Q I.R I.t 6 - fun J w => I.r *
        (driftFoldTensor P (I.T (I.i + 1)).G J w +
          I.t / I.r * (0 : DriftTensor d (Site I.s I.s) 6) J w)) E.ρ
        (E.CP * (I.t + I.t ^ 3)) := by
      intro J w hw
      have h := I.period_at 6 (Or.inr (Or.inr rfl)) J w hw
      simp only [show (4 : ℕ) - 6 / 2 = 1 by norm_num, pow_one] at h
      simp only [Pi.sub_apply, Pi.zero_apply, mul_zero, add_zero]
      exact h
    have hdiff : TensorLe (driftFiniteMap Q I.V I.t 6 - driftFiniteMap Q I.R I.t 6 -
        ((driftFiniteCorrections Q I.V 6).2 -
          (driftFiniteCorrections Q ⟨I.V.K, I.V.F, I.R.G⟩ 6).2)) E.ρ
        (E.CL * (I.e₂ * E.mK + I.e₄ + 0)) := by
      intro J w hw
      have h' := cF.change₂ J w hw
      have e1 := hfV.2 J w
      have e2 := hfR.2 J w
      simp only [Pi.sub_apply] at h' ⊢
      rw [e1, e2]
      refine le_trans (le_of_eq (congrArg abs ?_)) h'
      ring
    have h := order_high (F₀ := driftFoldTensor P (I.T (I.i + 1)).G)
      (F₁ := (0 : DriftTensor d (Site I.s I.s) 6)) (t := I.t) hθ hr0 (fun _ _ => rfl) hJ₆
      h₃ hdiff hp₆ hnext.2
    have he : (fun J w => driftFoldTensor P (I.T (I.i + 1)).G J w +
        I.t / θ * (0 : DriftTensor d (Site I.s I.s) 6) J w) = N.G := by
      funext J w
      simp [hNG]
    rw [he] at h
    have a : 0 ≤ E.CL * (I.e₂ * E.mK + I.e₄ + 0) :=
      mul_nonneg hCL (add_nonneg (add_nonneg (mul_nonneg he2 hm) he4) le_rfl)
    have b : 0 ≤ E.Creg * I.t ^ (1 / 2 : ℝ) := mul_nonneg hCreg t12_0
    have c : 0 ≤ E.CP * (I.t + I.t ^ 3) :=
      mul_nonneg hCP (add_nonneg ht0 (pow_nonneg ht0 3))
    have f := mul_nonneg (abs_nonneg (I.r - θ)) hN
    refine h.mono (by positivity) le_rfl ?_
    have herr' : I.err ≤ I.e₂ + I.e₄ + 2 * I.t := by
      have a1 := mul_le_mul_of_nonneg_right ht1 he2
      have a2 := mul_le_mul_of_nonneg_right ht1 he4
      have a3 := mul_le_mul_of_nonneg_left I.e₆1 (sq_nonneg I.t)
      have a4 := I.t52_le
      unfold err
      linarith
    have a1 : 2 * π₆ ≤ I.e₆ / 8 + 2 * E.BH * E.mK * I.e₂ +
        4 * E.BH * E.mK * E.B * I.t + 2 * E.BH * I.e₄ +
        2 * E.BH * E.B * foldMass E.H 3 * I.t := by
      have d := mul_le_mul_of_nonneg_right hAHL he6
      rw [hπ₆]
      linarith
    have a3 : E.CP * (I.t + I.t ^ 3) ≤ 2 * E.CP * I.t := by
      have d : I.t ^ 3 ≤ I.t := I.t3_le.trans I.t52_le
      have e := mul_le_mul_of_nonneg_left d hCP
      linarith
    have a4 := hrN.trans (mul_le_mul_of_nonneg_left herr' (mul_nonneg hKr hN))
    have a6 : 2 * E.BH * E.mK * I.e₂ + 4 * E.BH * E.mK * E.B * I.t + 2 * E.BH * I.e₄ +
        2 * E.BH * E.B * foldMass E.H 3 * I.t + 2 * E.CL * E.mK * I.e₂ + 2 * E.CL * I.e₄ +
        2 * E.Creg * I.t ^ (1 / 2 : ℝ) + 4 * E.CP * I.t +
        2 * Kr E * N₀ E * (I.e₂ + I.e₄ + 2 * I.t) ≤
        C₆ E * (I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ)) := by
      have X : 0 ≤ I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ) := add_nonneg (add_nonneg he2 he4) t12_0
      have le2 : I.e₂ ≤ I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ) := by linarith
      have le4 : I.e₄ ≤ I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ) := by linarith
      have leT : I.t ≤ I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ) := by linarith
      have leR : I.t ^ (1 / 2 : ℝ) ≤ I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ) := by linarith
      have p1 : 0 ≤ 2 * E.BH * E.mK := mul_nonneg (mul_nonneg zero_le_two hBH) hm
      have p2 : 0 ≤ 4 * E.BH * E.mK * E.B :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBH) hm) hB
      have p3 : 0 ≤ 2 * E.BH := mul_nonneg zero_le_two hBH
      have p4 : 0 ≤ 2 * E.BH * E.B * foldMass E.H 3 :=
        mul_nonneg (mul_nonneg p3 hB) hBS
      have p5 : 0 ≤ 2 * E.CL * E.mK := mul_nonneg (mul_nonneg zero_le_two hCL) hm
      have p6 : 0 ≤ 2 * E.CL := mul_nonneg zero_le_two hCL
      have p7 : 0 ≤ 2 * E.Creg := mul_nonneg zero_le_two hCreg
      have p8 : 0 ≤ 4 * E.CP := mul_nonneg (by norm_num) hCP
      have p9 : 0 ≤ 2 * Kr E * N₀ E := mul_nonneg (mul_nonneg zero_le_two hKr) hN
      have h9 : 2 * Kr E * N₀ E * (I.e₂ + I.e₄ + 2 * I.t) ≤
          4 * Kr E * N₀ E * (I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ)) := by
        have q := mul_le_mul_of_nonneg_left
          (show I.e₂ + I.e₄ + 2 * I.t ≤ 2 * (I.e₂ + I.e₄ + I.t ^ (1 / 2 : ℝ)) by linarith) p9
        linarith
      have h1 := mul_le_mul_of_nonneg_left le2 p1
      have h2 := mul_le_mul_of_nonneg_left leT p2
      have h3 := mul_le_mul_of_nonneg_left le4 p3
      have h4 := mul_le_mul_of_nonneg_left leT p4
      have h5 := mul_le_mul_of_nonneg_left le2 p5
      have h6 := mul_le_mul_of_nonneg_left le4 p6
      have h7 := mul_le_mul_of_nonneg_left leR p7
      have h8 := mul_le_mul_of_nonneg_left leT p8
      unfold C₆
      linarith
    linarith

end Instance

end

end SigmaModel.ReferenceJetStep
