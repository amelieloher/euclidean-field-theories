module

public import SigmaModel.Proofs.Stiff.JetStep.Setting
public import SigmaModel.Proofs.Stiff.JetStep.Orders

/-!
# One square of the reference step

For `ReferenceJetStep` (P2:L2979–3000). The data of one observation: the two scalar kernels,
their Schur steps, the input tensors and their distance to the folded reference, and order two.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Compact

/-- The data of one reference step on a coarse square of side `s`. -/
structure Instance {φ : ℝ → ℝ} {F : FormClass} {d L : ℕ} [NeZero L]
    (E : Setting φ F d L) where
  s : ℕ
  [ns : NeZero s]
  hs : 3 ≤ s
  κ₀ : ℕ → Lattice → ℝ
  polys : ℕ → PolyCoef
  T : ℕ → DriftSeries d Lattice
  M : ℕ → ℝ → DriftTensors d Lattice
  α : ℕ → ℝ
  ζ : ℕ → ℝ
  traj : IsDriftMapTrajectory φ L κ₀ polys T M α ζ
  form : ∀ i, IsForm F (κ₀ i)
  loc : ∀ i, IsDriftJetLocal E.H (T i)
  size : ∀ i, driftSeriesNorm E.H (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal E.B
  coef : ∀ i, |α i| + |ζ i| ≤ E.B
  i : ℕ
  t : ℝ
  ht : 0 < t
  ht_le : t ≤ E.ts
  hexp : Real.exp (-E.cP * s) ≤ t ^ 2
  S : ScalarSeries (T i) E.H E.B
  S' : ScalarSeries (T (i + 1)) E.H E.B
  κ : Lattice → ℝ
  near : StripLe E.h (κ - κ₀ i) (E.Creg * t)
  total : ∑' x, κ x = 0
  turn : ∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x
  e₂ : ℝ
  e₄ : ℝ
  e₆ : ℝ
  e₄0 : 0 ≤ e₄
  e₆0 : 0 ≤ e₆
  e₂1 : e₂ ≤ 1
  e₄1 : e₄ ≤ 1
  e₆1 : e₆ ≤ 1
  close : StripLe E.h (κ - S.at_ t) e₂
  affine : driftAffine κ = 1 ∨ e₂ ≤ E.B * t ^ (5 / 2 : ℝ)
  C : Lattice → Lattice → ℝ
  Cstar : Lattice → Lattice → ℝ
  cov : (ordinaryGrid φ L).IsCovariance κ C
  covstar : (ordinaryGrid φ L).IsCovariance (S.at_ t) Cstar
  V : DriftTensors d (Site (L * s) (L * s))
  V_K : V.K = planeFold (L * s) (convKer κ)
  V_multiF : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
    ∀ w, V.F I w = T w
  V_multiG : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
    ∀ w, V.G I w = T w
  V_transF : ∀ x I w, V.F (fun j => x + I j) w = V.F I w
  V_transG : ∀ x I w, V.G (fun j => x + I j) w = V.G I w
  closeF : TensorLe
    (V.F - (((T i).eval t).fold (Periods.square (L * s) (L * s))).F) E.h' e₄
  closeG : TensorLe
    (V.G - (((T i).eval t).fold (Periods.square (L * s) (L * s))).G) E.h' e₆

namespace Instance

attribute [instance] Instance.ns

variable {φ : ℝ → ℝ} {F : FormClass} {d L : ℕ} [NeZero L] {E : Setting φ F d L}
  (I : Instance E)

/-- The coupling ratio. -/
@[expose] def r : ℝ := driftCoupling (I.α I.i) (I.ζ I.i) I.t

/-- The folded reference on the fine square. -/
@[expose] def R : DriftTensors d (Site (L * I.s) (L * I.s)) :=
  ((I.T I.i).eval I.t).fold (Periods.square (L * I.s) (L * I.s))

/-- The next reference plus the difference of the two Schur kernels. -/
@[expose] def W : Lattice → ℝ :=
  (fun y => I.r * (I.S'.at_ (I.t / I.r)) y) + (ordinaryGrid φ L).nextForm I.C -
    (ordinaryGrid φ L).nextForm I.Cstar

/-- The scale of the remainder after the leading terms. -/
@[expose] def err : ℝ :=
  I.t * I.e₂ + I.t * I.e₄ + I.t ^ 2 * I.e₆ + I.t ^ (5 / 2 : ℝ)

theorem e₂0 : 0 ≤ I.e₂ := I.close.nonneg

theorem t_le_one : I.t ≤ 1 := I.ht_le.trans (E.ts_eighth.trans (by norm_num))

theorem abs_t : |I.t| = I.t := abs_of_pos I.ht

theorem abs_t_le : |I.t| ≤ 1 := I.abs_t.trans_le I.t_le_one

theorem t52_pos : 0 < I.t ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos I.ht _

theorem t52_le : I.t ^ (5 / 2 : ℝ) ≤ I.t := by
  have h := Real.rpow_le_rpow_of_exponent_ge I.ht I.t_le_one
    (show (1 : ℝ) ≤ 5 / 2 by norm_num)
  rwa [Real.rpow_one] at h

theorem t3_le : I.t ^ 3 ≤ I.t ^ (5 / 2 : ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_ge I.ht I.t_le_one
    (show (5 / 2 : ℝ) ≤ (3 : ℕ) by norm_num)
  rwa [Real.rpow_natCast] at h

theorem err_nonneg : 0 ≤ I.err := by
  have h1 := I.ht.le
  have h2 := I.e₂0
  have h3 := I.e₄0
  have h4 := I.e₆0
  have h5 := I.t52_pos.le
  unfold err
  positivity

theorem t_ts : E.Creg * I.t ≤ E.ε ∧ 2 * E.B * |I.t| ≤ E.ε ∧ (E.B + 1) * I.t ≤ 1 / 8 := by
  have hB := E.hB
  refine ⟨(mul_le_mul_of_nonneg_left I.ht_le E.hCreg.le).trans E.ts_Creg, ?_,
    (mul_le_mul_of_nonneg_left I.ht_le (by linarith)).trans E.ts_coupling⟩
  rw [I.abs_t]
  exact (mul_le_mul_of_nonneg_left I.ht_le (by linarith)).trans E.ts_B

theorem abs_r_sub_one : |I.r - 1| ≤ E.B * I.t := by
  have h1 := I.coef I.i
  have h2 : I.r - 1 = I.α I.i * I.t + I.ζ I.i * I.t ^ 2 := by
    unfold r driftCoupling
    ring
  have h3 : I.t ^ 2 ≤ I.t := by nlinarith [I.ht, I.t_le_one]
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, I.abs_t, abs_of_nonneg (sq_nonneg I.t)]
  have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (I.ζ I.i))
  have h5 := mul_le_mul_of_nonneg_right h1 I.ht.le
  linarith

theorem r_bounds : 7 / 8 ≤ I.r ∧ I.r ≤ 9 / 8 := by
  have h1 := I.abs_r_sub_one
  have h2 := I.t_ts.2.2
  have h3 : E.B * I.t ≤ 1 / 8 := by nlinarith [I.ht]
  have h4 := abs_le.mp (h1.trans h3)
  constructor <;> linarith [h4.1, h4.2]

theorem abs_t_div : |I.t / I.r| ≤ 1 := by
  have h1 := I.r_bounds.1
  have hr : 0 < I.r := by linarith
  rw [abs_of_pos (div_pos I.ht hr), div_le_one hr]
  have h2 := I.ht_le.trans E.ts_eighth
  linarith

theorem S_zero : I.S.k 0 = I.κ₀ I.i := by
  have h := (I.S.eq 0).symm.trans (I.traj I.i).2.1
  funext z
  have h' := congrFun (congrFun h 0) z
  simpa [convKer] using h'

theorem S'_zero : I.S'.k 0 = I.κ₀ (I.i + 1) := by
  have h := (I.S'.eq 0).symm.trans (I.traj (I.i + 1)).2.1
  funext z
  have h' := congrFun (congrFun h 0) z
  simpa [convKer] using h'

theorem scalar_ref : IsDriftScalar F E.h E.ε (I.S.at_ I.t) :=
  I.S.isScalar (I.S_zero ▸ I.form I.i) E.hh.le E.h_le_H I.abs_t_le I.t_ts.2.1

theorem strip_kappa : StripLe E.h I.κ (E.B + E.Creg * I.t) := by
  have h0 : StripLe E.h (I.κ₀ I.i) E.B := I.S_zero ▸ (I.S.strip 0).rate E.h_le_H
  have h : I.κ = I.κ₀ I.i + (I.κ - I.κ₀ I.i) := by abel
  rw [h]
  exact h0.add I.near

/-- Scalar membership of the input kernel at any smaller width. -/
theorem scalar_input {r : ℝ} (hr : 0 ≤ r) (hrh : r ≤ E.h) : IsDriftScalar F r E.ε I.κ := by
  have _ := hr
  have h0 : StripLe E.h (I.κ₀ I.i) E.B := I.S_zero ▸ (I.S.strip 0).rate E.h_le_H
  exact isDriftScalar_of (I.strip_kappa.rate hrh) (h0.rate hrh) I.total I.turn (I.form I.i)
    (I.near.rate hrh) I.t_ts.1

theorem schur_input : StepSchur φ L I.s I.κ I.C :=
  E.schur (I.scalar_input E.hh.le le_rfl) I.cov I.s

theorem schur_ref : StepSchur φ L I.s (I.S.at_ I.t) I.Cstar :=
  E.schur I.scalar_ref I.covstar I.s

theorem row_ne (y : Site I.s I.s) : ∑ x, stepAverage φ L I.s y x ≠ 0 := average_row E.regular y

theorem even_kappa (x : Lattice) : I.κ (-x) = I.κ x :=
  FreeStep.even_of_turn (fun x => (I.turn x).1) x

theorem even_ref (x : Lattice) : I.S.at_ I.t (-x) = I.S.at_ I.t x :=
  FreeStep.even_of_turn (fun x => (I.S.turn_at I.t x).1) x

theorem even_diff (x : Lattice) : (I.κ - I.S.at_ I.t) (-x) = (I.κ - I.S.at_ I.t) x := by
  simp only [Pi.sub_apply, I.even_kappa, I.even_ref]

theorem input_R : FiniteInput I.R E.h' (refMass E.H E.B) :=
  ref_input E.H_pos E.hB.le (I.loc I.i) (I.size I.i) E.h'_le_H I.abs_t_le

theorem R_K : I.R.K = planeFold (L * I.s) (convKer (I.S.at_ I.t)) := by
  unfold R
  change planeFold (L * I.s) ((I.T I.i).eval I.t).K = _
  rw [I.S.eval_eq]

theorem input_V : FiniteInput I.V E.h' (refMass E.H E.B + 1) := by
  have hM := refMass_nonneg E.H E.hB.le
  refine ⟨?_, ?_, I.V_multiF, I.V_multiG, I.V_transF, I.V_transG⟩
  · have h : I.V.F = I.R.F + (I.V.F - I.R.F) := by abel
    rw [h]
    refine (I.input_R.boundF.add I.closeF).mono (add_nonneg hM I.e₄0) le_rfl ?_
    have := I.e₄1
    linarith
  · have h : I.V.G = I.R.G + (I.V.G - I.R.G) := by abel
    rw [h]
    refine (I.input_R.boundG.add I.closeG).mono (add_nonneg hM I.e₆0) le_rfl ?_
    have := I.e₆1
    linarith

theorem input_R' : FiniteInput I.R E.h' (refMass E.H E.B + 1) := by
  have h := I.input_R
  have hM := refMass_nonneg E.H E.hB.le
  exact ⟨h.boundF.mono hM le_rfl (by linarith), h.boundG.mono hM le_rfl (by linarith),
    h.multiF, h.multiG, h.transF, h.transG⟩

theorem close_K : MatrixLe (Matrix.of I.R.K - Matrix.of I.V.K) E.h' (I.e₂ * E.mK) := by
  intro x y
  have h := E.matrix_of_strip (s := L * I.s) I.close I.even_diff x y
  have hsum (f : Lattice → ℝ) (hf : IsDriftScalar F E.h E.ε f) : Summable (fun z => |f z|) :=
    DriftMapFold.scalar_abs_summable E.hh.le hf
  rw [planeFold_conv_sub (hsum _ (I.scalar_input E.hh.le le_rfl)) (hsum _ I.scalar_ref),
    Matrix.sub_apply] at h
  rw [Matrix.sub_apply, I.R_K, I.V_K]
  change |planeFold (L * I.s) (convKer (I.S.at_ I.t)) x y -
    planeFold (L * I.s) (convKer I.κ) x y| ≤ _
  rwa [abs_sub_comm]

/-- The correction bounds between the reference and an input with the same precision
as `V`. -/
theorem corrections {A : DriftTensors d (Site (L * I.s) (L * I.s))} (hAK : A.K = I.V.K)
    (hA : FiniteInput A E.h' (refMass E.H E.B + 1)) {e₄ e₆ : ℝ} (h₄ : 0 ≤ e₄) (h₆ : 0 ≤ e₆)
    (d₄ : TensorLe (I.R.F - A.F) E.h' e₄) (d₆ : TensorLe (I.R.G - A.G) E.h' e₆)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) :
    CorrectionBounds (driftFiniteCorrections (stepAverage φ L I.s) I.R m)
      (driftFiniteCorrections (stepAverage φ L I.s) A m) E.ρ E.CL
      (I.e₂ * E.mK + e₄ + e₆) := by
  have hn : 3 ≤ L * I.s := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    exact I.hs.trans (Nat.le_mul_of_pos_left _ this)
  have hL := E.lip (I.S.at_ I.t) I.κ I.scalar_ref (I.scalar_input E.hh.le le_rfl) I.s I.hs
  have h := correction_bounds (Q := stepAverage φ L I.s) (h := E.h) (h' := E.h')
    (B := refMass E.H E.B + 1) (c := E.cL) (C := E.CL) E.h'_pos E.h'_le_h E.cL_nonneg E.hCL.le
    hL I.R_K (hAK.trans I.V_K) I.input_R' hA (mul_nonneg I.e₂0 E.mK_nonneg) h₄ h₆
    (hAK ▸ I.close_K) d₄ d₆ m hm
  have he : 0 ≤ I.e₂ * E.mK + e₄ + e₆ :=
    add_nonneg (add_nonneg (mul_nonneg I.e₂0 E.mK_nonneg) h₄) h₆
  have hC := E.hCL.le
  exact ⟨h.change₁.mono (mul_nonneg hC he) E.ρ_le_cL le_rfl,
    h.change₂.mono (mul_nonneg hC he) E.ρ_le_cL le_rfl, h.size₁.mono hC E.ρ_le_cL le_rfl,
    h.size₂.mono hC E.ρ_le_cL le_rfl⟩

theorem symm_close {m : ℕ} {A B : DriftTensor d (Site I.s I.s) m} {ρ M : ℝ}
    (h : TensorLe (A - B) ρ M) : TensorLe (B - A) ρ M := by
  intro J w hw
  have := h J w hw
  rwa [Pi.sub_apply, Pi.sub_apply, abs_sub_comm] at this

theorem swap_close {m : ℕ} {A B : DriftTensor d (Site (L * I.s) (L * I.s)) m} {ρ M : ℝ}
    (h : TensorLe (A - B) ρ M) : TensorLe (B - A) ρ M := by
  intro J w hw
  have := h J w hw
  rwa [Pi.sub_apply, Pi.sub_apply, abs_sub_comm] at this

/-- The period estimate at this square. -/
theorem period_at (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) :
    TensorLe (fun J w =>
      driftFiniteMap (stepAverage φ L I.s) I.R I.t m J w -
        I.r * (((I.T (I.i + 1)).eval (I.t / I.r)).fold (Periods.square I.s I.s)).entry m J w)
      E.ρ (E.CP * (I.t ^ (4 - m / 2) + I.t ^ 3)) := by
  have h := (E.period I.κ₀ I.polys I.T I.M I.α I.ζ
    (fun i => ⟨I.form i, I.size i, I.coef i, I.loc i⟩) I.traj I.i I.s I.hs m hm I.t I.ht
    (I.ht_le.trans E.ts_P)).2
  have h3 : I.t * Real.exp (-E.cP * I.s) ≤ I.t ^ 3 := by
    rw [pow_succ' I.t 2]
    exact mul_le_mul_of_nonneg_left I.hexp I.ht.le
  have h0 : 0 ≤ E.CP * (I.t ^ (4 - m / 2) + I.t ^ 3) :=
    mul_nonneg E.hCP.le (add_nonneg (pow_nonneg I.ht.le _) (pow_nonneg I.ht.le _))
  refine (tensorLe_of_periods E.cP_nonneg h0 (h.trans (ENNReal.ofReal_le_ofReal ?_))).mono h0
    E.ρ_le_cP le_rfl
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) E.hCP.le

/-- The constant of the order-two estimate. -/
@[expose] def K₂ (E : Setting φ F d L) : ℝ := E.Creg + 2 * E.CP + 2 * E.CL * (E.mK + 1)

theorem K₂_nonneg (E : Setting φ F d L) : 0 ≤ K₂ E := by
  have := E.hCreg
  have := E.hCP
  have := E.hCL
  have := E.mK_nonneg
  unfold K₂
  positivity

/-- Order two: the output precision is the fold of `W` up to a small matrix. -/
theorem order_two_bound (hd : 0 < d) {K : Matrix (Site I.s I.s) (Site I.s I.s) ℝ}
    (hJ : TensorLe ((fun J w => K (J 0) (J 1) * inner ℝ (w 0) (w 1)) -
      driftFiniteMap (stepAverage φ L I.s) I.V I.t 2) E.ρ (E.Creg * I.t ^ (5 / 2 : ℝ))) :
    MatrixLe (K - planeFold I.s (convKer I.W)) E.ρ (K₂ E * I.err) := by
  have hVsch := I.schur_input
  have hRsch := I.schur_ref
  have hFV (J : Fin 2 → Site I.s I.s) (w : Fin 2 → Amb d) :=
    finiteMap_two (stepAverage φ L I.s) I.V I.t I.row_ne I.V_multiF I.V_multiG
      (planeFold I.s (convKer ((ordinaryGrid φ L).nextForm I.C)))
      (by rw [I.V_K]; exact hVsch.schur) hVsch.symm J w
  have hFR (J : Fin 2 → Site I.s I.s) (w : Fin 2 → Amb d) :=
    finiteMap_two (stepAverage φ L I.s) I.R I.t I.row_ne I.input_R.multiF I.input_R.multiG
      (planeFold I.s (convKer ((ordinaryGrid φ L).nextForm I.Cstar)))
      (by rw [I.R_K]; exact hRsch.schur) hRsch.symm J w
  have hper : TensorLe (driftFiniteMap (stepAverage φ L I.s) I.R I.t 2 - fun J w =>
      I.r * (planeFold I.s (convKer (I.S'.at_ (I.t / I.r))) (J 0) (J 1) *
        inner ℝ (w 0) (w 1))) E.ρ (E.CP * (I.t ^ 3 + I.t ^ 3)) := by
    have h := I.period_at 2 (Or.inl rfl)
    have he : (((I.T (I.i + 1)).eval (I.t / I.r)).fold (Periods.square I.s I.s)).K =
        planeFold I.s (convKer (I.S'.at_ (I.t / I.r))) := by
      change planeFold I.s ((I.T (I.i + 1)).eval (I.t / I.r)).K = _
      rw [I.S'.eval_eq]
    intro J w hw
    have h' := h J w hw
    simp only [DriftTensors.entry, he] at h'
    exact h'
  have h6 : TensorLe (I.R.G - I.V.G) E.h' I.e₆ := I.swap_close I.closeG
  have h4 : TensorLe (I.R.F - I.V.F) E.h' I.e₄ := I.swap_close I.closeF
  have zero {m : ℕ} (A : DriftTensor d (Site (L * I.s) (L * I.s)) m) :
      TensorLe (A - A) E.h' 0 := by
    intro J w _
    simp
  have c₁ := I.corrections (A := ⟨I.V.K, I.V.F, I.R.G⟩) rfl
    ⟨I.input_V.boundF, I.input_R'.boundG, I.V_multiF, I.input_R.multiG, I.V_transF,
      I.input_R.transG⟩ I.e₄0 le_rfl h4 (zero I.R.G) 2 (Or.inl rfl)
  have c₂ := I.corrections (A := I.V) rfl I.input_V I.e₄0 I.e₆0 h4 h6 2 (Or.inl rfl)
  have d₁ : TensorLe ((driftFiniteCorrections (stepAverage φ L I.s) I.V 2).1 -
      (driftFiniteCorrections (stepAverage φ L I.s) I.R 2).1) E.ρ
      (E.CL * (I.e₂ * E.mK + I.e₄ + 0)) := c₁.change₁
  have h := order_two hd I.ht.le (K := K) (J := fun J w => K (J 0) (J 1) * inner ℝ (w 0) (w 1))
    (fun _ _ => rfl) hFV hFR hJ hper d₁ c₂.change₂
  have hW : planeFold I.s (convKer I.W) =
      I.r • planeFold I.s (convKer (I.S'.at_ (I.t / I.r))) +
        planeFold I.s (convKer ((ordinaryGrid φ L).nextForm I.C)) -
        planeFold I.s (convKer ((ordinaryGrid φ L).nextForm I.Cstar)) := by
    have hS : Summable (fun x => |I.S'.at_ (I.t / I.r) x|) :=
      (I.S'.strip_at I.abs_t_div).abs_summable E.H_pos.le
    have hrS : Summable (fun x => |I.r * I.S'.at_ (I.t / I.r) x|) := by
      simp_rw [abs_mul]
      exact hS.mul_left _
    have hsum : Summable (fun x => |((fun y => I.r * I.S'.at_ (I.t / I.r) y) +
        (ordinaryGrid φ L).nextForm I.C) x|) :=
      (hrS.add hVsch.summable).of_nonneg_of_le (fun _ => abs_nonneg _)
        fun x => abs_add_le _ _
    unfold W
    rw [planeFold_conv_sub hsum hRsch.summable, planeFold_conv_add hrS hVsch.summable,
      planeFold_conv_smul]
  rw [hW]
  intro x y
  refine (h x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have ht := I.ht.le
  have ht1 := I.t_le_one
  have h2 := I.e₂0
  have h4 := I.e₄0
  have h6 := I.e₆0
  have h3 := I.t3_le
  have h52 := I.t52_pos.le
  have hm := E.mK_nonneg
  have hC := E.hCL.le
  have htt : I.t ^ 2 ≤ I.t := by nlinarith [I.ht]
  have hinner : I.t * (I.e₂ * E.mK + I.e₄) ≤ (E.mK + 1) * I.err := by
    have h1 : I.t * I.e₂ + I.t * I.e₄ ≤ I.err := by
      unfold err
      have := mul_nonneg (sq_nonneg I.t) h6
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 (add_nonneg hm zero_le_one)
    have h7 := mul_nonneg ht h2
    have h8 := mul_nonneg hm (mul_nonneg ht h4)
    nlinarith
  have hfull : I.t ^ 2 * (I.e₂ * E.mK + I.e₄ + I.e₆) ≤ (E.mK + 1) * I.err := by
    have h1 : I.t ^ 2 * (I.e₂ * E.mK + I.e₄ + I.e₆) ≤
        E.mK * (I.t * I.e₂) + I.t * I.e₄ + I.t ^ 2 * I.e₆ := by
      have a := mul_le_mul_of_nonneg_right htt (mul_nonneg h2 hm)
      have b := mul_le_mul_of_nonneg_right htt h4
      nlinarith
    have h5 : E.mK * (I.t * I.e₂) + I.t * I.e₄ + I.t ^ 2 * I.e₆ ≤ (E.mK + 1) * I.err := by
      unfold err
      have a := mul_nonneg ht h2
      have b := mul_nonneg ht h4
      have c := mul_nonneg (sq_nonneg I.t) h6
      nlinarith [mul_nonneg hm b, mul_nonneg hm c, mul_nonneg hm h52]
    exact h1.trans h5
  have h52e : I.t ^ (5 / 2 : ℝ) ≤ I.err := by
    unfold err
    have a := mul_nonneg ht h2
    have b := mul_nonneg ht h4
    have c := mul_nonneg (sq_nonneg I.t) h6
    linarith
  have a1 := mul_le_mul_of_nonneg_left h52e E.hCreg.le
  have a2 := mul_le_mul_of_nonneg_left (h3.trans h52e) (by
    have := E.hCP
    positivity : (0 : ℝ) ≤ 2 * E.CP)
  have a3 := mul_le_mul_of_nonneg_left hinner hC
  have a4 := mul_le_mul_of_nonneg_left hfull hC
  unfold K₂
  nlinarith

end Instance

end

end SigmaModel.ReferenceJetStep
