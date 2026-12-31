module

public import YMFlow.M456.Statements.Typical
public import YMFlow.M456.Statements.Matrix
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M456.Proofs.LocalMatrix.Assemble
public import YMFlow.M456.Proofs.LocalMatrix.Consts
public import YMFlow.Lib.Laplace.Laplace01

/-!
# l.localmatrix, Lemma 13.1: the local matrix bound

For a link `e`, `Σ_f |block(Hess S(U) - β K[U])(e,f)| ≤ C + Cβ Σ_p e^{-c dist(e,p)} |U(p)|` with
`c = K.c/8`. The block at `(e,f)` is split as in 13:28 (`block_le`): the terms `E_X` (x.omission at
`D = 1`, `j = 2`, `ESum`), the terms `a_X ∘ θ_z` of `W` (`Sums`, `Geometry`, `WTerm`, `Transfer`) and the block
of `Hess H(1) - βK^Λ` (the sentence after c.matrix (ii), `FlatK` at `D = 1`). The large sets `X` contribute
`β e^{-c(L-4)/8}`, bounded by s.side.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow YMFlow.M2

/-- s.side: `β_m ≤ 2β_* + 2κ log b + 2κ log L`. -/
theorem beta_le_log {N : ℕ} {ε : ℝ} {K : Construction N ε} (hSide : Side.Stmt N ε K) (F : Flow K) (m : ℕ)
    (hm : F.Def m) :
    F.βs m ≤ (2 * K.βstar + 2 * (kappa N * Real.log K.b)) +
      2 * kappa N * Real.log ((F.side m : ℕ) : ℝ) := by
  obtain ⟨-, h2, h3⟩ := hSide F m hm
  have hκ := YMFlow.Lib.Laplace.kappa_pos N K.two_le_N
  have hL : (0 : ℝ) < ((F.side m : ℕ) : ℝ) := by exact_mod_cast (F.side m).pos
  have h4 := Real.le_log_iff_exp_le hL |>.2 (h3.trans h2)
  rw [div_le_iff₀ hκ] at h4
  linarith

/-- The terms `E_X`: `Σ_f Σ_X |D²E_X(U)(e,f)| ≤ |C₀| (c/10)^{-10}` (x.omission, `β^{-c} (log β)^{10}`). -/
theorem sum_E_le {N : ℕ} {ε : ℝ} {K : Construction N ε} {CO : ℝ}
    (hCO : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N))
      (e : Link (Torus (F.side m))) (r : ℝ), 0 ≤ r → ∀ j' : ℕ, j' < 6 →
        eTermSum F m hm (fun X => r ≤ (sdiam X : ℝ)) U e 1 j' ≤
          ENNReal.ofReal (CO * F.βs m ^ (((j' : ℝ) + 1) / 2 - 1 - K.c) *
            Real.log (F.βs m) ^ (2 * 1 + 8 * (j' : ℝ)) *
              Real.exp (-(K.c / 2 * r / Real.log (F.βs m) ^ 2))))
    (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) (e : Link (Torus (F.side m))) :
    ∑ f, ∑ X, (grpCoef ((F.adm m hm).E X) X U ![e, f]).toReal ≤ |CO| / (K.c / 10) ^ (10 : ℝ) := by
  have h := hCO F m hm U e 0 le_rfl 1 (by norm_num)
  have e1 : CO * F.βs m ^ ((((1 : ℕ) : ℝ) + 1) / 2 - 1 - K.c) *
      Real.log (F.βs m) ^ (2 * 1 + 8 * ((1 : ℕ) : ℝ)) *
        Real.exp (-(K.c / 2 * 0 / Real.log (F.βs m) ^ 2)) =
      CO * F.βs m ^ (-K.c) * Real.log (F.βs m) ^ (10 : ℝ) := by
    have h1 : (((1 : ℕ) : ℝ) + 1) / 2 - 1 - K.c = -K.c := by push_cast; ring
    have h2 : (2 * 1 + 8 * ((1 : ℕ) : ℝ)) = 10 := by push_cast; ring
    rw [h1, h2, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  rw [e1] at h
  have hfin : eTermSum F m hm (fun X => (0 : ℝ) ≤ (sdiam X : ℝ)) U e 1 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine (sum_f_grp_le F m hm U e hfin).trans ?_
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal']
  have hβ : (1 : ℝ) ≤ F.βs m := by linarith [(F.adm m hm).three_le]
  exact max_le (pow_log_le K.c_pos hβ) (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [K.c_pos]) _))

/-- The flat blocks at level `m`, summed over `f`. -/
theorem sum_flat_le {N : ℕ} {ε : ℝ} {K : Construction N ε} {CF : ℝ}
    (hCF : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
      ∑ f, (1 + (ldist e f : ℝ)) ^ (1 : ℝ) *
        matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f -
          (F.βs m * perKern (F.side m) (F.side m) (Kseq K.params m) e f) •
            (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) ≤ CF)
    (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))) :
    ∑ f, matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f -
      (F.βs m * perKern (F.side m) (F.side m) (Kseq K.params m) e f) •
        (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) ≤ CF := by
  have h := hCF F m hm e
  simp only [Real.rpow_one] at h
  refine le_trans (Finset.sum_le_sum fun f _ => ?_) h
  exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- `β` times the large-set factor is bounded, by `Side`. -/
theorem side_bound {N : ℕ} {ε : ℝ} {K : Construction N ε} (hSide : Side.Stmt N ε K) (F : Flow K) (m : ℕ)
    (hm : F.Def m) :
    F.βs m * Real.exp (-(K.c * (((F.side m : ℕ) : ℝ) - 4) / 8)) ≤
      Real.exp (4 * (K.c / 8)) * (|2 * K.βstar + 2 * (kappa N * Real.log K.b)| + 2 * kappa N / (K.c / 8)) := by
  have hN := K.two_le_N
  have hκ : 0 < K.c := K.c_pos
  have hL1 : (1 : ℝ) ≤ ((F.side m : ℕ) : ℝ) := by exact_mod_cast (F.side m).pos
  have := side_exp_le (a := K.c / 8) (by positivity) (by linarith [YMFlow.Lib.Laplace.kappa_pos N hN]) hL1
    (beta_le_log hSide F m hm)
  have e1 : -(K.c * (((F.side m : ℕ) : ℝ) - 4) / 8) = -(K.c / 8 * (((F.side m : ℕ) : ℝ) - 4)) := by ring
  rw [e1]
  exact this

/-- The sum over `f` of the norms of the blocks at `(e, f)`, for one level of one flow. -/
theorem sum_block_le {N : ℕ} {ε : ℝ} {K : Construction N ε} (hT : TreeGauge.TStmt N) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Cs * absSU V) {CO CF : ℝ}
    (hCO : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N))
      (e : Link (Torus (F.side m))) (r : ℝ), 0 ≤ r → ∀ j' : ℕ, j' < 6 →
        eTermSum F m hm (fun X => r ≤ (sdiam X : ℝ)) U e 1 j' ≤
          ENNReal.ofReal (CO * F.βs m ^ (((j' : ℝ) + 1) / 2 - 1 - K.c) *
            Real.log (F.βs m) ^ (2 * 1 + 8 * (j' : ℝ)) *
              Real.exp (-(K.c / 2 * r / Real.log (F.βs m) ^ 2))))
    (hCF : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
      ∑ f, (1 + (ldist e f : ℝ)) ^ (1 : ℝ) *
        matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f -
          (F.βs m * perKern (F.side m) (F.side m) (Kseq K.params m) e f) •
            (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) ≤ CF)
    (hSide : Side.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N))
    (e : Link (Torus (F.side m))) :
    ∑ f, matOpNorm (blockOf (formMat (vHess (F.S m hm) U) - F.βs m • F.Ktransported m U) e f) ≤
      (2 * (|CO| / (K.c / 10) ^ (10 : ℝ)) + CF + M2c K.c * (ENNReal.ofReal (K.Cj 2)).toReal *
        (Real.exp (4 * (K.c / 8)) *
          (|2 * K.βstar + 2 * (kappa N * Real.log K.b)| + 2 * kappa N / (K.c / 8)))) +
      M1c N K.c Cs * (ENNReal.ofReal (K.Cj 3)).toReal * (F.βs m * plaqSum (K.c / 8) U e.1) := by
  have hN := K.two_le_N
  have hκ : 0 < K.c := K.c_pos
  set CS := Real.exp (4 * (K.c / 8)) * (|2 * K.βstar + 2 * (kappa N * Real.log K.b)| + 2 * kappa N / (K.c / 8))
  set C2 := (ENNReal.ofReal (K.Cj 2)).toReal
  set C3 := (ENNReal.ofReal (K.Cj 3)).toReal
  set d := F.adm m hm
  have hβ0 : 0 ≤ F.βs m := by linarith [d.three_le]
  have hS : F.S m hm = Sd d := rfl
  have hK : F.Ktransported m U = transportedKern (Kseq K.params m) U := rfl
  have hblock := fun f => block_le hT hCs hlog hN hκ d hβ0 (Kseq K.params m) U e f
  rw [← hS, ← hK] at hblock
  refine (Finset.sum_le_sum fun f _ => hblock f).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hW := sum_f_tB_le d.W hCs U e
  have hE1 := sum_E_le hCO F m hm U e
  have hE2 := sum_E_le hCO F m hm 1 e
  have hF := sum_flat_le hCF F m hm e
  have hside := side_bound hSide F m hm
  have hPe : 0 ≤ F.βs m * plaqSum (K.c / 8) U e.1 := mul_nonneg hβ0 (plaqSum_nonneg _ _ _)
  have hM1 : 0 ≤ M1c N K.c Cs * C3 := by
    have := one_le_gD N
    unfold M1c K2c K1c
    positivity
  have hM2 : 0 ≤ M2c K.c * C2 := by unfold M2c K2c; positivity
  have h1 : F.βs m * ∑ f, ∑ z, ∑' X, tB d.W Cs U e f X z ≤
      M1c N K.c Cs * C3 * (F.βs m * plaqSum (K.c / 8) U e.1) + M2c K.c * C2 * CS := by
    calc F.βs m * ∑ f, ∑ z, ∑' X, tB d.W Cs U e f X z ≤ F.βs m *
          (M1c N K.c Cs * plaqSum (K.c / 8) U e.1 * C3 +
            M2c K.c * Real.exp (-(K.c * (((F.side m : ℕ) : ℝ) - 4) / 8)) * C2) :=
          mul_le_mul_of_nonneg_left hW hβ0
      _ = M1c N K.c Cs * C3 * (F.βs m * plaqSum (K.c / 8) U e.1) +
            M2c K.c * C2 * (F.βs m * Real.exp (-(K.c * (((F.side m : ℕ) : ℝ) - 4) / 8))) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hside hM2)
  linarith

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M456.CgmMatrix.Stmt N ε K) → (_root_.YMFlow.M2.Omission.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.Side.Stmt N ε K) → (_root_.YMFlow.CubeGauge.Stmt N ε K) → (_root_.YMFlow.Commutant.Stmt N) → (_root_.YMFlow.TreeGauge.Stmt N) → (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.M456.LocalMatrix.Stmt N ε K := by
  intro N ε K hCgm hOm _ hSide _ _ hTG hSU
  refine ⟨hCgm.1, ?_⟩
  obtain ⟨-, -, -, -, ⟨Cs, hCs, hlog⟩, -⟩ := hSU K.two_le_N
  obtain ⟨CO, hCO⟩ := hOm.1 1 le_rfl
  obtain ⟨CF, hCF⟩ := hCgm.2.2.2 1 le_rfl
  have hκ : 0 < K.c := K.c_pos
  set C0 := 2 * (|CO| / (K.c / 10) ^ (10 : ℝ)) + CF + M2c K.c * (ENNReal.ofReal (K.Cj 2)).toReal *
    (Real.exp (4 * (K.c / 8)) * (|2 * K.βstar + 2 * (kappa N * Real.log K.b)| + 2 * kappa N / (K.c / 8)))
  set C1 := M1c N K.c Cs * (ENNReal.ofReal (K.Cj 3)).toReal
  refine ⟨K.c / 8, max C0 C1, by positivity, fun F m hm U e => ?_⟩
  have h : _ ≤ C0 + C1 * (F.βs m * plaqSum (K.c / 8) U e.1) := sum_block_le hTG.2.1 hCs.le hlog hCO hCF hSide F m hm U e
  have hPe : 0 ≤ F.βs m * plaqSum (K.c / 8) U e.1 :=
    mul_nonneg (by linarith [(F.adm m hm).three_le]) (plaqSum_nonneg _ _ _)
  have h2 : C1 * (F.βs m * plaqSum (K.c / 8) U e.1) ≤ max C0 C1 * F.βs m * plaqSum (K.c / 8) U e.1 := by
    rw [mul_assoc (max C0 _)]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hPe
  have h3 : C0 ≤ max C0 C1 := le_max_left _ _
  change _ ≤ max C0 C1 + max C0 C1 * F.βs m * plaqSum (K.c / 8) U e.1
  linarith

end YMFlow.M456.Proofs.LocalMatrix
