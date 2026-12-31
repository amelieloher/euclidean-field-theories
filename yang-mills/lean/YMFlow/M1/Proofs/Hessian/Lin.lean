module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Derivs

/-!
# Hessian, helper: the scores as linear forms of `exp`

`ρ(V q⁻¹) = 1 - λ_q(V)` with a real-linear form `λ_q` of the matrix `V`, continuous in `q`; so the
derivatives of `t ↦ Σ_f ρ(exp(s(B + slice t))_f q_f⁻¹)` are `-Σ_f λ_{q_f}(D^k exp ...)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Hessian

variable {N : ℕ}

/-- The real-linear form `M ↦ Re tr(M c) / N`. -/
def lamL (c : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ where
  toFun M := (M * c).trace.re / N
  map_add' M M' := by simp [Matrix.add_mul, Matrix.trace_add, add_div]
  map_smul' r M := by
    simp [Matrix.trace_smul, mul_div_assoc]

/-- The continuous real-linear form `M ↦ Re tr(M c) / N`. -/
def lam (c : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (lamL c)

theorem lam_apply (c M : Matrix (Fin N) (Fin N) ℂ) : lam c M = (M * c).trace.re / N := rfl

theorem rho_mul_inv (V q : SU N) :
    rho (V * q⁻¹) = 1 - lam ((q⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) (V : Matrix (Fin N) (Fin N) ℂ) := by
  simp [rho, lam_apply]

theorem continuous_lam_left (M : Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun c : Matrix (Fin N) (Fin N) ℂ => lam c M := by
  simp only [lam_apply]
  fun_prop

theorem norm_entry_le (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def]
  have hs : ‖A i j‖ ^ (2 : ℝ) ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ (2 : ℝ) :=
    calc ‖A i j‖ ^ (2 : ℝ) ≤ ∑ j', ‖A i j'‖ ^ (2 : ℝ) :=
          Finset.single_le_sum (f := fun j' => ‖A i j'‖ ^ (2 : ℝ))
            (fun _ _ => by positivity) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ (2 : ℝ) :=
          Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖ ^ (2 : ℝ))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖A i j‖ = (‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hs (by norm_num)

theorem norm_unitary_le (c : Matrix (Fin N) (Fin N) ℂ) (hc : c ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖c‖ ≤ N := by
  rw [Matrix.frobenius_norm_def]
  have h1 : ∀ i j, ‖c i j‖ ^ (2 : ℝ) ≤ 1 := fun i j => by
    have := entry_norm_bound_of_unitary hc i j
    calc ‖c i j‖ ^ (2 : ℝ) ≤ 1 ^ (2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) this (by norm_num)
      _ = 1 := Real.one_rpow _
  have h2 : ∑ i, ∑ j, ‖c i j‖ ^ (2 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    calc _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = (N : ℝ) ^ (2 : ℝ) := by simp [pow_two]
  calc _ ≤ ((N : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          h2 (by norm_num)
    _ = N := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

theorem abs_lam_le (c M : Matrix (Fin N) (Fin N) ℂ) (hc : c ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    |lam c M| ≤ N * ‖M‖ := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp [lam_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [lam_apply, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |((M * c).trace).re| ≤ ‖(M * c).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖(M * c) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖M * c‖ := Finset.sum_le_sum fun i _ => norm_entry_le _ i i
    _ = N * ‖M * c‖ := by simp
    _ ≤ N * (‖M‖ * ‖c‖) := mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) hNpos.le
    _ ≤ N * (‖M‖ * N) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_unitary_le c hc)
        (norm_nonneg _)) hNpos.le
    _ = N * ‖M‖ * N := by ring

/-- The matrix `q⁻¹`. -/
def cinv (q : SU N) : Matrix (Fin N) (Fin N) ℂ := ((q⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)

theorem cinv_mem (q : SU N) : cinv q ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (q⁻¹).2).1

/-! ## The matrix exponential -/

/-- `Y ↦ exp(sY)` as a matrix. -/
def Tm (N : ℕ) (s : ℝ) (Y : Lie N) : Matrix (Fin N) (Fin N) ℂ := (expSU (s • Y) : Matrix (Fin N) (Fin N) ℂ)

/-- The consequences of Fact 2.6(d) used here: smoothness and the bounds of the derivatives of order
`1` and `2` in unit directions. -/
structure TBounds (N : ℕ) (s : ℝ) : Prop where
  smooth : ContDiff ℝ 2 (Tm N s)
  d1 : ∀ (A : Lie N) (Xs : Fin 1 → Lie N), (∀ i, ‖Xs i‖ ≤ 1) →
    ‖iteratedFDeriv ℝ 1 (Tm N s) A Xs‖ ≤ (Real.sqrt N * s) ^ 1
  d2 : ∀ (A : Lie N) (Xs : Fin 2 → Lie N), (∀ i, ‖Xs i‖ ≤ 1) →
    ‖iteratedFDeriv ℝ 2 (Tm N s) A Xs‖ ≤ (Real.sqrt N * s) ^ 2

theorem tBounds_of (hE : YMFlow.Facts.Calc.ExpBoundsStmt N) {s : ℝ} (hs : 0 < s) : TBounds N s := by
  have h1 := (hE.2 1 le_rfl).1 s hs
  have h2 := (hE.2 2 (by norm_num)).1 s hs
  exact ⟨contDiff_iff_contDiffAt.2 fun A => (h2 A).1, fun A Xs hX => (h1 A).2 Xs hX,
    fun A Xs hX => (h2 A).2 Xs hX⟩

/-- `Y ↦ Re tr(exp(sY) c)/N`. -/
def tau (N : ℕ) (s : ℝ) (c : Matrix (Fin N) (Fin N) ℂ) (Y : Lie N) : ℝ := lam c (Tm N s Y)

theorem contDiff_tau {s : ℝ} (hs : TBounds N s) (c : Matrix (Fin N) (Fin N) ℂ) :
    ContDiff ℝ 2 (tau N s c) :=
  (lam c).contDiff.comp hs.smooth

theorem iteratedFDeriv_tau {s : ℝ} (hs : TBounds N s) (c : Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
    (hj : j ≤ 2) (Y : Lie N) (Xs : Fin j → Lie N) :
    iteratedFDeriv ℝ j (tau N s c) Y Xs = lam c (iteratedFDeriv ℝ j (Tm N s) Y Xs) := by
  have := (lam c).iteratedFDeriv_comp_left (hs.smooth.contDiffAt (x := Y)) (i := j)
    (by exact_mod_cast hj)
  exact congrFun (congrArg DFunLike.coe this) Xs

theorem abs_iteratedFDeriv_tau {s : ℝ} (hs : TBounds N s) {c : Matrix (Fin N) (Fin N) ℂ}
    (hc : c ∈ Matrix.unitaryGroup (Fin N) ℂ) (Y : Lie N) :
    (∀ Xs : Fin 1 → Lie N, (∀ i, ‖Xs i‖ ≤ 1) →
      |iteratedFDeriv ℝ 1 (tau N s c) Y Xs| ≤ N * (Real.sqrt N * s)) ∧
    ∀ Xs : Fin 2 → Lie N, (∀ i, ‖Xs i‖ ≤ 1) →
      |iteratedFDeriv ℝ 2 (tau N s c) Y Xs| ≤ N * (Real.sqrt N * s) ^ 2 := by
  refine ⟨fun Xs hX => ?_, fun Xs hX => ?_⟩
  · rw [iteratedFDeriv_tau hs c 1 (by norm_num)]
    have := hs.d1 Y Xs hX
    rw [pow_one] at this
    exact (abs_lam_le c _ hc).trans (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
  · rw [iteratedFDeriv_tau hs c 2 le_rfl]
    exact (abs_lam_le c _ hc).trans
      (mul_le_mul_of_nonneg_left (hs.d2 Y Xs hX) (Nat.cast_nonneg _))

theorem continuous_iteratedFDeriv_tau {s : ℝ} (hs : TBounds N s) (j : ℕ) (hj : j ≤ 2) (Y : Lie N)
    (Xs : Fin j → Lie N) :
    Continuous fun c : Matrix (Fin N) (Fin N) ℂ => iteratedFDeriv ℝ j (tau N s c) Y Xs := by
  simp_rw [iteratedFDeriv_tau hs _ j hj]
  exact continuous_lam_left _

end YMFlow.M1.Hessian
