module

public import SigmaModel.Statements.Bg.Oper.TraceClass

/-!
# TraceSpectralPowers and TracePowerLaws (L6219–L6233, L7115–L7119)

Construct the powers as bounded real diagonal operators in Hilbert-basis coordinates.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg

section Diagonal

variable {ι : Type*}

local notation "Coordinates" => lp (fun _ : ι => ℂ) 2

private theorem diagonal_bound {w : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) (x : Coordinates) (i : ι) :
    ‖(w i : ℂ) * x i‖ ≤ ‖((C : ℂ) • x : Coordinates) i‖ := by
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

private noncomputable def diagonalLinear (w : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) : Coordinates →ₗ[ℂ] Coordinates where
  toFun x := ⟨fun i => (w i : ℂ) * x i,
    (lp.memℓp ((C : ℂ) • x)).mono' (diagonal_bound hC hw x)⟩
  map_add' _ _ := lp.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := lp.ext (funext fun _ => mul_left_comm _ _ _)

private noncomputable def diagonal (w : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) : Coordinates →L[ℂ] Coordinates :=
  (diagonalLinear w C hC hw).mkContinuous C fun x => by
    calc
      ‖diagonalLinear w C hC hw x‖ ≤ ‖(C : ℂ) • x‖ :=
        lp.norm_mono (by norm_num) (diagonal_bound hC hw x)
      _ = C * ‖x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]

private theorem diagonal_apply {w : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) (x : Coordinates) (i : ι) :
    diagonal w C hC hw x i = (w i : ℂ) • x i := rfl

private theorem diagonal_positive {w : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) (hw₀ : ∀ i, 0 ≤ w i) :
    (diagonal w C hC hw).IsPositive := by
  let D := diagonal w C hC hw
  have hD (x : Coordinates) (i : ι) : D x i = (w i : ℂ) • x i :=
    diagonal_apply hC hw x i
  constructor
  · intro x y
    change ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ
    rw [← (lp.hasSum_inner (D x) y).tsum_eq, ← (lp.hasSum_inner x (D y)).tsum_eq]
    congr 1
    funext i
    rw [hD, hD]
    exact (inner_smul_real_left (𝕜 := ℂ) (x i) (y i) (w i)).trans
      (inner_smul_real_right (𝕜 := ℂ) (x i) (y i) (w i)).symm
  · intro x
    change 0 ≤ (⟪D x, x⟫_ℂ).re
    have h := lp.hasSum_inner (𝕜 := ℂ) (D x) x
    rw [← h.tsum_eq, Complex.re_tsum h.summable]
    apply tsum_nonneg
    intro i
    have hinner : ⟪D x i, x i⟫_ℂ = w i • ⟪x i, x i⟫_ℂ :=
      (congrArg (fun z : ℂ => ⟪z, x i⟫_ℂ) (hD x i)).trans
        (inner_smul_real_left (𝕜 := ℂ) (x i) (x i) (w i))
    calc
      0 ≤ w i * (⟪x i, x i⟫_ℂ).re := mul_nonneg (hw₀ i) (inner_self_nonneg (𝕜 := ℂ))
      _ = (⟪D x i, x i⟫_ℂ).re := by
        simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] using (congrArg Complex.re hinner).symm

end Diagonal

section Powers

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem exists_diagonal_on_basis (e : HilbertBasis ι ℂ E) {w : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) (hw₀ : ∀ i, 0 ≤ w i) :
    ∃ T : E →L[ℂ] E, T.IsPositive ∧ ∀ i, T (e i) = (w i : ℂ) • e i := by
  classical
  let D := diagonal w C hC hw
  let T := e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    D ∘L e.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hT (x : E) : T x = e.repr.symm (D (e.repr x)) := rfl
  have hd := diagonal_positive hC hw hw₀
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
    simp only [← e.repr.inner_map_map, hT, LinearIsometryEquiv.apply_symm_apply]
    exact hd.inner_left_eq_inner_right _ _
  · intro x
    change 0 ≤ (⟪T x, x⟫_ℂ).re
    rw [← e.repr.inner_map_map, hT, e.repr.apply_symm_apply]
    exact hd.re_inner_nonneg_left _
  · intro i
    apply e.repr.injective
    simp only [hT, LinearIsometryEquiv.apply_symm_apply, map_smul, e.repr_self]
    apply lp.ext
    funext j
    change diagonal w C hC hw (lp.single 2 i 1) j = _
    rw [diagonal_apply]
    change (w j : ℂ) • (lp.single 2 i (1 : ℂ) : lp (fun _ : ι => ℂ) 2) j =
      (w i : ℂ) • (lp.single 2 i (1 : ℂ) : lp (fun _ : ι => ℂ) 2) j
    by_cases h : j = i
    · subst j
      rfl
    · simp [lp.single_apply, h]

theorem TraceSpectralPowers.proof : TraceSpectralPowers.Stmt := by
  classical
  intro E _ _ _ A ι e ev he
  have h (a : ℝ) (ha : 0 ≤ a) : ∃ T : E →L[ℂ] E,
      T.IsPositive ∧ ∀ i, T (e i) = (ev i ^ a : ℝ) • e i := by
    refine exists_diagonal_on_basis e (w := fun i => ev i ^ a) (C := ‖A‖ ^ a)
      (Real.rpow_nonneg (norm_nonneg A) a) ?_ (fun i => Real.rpow_nonneg (he i).1.1 a)
    intro i
    rw [abs_of_nonneg (Real.rpow_nonneg (he i).1.1 a)]
    exact Real.rpow_le_rpow (he i).1.1 (he i).1.2 ha
  choose Q hQ using h
  exact ⟨fun a => if ha : 0 ≤ a then Q a ha else 0, fun a ha => by
    simpa only [dite_eq_left ha] using hQ a ha⟩

omit [CompleteSpace E] in
private theorem eq_of_eq_on_hilbertBasis (e : HilbertBasis ι ℂ E) {A B : E →L[ℂ] E}
    (h : ∀ i, A (e i) = B (e i)) : A = B := by
  ext x : 1
  exact ((e.hasSum_repr x).mapL A).unique (by
    simpa only [map_smul, h] using (e.hasSum_repr x).mapL B)

private theorem pow_apply_basis {A : E →L[ℂ] E} {e : HilbertBasis ι ℂ E}
    {ev : ι → ℝ} (he : TraceClass.IsEigenbasis A e ev) (i : ι) (m : ℕ) :
    (A ^ m) (e i) = ((ev i : ℂ) ^ m) • e i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, (he i).2, map_smul, ih, smul_smul,
        pow_succ']

theorem TracePowerLaws.proof : TracePowerLaws.Stmt := by
  intro E _ _ _ A ι e ev P he hP
  constructor
  · intro m
    apply eq_of_eq_on_hilbertBasis e
    intro i
    rw [(hP m (Nat.cast_nonneg m)).2 i, pow_apply_basis he, Real.rpow_natCast]
    change ((↑(ev i ^ m) : ℂ) • e i) = ((ev i : ℂ) ^ m) • e i
    rw [Complex.ofReal_pow]
  · intro a b ha hb
    apply eq_of_eq_on_hilbertBasis e
    intro i
    rw [(hP (a + b) (add_nonneg ha hb)).2 i, mul_apply_eq_comp, (hP b hb).2 i]
    change (ev i ^ (a + b) : ℝ) • e i = P a ((↑(ev i ^ b) : ℂ) • e i)
    rw [map_smul, (hP a ha).2 i]
    change ((↑(ev i ^ (a + b)) : ℂ) • e i) = (↑(ev i ^ b) : ℂ) • (↑(ev i ^ a) : ℂ) • e i
    rw [smul_smul, Real.rpow_add_of_nonneg (he i).1.1 ha hb, Complex.ofReal_mul, mul_comm]

end Powers

end SigmaModel.Bg


