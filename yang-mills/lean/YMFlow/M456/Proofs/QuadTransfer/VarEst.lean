module

public import YMFlow.M456.Proofs.QuadTransfer.HessMom
public import YMFlow.M456.Proofs.QuadTransfer.Setup
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: the variance of `F̃ = ½Σ_a F_{p₀,u_a}²` and its distance from `F`

`α²Var_μ F̃ ≤ E_G[(𝔣°)²] + error` by the moments of order two and four at `p₀` (`var_ftil_le`);
`F - F̃ = O(|U(p₀)|³)` (`plaqRho_sub_ftil`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar YMFlow.M456

variable {N : ℕ} {L : ℕ+} {R : ℕ}

/-- `∫(V - EV)² = ∫V² - (EV)²`. -/
theorem integral_sub_sq {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {V : Ω → ℝ}
    (h1 : Integrable V ν) (h2 : Integrable (fun x => V x * V x) ν) (k : ℝ) :
    ∫ x, (V x - k) ^ 2 ∂ν = ∫ x, V x * V x ∂ν - 2 * k * ∫ x, V x ∂ν + k ^ 2 := by
  have e : ∀ x, (V x - k) ^ 2 = V x * V x - 2 * k * V x + k ^ 2 := fun x => by ring
  simp_rw [e]
  have h3 : Integrable (fun x => V x * V x - 2 * k * V x) ν := h2.sub (h1.const_mul _)
  rw [integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul]
  simp

/-- **Comparison of variances.** -/
theorem var_le_of_close {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {P : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {V : Ω → ℝ} {W : Ω' → ℝ} {c1 c2 B : ℝ}
    (h1 : Close μ P V W c1) (h2 : Close μ P (fun x => V x * V x) (fun y => W y * W y) c2)
    (hV : |∫ x, V x ∂μ| ≤ B) (k : ℝ) :
    ∫ x, (V x - ∫ x', V x' ∂μ) ^ 2 ∂μ ≤ ∫ y, (W y - k) ^ 2 ∂P + c2 + c1 * (2 * B + c1) := by
  rw [integral_sub_sq h1.1 h2.1, integral_sub_sq h1.2.1 h2.2.1]
  set v := ∫ x, V x ∂μ
  set w := ∫ y, W y ∂P
  have hd : |v - w| ≤ c1 := h1.2.2
  have h3 := (le_abs_self _).trans h2.2.2
  have hc1 : 0 ≤ c1 := (abs_nonneg _).trans hd
  have h4 : |w| ≤ B + c1 := by
    have : w = v - (v - w) := by ring
    rw [this]; exact (abs_sub _ _).trans (add_le_add hV hd)
  have h5 : (w - v) * (w + v) ≤ c1 * (2 * B + c1) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hd ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hc1
  nlinarith [sq_nonneg (w - k)]

/-- `αF̃ = ½Σ_aζ_a²`. -/
theorem alpha_ftil {α : ℝ} (hα : 0 ≤ α) (p : Plaq ℤ) (U : Field (Torus L) (SU N)) :
    α * ftil L R p U = (1 / 2) * ∑ a, zv α R p a U * zv α R p a U := by
  have hs : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα
  rw [ftil, ← mul_assoc, mul_comm α, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zv_eq, mul_mul_mul_comm, hs]

section Var

variable {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ] {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P : Measure Ω₀} [IsProbabilityMeasure P] {A : Ω₀ → Field ℤ (Lie N)} {α E Bz : ℝ}

/-- The fourth moments at one plaquette. -/
def FourMom (μ : Measure (Field (Torus L) (SU N))) (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N)) (α : ℝ) (R : ℕ)
    (p : Plaq ℤ) (E : ℝ) : Prop :=
  ∀ a b : LieIdx N, Close μ P
    (fun U => zv α R p a U * zv α R p a U * (zv α R p b U * zv α R p b U))
    (fun ω => gv p a (A ω) * gv p a (A ω) * (gv p b (A ω) * gv p b (A ω))) E

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem fourMom_of (hR1 : 1 ≤ R) (hRL : 4 * R < (L : ℕ)) (hRα : (R : ℝ) ≤ α ^ theta0) {p : Plaq ℤ}
    (hp : PlaqWithin (InCube 0 R) p)
    (hMM : ∀ (l : ℕ), (l = 2 ∨ l = 4) → ∀ (r : ℕ) (qs : Fin l → Plaq ℤ) (as : Fin l → LieIdx N),
          1 ≤ r → 4 * r < (L : ℕ) → (∀ i, PlaqWithin (InCube 0 r) (qs i)) →
          (∀ i, PlaqWithin (fun x : Pt ℤ => ∀ k, ((|x k| : ℤ) : ℝ) ≤ α ^ theta0) (qs i)) →
          Integrable (fun U => ∏ i, inner ℝ (rootedPlaq α (0 : Pt (Torus L)) r U (plaqAt 0 (qs i)))
            (lieBasis N (as i))) μ ∧
          Integrable (fun ω => ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω)) P ∧
          |∫ U, ∏ i, inner ℝ (rootedPlaq α (0 : Pt (Torus L)) r U (plaqAt 0 (qs i))) (lieBasis N (as i)) ∂μ -
              ∫ ω, ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω) ∂P| ≤ E) :
    FourMom μ P A α R p E := by
  intro a b
  have h := hMM 4 (Or.inr rfl) R (fun _ => p) ![a, a, b, b] hR1 hRL (fun _ => hp)
    (fun _ => plaqWithin_theta hRα hp)
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  refine Close.congr (show Close μ P _ _ _ from h) (fun U => ?_) (fun ω => ?_) le_rfl
  · simp only [zv]; ring
  · simp only [gv]; ring

/-- **`α²Var F̃ ≤ E_G[(𝔣°)²] + error`.** -/
theorem var_ftil_le (hα : 0 ≤ α) (hE : 0 ≤ E) (hBz : 0 ≤ Bz) {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p)
    (hM : PairMom μ P A α R E) (h4 : FourMom μ P A α R p E)
    (hζ : ∀ (q : Plaq ℤ) (a : LieIdx N), PlaqWithin (InCube 0 R) q → LpLe μ 6 (zv α R q a) Bz) (Cov : Kern) :
    α ^ 2 * ∫ U, (ftil L R p U - ∫ V, ftil L R p V ∂μ) ^ 2 ∂μ ≤
      ∫ ω, centredQuad (flatHess p) Cov (A ω) ^ 2 ∂P +
        (Fintype.card (LieIdx N) : ℝ) ^ 2 * E +
        Fintype.card (LieIdx N) * E * (2 * (Fintype.card (LieIdx N) * (Bz * Bz)) + Fintype.card (LieIdx N) * E) := by
  set d : ℝ := (Fintype.card (LieIdx N) : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have c1 : Close μ P (fun U => α * ftil L R p U)
      (fun ω => (1 / 2) * ∑ a, gv p a (A ω) * gv p a (A ω)) (d * E) := by
    have h := (Close.sum Finset.univ fun a _ => (show Close μ P _ _ E from hM p p a a hp hp)).const_mul (1 / 2)
    refine Close.congr h (fun U => (alpha_ftil hα p U).symm) (fun ω => rfl) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_of_pos (by norm_num), ← hd]
    nlinarith [mul_nonneg hd0 hE]
  have c2 : Close μ P (fun U => α * ftil L R p U * (α * ftil L R p U))
      (fun ω => (1 / 2) * (∑ a, gv p a (A ω) * gv p a (A ω)) * ((1 / 2) * ∑ a, gv p a (A ω) * gv p a (A ω)))
      (d ^ 2 * E) := by
    have h := (Close.sum Finset.univ fun a _ => Close.sum Finset.univ fun b _ => h4 a b).const_mul (1 / 4)
    refine Close.congr h (fun U => ?_) (fun ω => ?_) ?_
    · rw [alpha_ftil hα, ← Finset.sum_mul_sum]; ring
    · rw [← Finset.sum_mul_sum]; ring
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hd]
      rw [abs_of_pos (by norm_num)]
      nlinarith [mul_nonneg (mul_nonneg hd0 hd0) hE]
  have hV : |∫ U, α * ftil L R p U ∂μ| ≤ d * (Bz * Bz) := by
    have h := Lib.Misc.lpLe_const_mul (LpLe.sum (μ := μ) (p := 1) le_rfl Finset.univ (fun a _ =>
      LpLe.mono_exp (LpLe.mul (p := 6) (q := 6) (r := 3) (hζ p a hp) (hζ p a hp) hBz) (q := 1) (by norm_num))
      (fun _ _ => by positivity)) (1 / 2)
    have h' := Lib.Misc.lpLe_abs_integral_le h (by positivity)
    simp only [alpha_ftil hα]
    refine h'.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_of_pos (by norm_num), ← hd]
    nlinarith [mul_nonneg hd0 (mul_nonneg hBz hBz)]
  set k := (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), flatHess p xy.1 xy.2 * scalarCov Cov xy.2 xy.1) / 2
    with hk
  have h := var_le_of_close c1 c2 hV k
  have e1 : ∫ ω, ((1 / 2) * ∑ a, gv p a (A ω) * gv p a (A ω) - k) ^ 2 ∂P =
      ∫ ω, centredQuad (flatHess p) Cov (A ω) ^ 2 ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [centredQuad_flat hp, hk]
    congr 1
    simp only [sq]
    ring
  have e2 : α ^ 2 * ∫ U, (ftil L R p U - ∫ V, ftil L R p V ∂μ) ^ 2 ∂μ =
      ∫ U, (α * ftil L R p U - ∫ V, α * ftil L R p V ∂μ) ^ 2 ∂μ := by
    rw [integral_const_mul α, ← integral_const_mul (α ^ 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
  rw [e2]
  rw [e1] at h
  linarith

end Var

/-- **`|F - F̃| ≤ C|U(p₀)|³`.** -/
theorem plaqRho_sub_ftil (U : Field (Torus L) (SU N)) {C : ℝ}
    (hC : ∀ V : SU N, |rhoErr V| ≤ C * absSU V ^ 3) :
    |plaqRho U - ftil L R (plaqJ 0) U| ≤ C * absSU (hol U (plaq0 L)) ^ 3 := by
  have h0 : plaqAt (0 : Pt (Torus L)) (plaqJ 0) = plaq0 L := by
    have hx : (((0 : ℕ) : ℤ) • (unit 3 : Pt ℤ)) = 0 := by simp
    unfold plaqAt plaqJ plaq0
    rw [hx]
    refine Prod.ext ?_ rfl
    funext i
    simp [proj]
  have h1 : hol (rootedField (0 : Pt (Torus L)) R U) (plaq0 L) = hol U (plaq0 L) := by
    have h := YMFlow.Lib.Misc.hol_gaugeAct (torusTreeGauge (0 : Pt (Torus L)) R U) U (plaq0 L)
    rw [rootedField, h]
    have h2 : (plaq0 L : Plaq (Torus L)).1 = 0 := rfl
    rw [h2, torusTreeGauge_root]
    simp
  have h3 : plaqRho U - ftil L R (plaqJ 0) U = rhoErr (hol U (plaq0 L)) := by
    rw [rhoErr, ftil, plaqRho]
    simp only [Fpxi, h0, h1, sq]
  rw [h3]
  exact hC _

end YMFlow.M456.Proofs.QuadTransfer
