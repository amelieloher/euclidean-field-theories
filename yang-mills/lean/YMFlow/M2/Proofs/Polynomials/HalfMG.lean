module

public import YMFlow.M2.Proofs.Polynomials.HalfBase
public import YMFlow.M2.Proofs.Polynomials.CovBound
public import YMFlow.M2.Proofs.Polynomials.PolyL2
public import YMFlow.M2.Proofs.Polynomials.FePoly
public import YMFlow.M2.Proofs.Polynomials.RDeriv
public import YMFlow.M2.Proofs.Polynomials.Decay
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomials, helper: `𝓜_G f` for the vertices and the remainder

* `𝓜_{Σ s^jY_j + 𝓡} f = Σ s^j 𝓜_{Y_j} f + 𝓜_𝓡 f` at the fields which vanish on `𝒯` (the gradients are taken at
  free links only, where the vertices are polynomials);
* `(A, B) ↦ 𝓜_𝓡 f(A, B)` is continuous for a polynomial `f`;
* `|E f(A₀+Z,B)| ≤ (1+ρ+σγ_D)^D Σ|Q|` for a polynomial;
* (e.rvertex): `|𝓜_𝓡 f| ≤ C β^{-u+ε}` at the fields with `|A|, |B| ≤ 2(log β)^{2D+7}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+}

theorem differentiable_slice (A : Field (Torus Lf) (Lie N)) (e : Link (Torus Lf)) :
    Differentiable ℝ (fun X : Lie N => A + atLink e X) := by
  have : (fun X : Lie N => A + atLink e X) =
      fun X => A + ContinuousLinearMap.single ℝ (fun _ : Link (Torus Lf) => Lie N) e X := by
    funext X; rfl
  rw [this]
  exact (differentiable_const A).add (ContinuousLinearMap.differentiable _)

theorem differentiableAt_slice_polyFn (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (e : Link (Torus Lf)) :
    DifferentiableAt ℝ (fun X : Lie N => M2.PolyBridge.polyFn P D (A + atLink e X) B) 0 := by
  simp only [YMFlow.Lib.Poly.polyFn_eq]
  exact ((YMFlow.Lib.Poly.differentiable_eval _).comp (YMFlow.Lib.Poly.differentiable_cW_atLink A B e)) 0

/-- **`𝓜_{Σ s^jY_j + 𝓡} f = Σ s^j 𝓜_{Y_j} f + 𝓜_𝓡 f`** at a field which vanishes on `𝒯`, if the vertices are
polynomials there. -/
theorem MG_split {b : ℕ} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    (hΓ : ∀ e e', inTreeT b e → Γ e e' = 0) (hΓ' : ∀ e e', inTreeT b e' → Γ e e' = 0) (n : ℕ) (s : ℝ)
    (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N)
    (hY : ∀ j, 1 ≤ j → ∀ A B, (∀ e, inTreeT b e → A e = 0) → Y j A B = M2.PolyBridge.polyFn (Ys j) (j + 2) A B)
    (R : Field (Torus Lf) (Lie N) → ℝ) (hR : Differentiable ℝ R)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) (B : Field (Torus Lc) (Lie N)) :
    MG Γ J (fun A' B' => ∑ j ∈ Finset.Icc 1 n, s ^ j * Y j A' B' + R A') f A B =
      ∑ j ∈ Finset.Icc 1 n, s ^ j * MG Γ J (M2.PolyBridge.polyFn (Ys j) (j + 2)) f A B +
        MG Γ J (fun A' _ => R A') f A B := by
  have hgrad : ∀ e' : FreeT b Lf,
      coordGrad (fun A' => ∑ j ∈ Finset.Icc 1 n, s ^ j * Y j A' B + R A') A e'.1 =
        ∑ j ∈ Finset.Icc 1 n, s ^ j • coordGrad (fun A' => M2.PolyBridge.polyFn (Ys j) (j + 2) A' B) A e'.1 +
          coordGrad R A e'.1 := by
    intro e'
    have htree : ∀ X : Lie N, ∀ e, inTreeT b e → (A + atLink e'.1 X) e = 0 := by
      intro X e he
      have hne : e ≠ e'.1 := fun h => e'.2 (h ▸ he)
      simp [atLink, hA e he, hne]
    rw [coordGrad_congr A e'.1
      (G' := fun A' => ∑ j ∈ Finset.Icc 1 n, s ^ j * M2.PolyBridge.polyFn (Ys j) (j + 2) A' B + R A')
      (fun X => by
        congr 1
        exact Finset.sum_congr rfl fun j hj => by rw [hY j (Finset.mem_Icc.1 hj).1 _ _ (htree X)])]
    rw [coordGrad_add (G := fun A' => ∑ j ∈ Finset.Icc 1 n, s ^ j * M2.PolyBridge.polyFn (Ys j) (j + 2) A' B)
      (G' := R) A e'.1 ?_ ?_]
    · rw [coordGrad_sum (G := fun j A' => s ^ j * M2.PolyBridge.polyFn (Ys j) (j + 2) A' B) (Finset.Icc 1 n) A e'.1
        fun j _ => (differentiableAt_slice_polyFn _ _ _ _ _).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        coordGrad_const_mul (G := fun A' => M2.PolyBridge.polyFn (Ys j) (j + 2) A' B) _ A e'.1
          (differentiableAt_slice_polyFn _ _ _ _ _)
    · exact DifferentiableAt.fun_sum fun j _ => (differentiableAt_slice_polyFn _ _ _ _ _).const_mul _
    · exact (hR _).comp 0 (differentiable_slice A e'.1 0)
  rw [YMFlow.Lib.Poly.MG_eq_free hΓ hΓ', YMFlow.Lib.Poly.MG_eq_free hΓ hΓ' (fun A' _ => R A')]
  simp_rw [YMFlow.Lib.Poly.MG_eq_free hΓ hΓ' (M2.PolyBridge.polyFn (Ys _) _)]
  simp only [hgrad, inner_add_right, inner_sum, inner_smul_right, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  ring

theorem continuous_cW : Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
    YMFlow.Lib.Poly.cW p.1 p.2) := by
  refine continuous_pi fun a => ?_
  rcases a with ⟨e | c, α⟩
  · exact continuous_const.inner ((continuous_apply e).comp continuous_fst)
  · exact continuous_const.inner ((continuous_apply c).comp continuous_snd)

/-- `(A, B) ↦ 𝓜_𝓡 f(A, B)` is continuous for a polynomial `f` and `𝓡 ∈ C¹`. -/
theorem continuous_MG_R {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ} (hP : P.DegLE D)
    {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 1 R) :
    Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      MG Γ J (fun A _ => R A) (M2.PolyBridge.polyFn P D) p.1 p.2) := by
  unfold MG
  simp only [YMFlow.Lib.Poly.fBracket_poly Γ hΓ hsym J hP]
  refine continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun e' _ => continuous_const.mul ?_
  refine Continuous.inner ?_ ((YMFlow.Lib.Misc.continuous_coordGrad hR e').comp continuous_fst)
  exact continuous_finsetSum _ fun α _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_cW).smul continuous_const

/-- `|E f(A₀+Z,B)| ≤ (1+ρ+σγ_D)^D Σ|Q|` for a polynomial. -/
theorem abs_gaussExpT_polyFn_le {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : ∀ i, Real.sqrt (covMatT (N := N) Γ i i) ≤ σ)
    (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) {A₀ : Field (Torus Lf) (Lie N)}
    {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A₀ e‖ ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ) :
    |gaussExpT (N := N) Γ (fun Z => M2.PolyBridge.polyFn Q D (A₀ + Z) B)| ≤
      (1 + ρ + σ * gam D) ^ D *
        ∑ a ∈ Finset.range (D + 1), ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |Q a s| := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) (covMatT (N := N) Γ)
  set g := fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
    M2.polyEvalT Q D (Sum.elim (A₀ + fieldOfCoord x) B)
  have hg : Continuous g := continuous_polyEvalT _ _ fun x => by
    rcases x with x | x
    · exact continuous_const.add ((continuous_apply x).comp YMFlow.Lib.Gaussian.continuous_fieldOfCoord)
    · exact continuous_const
  have h2 := eLpNorm_polyEvalT_le (Lc := Lc) (0, 0) Q D hΓ hσ0 hσ hρ hA hB
  have h1 : eLpNorm g 1 μ ≤ eLpNorm g 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hg.aestronglyMeasurable
  have h0 : ‖∫ x, g x ∂μ‖ₑ ≤ eLpNorm g 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact enorm_integral_le_lintegral_enorm _
  have hb : 0 ≤ (1 + ρ + σ * gam D) ^ D *
      ∑ a ∈ Finset.range (D + 1), ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |Q a s| := by
    have := gam_nonneg D
    positivity
  have h := h0.trans (h1.trans h2)
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 h

end YMFlow.M2.Proofs.Polynomials
