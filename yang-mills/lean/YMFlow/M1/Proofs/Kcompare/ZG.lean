module

public import YMFlow.M1.Proofs.Kcompare.Poly
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.OneStep
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Series.Series01

/-!
# Kcompare, helper: the Gaussian expectations of `f_i` and `f_1 f_2` (Step 2)

With `Z = Z^Λ` the centred Gaussian field of covariance `Γ^Λ`:
`E[f_i(J^ΛB + Z, B)] = Σ_f K'^Λ(e_i, f)⟨X, B_f⟩` and
`E[f_1 f_2] - E[f_1]E[f_2] = |X|² Σ_{e,e'} T̄^Λ(e_1,e) Γ^Λ(e,e') T̄^Λ(e_2,e') = |X|²(δ - K'^Λ(e_1,e_2))`.
The positive semidefiniteness of `Γ^Λ` (from 4.9(vi), as in `Interpolation/Psd.lean`) makes
`multivariateGaussian` the Gaussian law.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow MeasureTheory ProbabilityTheory
open scoped Matrix

variable {N : ℕ}

/-! ## Moments of affine functions of the coordinates -/

section Moments

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem memLp_coord (S : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι => x i) 2 (multivariateGaussian 0 S) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp'
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S))

/-- A linear form of the coordinates. -/
def linF (w : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ := ∑ i, w i * x i

theorem integrable_linF (S : Matrix ι ι ℝ) (w : ι → ℝ) :
    Integrable (linF w) (multivariateGaussian 0 S) :=
  integrable_finsetSum _ fun i _ => ((memLp_coord S i).integrable one_le_two).const_mul (w i)

theorem integral_linF (S : Matrix ι ι ℝ) (w : ι → ℝ) :
    ∫ x, linF w x ∂(multivariateGaussian 0 S) = 0 := by
  unfold linF
  rw [integral_finsetSum _ fun i _ => ((memLp_coord S i).integrable one_le_two).const_mul (w i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, Lib.Gaussian.integral_coord, mul_zero]

theorem integral_affine (S : Matrix ι ι ℝ) (c : ℝ) (w : ι → ℝ) :
    ∫ x, (c + linF w x) ∂(multivariateGaussian 0 S) = c := by
  rw [integral_add (integrable_const c) (integrable_linF S w), integral_linF, integral_const]
  simp

theorem integral_affine_mul {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c₁ c₂ : ℝ) (w₁ w₂ : ι → ℝ) :
    ∫ x, (c₁ + linF w₁ x) * (c₂ + linF w₂ x) ∂(multivariateGaussian 0 S) =
      c₁ * c₂ + ∑ i, ∑ j, w₁ i * w₂ j * S i j := by
  have hij : ∀ i j, Integrable (fun x : EuclideanSpace ℝ ι => w₁ i * w₂ j * (x i * x j))
      (multivariateGaussian 0 S) := fun i j =>
    ((memLp_coord S i).integrable_mul (memLp_coord S j)).const_mul _
  have hq : Integrable (fun x : EuclideanSpace ℝ ι => ∑ i, ∑ j, w₁ i * w₂ j * (x i * x j))
      (multivariateGaussian 0 S) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j
  have e : (fun x : EuclideanSpace ℝ ι => (c₁ + linF w₁ x) * (c₂ + linF w₂ x)) = fun x =>
      c₁ * c₂ + (c₁ * linF w₂ x + (c₂ * linF w₁ x + ∑ i, ∑ j, w₁ i * w₂ j * (x i * x j))) := by
    funext x
    have : linF w₁ x * linF w₂ x = ∑ i, ∑ j, w₁ i * w₂ j * (x i * x j) := by
      unfold linF
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← this]
    ring
  have i1 : ∫ _x : EuclideanSpace ℝ ι, c₁ * c₂ ∂(multivariateGaussian 0 S) = c₁ * c₂ := by simp
  have i2 : ∫ x, c₁ * linF w₂ x ∂(multivariateGaussian 0 S) = 0 := by
    rw [integral_const_mul, integral_linF, mul_zero]
  have i3 : ∫ x, c₂ * linF w₁ x ∂(multivariateGaussian 0 S) = 0 := by
    rw [integral_const_mul, integral_linF, mul_zero]
  have i4 : ∫ x : EuclideanSpace ℝ ι, ∑ i, ∑ j, w₁ i * w₂ j * (x i * x j) ∂(multivariateGaussian 0 S) =
      ∑ i, ∑ j, w₁ i * w₂ j * S i j := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, Lib.Gaussian.integral_coord_mul hS]
  have H3 : Integrable (fun x : EuclideanSpace ℝ ι =>
      c₂ * linF w₁ x + ∑ i, ∑ j, w₁ i * w₂ j * (x i * x j)) (multivariateGaussian 0 S) :=
    ((integrable_linF S w₁).const_mul _).add hq
  have H2 : Integrable (fun x : EuclideanSpace ℝ ι =>
      c₁ * linF w₂ x + (c₂ * linF w₁ x + ∑ i, ∑ j, w₁ i * w₂ j * (x i * x j)))
      (multivariateGaussian 0 S) :=
    ((integrable_linF S w₂).const_mul _).add H3
  rw [e, integral_add (integrable_const _) H2, integral_add ((integrable_linF S w₂).const_mul _) H3,
    integral_add ((integrable_linF S w₁).const_mul _) hq, i1, i2, i3, i4]
  ring

end Moments

/-! ## The polynomials at `J^ΛB + Z` -/

variable {Lc Lf : ℕ+}

theorem sum_ite_free {β : Type} [AddCommMonoid β] (b : ℕ) (g : Link (Torus Lf) → β) :
    ∑ e, (if inTreeT b e then 0 else g e) = ∑ e : FreeT b Lf, g e.1 := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  exact Finset.sum_subtype _ (by simp) g

/-- The weights of the Gaussian part of `f`. -/
def wF (p : BlockParams) (f₀ : Link (Torus Lc)) (X : Lie N) (q : Link (Torus Lf) × LieIdx N) : ℝ :=
  if inTreeT p.b q.1 then 0 else -(TbT p Lc Lf f₀ q.1 * inner ℝ X (lieBasis N q.2))

theorem inner_fieldOfCoord (X : Lie N) (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N))
    (e : Link (Torus Lf)) :
    inner ℝ X (fieldOfCoord x e) = ∑ a, x (e, a) * inner ℝ X (lieBasis N a) := by
  unfold fieldOfCoord
  rw [inner_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [inner_smul_right]

theorem fF_add_field (p : BlockParams) (f₀ : Link (Torus Lc)) (X : Lie N)
    (A : Field (Torus Lf) (Lie N)) (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N))
    (B : Field (Torus Lc) (Lie N)) :
    fF p f₀ X (A + fieldOfCoord x) B = fF p f₀ X A B + linF (wF p f₀ X) x := by
  unfold fF linF
  rw [Fintype.sum_prod_type]
  simp only [wF]
  have h : ∀ e : Link (Torus Lf), ∑ a, (if inTreeT p.b e then 0 else
      -(TbT p Lc Lf f₀ e * inner ℝ X (lieBasis N a))) * x (e, a) =
      if inTreeT p.b e then 0 else -(TbT p Lc Lf f₀ e * ∑ a, x (e, a) * inner ℝ X (lieBasis N a)) := by
    intro e
    split_ifs
    · simp
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl fun e _ => h e, sum_ite_free]
  simp only [Pi.add_apply, inner_add_right, inner_fieldOfCoord, mul_add, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

variable {ε : ℝ} {K : Construction N ε}

/-- `f(J^ΛB, B) = Σ_f K'^Λ(f₀, f)⟨X, B_f⟩`. -/
theorem fF_JL (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (f₀ : Link (Torus (F.side (m + 1))))
    (X : Lie N) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    fF K.params f₀ X (F.JL m hm1 B) B =
      ∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₀ f * inner ℝ X (B f) := by
  unfold fF
  rw [← Lib.Series.sum_free K.params.b (fun e => TbT K.params (F.side (m + 1)) (F.side m) f₀ e *
    inner ℝ X (F.JL m hm1 B e)) (fun e he => by rw [Lib.Graphs.JL_tree F m hm1 B he, inner_zero_right, mul_zero])]
  have h1 : ∀ e, inner ℝ X (F.JL m hm1 B e) =
      ∑ f, jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f * inner ℝ X (B f) := by
    intro e
    unfold Flow.JL
    rw [inner_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [inner_smul_right]
  simp_rw [h1, Finset.mul_sum]
  unfold primeT
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · simp [ite_mul]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by ring

theorem gamma_tree (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e e' : Link (Torus (F.side m)))
    (h : inTreeT K.b e ∨ inTreeT K.b e') : F.GammaL m hm1 e e' = 0 := by
  unfold Flow.GammaL gammaT
  rw [dif_neg]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact h1 h
  · exact h2 h

/-- The covariance of the Gaussian parts. -/
theorem cov_wF (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (f₁ f₂ : Link (Torus (F.side (m + 1))))
    (X : Lie N) :
    ∑ i, ∑ j, wF K.params f₁ X i * wF K.params f₂ X j * covMatT (N := N) (F.GammaL m hm1) i j =
      ‖X‖ ^ 2 * ((if f₁ = f₂ then 1 else 0) -
        primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₁ f₂) := by
  classical
  have hX : ∑ a, inner ℝ X (lieBasis N a) * inner ℝ X (lieBasis N a) = ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (lieBasis N).sum_inner_mul_inner X X]
    exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm X (lieBasis N a)]
  have hrow : ∀ (i : Link (Torus (F.side m)) × LieIdx N),
      ∑ j, wF K.params f₁ X i * wF K.params f₂ X j * covMatT (N := N) (F.GammaL m hm1) i j =
        ∑ e', TbT K.params (F.side (m + 1)) (F.side m) f₁ i.1 *
          TbT K.params (F.side (m + 1)) (F.side m) f₂ e' * F.GammaL m hm1 i.1 e' *
            (inner ℝ X (lieBasis N i.2) * inner ℝ X (lieBasis N i.2)) := by
    intro i
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [Finset.sum_eq_single i.2]
    · unfold covMatT wF
      simp only [if_true]
      by_cases h1 : inTreeT K.params.b i.1
      · rw [gamma_tree F m hm1 _ _ (Or.inl h1)]; simp
      by_cases h2 : inTreeT K.params.b e'
      · rw [gamma_tree F m hm1 _ _ (Or.inr h2)]; simp
      rw [if_neg h1, if_neg h2]
      ring
    · intro a _ ha
      unfold covMatT
      rw [if_neg (Ne.symm ha), mul_zero]
    · simp
  rw [Finset.sum_congr rfl fun i _ => hrow i, Fintype.sum_prod_type]
  have h2 : ∀ e : Link (Torus (F.side m)), ∑ a, ∑ e', TbT K.params (F.side (m + 1)) (F.side m) f₁ e *
      TbT K.params (F.side (m + 1)) (F.side m) f₂ e' * F.GammaL m hm1 e e' *
        (inner ℝ X (lieBasis N a) * inner ℝ X (lieBasis N a)) =
      ‖X‖ ^ 2 * (TbT K.params (F.side (m + 1)) (F.side m) f₁ e *
        jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f₂) := by
    intro e
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [hX]
    unfold jmapT
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    unfold Flow.GammaL
    ring
  rw [Finset.sum_congr rfl fun e _ => h2 e, ← Finset.mul_sum]
  unfold primeT
  ring

/-! ## `ZExp` of the polynomials -/

theorem ZExp_polyF (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (f₀ : Link (Torus (F.side (m + 1))))
    (X : Lie N) (M : ℝ) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params f₀ X M)) B =
      M⁻¹ * ∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₀ f *
        inner ℝ X (B f) := by
  unfold Flow.ZExp gaussExpT
  simp only [localEval_polyF, fF_add_field]
  rw [integral_const_mul, integral_affine, fF_JL]

theorem ZExp_polyF2 (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (hpsd : (covMatT (N := N) (F.GammaL m hm1)).PosSemidef)
    (f₁ f₂ : Link (Torus (F.side (m + 1)))) (X : Lie N) (M : ℝ)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    F.ZExp m hm1 (localEval (polyF2 (Lf := F.side m) K.params f₁ f₂ X M)) B =
      F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params f₁ X M)) B *
        F.ZExp m hm1 (localEval (polyF (Lf := F.side m) K.params f₂ X M)) B +
      M⁻¹ * M⁻¹ * (‖X‖ ^ 2 * ((if f₁ = f₂ then 1 else 0) -
        primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f₁ f₂)) := by
  rw [ZExp_polyF, ZExp_polyF]
  unfold Flow.ZExp gaussExpT
  simp only [localEval_polyF2, fF_add_field]
  have e : ∀ x : EuclideanSpace ℝ (Link (Torus (F.side m)) × LieIdx N),
      M⁻¹ * (fF K.params f₁ X (F.JL m hm1 B) B + linF (wF K.params f₁ X) x) *
        (M⁻¹ * (fF K.params f₂ X (F.JL m hm1 B) B + linF (wF K.params f₂ X) x)) =
      (M⁻¹ * M⁻¹) * ((fF K.params f₁ X (F.JL m hm1 B) B + linF (wF K.params f₁ X) x) *
        (fF K.params f₂ X (F.JL m hm1 B) B + linF (wF K.params f₂ X) x)) := fun x => by ring
  simp only [e]
  rw [integral_const_mul, integral_affine_mul hpsd, cov_wF, fF_JL, fF_JL]
  ring

end YMFlow.M1.Kcompare
