module

public import YMFlow.M2.Proofs.FormalZ.WFin2
public import YMFlow.Lib.Gaussian.Gaussian02

/-!
# x.formalz, helper (`PartWick`): the heat semigroup on finitely many fine links is the Gaussian expectation

For kernels on a finite set `Fi'` of fine links `φ x` given by the forms of `P`, `T_1 F'` at `X = μ ∘ φ` is
`∫ Σ_{D,e'} P^{(D)}(φ e')[μ_{φ e'_i} + x_{e'_i}] dN(0, Γ(φ x, φ y)δ_{ab})` (`heat_gauss`), and each term is the M1
term `gaussTerm Γ μ (φ ∘ e')` (the coordinates at `φ ∘ e'` are a linear image of the coordinates on `Fi'`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Matrix
open Function MeasureTheory ProbabilityTheory MvPolynomial

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi' : Type} [Fintype Fi'] [DecidableEq Fi']

/-- The selection matrix: the slot `(x, α)` reads the coordinate `(x, α)`. -/
def selF (Fi' : Type) (N : ℕ) [DecidableEq Fi'] : Matrix (MSlot Fi' Empty N) (Fi' × LieIdx N) ℝ :=
  fun a q => Sum.elim (fun x => if q = (x, a.2) then 1 else 0) (fun _ => 0) a.1

theorem selF_mulVec (x : Fi' × LieIdx N → ℝ) (y : Fi') (α : LieIdx N) :
    (selF Fi' N *ᵥ x) (Sum.inl y, α) = x (y, α) := by
  simp [Matrix.mulVec, dotProduct, selF]

theorem selF_cov (Γ : Kern) (φ : Fi' → Link ℤ) (a b : MSlot Fi' Empty N) :
    (selF Fi' N * covK (N := N) Γ φ * (selF Fi' N)ᵀ : Matrix _ _ ℝ) a b = 1 * Lib.Gaussian.ghat (fun x y => Γ (φ x) (φ y)) a b := by
  rcases a with ⟨x | e, α⟩
  · rcases b with ⟨y | e', β⟩
    · simp [Matrix.mul_apply, selF, covK, Lib.Gaussian.ghat]
      rw [Finset.sum_eq_single (x, α) (fun z _ hz => by simp [hz]) (by simp)]
      simp
    · exact e'.elim
  · exact e.elim

/-- Expansion of a form in the coordinates of its arguments. -/
theorem form_coords {D : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin D => Lie N) ℝ) (c : Fin D → LieIdx N → ℝ) :
    F (fun i => ∑ a, c i a • lieBasis N a) = ∑ α : Fin D → LieIdx N, F (fun i => lieBasis N (α i)) * ∏ i, c i (α i) := by
  classical
  rw [F.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [F.map_smul_univ (fun i => c i (α i)) (fun i => lieBasis N (α i)), smul_eq_mul, mul_comm]

/-- The integrand of `heat_gauss` as a sum of the terms of `P`. -/
theorem integrand_eq (φ : Fi' → Link ℤ) (μ : Field ℤ (Lie N)) {d : ℕ} (P : Poly N d) (F' : MFam Fi' Empty N)
    (hF : ∀ D (e' : Fin D → Fi') (α : Fin D → LieIdx N),
      F' D (fun i => (Sum.inl (e' i), α i)) = P.coef D (fun i => φ (e' i)) (fun i => lieBasis N (α i)))
    (x : EuclideanSpace ℝ (Fi' × LieIdx N)) :
    eval (fun a => Lib.Gaussian.coordV (Sum.elim (fun y => μ (φ y)) Empty.elim) a + (selF Fi' N *ᵥ x.ofLp) a) (Lib.Gaussian.polyF F' d) =
      ∑ D ∈ Finset.range (d + 1), ∑ e' : Fin D → Fi',
        P.coef D (fun i => φ (e' i)) (fun i => μ (φ (e' i)) + ∑ a, x (e' i, a) • lieBasis N a) := by
  unfold Lib.Gaussian.polyF
  rw [map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Lib.Gaussian.eval_polyK, ← (slotEquiv Fi' N D).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have hc : ∀ i, μ (φ (e' i)) + ∑ a, x (e' i, a) • lieBasis N a =
      ∑ a, (inner ℝ (lieBasis N a) (μ (φ (e' i))) + x (e' i, a)) • lieBasis N a := by
    intro i
    simp only [add_smul, Finset.sum_add_distrib, (lieBasis N).sum_repr']
  simp only [hc, form_coords]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [slotEquiv, Equiv.coe_fn_mk, hF, selF_mulVec, Lib.Gaussian.coordV, Sum.elim_inl]

/-- The selection of the coordinates at the links `e'`. -/
def selE {D : ℕ} (e' : Fin D → Fi') : Matrix (Fin D × LieIdx N) (Fi' × LieIdx N) ℝ :=
  fun p q => if q = (e' p.1, p.2) then 1 else 0

theorem selE_mulVec {D : ℕ} (e' : Fin D → Fi') (x : Fi' × LieIdx N → ℝ) (p : Fin D × LieIdx N) :
    (selE (N := N) e' *ᵥ x) p = x (e' p.1, p.2) := by
  simp [Matrix.mulVec, dotProduct, selE]

theorem selE_cov (Γ : Kern) (φ : Fi' → Link ℤ) {D : ℕ} (e' : Fin D → Fi') :
    selE (N := N) e' * covK Γ φ * (selE e')ᵀ = covMatGen (scalarCov Γ) (fun i => φ (e' i)) := by
  ext p q
  simp [Matrix.mul_apply, selE, covK, covMatGen, scalarCov]
  rw [Finset.sum_eq_single (e' p.1, p.2) (fun x _ hx => by simp [hx]) (by simp)]
  simp

end YMFlow.M2.Proofs.FormalZ
