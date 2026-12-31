module

public import SigmaModel.Proofs.Stable.Collision.Exponential
public import SigmaModel.Statements.Stable.Collision
import Mathlib.Tactic.Ring

/-!
# Constant-coefficient operators for the rotor collision

Degree bounds, coefficient limits, and affine substitutions for
`RotorUndoDeformation.Stmt` and `RotorCollision.Stmt`, L6432–L6438. The quadratic
operator span follows `SigmaModel/Proofs/Stable/Equation/Conjugation.lean`.
-/

public section

open Filter MvPolynomial Topology

namespace SigmaModel.RotorCollision

noncomputable section

variable {σ : Type*} {V : Type*} {d : ℕ}

/-- Coefficientwise convergence of real multivariate polynomials. -/
@[expose] def CoeffTendsto {ι : Type*} (p : ι → MvPolynomial σ ℝ) (q : MvPolynomial σ ℝ)
    (l : Filter ι) : Prop :=
  ∀ a, Tendsto (fun k => (p k).coeff a) l (𝓝 (q.coeff a))

private theorem partial_lowers (i : σ) : Lowers (pderiv (R := ℝ) i).toLinearMap := by
  intro p a h
  change (pderiv i p).coeff a = 0
  rw [coeff_pderiv, coeff_eq_zero_of_totalDegree_lt, zero_mul]
  change p.totalDegree < Finsupp.degree (a + Finsupp.single i 1)
  rw [map_add, Finsupp.degree_single]
  omega

/-- The space of constant-coefficient homogeneous second-order operators. -/
def quadraticOperators (σ : Type*) : Submodule ℝ (Module.End ℝ (MvPolynomial σ ℝ)) :=
  Submodule.span ℝ (Set.range fun ij : σ × σ =>
    (pderiv (R := ℝ) ij.1).toLinearMap * (pderiv (R := ℝ) ij.2).toLinearMap)

private theorem partial_mul_mem (i j : V × Fin (d + 1)) :
    rotorPartial i * rotorPartial j ∈ quadraticOperators (V × Fin (d + 1)) :=
  Submodule.subset_span ⟨(i, j), rfl⟩

private theorem bondDeriv_mem (i j : V) :
    rotorBondDeriv d i j ∈ quadraticOperators (V × Fin (d + 1)) :=
  Submodule.sub_mem _ (partial_mul_mem _ _) (Submodule.sum_mem _ fun _ _ => partial_mul_mem _ _)

theorem bondOp_mem (g : SpinGraph V) (d : ℕ) :
    g.bondOp d ∈ quadraticOperators (V × Fin (d + 1)) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (bondDeriv_mem _ _)

theorem deformationOp_mem [Fintype V] (g : SpinGraph V) (d : ℕ) (δ t : ℝ) :
    g.deformationOp d δ t ∈ quadraticOperators (V × Fin (d + 1)) := by
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    simp only [rotorAxisDeriv, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => partial_mul_mem _ _
  · exact Submodule.smul_mem _ _ (bondOp_mem g d)

theorem quadratic_lowers {D : Module.End ℝ (MvPolynomial σ ℝ)}
    (hD : D ∈ quadraticOperators σ) : Lowers D := by
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hD
    intro p a hp
    have hd := (partial_lowers j).pow_degree_le p 1
    rw [pow_one] at hd
    exact partial_lowers i _ a (hd.trans hp)
  | zero => intro p a _; simp
  | add D B _ _ hD hB => exact hD.add hB
  | smul r D _ hD => exact hD.smul r

private theorem partial_commute (i j : σ) :
    Commute (pderiv (R := ℝ) i).toLinearMap (pderiv (R := ℝ) j).toLinearMap := by
  classical
  apply LinearMap.ext
  intro p
  apply MvPolynomial.ext
  intro a
  change (pderiv i (pderiv j p)).coeff a = (pderiv j (pderiv i p)).coeff a
  rcases eq_or_ne i j with rfl | hij
  · rfl
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, hij, Ne.symm hij,
    ↓reduceIte, add_zero]
  rw [add_right_comm a]
  ring

theorem quadratic_commute {D B : Module.End ℝ (MvPolynomial σ ℝ)}
    (hD : D ∈ quadraticOperators σ) (hB : B ∈ quadraticOperators σ) : Commute D B := by
  have hp (i : σ) : Commute (pderiv (R := ℝ) i).toLinearMap B := by
    induction hB using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨j, k⟩, rfl⟩ := hb
      exact (partial_commute i j).mul_right (partial_commute i k)
    | zero => exact Commute.zero_right _
    | add b c _ _ hb hc => exact hb.add_right hc
    | smul r b _ hb => exact hb.smul_right r
  induction hD using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hb
    exact (hp i).mul_left (hp j)
  | zero => exact Commute.zero_left _
  | add b c _ _ hb hc => exact hb.add_left hc
  | smul r b _ hb => exact hb.smul_left r

private theorem coeffTendsto_partial {ι : Type*} {l : Filter ι}
    {p : ι → MvPolynomial σ ℝ} {q : MvPolynomial σ ℝ} (h : CoeffTendsto p q l) (i : σ) :
    CoeffTendsto (fun k => pderiv i (p k)) (pderiv i q) l := by
  intro a
  simpa only [coeff_pderiv] using (h (a + Finsupp.single i 1)).mul_const _

theorem coeffTendsto_quadratic {D : Module.End ℝ (MvPolynomial σ ℝ)}
    (hD : D ∈ quadraticOperators σ) {ι : Type*} {l : Filter ι}
    {p : ι → MvPolynomial σ ℝ} {q : MvPolynomial σ ℝ} (h : CoeffTendsto p q l) :
    CoeffTendsto (fun k => D (p k)) (D q) l := by
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hD
    exact coeffTendsto_partial (coeffTendsto_partial h j) i
  | zero => intro a; simpa using tendsto_const_nhds
  | add D B _ _ hD hB =>
    intro a
    simpa only [LinearMap.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using
      (hD a).add (hB a)
  | smul r D _ hD =>
    intro a
    simpa only [LinearMap.smul_apply, coeff_smul, smul_eq_mul] using (hD a).const_mul r

theorem coeffTendsto_expNeg_smul {D : Module.End ℝ (MvPolynomial σ ℝ)}
    (hD : D ∈ quadraticOperators σ) {ι : Type*} {l : Filter ι}
    {p : ι → MvPolynomial σ ℝ} {q : MvPolynomial σ ℝ} {r : ι → ℝ} {s : ℝ}
    (h : CoeffTendsto p q l) (hr : Tendsto r l (𝓝 s))
    (m : ℕ) (hp : ∀ i, (p i).totalDegree ≤ m) (hq : q.totalDegree ≤ m) :
    CoeffTendsto (fun i => rotorExpNeg (r i • D) (p i)) (rotorExpNeg (s • D) q) l := by
  have hpow (k : ℕ) : CoeffTendsto (fun i => (D ^ k) (p i)) ((D ^ k) q) l := by
    induction k with
    | zero => exact h
    | succ k hk =>
      simpa only [pow_succ', Module.End.mul_apply] using coeffTendsto_quadratic hD hk
  intro a
  simp only [expNeg_eq_sum ((quadratic_lowers hD).smul _) _ m (hp _),
    expNeg_eq_sum ((quadratic_lowers hD).smul _) _ m hq, smul_pow, LinearMap.smul_apply,
    coeff_sum, coeff_smul, smul_eq_mul]
  exact tendsto_finsetSum _ fun k _ =>
    ((hr.pow k).mul (hpow k a)).const_mul _

/-- The substitution sending each variable to its real affine transform. -/
def affineSubstitution (x : σ → ℝ) (r : ℝ) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval fun j => C (x j) + r • X j

@[simp] theorem affineSubstitution_X (x : σ → ℝ) (r : ℝ) (j : σ) :
    affineSubstitution x r (X j) = C (x j) + r • X j :=
  aeval_X _ _

@[simp] theorem affineSubstitution_C (x : σ → ℝ) (r c : ℝ) :
    affineSubstitution x r (C c) = C c :=
  aeval_C _ _

theorem affineSubstitution_degree (x : σ → ℝ) (r : ℝ) (p : MvPolynomial σ ℝ) :
    (affineSubstitution x r p).totalDegree ≤ p.totalDegree := by
  have hX (j : σ) : (C (x j) + r • X j : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_smul_le _ _).trans (by simp)))
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [affineSubstitution, aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
    (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a j) (hX j))

theorem affineSubstitution_one (x : V × Fin (d + 1) → ℝ) (p : RotorPoly V d) :
    affineSubstitution x 1 p = RotorPoly.translate p x := by
  rw [affineSubstitution, RotorPoly.translate]
  simp only [one_smul, add_comm]

private theorem affineSubstitution_partial (x : σ → ℝ) (r : ℝ) (i : σ) :
    SemiconjBy (affineSubstitution x r).toLinearMap (r • (pderiv i).toLinearMap)
      (pderiv i).toLinearMap := by
  apply LinearMap.ext
  intro p
  change affineSubstitution x r (r • pderiv i p) = pderiv i (affineSubstitution x r p)
  rw [map_smul]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | mul_X p j hp =>
    classical
    have he : pderiv i (X j : MvPolynomial σ ℝ) = C (if j = i then 1 else 0) := by
      by_cases h : j = i <;> simp [h]
    have hrs : pderiv i (r • X j : MvPolynomial σ ℝ) =
        r • pderiv i (X j : MvPolynomial σ ℝ) := (pderiv i).toLinearMap.map_smul r _
    simp only [pderiv_mul, map_add, map_mul, affineSubstitution_X,
      affineSubstitution_C, pderiv_C, zero_add, hrs, he, smul_add]
    rw [← smul_mul_assoc, hp, mul_smul_comm]

theorem affineSubstitution_quadratic (x : σ → ℝ) (r : ℝ)
    {D : Module.End ℝ (MvPolynomial σ ℝ)} (hD : D ∈ quadraticOperators σ) :
    SemiconjBy (affineSubstitution x r).toLinearMap (r ^ 2 • D) D := by
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hD
    have h := (affineSubstitution_partial x r i).mul_right (affineSubstitution_partial x r j)
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, pow_two] using h
  | zero => simp [SemiconjBy]
  | add D B _ _ hD hB =>
    change _ * (_ • (D + B)) = (D + B) * _
    rw [smul_add, mul_add, add_mul, hD.eq, hB.eq]
  | smul s D _ hD =>
    change _ * (_ • (s • D)) = (s • D) * _
    rw [smul_comm (r ^ 2) s, mul_smul_comm, smul_mul_assoc, hD.eq]

theorem CoeffTendsto.degree_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : ι → MvPolynomial σ ℝ} {q : MvPolynomial σ ℝ} (h : CoeffTendsto p q l)
    (m : ℕ) (hp : ∀ i, (p i).totalDegree ≤ m) : q.totalDegree ≤ m := by
  apply Finset.sup_le
  intro a ha
  change Finsupp.degree a ≤ m
  by_contra! hma
  have hz (i : ι) : (p i).coeff a = 0 :=
    coeff_eq_zero_of_totalDegree_lt ((hp i).trans_lt hma)
  have ht : Tendsto (fun i => (p i).coeff a) l (𝓝 0) := by
    simpa only [hz] using tendsto_const_nhds
  exact (mem_support_iff.mp ha) (tendsto_nhds_unique (h a) ht)

theorem affineSubstitution_aeval (x : σ → ℝ) (r : ℝ) (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    aeval z (affineSubstitution x r p) =
      aeval (fun j => (x j : ℂ) + (r : ℂ) * z j) p := by
  rw [affineSubstitution, comp_aeval_apply]
  apply congrArg (fun w : σ → ℂ => aeval w p)
  funext j
  simp [Algebra.smul_def]

theorem deformation_shift [Fintype V] (g : SpinGraph V) (N : V → ℕ) (δ t s : ℝ) :
    g.deformation (d := d) N δ s =
      rotorExpNeg ((s - t) • g.bondOp d) (g.deformation N δ t : RotorPoly V d) := by
  have ha : (s - t) • g.bondOp d + g.deformationOp d δ t = g.deformationOp d δ s := by
    rw [SpinGraph.deformationOp, SpinGraph.deformationOp, ← add_assoc,
      add_comm (_ • g.bondOp d) (δ • rotorAxisDeriv d ^ 2), add_assoc, ← add_smul,
      sub_add_cancel]
  have hB := Submodule.smul_mem _ (s - t) (bondOp_mem g d)
  have hD := deformationOp_mem g d δ t
  unfold SpinGraph.deformation
  rw [← expNeg_add (quadratic_lowers hB) (quadratic_lowers hD) (quadratic_commute hB hD),
    ha]

theorem affineSubstitution_shift [Fintype V] (g : SpinGraph V) (N : V → ℕ) (δ t s : ℝ)
    (x : V × Fin (d + 1) → ℝ) (r : ℝ) (hr : r ≠ 0) :
    affineSubstitution x r (g.deformation N δ s) =
      rotorExpNeg (((s - t) / r ^ 2) • g.bondOp d)
        (affineSubstitution x r (g.deformation N δ t)) := by
  let B := ((s - t) / r ^ 2) • g.bondOp d
  have hB : B ∈ quadraticOperators (V × Fin (d + 1)) :=
    Submodule.smul_mem _ _ (bondOp_mem g d)
  have h := affineSubstitution_quadratic x r hB
  have he : r ^ 2 • B = (s - t) • g.bondOp d := by
    dsimp only [B]
    rw [smul_smul, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hr)]
  rw [deformation_shift g N δ t s, ← he]
  exact expNeg_semiconj (quadratic_lowers hB) h _ (affineSubstitution_degree _ _ _)

end

end SigmaModel.RotorCollision
