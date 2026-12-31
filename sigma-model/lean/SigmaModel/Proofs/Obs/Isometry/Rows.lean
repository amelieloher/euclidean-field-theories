module

public import SigmaModel.Proofs.Obs.Isometry.DepthZero
public import SigmaModel.Proofs.Obs.Isometry.Completion
public import SigmaModel.Proofs.Obs.Isometry.EdgeInverse
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.Covariance.Coercivity
import Mathlib.Tactic.Ring

/-!
# Energy rows and the exact identities of the completed observation step
(Isometry, L935–L945, L1002–L1011).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

noncomputable section

/-- Uniform absolute sums after adding a finite row tag. -/
theorem abs_finite_rows {I X Y : Type} [Fintype I] {K : I × X → Y → ℝ}
    (h : ∀ i, AbsBound (fun x y => K (i, x) y)) : AbsBound K := by
  choose r c hr hc hb using h
  let r' := ∑ i, r i
  let c' := ∑ i, c i
  refine ⟨r', c', Finset.sum_nonneg (fun i _ => hr i),
    Finset.sum_nonneg (fun i _ => hc i), ?_, ?_⟩
  · rintro ⟨i, x⟩
    exact ⟨((hb i).1 x).1, (((hb i).1 x).2).trans
      (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i))⟩
  · intro y
    let f (p : I × X) := Real.exp (0 * 0) * ‖K p y‖
    have hf : Summable f := (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
      ⟨fun i => ((hb i).2 y).1, Summable.of_finite⟩
    refine ⟨hf, ?_⟩
    change (∑' p, f p) ≤ c'
    rw [hf.tsum_prod, tsum_fintype]
    exact Finset.sum_le_sum fun i _ => ((hb i).2 y).2

/-- Gram of a kernel whose first coordinate is an independent finite row tag. -/
theorem gram_finite_rows {I X Y : Type} [Fintype I] {K : I × X → Y → ℝ}
    (h : ∀ i, AbsBound (fun x y => K (i, x) y)) :
    Kᵀ ⬝ K = ∑ i, (fun x y => K (i, x) y)ᵀ ⬝ (fun x y => K (i, x) y) := by
  funext x y
  have hK := abs_finite_rows h
  have hs := ((hK.transpose.mul hK).1 x y).of_norm
  change Summable (fun p : I × X => K p x * K p y) at hs
  simp only [Finset.sum_apply]
  change (∑' p : I × X, K p x * K p y) =
    ∑ i, ∑' z, K (i, z) x * K (i, z) y
  rw [hs.tsum_prod, tsum_fintype]

/-- The two components of the tall edge matrix in L936. -/
@[expose] def tall (c₀ : ℝ) (E : EdgeOf Lattice → EdgeOf Lattice → ℝ) :
    RowOf Lattice → EdgeOf Lattice → ℝ :=
  fun r e => if r.1 = 0 then √c₀ * kerOne r.2 e else E r.2 e

theorem tall_abs (c₀ : ℝ) {E : EdgeOf Lattice → EdgeOf Lattice → ℝ} (hE : AbsBound E) :
    AbsBound (tall c₀ E) := by
  apply abs_finite_rows
  intro i
  by_cases hi : i = 0
  · simp only [tall, hi, ite_true]
    change AbsBound (√c₀ • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ))
    exact abs_smul absBound_one (√c₀)
  · simpa only [tall, hi, ite_false] using hE

theorem row_tall (c₀ : ℝ) (E : EdgeOf Lattice → EdgeOf Lattice → ℝ) :
    rowKer unitStep c₀ E = tall c₀ E ⬝ gradKer unitStep := by
  funext r x
  obtain ⟨i, e⟩ := r
  by_cases hi : i = 0
  · subst i
    simp only [rowKer, tall, ite_true, kerMul, mul_assoc, tsum_mul_left]
    rw [show (∑' f, kerOne e f * gradKer unitStep f x) =
      kerMul kerOne (gradKer unitStep) e x from rfl, kerMul_one_left]
  · simp only [rowKer, tall, hi, ite_false, kerMul]

theorem tall_gram {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {E : EdgeOf Lattice → EdgeOf Lattice → ℝ} (hE : AbsBound E) :
    (tall c₀ E)ᵀ ⬝ tall c₀ E = c₀ • kerOne + Eᵀ ⬝ E := by
  have h i : AbsBound (fun e f => tall c₀ E (i, e) f) := by
    by_cases hi : i = 0
    · simp only [tall, hi, ite_true]
      change AbsBound (√c₀ • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ))
      exact abs_smul absBound_one (√c₀)
    · simpa only [tall, hi, ite_false] using hE
  rw [gram_finite_rows h, Fin.sum_univ_two]
  have h₀ : (fun e f => tall c₀ E (0, e) f) =
      √c₀ • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ) := by rfl
  have h₁ : (fun e f => tall c₀ E (1, e) f) = E := by rfl
  rw [h₀, h₁]
  have ht : (kerT (√c₀ • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ))) =
      √c₀ • kerOne := by
    funext e f
    change √c₀ * kerOne f e = √c₀ * kerOne e f
    rw [show kerOne f e = kerOne e f from congrFun (congrFun transpose_one e) f]
  rw [ht, kernel_smul_mul, kernel_mul_smul, kerMul_one_left, smul_smul,
    ← pow_two, Real.sq_sqrt hc₀]

/-- The exact Gram of the energy rows of a form. -/
theorem edge_form_identity {β : EdgeCoef} (hβ : AbsBound (edgeKer β)) :
    kerMul (kerT (gradKer unitStep)) (kerMul (edgeKer β) (gradKer unitStep)) =
      convKer (formOfEdge β) := by
  have hd := ObsTorus.grad_abs
  have he (e : EdgeOf Lattice) (z : Lattice) :
      kerMul (edgeKer β) (gradKer unitStep) e z =
        ∑ i, (edgeKer β e (z - unitStep i, i) - edgeKer β e (z, i)) := by
    have h := grad_transpose_apply hβ.transpose z e
    have h' : kerMul (kerT (gradKer unitStep)) (kerT (edgeKer β)) =
        kerT (kerMul (edgeKer β) (gradKer unitStep)) :=
      (transpose_mul _ _).symm
    rwa [h', kerT] at h
  funext x z
  rw [grad_transpose_apply (hβ.mul hd).2]
  simp only [he, edgeKer, convKer, formOfEdge, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show z - unitStep j - (x - unitStep i) = z - x + unitStep i - unitStep j by abel,
    show z - (x - unitStep i) = z - x + unitStep i by abel,
    show z - unitStep j - x = z - x - unitStep j by abel]
  ring

theorem root_row_gram {κ : Lattice → ℝ} {ε : EdgeCoef} {c₀ a B : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c₀) (h : ε.IsRoot κ c₀ a B) :
    (rowKer unitStep c₀ (edgeKer ε))ᵀ ⬝ rowKer unitStep c₀ (edgeKer ε) = convKer κ := by
  let E := edgeKer ε
  let D := gradKer unitStep
  have hE := kernel_abs ha h.bound
  have hD := ObsTorus.grad_abs
  have hED := (hE.mul hD).2
  have hrows i : AbsBound (fun e x => rowKer unitStep c₀ E (i, e) x) := by
    by_cases hi : i = 0
    · simp only [rowKer, hi, ite_true]
      change AbsBound (√c₀ • D)
      exact abs_smul hD (√c₀)
    · simpa only [rowKer, hi, ite_false] using hED
  rw [gram_finite_rows hrows, Fin.sum_univ_two]
  have h₀ : (fun e x => rowKer unitStep c₀ E (0, e) x) = √c₀ • D := by rfl
  have h₁ : (fun e x => rowKer unitStep c₀ E (1, e) x) = E ⬝ D := by rfl
  rw [h₀, h₁]
  have ht : (kerT (√c₀ • D)) = √c₀ • kerT D := rfl
  rw [ht, kernel_smul_mul, kernel_mul_smul, smul_smul, ← pow_two, Real.sq_sqrt hc]
  funext x y
  exact h.form x y

/-- Specialization of the completion algebra to the two tall energy matrices.
The exponential bounds and the factorization of the defect are used before this
lemma, so the conclusion is exactly the system of algebraic identities. -/
theorem completed_exact {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef} {c₀ a B : ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (ha : 0 ≤ a) (hc : 0 ≤ c₀) (hε : ε.IsRoot κ c₀ a B)
    (hε' : ε'.IsRoot (g.nextForm C) c₀ a B)
    (d : CompletionData (EdgeOf Lattice) (EdgeOf Lattice) Lattice Lattice
      (RowOf Lattice) (RowOf Lattice) Lattice)
    (hA : d.A = tall c₀ (edgeKer ε)) (hA' : d.A' = tall c₀ (edgeKer ε'))
    (hD : d.D = gradKer unitStep) (hD' : d.D' = gradKer unitStep)
    (hP : d.P = g.pred C) (hQ : d.Q = g.avg) :
    let O : StepOps Lattice Lattice :=
      ⟨C, g.pred C, g.avg, edgeKer ε, edgeKer ε', Sum.elim d.Mf d.Mc,
        Sum.elim d.Ne d.Np⟩
    O.IsExact unitStep unitStep c₀ := by
  let E := edgeKer ε
  let E' := edgeKer ε'
  let O : StepOps Lattice Lattice :=
    ⟨C, g.pred C, g.avg, E, E', Sum.elim d.Mf d.Mc, Sum.elim d.Ne d.Np⟩
  have hrows : rowKer unitStep c₀ E = d.A ⬝ d.D := by rw [hA, hD, row_tall]
  have hrows' : rowKer unitStep c₀ E' = d.A' ⬝ d.D' := by rw [hA', hD', row_tall]
  have hgram : O.gram unitStep c₀ = g.precision κ := by
    funext x y
    change kerMul (kerT (rowKer unitStep c₀ E)) (rowKer unitStep c₀ E) x y +
      kerMul (kerT g.avg) g.avg x y = _
    rw [root_row_gram ha hc hε, precision_eq hg.lawful]
  have hcov : kerT C = C := by
    apply inverse_selfAdjoint (precision_abs hg hκ) (cov_abs hC)
    · funext x y
      exact ObsCovariance.precision_symmetric g hκ y x
    · exact hC.right
  refine ⟨by rw [hgram]; exact hC.left,
    fun x y => (congrFun (congrFun hcov x) y).symm,
    pred_eq hg.lawful, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y Z
    change ((rowKer unitStep c₀ E')ᵀ ⬝ rowKer unitStep c₀ E') Y Z = _
    rw [root_row_gram ha hc hε', next_eq hg hκ hC]
    ring
  · exact fun x y => (congrFun (congrFun ((coef_symm_iff ε).mp hε.symm) x) y).symm
  · exact fun x y => (congrFun (congrFun ((coef_symm_iff ε').mp hε'.symm) x) y).symm
  · intro r t
    exact congrFun (congrFun d.isometry r) t
  · intro Y r
    change d.Mc Y r = _
    rw [CompletionData.Mc, ← hrows']
    rfl
  · intro r x
    change (d.Mfᵀ ⬝ rowKer unitStep c₀ E) r x = (d.Mcᵀ ⬝ g.avg) r x
    rw [hrows, CompletionData.Mc, transpose_transpose, ← hQ, d.fine_adjoint]
  · intro ρ Y
    change (d.Mf ⬝ rowKer unitStep c₀ E') ρ Y =
      (rowKer unitStep c₀ E ⬝ g.pred C) ρ Y
    rw [hrows', hrows, ← hP, d.fine_pred]
  · intro h Y
    cases h with
    | inl h =>
      change (d.Ne ⬝ rowKer unitStep c₀ E') h Y = 0
      rw [hrows', d.edge_zero]
      rfl
    | inr h =>
      change (d.Np ⬝ rowKer unitStep c₀ E') h Y = 0
      rw [hrows', d.plaquette_zero]
      rfl

end

end SigmaModel.ObsIsometry
