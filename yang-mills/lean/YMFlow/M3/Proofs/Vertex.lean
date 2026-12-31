module

public import YMFlow.M3.Proofs.Vertex.Uniq
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.Flow
public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Statements.Joint
public import YMFlow.M1.Statements.Basics

/-!
# l.vertex (Lemma B.14)

The constants come from `main_bound` (the weighted sum of the 2-jets of `Φ'''`, uniform in `X` and in the base point in `t`). The
clauses with sums are in `Hat` (termwise coefficients, independence of `e₀`, permutations, `Φ̂'''(0) = 0`, shifts). The linear part at
`t = 0` is `lin_part`: the gauge identity at the flat field (stationary by M1 DerivNorm), the zeroth and second moments of `K_∞`
(M2 l.flowseries (iv), l.km: Maxwell coefficient one) and the uniqueness of the linear polynomial. `Ward.Stmt` and
`Perturbative.Stmt` are not used.
-/

public section

namespace YMFlow.M3.Proofs.Vertex

open _root_.YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The identity for the linear part for the limit action `W_{∞,0}` of a flow. -/
theorem flow_lin {q : ℕ} (hq : 1 ≤ q) (Fd : M2.PertFlow K q) (hF : M2.FlowSeries.Stmt N ε K)
    (hK : M2.KmAll.Stmt N ε K) (hD : _root_.YMFlow.DerivNorm.Stmt N) {X : Lie N} (hX : ‖X‖ = 1)
    (i₁ i₂ : Dir) (Y : Fin 3 → Lie N) (k₁ k₂ : Dir → ℝ) :
    ∑ i, (k₁ i + k₂ i) * ∑' x, F0 (Fd.Winf 0).toLocalTerms X i i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x =
      cfrak (Y 0) (Y 1) (Y 2) * (((∑ a, k₂ a ^ 2) - ∑ a, k₁ a ^ 2) * (if i₁ = i₂ then 1 else 0) +
        k₁ i₁ * k₁ i₂ - k₂ i₁ * k₂ i₂) := by
  obtain ⟨hKinf, hess, hMax, -, -⟩ := (hF q hq Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit
  obtain ⟨-, -, c', ν, C', -, -, hν, -, -, -, ⟨G, hG⟩, hlim⟩ := hK
  have hC := (hlim _ G hKinf hG).1.2.1
  exact lin_ward hD (Fd.Winf 0) hX (hess _ hKinf) hC.isSymm hC.transInv hν hC.wnorm_le hMax i₁ i₂ Y k₁ k₂

/-- The weighted sum of the coefficients in colour components. -/
theorem coeff_sum {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {a C : ℝ} {X : Lie N} (hX : ‖X‖ = 1) (e₀ : Link ℤ)
    {B : Link ℤ × Link ℤ → ℝ} (hs : Summable fun q => wgt a e₀ q * B q) (hb : ∑' q, wgt a e₀ q * B q ≤ C)
    (hj : ∀ X : Lie N, ‖X‖ = 1 → ∀ (Y : Fin 3 → Lie N) (t₀ : ℝ) (q : Link ℤ × Link ℤ),
      Lib.Taylor.t3n (Lib.Taylor.tay fun s => Phi3 W X (t₀ + s) ![e₀, q.1, q.2] Y) ≤ B q * (‖Y 0‖ * ‖Y 1‖ * ‖Y 2‖))
    (j : Fin 3) (α : Fin 3 → LieIdx N) :
    (Summable fun p : Link ℤ × Link ℤ => wgt a e₀ p *
      |taylorCoeff j (fun t => Phi3 W X t ![e₀, p.1, p.2] fun b => lieBasis N (α b))|) ∧
    ∑' p : Link ℤ × Link ℤ, wgt a e₀ p *
      |taylorCoeff j (fun t => Phi3 W X t ![e₀, p.1, p.2] fun b => lieBasis N (α b))| ≤ C := by
  have hn : ∀ α : LieIdx N, ‖lieBasis N α‖ = 1 := fun α => (lieBasis N).orthonormal.1 α
  have hp : ∀ p : Link ℤ × Link ℤ, wgt a e₀ p *
      |taylorCoeff j (fun t => Phi3 W X t ![e₀, p.1, p.2] fun b => lieBasis N (α b))| ≤ wgt a e₀ p * B p := by
    intro p
    refine mul_le_mul_of_nonneg_left ?_ (wgt_pos a e₀ p).le
    have h := (Lib.Taylor.abs_le_t3n _ j).trans (hj X hX (fun b => lieBasis N (α b)) 0 p)
    simpa only [Lib.Taylor.tay, zero_add, hn, mul_one] using h
  have hs' := Summable.of_nonneg_of_le (fun p => mul_nonneg (wgt_pos a e₀ p).le (abs_nonneg _)) hp hs
  exact ⟨hs', (hs'.tsum_le_tsum hp hs).trans hb⟩

/-- **Lemma B.14 (l.vertex).** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Ward.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.DerivNorm.Stmt N) →
    _root_.YMFlow.M3.Vertex.Stmt N ε K := by
  intro N ε K _ _ hF hK hD q hq Fd
  obtain ⟨a, C, ha, -, hB⟩ := main_bound (Fd.Winf 0).toLocalTerms
  refine ⟨a, C, ha, fun X hX => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j e₀ i₁ i₂ k Y
    exact ⟨fun t => Phi3_summable _ hX t e₀ i₁ i₂ Y, hat_coeff _ hX j e₀ i₁ i₂ k Y⟩
  · intro t e₀ e₀' i₁ i₂ k Y h
    exact hat_base _ X t e₀ e₀' i₁ i₂ k Y h
  · intro t e₀ i₁ i₂ k Y σ
    exact hat_perm _ X t e₀.1 ![e₀.2, i₁, i₂] k Y σ
  · intro j e₀ α
    obtain ⟨B, -, hs, hb, hj⟩ := hB e₀
    exact coeff_sum _ hX e₀ hs hb hj j α
  · intro j e₀ i₁ i₂ Y
    simp only [hat_zero, Complex.zero_re, Complex.zero_im, Lib.Misc.tc_const, ite_self, and_self]
  · intro t e₀ i₁ i₂ k v Y
    exact hat_add _ X t e₀ i₁ i₂ k v Y
  · intro e₀ i₁ i₂ k Y
    have h := hat_deriv (Fd.Winf 0).toLocalTerms hX ![e₀.2, i₁, i₂] k Y
    rw [lin_part (Fd.Winf 0) hX (flow_lin hq Fd hF hK hD hX), ← perm_poly] at h
    have e : (fun s : ℝ => Phi3hat (Fd.Winf 0).toLocalTerms X 0 e₀ i₁ i₂ (s • k) Y) =
        fun s : ℝ => Phi3hat (Fd.Winf 0).toLocalTerms X 0 (0, e₀.2) i₁ i₂ (s • k) Y :=
      funext fun s => hat_base _ X 0 (0, e₀.2) e₀ i₁ i₂ (s • k) Y rfl
    show HasDerivAt (fun s : ℝ => Phi3hat (Fd.Winf 0).toLocalTerms X 0 e₀ i₁ i₂ (s • k) Y) _ 0
    rw [e]
    exact h

end YMFlow.M3.Proofs.Vertex
