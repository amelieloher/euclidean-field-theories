module

public import YMFlow.M2.Proofs.DetInterp.Ends

/-!
# x.detinterp, helper: products of block `t`-kernels (11:346-348)

`fromRows`, `fromCols` and `tkSum` of `t`-kernels with summable products: `(X; Y)Z = (XZ; YZ)`,
`Z(X Y) = (ZX ZY)`, `(X Y)(X'; Y') = XX' + YY'`, adjoints, and the rectangular block sum.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Resolvent Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section Rows

variable {ι ι' κ κ' μ : Type}

theorem summ_rows {α : Type} {f : α → Matrix ι μ ℝ} {g : α → Matrix ι' μ ℝ} (hf : Summable f)
    (hg : Summable g) : Summable fun a => Matrix.fromRows (f a) (g a) := by
  have hf' : Summable fun a => (f a : ι → μ → ℝ) := hf
  have hg' : Summable fun a => (g a : ι' → μ → ℝ) := hg
  have h : Summable fun a => (Matrix.fromRows (f a) (g a) : ι ⊕ ι' → μ → ℝ) := by
    refine Pi.summable.2 fun i => Pi.summable.2 fun k => ?_
    rcases i with i | i
    · simpa using Pi.summable.1 (Pi.summable.1 hf' i) k
    · simpa using Pi.summable.1 (Pi.summable.1 hg' i) k
  exact h

theorem summ_cols {α : Type} {f : α → Matrix μ ι ℝ} {g : α → Matrix μ ι' ℝ} (hf : Summable f)
    (hg : Summable g) : Summable fun a => Matrix.fromCols (f a) (g a) := by
  have hf' : Summable fun a => (f a : μ → ι → ℝ) := hf
  have hg' : Summable fun a => (g a : μ → ι' → ℝ) := hg
  have h : Summable fun a => (Matrix.fromCols (f a) (g a) : μ → ι ⊕ ι' → ℝ) := by
    refine Pi.summable.2 fun k => Pi.summable.2 fun i => ?_
    rcases i with i | i
    · simpa using Pi.summable.1 (Pi.summable.1 hf' k) i
    · simpa using Pi.summable.1 (Pi.summable.1 hg' k) i
  exact h

variable [Fintype κ]

theorem rows_mul [Fintype ι] [Fintype ι'] [Fintype μ] {X : TKernel ι κ} {Y : TKernel ι' κ}
    {Z : TKernel κ μ} (hX : KBt X.toC) (hY : KBt Y.toC) (hZ : KBt Z.toC) :
    (TKernel.fromRows X Y).mul Z = TKernel.fromRows (X.mul Z) (Y.mul Z) := by
  funext n y y''
  ext i k
  simp only [TKernel.mul, TKernel.fromRows]
  rcases i with i | i <;>
  · simp only [Matrix.sum_apply, fromRows_apply_inl, fromRows_apply_inr]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [KernelM.comp, TKernel.fromRows, Matrix.fromRows_mul]
      rw [mat_tsum_apply_real (summ_rows (summable_real (hX a) (hZ b) y y'')
        (summable_real (hY a) (hZ b) y y''))]
      first
        | rw [mat_tsum_apply_real (summable_real (hX a) (hZ b) y y'')]; simp
        | rw [mat_tsum_apply_real (summable_real (hY a) (hZ b) y y'')]; simp
    · simp

theorem mul_cols [Fintype ι] [Fintype ι'] [Fintype μ] {X : TKernel κ ι} {Y : TKernel κ ι'}
    {Z : TKernel μ κ} (hX : KBt X.toC) (hY : KBt Y.toC) (hZ : KBt Z.toC) :
    Z.mul (TKernel.fromCols X Y) = TKernel.fromCols (Z.mul X) (Z.mul Y) := by
  funext n y y''
  ext k i
  simp only [TKernel.mul, TKernel.fromCols]
  rcases i with i | i <;>
  · simp only [Matrix.sum_apply, fromCols_apply_inl, fromCols_apply_inr]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [KernelM.comp, TKernel.fromCols, Matrix.mul_fromCols]
      rw [mat_tsum_apply_real (summ_cols (summable_real (hZ a) (hX b) y y'')
        (summable_real (hZ a) (hY b) y y''))]
      first
        | rw [mat_tsum_apply_real (summable_real (hZ a) (hX b) y y'')]; simp
        | rw [mat_tsum_apply_real (summable_real (hZ a) (hY b) y y'')]; simp
    · simp

omit [Fintype κ] in
theorem cols_mul_rows [Fintype ι] [Fintype κ'] [Fintype μ] {X : TKernel μ ι} {Y : TKernel μ κ'}
    {X' : TKernel ι κ} {Y' : TKernel κ' κ} (hX : KBt X.toC) (hY : KBt Y.toC) (hX' : KBt X'.toC)
    (hY' : KBt Y'.toC) :
    (TKernel.fromCols X Y).mul (TKernel.fromRows X' Y') = X.mul X' + Y.mul Y' := by
  funext n y y''
  simp only [TKernel.mul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [KernelM.comp, TKernel.fromCols, TKernel.fromRows, Matrix.fromCols_mul_fromRows]
    exact (summable_real (hX a) (hX' b) y y'').tsum_add (summable_real (hY a) (hY' b) y y'')
  · simp

omit [Fintype κ] in
theorem adj_rows (X : TKernel ι κ) (Y : TKernel ι' κ) :
    (TKernel.fromRows X Y).adj = TKernel.fromCols X.adj Y.adj := by
  funext n y y'; simp [TKernel.adj, TKernel.fromRows, TKernel.fromCols, Matrix.transpose_fromRows]

omit [Fintype κ] in
theorem adj_tkSum (X : TKernel ι κ) (Y : TKernel ι' κ') : (M2.tkSum X Y).adj = M2.tkSum X.adj Y.adj := by
  funext n y y'; simp [TKernel.adj, M2.tkSum, fromBlocks_transpose]

omit [Fintype κ] in
theorem rows_cols_blk (X : TKernel ι κ) (Y : TKernel ι' κ') :
    TKernel.fromRows (TKernel.fromCols X (0 : TKernel ι κ')) (TKernel.fromCols (0 : TKernel ι' κ) Y) =
      M2.tkSum X Y := by
  funext n y y'; simp [TKernel.fromRows, TKernel.fromCols, M2.tkSum, Matrix.fromRows_fromCols_eq_fromBlocks]

omit [Fintype κ] in
theorem cols_rows0 (X : TKernel ι κ) :
    TKernel.fromCols (TKernel.fromRows X (0 : TKernel ι' κ)) (0 : TKernel (ι ⊕ ι') κ') =
      M2.tkSum X 0 := by
  funext n y y'
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [TKernel.fromRows, TKernel.fromCols, M2.tkSum]

omit [Fintype κ] in
theorem cols0_rows (Y : TKernel ι' κ') :
    TKernel.fromCols (0 : TKernel (ι ⊕ ι') κ) (TKernel.fromRows (0 : TKernel ι κ') Y) =
      M2.tkSum 0 Y := by
  funext n y y'
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [TKernel.fromRows, TKernel.fromCols, M2.tkSum]

end Rows

section Bounds

variable {ι ι' κ κ' : Type}

theorem kb_mono {x c C c' C' : ℝ} {d d' p p' : ℕ} (hc : c' ≤ c) (hC : C ≤ C') (hp : p ≤ p') (hC0 : 0 ≤ C)
    (h : x ≤ C * (1 + (d : ℝ)) ^ p * Real.exp (-(c * d'))) :
    x ≤ C' * (1 + (d : ℝ)) ^ p' * Real.exp (-(c' * d')) := by
  refine h.trans ?_
  have h1 : (1 : ℝ) ≤ 1 + d := le_add_of_nonneg_right (Nat.cast_nonneg d)
  have hC' := hC0.trans hC
  exact mul_le_mul (mul_le_mul hC (pow_le_pow_right₀ h1 hp) (by positivity) hC')
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))) (by positivity)
    (by positivity)

/-- Two kernel bounds give a common one. -/
theorem kb_two {K : KernelC ι ι'} {L : KernelC κ κ'} (hK : KB K) (hL : KB L) :
    ∃ c C : ℝ, ∃ p : ℕ, 0 < c ∧ 0 ≤ C ∧ (∀ y y' i j,
      ‖K y y' i j‖ ≤ C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y'))) ∧ ∀ y y' i j,
      ‖L y y' i j‖ ≤ C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y')) := by
  obtain ⟨c1, C1, p1, hc1, hC1, h1⟩ := hK
  obtain ⟨c2, C2, p2, hc2, hC2, h2⟩ := hL
  exact ⟨min c1 c2, max C1 C2, max p1 p2, lt_min hc1 hc2, le_max_of_le_left hC1,
    fun y y' i j => kb_mono (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) hC1 (h1 y y' i j),
    fun y y' i j => kb_mono (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) hC2 (h2 y y' i j)⟩

theorem kbt_rows {X : TKernel ι κ} {Y : TKernel ι' κ} (hX : KBt X.toC) (hY : KBt Y.toC) :
    KBt (TKernel.fromRows X Y).toC := fun n => by
  obtain ⟨c, C, p, hc, hC, h1, h2⟩ := kb_two (hX n) (hY n)
  refine ⟨c, C, p, hc, hC, fun y y' i j => ?_⟩
  rcases i with i | i
  · simpa [TKernel.toC, KernelM.toC, TKernel.fromRows] using h1 y y' i j
  · simpa [TKernel.toC, KernelM.toC, TKernel.fromRows] using h2 y y' i j

theorem kbt_cols {X : TKernel κ ι} {Y : TKernel κ ι'} (hX : KBt X.toC) (hY : KBt Y.toC) :
    KBt (TKernel.fromCols X Y).toC := fun n => by
  obtain ⟨c, C, p, hc, hC, h1, h2⟩ := kb_two (hX n) (hY n)
  refine ⟨c, C, p, hc, hC, fun y y' j i => ?_⟩
  rcases i with i | i
  · simpa [TKernel.toC, KernelM.toC, TKernel.fromCols] using h1 y y' j i
  · simpa [TKernel.toC, KernelM.toC, TKernel.fromCols] using h2 y y' j i

theorem kbt_tkSum {X : TKernel ι κ} {Y : TKernel ι' κ'} (hX : KBt X.toC) (hY : KBt Y.toC) :
    KBt (M2.tkSum X Y).toC := fun n => by
  obtain ⟨c, C, p, hc, hC, h1, h2⟩ := kb_two (hX n) (hY n)
  refine ⟨c, C, p, hc, hC, fun y y' i j => ?_⟩
  rcases i with i | i <;> rcases j with j | j
  · simpa [TKernel.toC, KernelM.toC, M2.tkSum] using h1 y y' i j
  · simp only [TKernel.toC, KernelM.toC, M2.tkSum, Matrix.map_apply, fromBlocks_apply₁₂, Matrix.zero_apply,
      Complex.ofReal_zero, norm_zero]
    positivity
  · simp only [TKernel.toC, KernelM.toC, M2.tkSum, Matrix.map_apply, fromBlocks_apply₂₁, Matrix.zero_apply,
      Complex.ofReal_zero, norm_zero]
    positivity
  · simpa [TKernel.toC, KernelM.toC, M2.tkSum] using h2 y y' i j

end Bounds

section Energy

variable {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  [DecidableEq κ] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adF : Matrix κ κ ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem kbt0 : KBt (0 : TKernel ι κ).toC := isCov_kbt ⟨_, cov_zero (0 : Matrix ι ι ℝ) (0 : Matrix κ κ ℝ)⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem adj0 : (0 : TKernel ι κ).adj = 0 := by funext n y y'; simp [TKernel.adj]

theorem posCov_one' : M2.IsPosCov adE (TKernel.one : TKernel ι ι) :=
  ⟨oneZr, cov_one adE, adj_one, fun k => by rw [tSymbol_oneZr]; exact Matrix.PosDef.one⟩

omit [DecidableEq ι] in
theorem posCov_smul' {O : TKernel ι ι} (hO : M2.IsPosCov adE O) {r : ℝ} (hr : 0 < r) :
    M2.IsPosCov adE (r • O) :=
  ⟨_, cov_smul r hO.choose_spec.1, (pos_smul hO hr).1, (pos_smul hO hr).2 _ (cov_smul r hO.choose_spec.1)⟩

omit [DecidableEq κ] in
/-- `𝒬 + ∇∇* + η²` is positive for `𝒬 ≥ 0`. -/
theorem posCov_shift (hE : adE.transpose = -adE) (hF : adF.transpose = -adF) {Q : TKernel ι ι}
    (hQ : M2.IsCov adE adE Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adE adE Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    {D : TKernel ι κ} (hD : M2.IsCov adE adF D) {η : ℝ} (hη : η ≠ 0) :
    M2.IsPosCov adE (Q + D.mul D.adj + (η ^ 2) • TKernel.one) := by
  have h := posCov_box hE hF isCov_one hQ hQa hQp hD hη
  rwa [adj_one, rmul_one (isCov_kbt hQ), rone_mul (isCov_kbt hQ)] at h

/-- `[tⁿ]Tr log((1+η²)·1) = 0` for `n ≠ 0`. -/
theorem trLog_one_shift (hE : adE.transpose = -adE) {η : ℝ} {n : Fin 3} (hn : n ≠ 0) :
    ((TKernel.one : TKernel ι ι) + (η ^ 2) • TKernel.one).trLog n = 0 := by
  have e : (TKernel.one : TKernel ι ι) + (η ^ 2) • TKernel.one = (1 + η ^ 2) • TKernel.one := by
    rw [add_smul, one_smul]
  rw [e, trLog_smul hE (posCov_one' (adE := adE)) (by positivity) n, trLog_one, if_neg hn, add_zero]

/-- **`2[t²]𝔈(𝒬₁ ⊕ 1, ∇₁ ⊕ 0) = 2[t²]𝔈(𝒬₁, ∇₁)`** (11:346, the pair `(𝒦̃ ⊕ 1, ∇̃ ⊕ 0)`). -/
theorem energy_zero (hE : adE.transpose = -adE) (hE' : adE'.transpose = -adE') (hF : adF.transpose = -adF)
    {Q : TKernel ι ι} (hQ : M2.IsCov adE adE Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adE adE Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    {D : TKernel ι κ} (hD : M2.IsCov adE adF D) {η : ℝ} (hη : 0 < η) {n : Fin 3} (hn : n ≠ 0) :
    regEnergy (M2.tkSum Q (TKernel.one : TKernel ι' ι')) (TKernel.fromRows D (0 : TKernel ι' κ)) η n =
      regEnergy Q D η n := by
  have kD := isCov_kbt hD
  have kDa := isCov_kbt (isCov_adj hE hF hD)
  have kGr : KBt (TKernel.fromRows D (0 : TKernel ι' κ)).toC :=
    isCov_kbt ⟨_, cov_fromRows hD.choose_spec (cov_zero adE' adF)⟩
  have e1 : (TKernel.fromRows D (0 : TKernel ι' κ)).mul (TKernel.fromRows D (0 : TKernel ι' κ)).adj =
      M2.tkSum (D.mul D.adj) 0 := by
    rw [adj_rows, adj0, mul_cols kDa kbt0 kGr, rows_mul kD kbt0 kDa,
      tkernel_zero_mul, tkernel_mul_zero, cols_rows0]
  have e2 : (TKernel.fromRows D (0 : TKernel ι' κ)).adj.mul (TKernel.fromRows D (0 : TKernel ι' κ)) =
      D.adj.mul D := by
    rw [adj_rows, adj0, cols_mul_rows kDa kbt0 kD kbt0, tkernel_zero_mul, add_zero]
  have e3 : M2.tkSum Q (TKernel.one : TKernel ι' ι') + M2.tkSum (D.mul D.adj) 0 + (η ^ 2) • TKernel.one =
      M2.tkSum (Q + D.mul D.adj + (η ^ 2) • TKernel.one) (TKernel.one + 0 + (η ^ 2) • TKernel.one) := by
    rw [blk_add, blk_add, blk_smul, blk_one]
  have hp1 := posCov_shift hE hF hQ hQa hQp hD hη.ne'
  have hp2 : M2.IsPosCov adE' ((TKernel.one : TKernel ι' ι') + 0 + (η ^ 2) • TKernel.one) := by
    rw [add_zero, ← one_smul ℝ (TKernel.one : TKernel ι' ι'), smul_smul, mul_one, ← add_smul]
    exact posCov_smul' posCov_one' (by positivity)
  unfold regEnergy
  rw [e1, e2, e3, trLog_blk hE hE' hp1 hp2, add_zero, trLog_one_shift hE' hn, add_zero]

end Energy

section EnergyN

variable {τ1 τ2 τ3 φ : Type} [Fintype τ1] [DecidableEq τ1] [Fintype τ2] [DecidableEq τ2] [Fintype τ3]
  [DecidableEq τ3] [Fintype φ] [DecidableEq φ] {a1 : Matrix τ1 τ1 ℝ} {a2 : Matrix τ2 τ2 ℝ}
  {a3 : Matrix τ3 τ3 ℝ} {aφ : Matrix φ φ ℝ}

/-- **`2[t²]𝔈_n = [t²]Tr log(𝒞⁻¹ + η²) + 2[t²]𝔈(𝒦, ∇; bη)`** (11:348): the pair `(𝒞⁻¹ ⊕ 0 ⊕ b⁻²𝒦,
(χ,φ) ↦ (0, χ, b⁻¹∇φ))`. -/
theorem energy_n (h1 : a1.transpose = -a1) (h2 : a2.transpose = -a2) (h3 : a3.transpose = -a3)
    (hφ : aφ.transpose = -aφ) {C : TKernel τ1 τ1} (hC : M2.IsCov a1 a1 C) (hCa : C.adj = C)
    (hCp : ∀ Cz, C.IsCovariantWith a1 a1 Cz → ∀ k, (tSymbol Cz 0 k).PosSemidef)
    {Kc : TKernel τ3 τ3} (hK : M2.IsCov a3 a3 Kc) (hKa : Kc.adj = Kc)
    (hKp : ∀ Kz, Kc.IsCovariantWith a3 a3 Kz → ∀ k, (tSymbol Kz 0 k).PosSemidef)
    {Gc : TKernel τ3 φ} (hG : M2.IsCov a3 aφ Gc) {b η : ℝ} (hb : 0 < b) (hη : 0 < η) {n : Fin 3}
    (hn : n ≠ 0) :
    regEnergy (M2.tkSum C (M2.tkSum (0 : TKernel τ2 τ2) ((b ^ 2)⁻¹ • Kc)))
      (TKernel.fromRows (0 : TKernel τ1 (τ2 ⊕ φ))
        (TKernel.fromRows (TKernel.fromCols TKernel.one (0 : TKernel τ2 φ))
          (TKernel.fromCols (0 : TKernel τ3 τ2) (b⁻¹ • Gc)))) η n =
      (1 / 2) * (C + (η ^ 2) • TKernel.one).trLog n + regEnergy Kc Gc (b * η) n := by
  rw [rows_cols_blk]
  have kG := isCov_kbt hG
  have kGa := isCov_kbt (isCov_adj h3 hφ hG)
  have kS : KBt (b⁻¹ • Gc).toC := isCov_kbt (isCov_smul _ hG)
  have kSa' : KBt (b⁻¹ • Gc.adj).toC := isCov_kbt (isCov_smul _ (isCov_adj h3 hφ hG))
  have kSa : KBt (b⁻¹ • Gc).adj.toC := by rw [adj_smul]; exact kSa'
  have k1 : KBt (TKernel.one : TKernel τ2 τ2).toC := isCov_kbt (isCov_one (adE := a2))
  have kR : KBt (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc)).toC := kbt_tkSum k1 kS
  have kRa : KBt (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc)).adj.toC := by
    rw [adj_tkSum, adj_one]; exact kbt_tkSum k1 kSa
  have kD : KBt (TKernel.fromRows (0 : TKernel τ1 (τ2 ⊕ φ))
      (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc))).toC := kbt_rows kbt0 kR
  have hr : (b ^ 2)⁻¹ = b⁻¹ * b⁻¹ := by rw [← mul_inv, sq]
  have eRR : (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc)).mul
      (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc)).adj =
      M2.tkSum TKernel.one ((b ^ 2)⁻¹ • Gc.mul Gc.adj) := by
    rw [adj_tkSum, adj_one, mul_blk k1 k1 kS kSa, rmul_one k1, adj_smul, rsmul_mul _ kG kSa',
      rmul_smul _ kG kGa, smul_smul, ← hr]
  have eRaR : (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc)).adj.mul
      (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc)) =
      M2.tkSum TKernel.one ((b ^ 2)⁻¹ • Gc.adj.mul Gc) := by
    rw [adj_tkSum, adj_one, mul_blk k1 k1 kSa kS, rmul_one k1, adj_smul, rsmul_mul _ kGa kS,
      rmul_smul _ kGa kG, smul_smul, ← hr]
  have e1 : (TKernel.fromRows (0 : TKernel τ1 (τ2 ⊕ φ)) (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc))).mul
      (TKernel.fromRows (0 : TKernel τ1 (τ2 ⊕ φ)) (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc))).adj =
      M2.tkSum 0 (M2.tkSum TKernel.one ((b ^ 2)⁻¹ • Gc.mul Gc.adj)) := by
    rw [adj_rows, adj0, mul_cols kbt0 kRa kD, tkernel_mul_zero, rows_mul kbt0 kR kRa,
      tkernel_zero_mul, eRR, cols0_rows]
  have e2 : (TKernel.fromRows (0 : TKernel τ1 (τ2 ⊕ φ)) (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc))).adj.mul
      (TKernel.fromRows (0 : TKernel τ1 (τ2 ⊕ φ)) (M2.tkSum (TKernel.one : TKernel τ2 τ2) (b⁻¹ • Gc))) =
      M2.tkSum TKernel.one ((b ^ 2)⁻¹ • Gc.adj.mul Gc) := by
    rw [adj_rows, adj0, cols_mul_rows kbt0 kRa kbt0 kR, tkernel_zero_mul, zero_add, eRaR]
  have hrη : (b ^ 2)⁻¹ * (b * η) ^ 2 = η ^ 2 := by field_simp
  have e3 : M2.tkSum C (M2.tkSum (0 : TKernel τ2 τ2) ((b ^ 2)⁻¹ • Kc)) +
      M2.tkSum 0 (M2.tkSum TKernel.one ((b ^ 2)⁻¹ • Gc.mul Gc.adj)) + (η ^ 2) • TKernel.one =
      M2.tkSum (C + 0 + (η ^ 2) • TKernel.one) (M2.tkSum (0 + TKernel.one + (η ^ 2) • TKernel.one)
        ((b ^ 2)⁻¹ • (Kc + Gc.mul Gc.adj + ((b * η) ^ 2) • TKernel.one))) := by
    rw [smul_add, smul_add, smul_smul, hrη]
    simp only [blk_add, blk_smul, blk_one]
  have e4 : M2.tkSum (TKernel.one : TKernel τ2 τ2) ((b ^ 2)⁻¹ • Gc.adj.mul Gc) + (η ^ 2) • TKernel.one =
      M2.tkSum ((TKernel.one : TKernel τ2 τ2) + (η ^ 2) • TKernel.one)
        ((b ^ 2)⁻¹ • (Gc.adj.mul Gc + ((b * η) ^ 2) • TKernel.one)) := by
    rw [smul_add, smul_smul, hrη]
    simp only [blk_add, blk_smul, blk_one]
  have hbη : b * η ≠ 0 := (mul_pos hb hη).ne'
  have hb2 : 0 < (b ^ 2)⁻¹ := by positivity
  have pC : M2.IsPosCov a1 (C + 0 + (η ^ 2) • TKernel.one) := by
    have h := posCov_shift h1 h1 hC hCa hCp ⟨_, cov_zero a1 a1⟩ hη.ne'
    rwa [adj0, tkernel_zero_mul] at h
  have pP := posCov_shift h3 hφ hK hKa hKp hG hbη
  have pP' := posCov_lap h3 hφ hG hbη
  have p1 : M2.IsPosCov a2 ((TKernel.one : TKernel τ2 τ2) + (η ^ 2) • TKernel.one) := by
    rw [← one_smul ℝ (TKernel.one : TKernel τ2 τ2), smul_smul, mul_one, ← add_smul]
    exact posCov_smul' posCov_one' (by positivity)
  have p1φ : M2.IsPosCov aφ ((TKernel.one : TKernel φ φ) + (η ^ 2) • TKernel.one) := by
    rw [← one_smul ℝ (TKernel.one : TKernel φ φ), smul_smul, mul_one, ← add_smul]
    exact posCov_smul' posCov_one' (by positivity)
  have p10 : M2.IsPosCov a2 (0 + (TKernel.one : TKernel τ2 τ2) + (η ^ 2) • TKernel.one) := by
    rw [zero_add]; exact p1
  unfold regEnergy
  rw [e1, e2, e3, e4, trLog_blk h1 (adS_anti h2 h3) pC (posCov_blk p10 (posCov_smul' pP hb2)),
    trLog_blk h2 h3 p10 (posCov_smul' pP hb2), trLog_blk h2 hφ p1 (posCov_smul' pP' hb2),
    trLog_smul h3 pP hb2, trLog_smul hφ pP' hb2]
  simp only [if_neg hn, zero_add, add_zero, trLog_one_shift h2 hn]
  ring

end EnergyN

end YMFlow.M2.Proofs.DetInterp
