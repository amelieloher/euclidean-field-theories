module

public import YMFlow.M3.Proofs.FieldEnergyS.Flat
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Critical.RY1
public import YMFlow.Lib.Critical.RAC1

/-!
# l.fieldenergy, stage A1: the kernels at the flat field in the inserted directions

The bound of `IsGaugeCondOn` in the basis directions gives, through `dirDeriv_expand`, a bound in any directions
`Y_r`: `(dim)^k C_k e^{-c d} Π_r ‖Y_r‖`. With `Y_r = Ã^{(1)}(e_r)` (`‖Ã^{(1)}(e)‖ ≤ 3|e| + 1`, `YMFlow.Lib.Taylor.norm_aT_le`)
this is the bound of the coefficients of the insertion of `Ã^{(1)}` into the kernels at the flat field `U = 1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {R : Type} [DecidableEq R]

/-- A bound of the derivatives in the basis directions bounds the derivative in any directions. -/
theorem abs_dirDeriv_le_basis {F : Field R (Lie N) → ℝ} {A : Field R (Lie N)} {k : ℕ} (hF : SmoothSlicesAt k F A)
    (es : Fin k → Link R) (Ys : Fin k → Lie N) {B : ℝ}
    (hB : ∀ α : Fin k → LieIdx N, |dirDeriv F A es (fun r => lieBasis N (α r))| ≤ B) :
    |dirDeriv F A es Ys| ≤ (Fintype.card (LieIdx N) : ℝ) ^ k * B * ∏ r, ‖Ys r‖ := by
  rw [YMFlow.Lib.Critical.dirDeriv_expand hF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ α : Fin k → LieIdx N, |(∏ r, inner ℝ (lieBasis N (α r)) (Ys r)) *
      dirDeriv F A es (fun r => lieBasis N (α r))| ≤ B * ∏ r, ‖Ys r‖ := by
    intro α
    rw [abs_mul, Finset.abs_prod, mul_comm]
    refine mul_le_mul (hB α) (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun r _ => ?_)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hB α))
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 (α r), one_mul]
  refine (Finset.sum_le_sum fun α _ => hterm α).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
  simp only [Fintype.card_fin, le_refl]

/-- `‖Ã^{(1)}(e)‖ ≤ 3|e| + 1` for a unit `X`. -/
theorem norm_magTildeA1_le (b : ℕ) (hb : 0 < b) (X : Lie N) (hX : ‖X‖ = 1) (e : Link ℤ) :
    ‖magTildeA1 b X e‖ ≤ 3 * (pdist e.1 0 : ℝ) + 1 := by
  rw [YMFlow.Lib.Taylor.magTildeA1_eq]
  exact YMFlow.Lib.Taylor.norm_aT_le b hb X hX e

/-- The flat field of `ℤ⁴` has small plaquettes. -/
theorem flat_small (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) (p : Plaq ℤ) : absSU (hol (1 : Field ℤ (SU N)) p) ≤ δ := by
  rw [YMFlow.Lib.Taylor.hol_one', YMFlow.Lib.Critical.absSU_one hN]
  exact hδ

variable {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ} {G : GaugeKernels ℤ N T}

/-- The derivatives of `U ↦ 𝔨_U` at the flat field in any directions. -/
theorem abs_k_dir (hG : IsGaugeCondOn coarse tg δ c C G) (hN : 1 ≤ N) (hδ : 0 ≤ δ) (τ : T) (i : FLab N) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    |dirDeriv (fun B => G.k (expField B) τ i) 0 es Ys| ≤ (Fintype.card (LieIdx N) : ℝ) ^ k *
      (C k * Real.exp (-(c * (tupleDiam (Matrix.vecCons (tg.site τ, (0 : Dir)) (Matrix.vecCons i.1 es)) : ℝ)))) *
      ∏ r, ‖Ys r‖ := by
  have h1 := flat_small hN hδ (N := N)
  have hfun : (fun B => G.k (expField B) τ i) = fun A => G.k (expMul A 1) τ i := by
    funext A
    rw [YMFlow.Lib.Critical.expMul_one]
  rw [hfun]
  have hb := (hG 1 h1).2.2.2.2.2.2.2.2.1 k es
  refine abs_dirDeriv_le_basis (slice_k hG h1 τ i k) es Ys fun α => ?_
  convert hb α τ i using 2
  congr

/-- The derivatives of `U ↦ (𝔨_U𝒟_U(0))⁻¹` at the flat field in any directions. -/
theorem abs_inv_dir (hG : IsGaugeCondOn coarse tg δ c C G) (hN : 1 ≤ N) (hδ : 0 ≤ δ) (φ : GLab N) (τ : T) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    |dirDeriv (fun B => G.inv (expField B) φ τ) 0 es Ys| ≤ (Fintype.card (LieIdx N) : ℝ) ^ k *
      (C k * Real.exp (-(c * (tupleDiam (Matrix.vecCons (φ.1, (0 : Dir))
        (Matrix.vecCons (tg.site τ, (0 : Dir)) es)) : ℝ)))) * ∏ r, ‖Ys r‖ := by
  have h1 := flat_small hN hδ (N := N)
  have hfun : (fun B => G.inv (expField B) φ τ) = fun A => G.inv (expMul A 1) φ τ := by
    funext A
    rw [YMFlow.Lib.Critical.expMul_one]
  rw [hfun]
  have hb := (hG 1 h1).2.2.2.2.2.2.2.2.2 k es
  refine abs_dirDeriv_le_basis (slice_inv hG h1 φ τ k) es Ys fun α => ?_
  convert hb α φ τ using 2
  congr

end YMFlow.M3.Proofs.FieldEnergyS
