module

public import YMFlow.Lib.Torus.PJ3
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor26

/-!
# x.blocksymbols, helper: coefficients decaying uniformly in `X`

`BlockSymbols.Stmt` chooses `C` before `X` (11:8, "the constants … depend only on `N`"), while the used statements
give the decay of the coefficients of each covariant `t`-kernel for each `X` separately. Here the decay is proved
uniformly in `‖X‖ = 1` from the definitions:
* `coeff_unif`: a covariant `t`-kernel whose row `y = 0` decays, with `ad_X` bounded, has coefficients which decay
  with constants depending only on these two bounds (`coeff_eq`: the coefficients are `exp(-twad_X)` of the row);
* `adMat_unif`, `normA_adIdx_le`: the entries of `ad_X` are bounded uniformly in `‖X‖ = 1`;
* `Ktilde_unif`: the coefficients of `𝒦̃` (the Hessian at `Ũ^{(t)}`, library `hess_TD`, `abs_hessC_le` with the
  exponent `thB b`, `|thB b l| ≤ 3|l₀| + 1`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.Series

variable {N : ℕ}

/-! ## Covariant coefficients from the row `y = 0` -/

/-- `1 + |w| + w² ≤ 3(1+p)⁴` for the phase `w = -z₀z₁/2` of a point at distance `p` from `0`. -/
theorem poly_w_le (z : Pt ℤ) :
    1 + |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| + (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2 ≤
      3 * (1 + (pdist z 0 : ℝ)) ^ 4 := by
  set p : ℝ := (pdist z 0 : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hc : ∀ j : Dir, |(z j : ℝ)| ≤ p := fun j => by
    have h := YMFlow.Lib.LatticeSym.natAbs_le_pdist z 0 j
    simp only [Pi.zero_apply, sub_zero] at h
    have h' : (((z j).natAbs : ℕ) : ℝ) ≤ p := by simp only [p]; exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  have h0 := hc 0
  have h1 := hc 1
  have hw : |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| ≤ p ^ 2 := by
    rw [abs_neg, abs_div, abs_mul, abs_two]
    nlinarith [abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ)]
  have hw2 : (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2 ≤ p ^ 4 := by
    rw [← sq_abs]
    calc |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| ^ 2 ≤ (p ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
      _ = p ^ 4 := by ring
  have e1 : p ^ 2 ≤ (1 + p) ^ 4 := by nlinarith [sq_nonneg p, sq_nonneg (1 + p), mul_nonneg hp (sq_nonneg p)]
  have e2 : p ^ 4 ≤ (1 + p) ^ 4 := pow_le_pow_left₀ hp (by linarith) 4
  have e3 : 1 ≤ (1 + p) ^ 4 := one_le_pow₀ (by linarith)
  linarith

/-- **Uniform decay of covariant coefficients.** If the row `y = 0` of a covariant `t`-kernel is at most
`C₀e^{-a|z|}` and `Σ|ad_E| ≤ nA`, its coefficients are at most `3(1+nA+nA²)C₀·A₄(a)·e^{-a|z|/2}`. -/
theorem coeff_unif {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz)
    {a C₀ nA : ℝ} (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hA : normA adE ≤ nA)
    (hrow : ∀ n z i j, |O n 0 z i j| ≤ C₀ * Real.exp (-(a * pdist z 0))) (z : Pt ℤ) (n : Fin 3) (i : ι)
    (j : ι') : |Oz z n i j| ≤ 3 * (1 + nA + nA * nA) * C₀ * powA 4 a * Real.exp (-(a / 2 * pdist z 0)) := by
  rw [coeff_eq h z]
  have hA0 := normA_nonneg adE
  have hE : 0 ≤ C₀ * Real.exp (-(a * pdist z 0)) := by positivity
  refine (abs_rexp_le _ adE (fun n => O n 0 z) hE (fun m i j => hrow m z i j) n i j).trans ?_
  have hp := pdist_nonneg' z 0
  have hpe := pow_exp_le 4 ha hp
  have hpoly := poly_w_le z
  have hnA : 0 ≤ nA := hA0.trans hA
  have hAA : 1 + normA adE + normA adE * normA adE ≤ 1 + nA + nA * nA := by gcongr
  have hq : 0 ≤ 1 + normA adE + normA adE * normA adE := by positivity
  calc (1 + |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| + (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2) *
        (1 + normA adE + normA adE * normA adE) * (C₀ * Real.exp (-(a * pdist z 0)))
      ≤ (3 * (1 + (pdist z 0 : ℝ)) ^ 4) * (1 + nA + nA * nA) * (C₀ * Real.exp (-(a * pdist z 0))) := by
        gcongr
    _ = 3 * (1 + nA + nA * nA) * C₀ * ((1 + (pdist z 0 : ℝ)) ^ 4 * Real.exp (-(a * pdist z 0))) := by ring
    _ ≤ 3 * (1 + nA + nA * nA) * C₀ * (powA 4 a * Real.exp (-(a / 2 * pdist z 0))) := by
        have : 0 ≤ 3 * (1 + nA + nA * nA) * C₀ := by positivity
        exact mul_le_mul_of_nonneg_left hpe this
    _ = _ := by ring

/-! ## `ad_X` is bounded uniformly in `‖X‖ = 1` -/

/-- The bound of the entries of `ad_X`, `‖X‖ = 1` (library `adMat_bound`). -/
def adB (N : ℕ) : ℝ := (YMFlow.Lib.Torus.adMat_bound N).choose

theorem adB_nonneg : 0 ≤ adB N := (YMFlow.Lib.Torus.adMat_bound N).choose_spec.1

theorem adMat_unif (X : Lie N) (hX : ‖X‖ = 1) (α β : LieIdx N) : |adMat X α β| ≤ adB N :=
  (YMFlow.Lib.Torus.adMat_bound N).choose_spec.2 X hX α β

/-- `Σ|ad_X|` on a coordinate space is at most `|ι|²·adB`, uniformly in `‖X‖ = 1`. -/
theorem normA_adIdx_le {ι κ : Type} [Fintype ι] [DecidableEq κ] (X : Lie N) (hX : ‖X‖ = 1) (rest : ι → κ)
    (lie : ι → LieIdx N) : normA (M2.adIdx X rest lie) ≤ (Fintype.card ι : ℝ) ^ 2 * adB N := by
  unfold normA
  calc ∑ i, ∑ k, |M2.adIdx X rest lie i k| ≤ ∑ _i : ι, ∑ _k : ι, adB N := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        unfold M2.adIdx
        split_ifs
        · exact adMat_unif X hX _ _
        · rw [abs_zero]; exact adB_nonneg
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## `𝒦̃` -/

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- The row `y = 0` of `𝒦̃` is the Taylor data `hessC` of the Hessian along `exp(t thB_b X)`. -/
theorem Ktilde_row (b : ℕ) (hb : 0 < b) (W0 : LocalAction N c Cj) (X : Lie N) (n : Fin 3) (z : Pt ℤ)
    (i j : CellIdx b N) :
    Ktilde b W0 X n 0 z i j =
      hessC W0.toLocalTerms (thB b) X (i.link 0) (j.link z) (lieBasis N i.2.2) (lieBasis N j.2.2) n := by
  have h := (hess_TD W0.toLocalTerms (thB b) (by norm_num : (0 : ℝ) ≤ 3) zero_le_one (abs_thB_le b hb) X
    (i.link 0) (j.link z) (lieBasis N i.2.2) (lieBasis N j.2.2)).taylor n
  rw [← h]
  unfold Ktilde tKernelOf
  congr 1
  funext t
  simp only [magTilde_eq_CovOps]

/-- A fine link of the cell at `0` and one of the cell at `z` are at distance at least `|z| - 1`. -/
theorem pdist_link_ge (b : ℕ) (hb : 0 < b) (z : Pt ℤ) (i j : CellIdx b N) :
    (pdist z 0 : ℝ) ≤ pdist (i.link 0).1 (j.link z).1 + 1 := by
  have h : pdist z 0 ≤ pdist (i.link 0).1 (j.link z).1 + 1 := by
    rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
    intro k
    have hk := YMFlow.Lib.LatticeSym.natAbs_le_pdist (i.link 0).1 (j.link z).1 k
    simp only [CellIdx.link, Pi.zero_apply, mul_zero, zero_add, sub_zero] at hk ⊢
    have hr := (i.1 k).isLt
    have hr' := (j.1 k).isLt
    have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have key : |z k| ≤ |((i.1 k : ℕ) : ℤ) - ((b : ℤ) * z k + ((j.1 k : ℕ) : ℤ))| + 1 := by
      set r : ℤ := ((i.1 k : ℕ) : ℤ)
      set r' : ℤ := ((j.1 k : ℕ) : ℤ)
      have h0 : 0 ≤ r := by positivity
      have h0' : 0 ≤ r' := by positivity
      have h1 : r < b := by simp only [r]; exact_mod_cast hr
      have h1' : r' < b := by simp only [r']; exact_mod_cast hr'
      have hb1 : (0 : ℤ) ≤ (b : ℤ) - 1 := by linarith
      rcases lt_trichotomy (z k) 0 with hz | hz | hz
      · rw [abs_of_neg hz]
        have hz1 : (0 : ℤ) ≤ -z k - 1 := by linarith
        nlinarith [mul_nonneg hb1 hz1, le_abs_self (r - ((b : ℤ) * z k + r'))]
      · rw [hz, abs_zero]; positivity
      · rw [abs_of_pos hz]
        have hz1 : (0 : ℤ) ≤ z k - 1 := by linarith
        nlinarith [mul_nonneg hb1 hz1, neg_abs_le (r - ((b : ℤ) * z k + r'))]
    have : (z k).natAbs ≤ (((i.1 k : ℕ) : ℤ) - ((b : ℤ) * z k + ((j.1 k : ℕ) : ℤ))).natAbs + 1 := by
      have e1 : ((z k).natAbs : ℤ) = |z k| := Int.natCast_natAbs _
      have e2 : ((((i.1 k : ℕ) : ℤ) - ((b : ℤ) * z k + ((j.1 k : ℕ) : ℤ))).natAbs : ℤ) =
          |((i.1 k : ℕ) : ℤ) - ((b : ℤ) * z k + ((j.1 k : ℕ) : ℤ))| := Int.natCast_natAbs _
      omega
    omega
  exact_mod_cast h

/-- **The coefficients of `𝒦̃` decay uniformly in `X`** (11:171 with the constants of 11:8). -/
theorem Ktilde_unif (b : ℕ) (hb : 0 < b) (W0 : LocalAction N c Cj) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ Kz,
      (Ktilde b W0 X).IsCovariantWith (M2.adCell X b) (M2.adCell X b) Kz →
        ∀ z n i j, |Kz z n i j| ≤ C * Real.exp (-(a * pdist z 0)) := by
  have hc : 0 < c / 2 := by have := W0.toLocalTerms.c_pos; positivity
  set kB : ℝ := 6 + 3 * b
  set C₀ : ℝ := 24 * (1 + Cb N * kB) ^ 4 * MW W0.toLocalTerms * Real.exp (c / 2)
  set nA : ℝ := (Fintype.card (CellIdx b N) : ℝ) ^ 2 * adB N
  have hMW := MW_nonneg W0.toLocalTerms
  have hCb : 0 ≤ Cb N := by unfold Cb; positivity
  have hkB : 0 ≤ kB := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hnA : 0 ≤ nA := by have := adB_nonneg (N := N); positivity
  refine ⟨c / 2 / 2, 3 * (1 + nA + nA * nA) * C₀ * powA 4 (c / 2), by positivity,
    by have := powA_nonneg 4 hc; positivity, fun X hX Kz hK z n i j => ?_⟩
  refine coeff_unif hK hc hC₀ (normA_adIdx_le X hX _ _) (fun m z i j => ?_) z n i j
  rw [Ktilde_row b hb]
  refine (abs_hessC_le W0.toLocalTerms (thB b) (by norm_num : (0 : ℝ) ≤ 3) zero_le_one (abs_thB_le b hb) X
    _ _ _ _ m).trans ?_
  have hkap : kap X (lieBasis N i.2.2) (lieBasis N j.2.2) 3 1 (i.link 0) ≤ kB := by
    unfold kap
    rw [(lieBasis N).orthonormal.1 i.2.2, (lieBasis N).orthonormal.1 j.2.2, hX]
    have hr : |(((i.link 0).1 0 : ℤ) : ℝ)| ≤ b := by
      simp only [CellIdx.link, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (i.1 0).isLt.le
    simp only [kB]
    linarith
  have hd := pdist_link_ge b hb z i j
  have hexp : Real.exp (-(c / 2 * pdist (i.link 0).1 (j.link z).1)) ≤
      Real.exp (c / 2) * Real.exp (-(c / 2 * pdist z 0)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hk0 : 0 ≤ kap X (lieBasis N i.2.2) (lieBasis N j.2.2) 3 1 (i.link 0) := by
    unfold kap; positivity
  calc 24 * (1 + Cb N * kap X (lieBasis N i.2.2) (lieBasis N j.2.2) 3 1 (i.link 0)) ^ 4 *
        MW W0.toLocalTerms * Real.exp (-(c / 2 * pdist (i.link 0).1 (j.link z).1))
      ≤ 24 * (1 + Cb N * kB) ^ 4 * MW W0.toLocalTerms *
          (Real.exp (c / 2) * Real.exp (-(c / 2 * pdist z 0))) := by
        gcongr
    _ = C₀ * Real.exp (-(c / 2 * pdist z 0)) := by simp only [C₀]; ring

end YMFlow.M2.Proofs.BlockSymbols
