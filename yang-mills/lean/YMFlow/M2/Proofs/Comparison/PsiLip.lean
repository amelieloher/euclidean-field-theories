module

public import YMFlow.M2.Proofs.Comparison.Domain
public import YMFlow.M2.Proofs.Comparison.GaussLip
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.XU1

/-!
# p.comparison: the hypotheses at a level, and the variation of `Ψ` (Step 4 of the proof)

`Cst` collects the constants of the hypotheses (all chosen before the data `W`), `Hyp` the bounds at a level
for the data `W`, `AvgAt` the clauses of l.gaussaverage at a field. `psi_lip`: if `|B|, |B'| ≤ M` and
`|B - B'| ≤ δ` on the links within `ρ` of `e`, the derivatives of `Ψ` at `e, e_2, …` in unit directions at
`B` and `B'` differ by at most `KA β^KP M^{n+3} (δ + exp(-κρ/(1 + (log β)²)))`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The constants of the hypotheses: (e.everyfield) for `S̄_{m+1}` and for `𝓡`, Statement 4.9(i) for `K'`
and `J`, l.graphs (i) for `G'`. -/
structure Cst where
  cS : ℝ
  CS : ℝ
  cR : ℝ
  CR : ℝ
  cF : ℝ
  CF : ℝ
  cJ : ℝ
  CJ : ℝ
  νG : ℝ
  CG : ℝ
  hcS : 0 < cS
  hCS : 0 < CS
  hcR : 0 < cR
  hCR : 0 < CR
  hcF : 0 < cF
  hCF : 0 ≤ CF
  hcJ : 0 < cJ
  hCJ : 0 ≤ CJ
  hνG : 0 < νG
  hCG : 0 ≤ CG

/-- The bounds at a level, for the data `W` and the realisation `(P, Z)`. -/
structure Hyp (k : Cst) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ) {Ω₀ : Type}
    [MeasurableSpace Ω₀] (P : Measure Ω₀) : Prop where
  hS : M2.EveryFieldFam k.cS k.CS (F.βs (m + 1)) (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)))
  hSdep : ∀ i, ∃ X : Finset (Link ℤ),
    DependsOn (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) (X : Set (Link ℤ))
  hR : M2.EveryFieldFam k.cR k.CR (F.βs m) (F.remTerm m hm1.prev q W)
  hRdep : ∀ i, ∃ X : Finset (Link ℤ), DependsOn (F.remTerm m hm1.prev q W i) (X : Set (Link ℤ))
  hK' : ((W 0).kernel.prime K.params).wnorm k.cF ≤ ENNReal.ofReal k.CF
  hJ : ∀ f e, |(W 0).kernel.jmap K.params f e| ≤
    k.CJ * Real.exp (-(k.cJ * pdist f.1 (coarseZ K.params.b e.1)))
  hHeat : HeatConvZ K H q (W 0).kernel (actionForms W) n
  hG : ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
    (GprimeZ K H q (W 0).kernel (actionForms W) h l).wnorm k.νG ≤ ENNReal.ofReal k.CG
  hP : IsProbabilityMeasure P

/-- The clauses of l.gaussaverage at a field `B`. -/
structure AvgAt (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) (B : Field ℤ (Lie N)) : Prop where
  rows : ∀ e, Summable fun f => ‖(W 0).kernel.jmap K.params e f • B f‖
  smooth : ∀ (i : F.RemIdx m q) (ω : Ω₀), SmoothSlicesAt 3 (F.remTerm m hm1.prev q W i)
    (((W 0).kernel.jmap K.params).act B + Z ω)
  terms : ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
    (∀ (i : F.RemIdx m q) (e' : Fin (j + 1) → Link ℤ), Integrable (fun ω =>
      dirDeriv (F.remTerm m hm1.prev q W i) (((W 0).kernel.jmap K.params).act B + Z ω) e' Xs) P) ∧
    (Summable fun p : F.RemIdx m q × (Fin (j + 1) → Link ℤ) =>
      |remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs p.1 p.2|) ∧
    RemGaussAbsSummable F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs

theorem rem_dep (hT : M2.Remainder.Terms N ε K) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ} (F : Flow K) {m : ℕ}
    (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) :
    ∃ X : Finset (Link ℤ), DependsOn (F.remTerm m hm q W i) (X : Set (Link ℤ)) := by
  obtain ⟨g, hg, -, hX, -, -⟩ := hT q c' Cj' F m hm W
  obtain ⟨X, hXd, -⟩ := hX i
  refine ⟨X, fun A A' hAA => ?_⟩
  rw [hg, hg]
  refine hXd _ _ fun e he => ?_
  simp only [expField, Pi.smul_apply, hAA e he]

/-! ## Constants -/

namespace Cst

variable (k : Cst)

/-- The rate of the variation bound. -/
def κ : ℝ := min (min k.cS k.cF) (min k.νG (min (k.cR / 4) (k.cJ / 8)))

/-- The power of `β` in the variation and tail bounds. -/
def KP : ℝ := k.CS + k.CR + 1

theorem κ_pos : 0 < k.κ := by
  have := k.hcS; have := k.hcF; have := k.hνG; have := k.hcR; have := k.hcJ
  unfold κ
  simp only [lt_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

theorem κ_le_cS : k.κ ≤ k.cS := (min_le_left _ _).trans (min_le_left _ _)
theorem κ_le_cF : k.κ ≤ k.cF := (min_le_left _ _).trans (min_le_right _ _)
theorem κ_le_νG : k.κ ≤ k.νG := (min_le_right _ _).trans (min_le_left _ _)
theorem κ_le_cR : k.κ ≤ k.cR / 4 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
theorem κ_le_cJ : k.κ ≤ k.cJ / 8 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

end Cst

/-- The decay factor `exp(-κρ/(1 + (log β)²))`. -/
def decay (κ ρ β : ℝ) : ℝ := Real.exp (-(κ * ρ) / (1 + Real.log β ^ 2))

theorem decay_eq (κ ρ β : ℝ) : decay κ ρ β = Real.exp (-(κ * ρ) / (1 + Real.log β ^ 2)) := by
  rw [decay]

theorem decay_zero (κ β : ℝ) : decay κ 0 β = 1 := by simp [decay]

theorem decay_pos (κ ρ β : ℝ) : 0 < decay κ ρ β := Real.exp_pos _

/-- A faster rate, a smaller logarithm: a smaller decay factor. -/
theorem exp_le_decay {κ c ρ β β' : ℝ} (hκ : 0 ≤ κ) (hc : κ ≤ c) (hρ : 0 ≤ ρ) (hβ' : 1 ≤ β')
    (hββ : β' ≤ β) : Real.exp (-(c * ρ) / (1 + Real.log β' ^ 2)) ≤ decay κ ρ β := by
  unfold decay
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ Real.log β' := Real.log_nonneg hβ'
  have h1 : Real.log β' ≤ Real.log β := Real.log_le_log (by linarith) hββ
  have h2 : Real.log β' ^ 2 ≤ Real.log β ^ 2 := pow_le_pow_left₀ h0 h1 2
  rw [neg_div, neg_div, neg_le_neg_iff]
  calc κ * ρ / (1 + Real.log β ^ 2) ≤ c * ρ / (1 + Real.log β ^ 2) := by
        gcongr
    _ ≤ c * ρ / (1 + Real.log β' ^ 2) := by
        apply div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by linarith)

/-- An exponential without the logarithm is smaller than the decay factor. -/
theorem exp_le_decay' {κ c ρ β : ℝ} (hκ : 0 ≤ κ) (hc : κ ≤ c) (hρ : 0 ≤ ρ) :
    Real.exp (-(c * ρ)) ≤ decay κ ρ β := by
  unfold decay
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_le_neg_iff]
  calc κ * ρ / (1 + Real.log β ^ 2) ≤ κ * ρ :=
        div_le_self (by positivity) (by nlinarith [sq_nonneg (Real.log β)])
    _ ≤ c * ρ := by gcongr

theorem rpow_le_KP {k : Cst} {β a : ℝ} (hβ : 1 ≤ β) (ha : a ≤ k.KP) : β ^ a ≤ β ^ k.KP :=
  Real.rpow_le_rpow_of_exponent_le hβ ha

theorem one_le_pow_M {M : ℝ} (hM : 1 ≤ M) (n : ℕ) : 1 ≤ M ^ n := one_le_pow₀ hM

theorem one_add_log_sq_le {β : ℝ} (hβ : 1 ≤ β) : 1 + Real.log β ^ 2 ≤ 5 * β := by
  have h0 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by linarith)] at h1
  have h2 : Real.log β ≤ 2 * Real.sqrt β := by linarith
  have h3 : Real.log β ^ 2 ≤ (2 * Real.sqrt β) ^ 2 := pow_le_pow_left₀ h0 h2 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at h3
  linarith

/-! ## The variation of the parts -/

section Parts

variable (k : Cst) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
  {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N} {n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}

theorem beta_ge (hm1 : F.Def (m + 1)) : 3 ≤ F.βs (m + 1) ∧ F.βs (m + 1) ≤ F.βs m :=
  ⟨YMFlow.Lib.Misc.three_le_beta hm1, YMFlow.Lib.OneStep.beta_succ_le F hm1⟩

theorem one_le_KP : 1 ≤ k.KP := by have := k.hCS; have := k.hCR; unfold Cst.KP; linarith

theorem one_le_rpow_KP {β : ℝ} (hβ : 1 ≤ β) : 1 ≤ β ^ k.KP :=
  Real.one_le_rpow hβ (by have := k.hCS; have := k.hCR; unfold Cst.KP; linarith)

theorem norm_sub_le_two {B B' : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ f, ‖B f‖ ≤ M)
    (hB' : ∀ f, ‖B' f‖ ≤ M) (f : Link ℤ) : ‖B f - B' f‖ ≤ 2 * M :=
  (norm_sub_le _ _).trans (by linarith [hB f, hB' f])

/-- The termwise derivatives of `S̄_{m+1}`. -/
theorem lipS (hy : Hyp k F m hm1 W H n P) {B B' : Field ℤ (Lie N)} {M δ ρ : ℝ} (hM : 1 ≤ M)
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (e : Link ℤ) (hBB : ∀ f, (ldist e f : ℝ) < ρ → ‖B f - B' f‖ ≤ δ)
    {j' : ℕ} (hj : j' < 3) (es : Fin j' → Link ℤ) (Xs : Fin (j' + 1) → Lie N)
    (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖(∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B (Fin.cons e es) Xs) -
        ∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B' (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (2 * k.CS * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m))) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hβ0 : 0 < F.βs (m + 1) := by linarith
  refine (tsum_sub_enorm_le (fam_summable hy.hS k.hcS k.hCS hβ0 B (by omega) _ Xs).of_abs
    (fam_summable hy.hS k.hcS k.hCS hβ0 B' (by omega) _ Xs).of_abs).trans ?_
  refine (lip_family hy.hS hy.hSdep k.hCS hβ0 B B' e hρ hδ hBB (by omega) es Xs hXs).trans ?_
  have ha : 0 ≤ k.CS * F.βs (m + 1) ^ k.CS := by have := k.hCS; positivity
  have he := exp_le_decay (c := k.cS) (ρ := ρ) k.κ_pos.le k.κ_le_cS hρ (by linarith) hββ
  have hpow : F.βs (m + 1) ^ k.CS ≤ F.βs m ^ k.KP :=
    (Real.rpow_le_rpow (by linarith) hββ k.hCS.le).trans
      (rpow_le_KP (by linarith) (by have := k.hCR; unfold Cst.KP; linarith))
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM' := one_le_pow_M hM (n + 3)
  have hD := decay_pos k.κ ρ (F.βs m)
  have hA : k.CS * F.βs (m + 1) ^ k.CS ≤ k.CS * F.βs m ^ k.KP :=
    mul_le_mul_of_nonneg_left hpow k.hCS.le
  have h1 : k.CS * F.βs (m + 1) ^ k.CS * Real.exp (-(k.cS * ρ) / (1 + Real.log (F.βs (m + 1)) ^ 2)) ≤
      k.CS * F.βs m ^ k.KP * decay k.κ ρ (F.βs m) :=
    mul_le_mul hA he (Real.exp_pos _).le
      (mul_nonneg k.hCS.le (Real.rpow_nonneg (by linarith) _))
  have h2 : δ * (k.CS * F.βs (m + 1) ^ k.CS) ≤ δ * (k.CS * F.βs m ^ k.KP) :=
    mul_le_mul_of_nonneg_left hA hδ
  have h3 : 0 ≤ k.CS * F.βs m ^ k.KP * (δ + decay k.κ ρ (F.βs m)) :=
    mul_nonneg (mul_nonneg k.hCS.le (Real.rpow_nonneg (by linarith) _)) (by linarith)
  nlinarith

/-- The quadratic part. -/
theorem lipQ (hy : Hyp k F m hm1 W H n P) {B B' : Field ℤ (Lie N)} {M δ ρ : ℝ} (hM : 1 ≤ M)
    (hB : ∀ f, ‖B f‖ ≤ M) (hB' : ∀ f, ‖B' f‖ ≤ M)
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (e : Link ℤ) (hBB : ∀ f, (ldist e f : ℝ) < ρ → ‖B f - B' f‖ ≤ δ)
    {j' : ℕ} (es : Fin j' → Link ℤ) (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖(1 / 2) * quadDeriv ((W 0).kernel.prime K.params) B (j' + 1) (Fin.cons e es) Xs -
        (1 / 2) * quadDeriv ((W 0).kernel.prime K.params) B' (j' + 1) (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (2 * k.CF * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m))) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hq := quad_lip k.hcF.le k.hCF hy.hK' hB hB' hδ (by linarith : (0 : ℝ) ≤ 2 * M)
    (Fin.cons e es : Fin (j' + 1) → Link ℤ) Xs hXs (ρ := ρ)
    (fun h f hf => hBB f (by simpa using hf)) (norm_sub_le_two hB hB')
  rw [Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have he := exp_le_decay' (β := F.βs m) k.κ_pos.le k.κ_le_cF hρ
  have hM' : M ≤ M ^ (n + 3) := le_self_pow₀ hM (by omega)
  have hK := one_le_rpow_KP k (β := F.βs m) (by linarith)
  have hD := decay_pos k.κ ρ (F.βs m)
  have hCF := k.hCF
  have h1 : δ + 2 * M * Real.exp (-(k.cF * ρ)) ≤ 2 * M * (δ + decay k.κ ρ (F.βs m)) := by
    nlinarith [Real.exp_pos (-(k.cF * ρ))]
  have h2 : 2 * M * (δ + decay k.κ ρ (F.βs m)) ≤
      2 * (F.βs m ^ k.KP * M ^ (n + 3)) * (δ + decay k.κ ρ (F.βs m)) := by
    gcongr
    nlinarith
  calc 1 / 2 * |quadDeriv ((W 0).kernel.prime K.params) B (j' + 1) (Fin.cons e es) Xs -
        quadDeriv ((W 0).kernel.prime K.params) B' (j' + 1) (Fin.cons e es) Xs|
      ≤ 1 / 2 * (2 * k.CF * (δ + 2 * M * Real.exp (-(k.cF * ρ)))) := by gcongr
    _ ≤ k.CF * (2 * (F.βs m ^ k.KP * M ^ (n + 3)) * (δ + decay k.κ ρ (F.βs m))) := by
        rw [show 1 / 2 * (2 * k.CF * (δ + 2 * M * Real.exp (-(k.cF * ρ)))) =
          k.CF * (δ + 2 * M * Real.exp (-(k.cF * ρ))) by ring]
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hCF
    _ = _ := by ring

/-- The constant of the polynomial part. -/
def Cst.AP (k : Cst) (N n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 2) ^ 3 * ((Fintype.card (LieIdx N) : ℝ) + 1) ^ (n + 2) * k.CG

theorem card_mul_ofReal_le {s : ℕ} {a T : ℝ} (hs : (s : ℝ) ≤ a) (hT : 0 ≤ T) :
    (s : ℝ≥0∞) * ENNReal.ofReal T ≤ ENNReal.ofReal (a * T) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs hT)

theorem mem_degs {j d : ℕ} (hd : d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0)) :
    1 ≤ d ∧ d ≤ j + 2 ∧ ¬ BadDeg j d := by
  rw [Finset.mem_filter, Finset.mem_Icc] at hd
  refine ⟨hd.1.1, hd.1.2, ?_⟩
  rw [badDeg_iff]
  omega

theorem card_degs_le (j : ℕ) :
    ((Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0)).card ≤ j + 2 :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The polynomial part. -/
theorem lipP (hy : Hyp k F m hm1 W H n P) {B B' : Field ℤ (Lie N)} {M δ ρ : ℝ} (hM : 1 ≤ M)
    (hB : ∀ f, ‖B f‖ ≤ M) (hB' : ∀ f, ‖B' f‖ ≤ M)
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (e : Link ℤ) (hBB : ∀ f, (ldist e f : ℝ) < ρ → ‖B f - B' f‖ ≤ δ)
    {j' : ℕ} (es : Fin j' → Link ℤ) (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖(∑ j ∈ Finset.Icc 1 n, F.βs m ^ (-(j : ℝ) / 2) *
          PjDerivZ K H q (W 0).kernel (actionForms W) j B (Fin.cons e es) Xs) -
        ∑ j ∈ Finset.Icc 1 n, F.βs m ^ (-(j : ℝ) / 2) *
          PjDerivZ K H q (W 0).kernel (actionForms W) j B' (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (k.AP N n * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m))) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hβ1 : 1 ≤ F.βs m := by linarith
  set cl : ℝ := (Fintype.card (LieIdx N) : ℝ) with hcl
  have hcl0 : 0 ≤ cl := Nat.cast_nonneg _
  set ex := Real.exp (-(k.νG * ρ)) with hex
  set T' : ℝ := M ^ (n + 2) * ((n : ℝ) + 2) * (δ + 2 * M * ex) * ((cl + 1) ^ (n + 2) * k.CG)
    with hT'
  have hCG := k.hCG
  have hT'0 : 0 ≤ T' := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      ‖F.βs m ^ (-(j : ℝ) / 2) * PjDerivZ K H q (W 0).kernel (actionForms W) j B (Fin.cons e es) Xs -
        F.βs m ^ (-(j : ℝ) / 2) * PjDerivZ K H q (W 0).kernel (actionForms W) j B' (Fin.cons e es) Xs‖ₑ
        ≤ ENNReal.ofReal (((n : ℝ) + 2) * T') := by
    intro j hj
    have hjn := (Finset.mem_Icc.1 hj)
    rw [← mul_sub, enorm_mul]
    have h1 : ‖F.βs m ^ (-(j : ℝ) / 2)‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith))
    refine (mul_le_of_le_one_left zero_le h1).trans ?_
    unfold PjDerivZ
    rw [← Finset.sum_sub_distrib]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal T')
      fun d hd => ?_).trans ?_)
    · obtain ⟨hd1, hd2, hdb⟩ := mem_degs hd
      have hw := hy.hG ((j + 2 - d) / 2) d hd1 (by rw [badDeg_iff] at hdb; omega)
        (by rw [badDeg_iff] at hdb; omega)
      rw [gprimeZ_eq H q _ _ hjn.1 hd1 hdb] at hw
      refine (poly_lip (by omega) _ k.hνG.le hCG hw hB hB' hM (Fin.cons e es : Fin (j' + 1) → Link ℤ)
        hXs hδ (by linarith : (0 : ℝ) ≤ 2 * M) (ρ := ρ) (fun c hc => hBB c (by simpa using hc))
        (norm_sub_le_two hB hB')).trans ?_
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (q := M ^ (n + 2) * ((n : ℝ) + 2) * (δ + 2 * M * ex)) ?_)
        (mul_le_mul' (?_ : ((Fintype.card (Fin d → LieIdx N) : ℕ) : ℝ≥0∞) ≤
          ENNReal.ofReal ((cl + 1) ^ (n + 2))) (le_refl (ENNReal.ofReal k.CG)))).trans
        (le_of_eq ?_)
      rotate_left 2
      · rw [hT', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      · have hex0 : 0 ≤ δ + 2 * M * ex := by positivity
        have hd' : (d : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : d ≤ n + 2)
        have hMd : M ^ d ≤ M ^ (n + 2) := pow_le_pow_right₀ hM (by omega)
        have := mul_le_mul hMd hd' (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right this hex0
      · rw [Fintype.card_fun, Fintype.card_fin, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        have hc : ((Module.finrank ℝ (Lie N) : ℕ) : ℝ) = cl := by rw [hcl]; simp
        rw [hc, Fintype.card_fin]
        calc cl ^ d ≤ (cl + 1) ^ d := pow_le_pow_left₀ hcl0 (by linarith) d
          _ ≤ (cl + 1) ^ (n + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    · rw [nsmul_eq_mul]
      exact card_mul_ofReal_le (by
        have := card_degs_le j
        have : ((((Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0)).card : ℕ) : ℝ) ≤
            (j : ℝ) + 2 := by exact_mod_cast this
        have : (j : ℝ) ≤ n := by exact_mod_cast hjn.2
        linarith) hT'0
  rw [← Finset.sum_sub_distrib]
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  refine (card_mul_ofReal_le (a := (n : ℝ) + 2) (by linarith) (by positivity)).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have he := exp_le_decay' (β := F.βs m) k.κ_pos.le k.κ_le_νG hρ
  have hK := one_le_rpow_KP k hβ1
  have hD := decay_pos k.κ ρ (F.βs m)
  have h1 : δ + 2 * M * ex ≤ 2 * M * (δ + decay k.κ ρ (F.βs m)) := by
    nlinarith [Real.exp_pos (-(k.νG * ρ))]
  have hMp : M ^ (n + 2) * M = M ^ (n + 3) := by ring
  have hA : 0 ≤ ((cl + 1) ^ (n + 2) * k.CG) := by positivity
  have hM0 : 0 ≤ M ^ (n + 2) := by positivity
  calc ((n : ℝ) + 2) * (((n : ℝ) + 2) * T')
      ≤ ((n : ℝ) + 2) * (((n : ℝ) + 2) * (M ^ (n + 2) * ((n : ℝ) + 2) *
          (2 * M * (δ + decay k.κ ρ (F.βs m))) * ((cl + 1) ^ (n + 2) * k.CG))) := by
        rw [hT']; gcongr
    _ = 2 * ((n : ℝ) + 2) ^ 3 * ((cl + 1) ^ (n + 2) * k.CG) * (M ^ (n + 3)) *
          (δ + decay k.κ ρ (F.βs m)) := by rw [← hMp]; ring
    _ ≤ 2 * ((n : ℝ) + 2) ^ 3 * ((cl + 1) ^ (n + 2) * k.CG) * (F.βs m ^ k.KP * M ^ (n + 3)) *
          (δ + decay k.κ ρ (F.βs m)) := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) hK
    _ = _ := by unfold Cst.AP; ring

/-- The constant of the part `𝓡`. -/
def Cst.AR (k : Cst) (b : ℕ) : ℝ :=
  let a := k.CJ * YMFlow.Lib.Series.Sρ (k.cJ / 2)
  let B₀ := k.CJ * (Real.exp (k.cJ / 2 * b) * YMFlow.Lib.Series.Sρ (k.cJ / 2))
  (2 * a * k.CR + 2 * a * B₀ * k.CR + 2 * k.CR * (1 + 10 / k.cR) * a) * (a + 1) ^ 2

/-- The bound of `gauss_lip` in real numbers. -/
theorem gauss_lip_real {a x1 x2 x3 x4 x5 : ℝ} (ha : 0 ≤ a) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (j' : ℕ) :
    (ENNReal.ofReal a * (2 * ENNReal.ofReal x1 + ENNReal.ofReal x2 * ENNReal.ofReal x3) +
        2 * ENNReal.ofReal x4 * ENNReal.ofReal x5 * ENNReal.ofReal a) * ENNReal.ofReal a ^ j' =
      ENNReal.ofReal ((a * (2 * x1 + x2 * x3) + 2 * x4 * x5 * a) * a ^ j') := by
  rw [← ENNReal.ofReal_pow ha, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2) (q := x1), ← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2) (q := x4),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * x4) (q := x5),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * x4 * x5) (q := a),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- The part `𝓡`. -/
theorem lipR (hy : Hyp k F m hm1 W H n P) {B B' : Field ℤ (Lie N)} {M δ ρ : ℝ} (hM : 1 ≤ M)
    (hB : ∀ f, ‖B f‖ ≤ M) (hB' : ∀ f, ‖B' f‖ ≤ M) (hAB : AvgAt F m hm1 W P Z B)
    (hAB' : AvgAt F m hm1 W P Z B')
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (e : Link ℤ) (hBB : ∀ f, (ldist e f : ℝ) < ρ → ‖B f - B' f‖ ≤ δ)
    {j' : ℕ} (hj : j' < 3) (es : Fin j' → Link ℤ) (Xs : Fin (j' + 1) → Lie N)
    (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖(∑' p : F.RemIdx m q × (Fin (j' + 1) → Link ℤ),
          remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B (Fin.cons e es) Xs p.1 p.2) -
        ∑' p : F.RemIdx m q × (Fin (j' + 1) → Link ℤ),
          remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B' (Fin.cons e es) Xs p.1 p.2‖ₑ ≤
      ENNReal.ofReal (k.AR K.params.b * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m))) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hβ1 : 1 ≤ F.βs m := by linarith
  have hβ0 : 0 < F.βs m := by linarith
  haveI := hy.hP
  have hb : 1 ≤ K.params.b := by have := K.three_le_b; exact (by omega : 1 ≤ K.b)
  have hT := hAB.terms j' (Finset.mem_range.2 hj) (Fin.cons e es) Xs
  have hT' := hAB'.terms j' (Finset.mem_range.2 hj) (Fin.cons e es) Xs
  have hg := gauss_lip hy.hR hy.hRdep k.hcR k.hCR hβ0 P Z ((W 0).kernel.jmap K.params) hb k.hcJ hy.hJ
    hAB.rows hAB'.rows e hδ (by linarith : (0 : ℝ) ≤ 2 * M) hBB (norm_sub_le_two hB hB')
    (by omega : j' < 5) es Xs hXs hT.1 hT'.1 hT.2.1.of_abs hT'.2.1.of_abs
  unfold remGaussTerm
  refine hg.trans ?_
  have hS0 := Lib.Misc.Sρ_nonneg (half_pos k.hcJ)
  have hCJ := k.hCJ
  have hCR := k.hCR
  have hcR := k.hcR
  set a := k.CJ * YMFlow.Lib.Series.Sρ (k.cJ / 2) with ha_def
  have ha : 0 ≤ a := by positivity
  set B₀ := k.CJ * (Real.exp (k.cJ / 2 * K.params.b) * YMFlow.Lib.Series.Sρ (k.cJ / 2)) with hB₀
  have hB0 : 0 ≤ B₀ := by positivity
  set L2 := 1 + Real.log (F.βs m) ^ 2 with hL2
  set X := k.CR * F.βs m ^ k.CR with hX
  have hX0 : 0 ≤ X := by positivity
  set e1 := Real.exp (-(k.cR * (ρ / 4)) / L2)
  set e2 := Real.exp (-(k.cJ * ρ / 4))
  set e3 := Real.exp (-(k.cJ / 2 * (ρ / 4)))
  rw [← ENNReal.ofReal_mul hCJ]
  rw [gauss_lip_real ha (by positivity : 0 ≤ X * e1) (by positivity : 0 ≤ (δ + 2 * M * e2) * B₀) hX0
    (by positivity : 0 ≤ X * (1 + 2 * L2 / k.cR)) (Real.exp_pos _).le j']
  refine ENNReal.ofReal_le_ofReal ?_
  set D := decay k.κ ρ (F.βs m)
  have hD := decay_pos k.κ ρ (F.βs m)
  have he1 : e1 ≤ D := by
    have := exp_le_decay (c := k.cR / 4) (ρ := ρ) k.κ_pos.le k.κ_le_cR hρ hβ1 le_rfl
    convert this using 4; ring
  have he2 : e2 ≤ D := by
    have := exp_le_decay' (c := k.cJ / 4) (ρ := ρ) (β := F.βs m) k.κ_pos.le
      (k.κ_le_cJ.trans (by linarith [k.hcJ])) hρ
    convert this using 3; ring
  have he3 : e3 ≤ D := by
    have := exp_le_decay' (c := k.cJ / 8) (ρ := ρ) (β := F.βs m) k.κ_pos.le k.κ_le_cJ hρ
    convert this using 3; ring
  have hL2le : L2 ≤ 5 * F.βs m := one_add_log_sq_le hβ1
  have hY : X ≤ k.CR * F.βs m ^ k.KP := mul_le_mul_of_nonneg_left
    (rpow_le_KP hβ1 (by unfold Cst.KP; linarith [k.hCS])) hCR.le
  have hX1 : X * (1 + 2 * L2 / k.cR) ≤ k.CR * F.βs m ^ k.KP * (1 + 10 / k.cR) := by
    have h1 : X * (1 + 2 * L2 / k.cR) ≤ k.CR * F.βs m ^ k.CR * (F.βs m * (1 + 10 / k.cR)) := by
      refine mul_le_mul_of_nonneg_left ?_ hX0
      have : 2 * L2 / k.cR ≤ F.βs m * (10 / k.cR) := by
        rw [div_le_iff₀ hcR, mul_assoc, div_mul_cancel₀ _ hcR.ne']; linarith
      nlinarith
    calc X * (1 + 2 * L2 / k.cR) ≤ k.CR * F.βs m ^ k.CR * (F.βs m * (1 + 10 / k.cR)) := h1
      _ = k.CR * F.βs m ^ (k.CR + 1) * (1 + 10 / k.cR) := by
        rw [Real.rpow_add hβ0, Real.rpow_one]; ring
      _ ≤ _ := by
        gcongr
        unfold Cst.KP; linarith [k.hCS]
  have hpow : a ^ j' ≤ (a + 1) ^ 2 :=
    (pow_le_pow_left₀ ha (by linarith) j').trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hM' : M ≤ M ^ (n + 3) := le_self_pow₀ hM (by omega)
  have hM1 : 1 ≤ M ^ (n + 3) := one_le_pow_M hM _
  set Y := k.CR * F.βs m ^ k.KP with hYd
  have hY0 : 0 ≤ Y := le_trans hX0 hY
  set U := M ^ (n + 3) * (δ + D)
  have hU1 : δ + D ≤ U := le_mul_of_one_le_left (by linarith) hM1
  have hU2 : δ + 2 * M * e2 ≤ 2 * U := by
    have : δ + 2 * M * e2 ≤ 2 * M * (δ + D) := by nlinarith [Real.exp_pos (-(k.cJ * ρ / 4))]
    refine this.trans ?_
    have : M * (δ + D) ≤ U := mul_le_mul_of_nonneg_right hM' (by linarith)
    linarith
  have hU0 : 0 ≤ U := by positivity
  have hin : a * (2 * (X * e1) + (δ + 2 * M * e2) * B₀ * X) + 2 * (X * (1 + 2 * L2 / k.cR)) * e3 * a
      ≤ (2 * a * k.CR + 2 * a * B₀ * k.CR + 2 * k.CR * (1 + 10 / k.cR) * a) * F.βs m ^ k.KP * U := by
    have t1 : X * e1 ≤ Y * U := mul_le_mul hY (he1.trans (by linarith)) (Real.exp_pos _).le hY0
    have t2 : (δ + 2 * M * e2) * B₀ * X ≤ 2 * U * B₀ * Y := by
      have := mul_le_mul_of_nonneg_right hU2 hB0
      exact mul_le_mul this hY hX0 (by positivity)
    have t3 : X * (1 + 2 * L2 / k.cR) * e3 ≤ Y * (1 + 10 / k.cR) * U :=
      mul_le_mul hX1 (he3.trans (by linarith)) (Real.exp_pos _).le (by positivity)
    have := mul_le_mul_of_nonneg_left t1 ha
    have := mul_le_mul_of_nonneg_left t2 ha
    have := mul_le_mul_of_nonneg_left t3 ha
    have hYU : Y * U = k.CR * F.βs m ^ k.KP * U := rfl
    linarith
  calc (a * (2 * (X * e1) + (δ + 2 * M * e2) * B₀ * X) + 2 * (X * (1 + 2 * L2 / k.cR)) * e3 * a) *
        a ^ j'
      ≤ ((2 * a * k.CR + 2 * a * B₀ * k.CR + 2 * k.CR * (1 + 10 / k.cR) * a) * F.βs m ^ k.KP * U) *
          (a + 1) ^ 2 := mul_le_mul hin hpow (by positivity) (by positivity)
    _ = _ := by simp only [Cst.AR, ha_def, hB₀]; ring

/-- The constant of the variation bound. -/
def Cst.KA (k : Cst) (N n b : ℕ) : ℝ := 2 * k.CS + 2 * k.CF + k.AP N n + k.AR b

theorem enorm_sub4_le (a b c d : ℝ) :
    ‖a - b - c - d‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ + ‖c‖ₑ + ‖d‖ₑ :=
  calc ‖a - b - c - d‖ₑ ≤ ‖a - b - c‖ₑ + ‖d‖ₑ := enorm_sub_le
    _ ≤ ‖a - b‖ₑ + ‖c‖ₑ + ‖d‖ₑ := by gcongr; exact enorm_sub_le
    _ ≤ ‖a‖ₑ + ‖b‖ₑ + ‖c‖ₑ + ‖d‖ₑ := by gcongr; exact enorm_sub_le

/-- **The variation of the derivatives of `Ψ`** (Step 4 of the proof). -/
theorem psi_lip (hy : Hyp k F m hm1 W H n P) {B B' : Field ℤ (Lie N)} {M δ ρ : ℝ} (hM : 1 ≤ M)
    (hB : ∀ f, ‖B f‖ ≤ M) (hB' : ∀ f, ‖B' f‖ ≤ M) (hAB : AvgAt F m hm1 W P Z B)
    (hAB' : AvgAt F m hm1 W P Z B')
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (e : Link ℤ) (hBB : ∀ f, (ldist e f : ℝ) < ρ → ‖B f - B' f‖ ≤ δ)
    {j' : ℕ} (hj : j' < 3) (es : Fin j' → Link ℤ) (Xs : Fin (j' + 1) → Lie N)
    (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖PsiDerivZ F m hm1 W H n P Z B (Fin.cons e es) Xs -
        PsiDerivZ F m hm1 W H n P Z B' (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (k.KA N n K.params.b * F.βs m ^ k.KP * M ^ (n + 3) *
        (δ + decay k.κ ρ (F.βs m))) := by
  have hS := lipS k hy hM hδ hρ e hBB hj es Xs hXs (B := B) (B' := B') (n := n)
  have hQ := lipQ k hy hM hB hB' hδ hρ e hBB es Xs hXs
  have hPp := lipP k hy hM hB hB' hδ hρ e hBB es Xs hXs
  have hR := lipR k hy hM hB hB' hAB hAB' hδ hρ e hBB hj es Xs hXs
  unfold PsiDerivZ
  set G := F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m)) with hG
  have hG0 : 0 ≤ G := by
    have := decay_pos k.κ ρ (F.βs m)
    have : 0 ≤ F.βs m ^ k.KP := Real.rpow_nonneg (by linarith [(beta_ge hm1).1, (beta_ge hm1).2]) _
    positivity
  have e1 : 2 * k.CS * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m)) = 2 * k.CS * G := by
    rw [hG]; ring
  have e2 : 2 * k.CF * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m)) = 2 * k.CF * G := by
    rw [hG]; ring
  have e3 : k.AP N n * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m)) = k.AP N n * G := by
    rw [hG]; ring
  have e4 : k.AR K.params.b * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m)) =
      k.AR K.params.b * G := by
    rw [hG]; ring
  rw [e1] at hS; rw [e2] at hQ; rw [e3] at hPp; rw [e4] at hR
  have hAP : 0 ≤ k.AP N n := by unfold Cst.AP; have := k.hCG; positivity
  have hAR : 0 ≤ k.AR K.params.b := by
    unfold Cst.AR
    have := k.hCJ; have := k.hCR; have := k.hcR; have := Lib.Misc.Sρ_nonneg (half_pos k.hcJ)
    positivity
  have hCS := k.hCS
  have hCF := k.hCF
  rw [show k.KA N n K.params.b * F.βs m ^ k.KP * M ^ (n + 3) * (δ + decay k.κ ρ (F.βs m)) =
    2 * k.CS * G + 2 * k.CF * G + k.AP N n * G + k.AR K.params.b * G by rw [hG]; unfold Cst.KA; ring]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  have key : ∀ a b c d a' b' c' d' : ℝ, a - b - c - d - (a' - b' - c' - d') =
      (a - a') - (b - b') - (c - c') - (d - d') := fun _ _ _ _ _ _ _ _ => by ring
  rw [key]
  exact (enorm_sub4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add hS hQ) hPp) hR)

end Parts

end YMFlow.M2.Proofs.Comparison
