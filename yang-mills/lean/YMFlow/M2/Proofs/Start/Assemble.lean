module

public import YMFlow.M2.Proofs.Start.Third
public import YMFlow.M2.Proofs.Start.Norm1
public import YMFlow.Lib.Misc.Misc05

/-!
# l.start: assembly

`‖𝓡_m‖_D ≤ C β_m^{-1/2+ε₁}` from the abstract bound (e.norm) of `Norm1` (`normDOf_le`), with the third
derivatives of `Third`, the second derivatives at `0` of `Zero2` and the bound of `K̃_m - K_m` of Steps 1-2
(`kbound`, from `ktilde` and `kdiff`). The bounds of the `E`-block of `𝓡_m` (finite supports, third
derivatives, second derivatives at `0`) are the hypothesis `EBlockBounds`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The bounds of the `E`-block of `𝓡_m`** (the terms `E_X` of `S̄_m` read on `ℤ⁴`, 04:20-28 with the
chain rule; they do not depend on the actions): for all `D ≥ 0`, `η > 0` there is `C` such that every term
depends on the links of a finite set `Y_i`, has third derivatives at most `B_i R³` in directions of size
`≤ R`, the weighted sum of the `B_i` over the terms containing a link is at most `C β_m^{-u+η}`, and so is
the weighted sum (e.norm) of the summed second derivatives at `0`. -/
@[expose] def EBlockBounds (K : Construction N ε) (u : ℝ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∀ η : ℝ, 0 < η → ∃ CE : ℝ, ∀ (q : ℕ) (c' : ℝ) (Cj' : ℕ → ℝ) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj'),
    ∃ (YE : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
        (Link (Torus (F.side m)) × Pt ℤ) → Finset (Link ℤ))
      (BE : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
        (Link (Torus (F.side m)) × Pt ℤ) → ℝ),
      (∀ i, DependsOn (F.remTerm m hm q W (Sum.inr (Sum.inl i))) (YE i : Set (Link ℤ))) ∧
      (∀ i, 0 ≤ BE i) ∧
      (∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
        |dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) A es Xs| ≤ BE i * R ^ 3) ∧
      (∀ e₁, ∑' i, (if e₁ ∈ YE i then ENNReal.ofReal (BE i) *
        ENNReal.ofReal ((1 + (sdiam (YE i) : ℝ)) ^ D) * ((YE i).card : ℝ≥0∞) ^ 2 else 0) ≤
          ENNReal.ofReal (CE * F.βs m ^ (-u + η))) ∧
      ∀ e₁, ∑' fs : Fin 1 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0
            (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) ≤ ENNReal.ofReal (CE * F.βs m ^ (-u + η))

/-- **(e.kdifference) from (e.ktilde)**: `Σ_{e'} (1 + |e-e'|)^D |K̃_m - K_m|(e,e') ≤ C β_m^{-1/2+δ}`. -/
theorem kbound (hNo : Normal.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) (hSt : Stability.Stmt N ε K)
    (hCmp : M2.Comparison.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K) (H : HaarChart N)
    {CR : ℝ → ℝ → ℝ} (hData : M2.OneStepDataWith K 0 (wtData hNo) 1 K.C CR)
    (hE2 : ∀ δ : ℝ, 0 < δ → ∃ CE : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e : Link ℤ)
      (a : LieIdx N), ∑' fs : Fin 1 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e fs : Fin 2 → Link ℤ) : ℝ)) ^ (4 : ℝ)) *
          ENNReal.ofReal |∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr i)) 0
            (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| ≤
        ENNReal.ofReal (CE * F.βs m ^ (-(1 : ℝ) / 2 + δ)))
    {δ D : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hD : 0 ≤ D) :
    ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link ℤ),
      ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
          ENNReal.ofReal |F.Kt m hm e e' - Kseq K.params m e e'| ≤
        ENNReal.ofReal (C * F.βs m ^ (-(1 : ℝ) / 2 + δ)) := by
  obtain ⟨CE, hCE⟩ := hE2 (δ / 2) (half_pos hδ)
  obtain ⟨Ck, hCk0, hkt⟩ := ktilde hNo hFl hCmp hGA H hData (half_pos hδ) hCE
  exact kdiff hNo hFl hSt hδ hδ' hD hCk0 hkt

theorem ofReal_three_le (a b x y : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ENNReal.ofReal a + ENNReal.ofReal b + n * (ENNReal.ofReal x * ENNReal.ofReal y) ≤
      ENNReal.ofReal (|a| + |b| + n * x * |y|) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hx]
  gcongr
  · exact le_abs_self a
  · exact le_abs_self b
  · exact le_abs_self y

/-- **(e.norm) of `𝓡_m` at one level**, from its ingredients. -/
theorem norm_level (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c : ℝ}
    {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj)
    (h0 : ∀ e e' X Y, (W 0).hessian e e' X Y = Kseq K.params m e e' * inner ℝ X Y)
    {cR CR : ℝ} (hEF : EveryFieldFam cR CR (F.βs m) (F.remTerm m hm q W))
    (hfirst : ∀ i e X, dirDeriv (F.remTerm m hm q W i) 0 ![e] ![X] = 0)
    {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s A) 0 ∧
        ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    {D : ℝ} (hD : 0 ≤ D) {Ckd CE : ℝ}
    (hkd : ∀ e, ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
      ENNReal.ofReal |F.Kt m hm e e' - Kseq K.params m e e'| ≤ ENNReal.ofReal Ckd)
    {YE : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
        (Link (Torus (F.side m)) × Pt ℤ) → Finset (Link ℤ)}
    {BE : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
        (Link (Torus (F.side m)) × Pt ℤ) → ℝ}
    (hYE : ∀ i, DependsOn (F.remTerm m hm q W (Sum.inr (Sum.inl i))) (YE i : Set (Link ℤ)))
    (hBE : ∀ i, 0 ≤ BE i)
    (hBE3 : ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) A es Xs| ≤ BE i * R ^ 3)
    (hSBE : ∀ e₁, ∑' i, (if e₁ ∈ YE i then ENNReal.ofReal (BE i) *
      ENNReal.ofReal ((1 + (sdiam (YE i) : ℝ)) ^ D) * ((YE i).card : ℝ≥0∞) ^ 2 else 0) ≤ ENNReal.ofReal CE)
    (hZE : ∀ e₁, ∑' fs : Fin 1 → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0
          (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) ≤ ENNReal.ofReal CE)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hρβ : Real.log (F.βs m) ^ D ≤ ρ) :
    F.remNormD m hm q W D ≤
      ENNReal.ofReal ((Fintype.card (LieIdx N) + 1) * ρ * (|Ckd| + |CE| + q * F.βs m ^ (-(1 : ℝ)) *
        |YMFlow.Lib.Series.polyA (c / 2) D * (Module.finrank ℝ (Lie N) * (16 * (1 + 32 / c) ^ 8) * Cj 2)|)) +
      ENNReal.ofReal (ρ ^ 3) * (ENNReal.ofReal (F.βs m ^ (-(1 : ℝ) / 2) * |locC K.c (nC hNo 3) Cm D|) +
        ENNReal.ofReal CE +
        ((q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (F.βs m ^ (-(1 : ℝ) / 2) * |locC c (Cj 3) Cm D|)) := by
  have hβ0 : 0 < F.βs m := by have := (F.adm m hm).three_le; linarith
  have hdep := fam_dep hNo F m hm W hYE
  have hsumm : ∀ A (es : Fin 2 → Link ℤ) Xs, Summable fun i => dirDeriv (F.remTerm m hm q W i) A es Xs :=
    fun A es Xs => (summable_of_EF hEF hdep (j' := 1) (by norm_num) A es Xs).of_abs
  have hsumm1 : ∀ A (es : Fin 1 → Link ℤ) Xs, Summable fun i => dirDeriv (F.remTerm m hm q W i) A es Xs :=
    fun A es Xs => (summable_of_EF hEF hdep (j' := 0) (by norm_num) A es Xs).of_abs
  have hfirst' : ∀ i (es : Fin 1 → Link ℤ) Xs, dirDeriv (F.remTerm m hm q W i) 0 es Xs = 0 := by
    intro i es Xs
    have h1 : es = ![es 0] := by funext k; fin_cases k; rfl
    have h2 : Xs = ![Xs 0] := by funext k; fin_cases k; rfl
    rw [h1, h2]; exact hfirst i (es 0) (Xs 0)
  have hEs : ∀ e e' X X', Summable fun i =>
      dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 ![e, e'] ![X, X'] := fun e e' X X' =>
    (hsumm 0 ![e, e'] ![X, X']).comp_injective (Sum.inr_injective.comp Sum.inl_injective)
  have hZ : ∀ e₁, ∑' fs : Fin 1 → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W i) 0 (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) ≤
      ENNReal.ofReal (|Ckd| + |CE| + q * F.βs m ^ (-(1 : ℝ)) *
        |YMFlow.Lib.Series.polyA (c / 2) D * (Module.finrank ℝ (Lie N) * (16 * (1 + 32 / c) ^ 8) * Cj 2)|) :=
    fun e₁ => (zb_bound hNo F m hm W h0 hD hkd hEs hZE e₁).trans
      (ofReal_three_le _ _ _ _ (by positivity) q)
  unfold Flow.remNormD
  exact normDOf_le hdep hEF.1 (fam_nonneg hNo F m hm W (by linarith) hBE) (fam_third hNo F m hm W hCm1 hCm hBE3)
    hsumm hsumm1 hfirst' (fun e₁ => tsum_dirDerivSup_ne_top hEF 0 e₁ (by norm_num)) hD hρ hρβ
    (by positivity) hZ (fam_SB hNo F m hm W (by linarith) hD hSBE)

/-- The final arithmetic: the bound of `norm_level` is at most `C β^{-1/2+ε₁}`. -/
theorem final_real {β ρ A ε₁ δ Ckd CE P L1 L2 : ℝ} {d q : ℕ} (hβ : 1 ≤ β) (hδ : δ ≤ ε₁ / 4)
    (hε : 0 < ε₁) (hρ1 : 1 ≤ ρ) (hρ3 : ρ ^ 3 ≤ A * β ^ (ε₁ / 2)) :
    ((d : ℝ) + 1) * ρ * (|Ckd * β ^ (-(1 : ℝ) / 2 + δ)| + |CE * β ^ (-(1 : ℝ) / 2 + ε₁ / 4)| +
        q * β ^ (-(1 : ℝ)) * |P|) +
      ρ ^ 3 * (β ^ (-(1 : ℝ) / 2) * |L1| + |CE * β ^ (-(1 : ℝ) / 2 + ε₁ / 4)| +
        ((q + 1 : ℕ) : ℝ) * (β ^ (-(1 : ℝ) / 2) * |L2|)) ≤
      (((d : ℝ) + 1) * A * (|Ckd| + |CE| + q * |P|) + A * (|L1| + |CE| + ((q + 1 : ℕ) : ℝ) * |L2|)) *
        β ^ (-(1 : ℝ) / 2 + ε₁) := by
  have hβ0 : 0 < β := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  set b : ℝ := β ^ (-(1 : ℝ) / 2 + ε₁ / 2) with hb
  have hb0 : 0 ≤ b := by positivity
  have hmono : ∀ x : ℝ, x ≤ -(1 : ℝ) / 2 + ε₁ / 2 → β ^ x ≤ b := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hβ hx
  have h1 : |Ckd * β ^ (-(1 : ℝ) / 2 + δ)| ≤ |Ckd| * b := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hβ0 _)]
    exact mul_le_mul_of_nonneg_left (hmono _ (by linarith)) (abs_nonneg _)
  have h2 : |CE * β ^ (-(1 : ℝ) / 2 + ε₁ / 4)| ≤ |CE| * b := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hβ0 _)]
    exact mul_le_mul_of_nonneg_left (hmono _ (by linarith)) (abs_nonneg _)
  have h3 : β ^ (-(1 : ℝ)) ≤ b := hmono _ (by linarith)
  have h4 : β ^ (-(1 : ℝ) / 2) ≤ b := hmono _ (by linarith)
  have hS1 : |Ckd * β ^ (-(1 : ℝ) / 2 + δ)| + |CE * β ^ (-(1 : ℝ) / 2 + ε₁ / 4)| + q * β ^ (-(1 : ℝ)) * |P| ≤
      (|Ckd| + |CE| + q * |P|) * b := by
    have : (q : ℝ) * β ^ (-(1 : ℝ)) * |P| ≤ q * b * |P| := by gcongr
    nlinarith
  have hS2 : β ^ (-(1 : ℝ) / 2) * |L1| + |CE * β ^ (-(1 : ℝ) / 2 + ε₁ / 4)| +
      ((q + 1 : ℕ) : ℝ) * (β ^ (-(1 : ℝ) / 2) * |L2|) ≤ (|L1| + |CE| + ((q + 1 : ℕ) : ℝ) * |L2|) * b := by
    have e1 : β ^ (-(1 : ℝ) / 2) * |L1| ≤ b * |L1| := by gcongr
    have e2 : ((q + 1 : ℕ) : ℝ) * (β ^ (-(1 : ℝ) / 2) * |L2|) ≤ ((q + 1 : ℕ) : ℝ) * (b * |L2|) := by gcongr
    nlinarith
  have hρρ : ρ ≤ ρ ^ 3 := le_self_pow₀ hρ1 (by norm_num)
  have hxb : β ^ (ε₁ / 2) * b = β ^ (-(1 : ℝ) / 2 + ε₁) := by
    rw [hb, ← Real.rpow_add hβ0]; ring_nf
  have hS10 : 0 ≤ (|Ckd| + |CE| + q * |P|) * b := by positivity
  have hS20 : 0 ≤ (|L1| + |CE| + ((q + 1 : ℕ) : ℝ) * |L2|) * b := by positivity
  have hd : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  calc _ ≤ ((d : ℝ) + 1) * ρ ^ 3 * ((|Ckd| + |CE| + q * |P|) * b) +
        ρ ^ 3 * ((|L1| + |CE| + ((q + 1 : ℕ) : ℝ) * |L2|) * b) := by
        gcongr
    _ ≤ ((d : ℝ) + 1) * (A * β ^ (ε₁ / 2)) * ((|Ckd| + |CE| + q * |P|) * b) +
        (A * β ^ (ε₁ / 2)) * ((|L1| + |CE| + ((q + 1 : ℕ) : ℝ) * |L2|) * b) := by
        gcongr
    _ = _ := by rw [← hxb]; ring

theorem ofReal_three_le' (x y z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (n : ℕ) :
    ENNReal.ofReal x + ENNReal.ofReal y + n * ENNReal.ofReal z ≤ ENNReal.ofReal (x + |y| + n * z) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hx (abs_nonneg _),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  gcongr
  exact le_abs_self y

/-- `(1 + (log β)^D)³ ≤ A β^{ε₁/2}`. -/
theorem rho_bound {D ε₁ : ℝ} (hD : 0 ≤ D) (hε : 0 < ε₁) :
    ∃ A : ℝ, ∀ β : ℝ, 1 ≤ β → (1 + Real.log β ^ D) ^ 3 ≤ A * β ^ (ε₁ / 2) := by
  obtain ⟨Cl, hCl0, hCl⟩ := YMFlow.Lib.Misc.log_rpow_le hD (show 0 < ε₁ / 6 by linarith)
  refine ⟨(1 + Cl) ^ 3, fun β hβ => ?_⟩
  have hL : 0 ≤ Real.log β ^ D := Real.rpow_nonneg (Real.log_nonneg hβ) _
  have hx : 1 ≤ β ^ (ε₁ / 6) := Real.one_le_rpow hβ (by positivity)
  have h1 : 1 + Real.log β ^ D ≤ (1 + Cl) * β ^ (ε₁ / 6) := by
    have := hCl β hβ; nlinarith
  calc (1 + Real.log β ^ D) ^ 3 ≤ ((1 + Cl) * β ^ (ε₁ / 6)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    _ = (1 + Cl) ^ 3 * β ^ (ε₁ / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (β ^ (ε₁ / 6)), ← Real.rpow_mul (by linarith)]
      congr 2; push_cast; ring

/-- **l.start, conditional on the `E`-block**: the remainders are of order `1/2`, given the data of order one
of `W̃` (`hData`), the second derivatives at `0` of the `E`-terms of `S̄_{m+1}` (`hE2`) and the bounds of the
`E`-block of `𝓡_m` (`hEB`). -/
theorem start_of_E (hNo : Normal.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) (hSt : Stability.Stmt N ε K)
    (hCmp : M2.Comparison.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K) (hRem : M2.Remainder.Stmt N ε K)
    (H : HaarChart N) {CR : ℝ → ℝ → ℝ} (hData : M2.OneStepDataWith K 0 (wtData hNo) 1 K.C CR)
    (hE2 : ∀ δ : ℝ, 0 < δ → ∃ CE : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e : Link ℤ)
      (a : LieIdx N), ∑' fs : Fin 1 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e fs : Fin 2 → Link ℤ) : ℝ)) ^ (4 : ℝ)) *
          ENNReal.ofReal |∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr i)) 0
            (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| ≤
        ENNReal.ofReal (CE * F.βs m ^ (-(1 : ℝ) / 2 + δ)))
    (hEB : EBlockBounds K (1 / 2)) : M2.Start.Stmt N ε K := by
  intro q Fd
  refine ⟨Fd.isFlow.1, by norm_num, fun D hD ε₁ hε₁ => ?_⟩
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨cR, CR', -, -, hEFall⟩ := hRem.2.2.2.2.2.2.1 q Fd.c Fd.Cj
  obtain ⟨Cm, hCm1, hCm⟩ := exists_logC (N := N) 3
  set δ : ℝ := min (ε₁ / 4) (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ2 : δ ≤ ε₁ / 4 := min_le_left _ _
  obtain ⟨Ckd, hkd⟩ := kbound hNo hFl hSt hCmp hGA H hData hE2 hδ0 hδ1 hD0
  obtain ⟨CE, hCE⟩ := hEB D hD0 (ε₁ / 4) (by linarith)
  obtain ⟨A, hA⟩ := rho_bound hD0 hε₁
  set P : ℝ := YMFlow.Lib.Series.polyA (Fd.c / 2) D *
    (Module.finrank ℝ (Lie N) * (16 * (1 + 32 / Fd.c) ^ 8) * Fd.Cj 2) with hP
  set L1 : ℝ := locC K.c (nC hNo 3) Cm D with hL1
  set L2 : ℝ := locC Fd.c (Fd.Cj 3) Cm D with hL2
  refine ⟨((Fintype.card (LieIdx N) : ℝ) + 1) * A * (|Ckd| + |CE| + q * |P|) +
    A * (|L1| + |CE| + ((q + 1 : ℕ) : ℝ) * |L2|), fun F m hm => ?_⟩
  have hEF := hEFall F m hm (Fd.W m)
  obtain ⟨YE, BE, hYE, hBE, hBE3, hSBE, hZE⟩ := hCE q Fd.c Fd.Cj F m hm (Fd.W m)
  have hex : -(1 / 2 : ℝ) + ε₁ / 4 = -(1 : ℝ) / 2 + ε₁ / 4 := by ring
  rw [hex] at hSBE hZE
  refine ⟨fun A' _ => ⟨fun i k es Xs => ((hEF.1 i).smoothSlicesAt A' k es Xs).of_le (by norm_num),
    fun j hj es Xs => summable_of_EF hEF (fam_dep hNo F m hm (Fd.W m) hYE)
      (by rw [Finset.mem_range] at hj; omega) A' es Xs⟩, ?_⟩
  have hβ1 : 1 ≤ F.βs m := by have := (F.adm m hm).three_le; linarith
  have hL : 0 ≤ Real.log (F.βs m) ^ D := Real.rpow_nonneg (Real.log_nonneg hβ1) _
  set ρ : ℝ := 1 + Real.log (F.βs m) ^ D with hρ
  have hρ1 : 1 ≤ ρ := by linarith
  have hn := norm_level hNo F m hm (Fd.W m) (Fd.isFlow.2.2.2.1 m).1 hEF (hRem.2.1 q Fd.c Fd.Cj F m hm (Fd.W m))
    hCm1 hCm hD0 (hkd F m hm) hYE hBE hBE3 hSBE hZE hρ1 (by linarith)
  refine hn.trans ?_
  rw [show -(1 / 2 : ℝ) + ε₁ = -(1 : ℝ) / 2 + ε₁ by ring]
  have hρ0 : 0 ≤ ρ := by linarith
  calc _ ≤ ENNReal.ofReal (((Fintype.card (LieIdx N) : ℝ) + 1) * ρ *
        (|Ckd * F.βs m ^ (-(1 : ℝ) / 2 + δ)| + |CE * F.βs m ^ (-(1 : ℝ) / 2 + ε₁ / 4)| +
          q * F.βs m ^ (-(1 : ℝ)) * |P|)) +
        ENNReal.ofReal (ρ ^ 3) * ENNReal.ofReal (F.βs m ^ (-(1 : ℝ) / 2) * |L1| +
          |CE * F.βs m ^ (-(1 : ℝ) / 2 + ε₁ / 4)| + ((q + 1 : ℕ) : ℝ) * (F.βs m ^ (-(1 : ℝ) / 2) * |L2|)) := by
        gcongr
        exact ofReal_three_le' _ _ _ (by positivity) (by positivity) (q + 1)
    _ = ENNReal.ofReal (((Fintype.card (LieIdx N) : ℝ) + 1) * ρ *
        (|Ckd * F.βs m ^ (-(1 : ℝ) / 2 + δ)| + |CE * F.βs m ^ (-(1 : ℝ) / 2 + ε₁ / 4)| +
          q * F.βs m ^ (-(1 : ℝ)) * |P|) +
        ρ ^ 3 * (F.βs m ^ (-(1 : ℝ) / 2) * |L1| +
          |CE * F.βs m ^ (-(1 : ℝ) / 2 + ε₁ / 4)| + ((q + 1 : ℕ) : ℝ) * (F.βs m ^ (-(1 : ℝ) / 2) * |L2|))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (final_real hβ1 hδ2 hε₁ hρ1 (hA _ hβ1))

end YMFlow.M2.Proofs.Start
