module

public import YMFlow.M2.Proofs.Start.Assemble

/-!
# l.start: the bounds of the `E`-block of `𝓡_m` from its reading on `ℤ⁴`

`EReading K` collects what the reading of the terms `E_X` of `S̄_m` on `ℤ⁴` gives (the facts of the
Remainder proof: `remTerm_inl_inr`, `eCoef_nonneg`, `eG_eq_zero`, `eG_dep`,
`eG_smooth`, `eG_supDeriv_le`, `eT_sdiam_le`, `e_count`, `c_s_le_tau`): each term is
`κ_i g_i(exp(β_m^{-1/2}A))`-shaped, `G_i(exp(β_m^{-1/2}A))`, with `G_i` a `C⁶` function of the links of a finite
set `T_i`, `‖D^lG_i‖_∞ ≤ κ_i ‖D^lE_{X_i}‖_∞`, `diam T_i ≤ diam X_i + 1`, and the count
`Σ_i κ_i [e₁ ∈ T_i] w(X_i) ≤ 4 sup_{e'} Σ_{X ∋ e'} w(X)`.

From it, `EBlockBounds K 1` (`eblock_of_reading`): the chain rule (`Fam`) bounds the derivative of order `j`
of a term by `j! (Cm j s)^j Σ_{l ≤ j} κ_i ‖D^lE_{X_i}‖_∞`; with `s ≤ (2/c) τ` (so `s^j ≤ a^j τ^l`) and the
retained diameters `≤ (log β)^5` the weighted sums are at most a power of `log β` times
`Σ_{X ∋ e'} τ^l ‖D^lE_X‖_∞ ≤ β^{-1-c}` (part (iii) of d.admissible).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The reading of the `E`-block of `𝓡_m` on `ℤ⁴`** (the facts needed from the
Remainder proof; see the module doc). -/
@[expose] def EReading (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    K.c * F.βs m ^ (-(1 : ℝ) / 2) ≤ 2 * (F.adm m hm).τ ∧
    ∃ (κ : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
        (Link (Torus (F.side m)) × Pt ℤ) → ℝ)
      (G : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
        (Link (Torus (F.side m)) × Pt ℤ) → Field ℤ (SU N) → ℝ)
      (T : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
        (Link (Torus (F.side m)) × Pt ℤ) → Finset (Link ℤ)),
      (∀ i, 0 ≤ κ i) ∧ (∀ i, κ i ≠ 0 → i.2.1 ∈ i.1.2.1) ∧
      (∀ (q : ℕ) (c' : ℝ) (Cj' : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c' Cj') i A,
        F.remTerm m hm q W (Sum.inr (Sum.inl i)) A = G i (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))) ∧
      (∀ i, DependsOn (G i) (T i : Set (Link ℤ))) ∧ (∀ i, IsCk 6 (G i) (T i)) ∧
      (∀ i (l : ℕ), l ≤ 6 → supDeriv (G i) (T i) l ≤
        ENNReal.ofReal (κ i) * supDeriv ((F.adm m hm).E i.1.2.1) i.1.2.1 l) ∧
      (∀ i, sdiam (T i) ≤ sdiam i.1.2.1 + 1) ∧
      ∀ (e₁ : Link ℤ) (w : Finset (Link (Torus (F.side m))) → ℝ≥0∞) (B : ℝ≥0∞),
        (∀ e', ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X), w X ≤ B) →
        ∑' i, ENNReal.ofReal (κ i) * (if e₁ ∈ T i then w i.1.2.1 else 0) ≤ 4 * B

/-- The real bound of order `j` of a term: `j! (Cm j s)^j Σ_{1≤l≤j} κ ‖D^lE‖_∞`. -/
@[expose] def tB (κ : ℝ) (sp : ℕ → ℝ≥0∞) (Cm s : ℝ) (j : ℕ) : ℝ :=
  j.factorial * (Cm * j * s) ^ j * ∑ l ∈ Finset.Icc 1 j, (ENNReal.ofReal κ * sp l).toReal

theorem tB_nonneg (κ : ℝ) (sp : ℕ → ℝ≥0∞) {Cm s : ℝ} (hCm : 0 ≤ Cm) (hs : 0 ≤ s) (j : ℕ) :
    0 ≤ tB κ sp Cm s j := by
  unfold tB
  have : 0 ≤ ∑ l ∈ Finset.Icc 1 j, (ENNReal.ofReal κ * sp l).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  positivity

/-- **The bound of one term** `G(exp(sA))` of order `j`, from the chain rule (`Fam`). -/
theorem term_bound {g : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)} (hY : DependsOn g (Y : Set (Link ℤ)))
    (hg : IsCk 6 g Y) {κ : ℝ} {sp : ℕ → ℝ≥0∞} {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6)
    (hsp : ∀ l ∈ Finset.Icc 1 j, supDeriv g Y l ≤ ENNReal.ofReal κ * sp l)
    (hfin : ∀ l ∈ Finset.Icc 1 j, ENNReal.ofReal κ * sp l ≠ ⊤)
    {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s A) 0 ∧
        ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ)
    (Xs : Fin j → Lie N) {R : ℝ} (hR : 0 ≤ R) (hXs : ∀ k, ‖Xs k‖ ≤ R) :
    |dirDeriv (fun A : Field ℤ (Lie N) => g (expField (s • A))) A es Xs| ≤ tB κ sp Cm s j * R ^ j := by
  have h := enorm_dirDeriv_expTerm_le 1 g Y hY hg hj1 hj6 hCm1 hCm hs0 hs1 A es Xs hR hXs
  simp only [one_mul, abs_one] at h
  have hS : ∑ l ∈ Finset.Icc 1 j, supDeriv g Y l ≤
      ENNReal.ofReal (∑ l ∈ Finset.Icc 1 j, (ENNReal.ofReal κ * sp l).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [ENNReal.ofReal_toReal (hfin l hl)]
    exact hsp l hl
  have hpos : 0 ≤ (j.factorial : ℝ) * (Cm * (j * R) * s) ^ j := by positivity
  have h2 := h.trans (mul_le_mul' le_rfl hS)
  rw [← ENNReal.ofReal_mul hpos, ← ofReal_norm, Real.norm_eq_abs] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpos
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))).1 h2
  calc _ ≤ _ := h3
    _ = tB κ sp Cm s j * R ^ j := by unfold tB; ring

/-- The polynomial of `log α` which bounds `(1 + diam T)^D |T|²` for the retained sets. -/
@[expose] def pP (α D : ℝ) : ℝ :=
  (2 + Real.log α ^ 5) ^ D * (4 * (2 * (Real.log α ^ 5 + 1) + 1) ^ 4) ^ 2

/-- `pP α D ≤ C α^η`. -/
theorem pP_le {D η : ℝ} (hD : 0 ≤ D) (hη : 0 < η) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ α : ℝ, 3 ≤ α → pP α D ≤ CP * α ^ η := by
  obtain ⟨C1, hC1, h1⟩ := YMFlow.Lib.Misc.log_rpow_le (show 0 ≤ 5 * D by positivity) (half_pos hη)
  obtain ⟨C2, hC2, h2⟩ := YMFlow.Lib.Misc.log_rpow_le (show (0 : ℝ) ≤ 40 by norm_num) (half_pos hη)
  refine ⟨3 ^ D * (16 * 5 ^ 8) * (C1 * C2), by positivity, fun α hα => ?_⟩
  have hα1 : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  set L := Real.log α with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hL0 : 0 ≤ L := by linarith
  have hL5 : 1 ≤ L ^ 5 := one_le_pow₀ hL
  have e1 : (3 * L ^ 5) ^ D = 3 ^ D * L ^ (5 * D) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul hL0]
    norm_cast
  have e2 : (4 * (5 * L ^ 5) ^ 4) ^ 2 = 16 * 5 ^ 8 * L ^ (40 : ℝ) := by
    rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hA : (2 + L ^ 5) ^ D ≤ (3 * L ^ 5) ^ D :=
    Real.rpow_le_rpow (by positivity) (by linarith) hD
  have hB : (4 * (2 * (L ^ 5 + 1) + 1) ^ 4) ^ 2 ≤ (4 * (5 * L ^ 5) ^ 4) ^ 2 := by
    gcongr
    linarith
  have hab : α ^ (η / 2) * α ^ (η / 2) = α ^ η := by
    rw [← Real.rpow_add hα0]; ring_nf
  calc pP α D = (2 + L ^ 5) ^ D * (4 * (2 * (L ^ 5 + 1) + 1) ^ 4) ^ 2 := rfl
    _ ≤ (3 * L ^ 5) ^ D * (4 * (5 * L ^ 5) ^ 4) ^ 2 := by gcongr
    _ = 3 ^ D * (16 * 5 ^ 8) * (L ^ (5 * D) * L ^ (40 : ℝ)) := by rw [e1, e2]; ring
    _ ≤ 3 ^ D * (16 * 5 ^ 8) * ((C1 * α ^ (η / 2)) * (C2 * α ^ (η / 2))) := by
        gcongr
        · exact h1 α hα1
        · exact h2 α hα1
    _ = _ := by rw [← hab]; ring

section Generic

variable {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

include d in
/-- `τ > 0` from `c s ≤ 2τ`, `s > 0`. -/
theorem tau_pos {s : ℝ} (hs : 0 < s) (hτ : c * s ≤ 2 * d.τ) : 0 < d.τ := by
  have := d.W.c_pos
  nlinarith [mul_pos this hs]

/-- `‖D^lE_X‖_∞ < ∞` for `X ∋ e`, `l ≤ 6` (part (iii) of d.admissible, `τ > 0`). -/
theorem sup_ne_top {X : Finset (Link (Torus L))} {e : Link (Torus L)} (he : e ∈ X) (hτ : 0 < d.τ)
    {l : ℕ} (hl : l ≤ 6) : supDeriv (d.E X) X l ≠ ⊤ := by
  intro htop
  have h1 := d.E_bound e l hl
  have h2 : ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ l) * supDeriv (d.E X) X l ≤
      ENNReal.ofReal (α ^ (-1 - c)) :=
    le_trans (Finset.single_le_sum (f := fun X : Finset (Link (Torus L)) =>
      ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ l) * supDeriv (d.E X) X l)
      (fun _ _ => bot_le) (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)) h1
  have hne : ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ l) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [htop, ENNReal.mul_top hne] at h2
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)

/-- `Σ_{X ∋ e'} Σ_{1≤l≤j} τ^l ‖D^lE_X‖_∞ ≤ j α^{-1-c}` (part (iii) of d.admissible). -/
theorem eSum_le {j : ℕ} (hj : j ≤ 6) (hτ : 0 ≤ d.τ) (e' : Link (Torus L)) :
    ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X),
        ∑ l ∈ Finset.Icc 1 j, ENNReal.ofReal (d.τ ^ l) * supDeriv (d.E X) X l ≤
      (j : ℝ≥0∞) * ENNReal.ofReal (α ^ (-1 - c)) := by
  rw [Finset.sum_comm]
  calc ∑ l ∈ Finset.Icc 1 j, ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X),
        ENNReal.ofReal (d.τ ^ l) * supDeriv (d.E X) X l
      ≤ ∑ _l ∈ Finset.Icc 1 j, ENNReal.ofReal (α ^ (-1 - c)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl6 : l ≤ 6 := (Finset.mem_Icc.1 hl).2.trans hj
        refine le_trans (Finset.sum_le_sum fun X _ => ?_) (d.E_bound e' l hl6)
        gcongr
        have hc := d.W.c_pos
        have h1 : 1 ≤ Real.exp (c * sdiam X / Real.log α ^ 2) := Real.one_le_exp (by positivity)
        have h2 : 0 ≤ d.τ ^ l := pow_nonneg hτ l
        nlinarith
    _ = _ := by simp

end Generic

end YMFlow.M2.Proofs.Start
