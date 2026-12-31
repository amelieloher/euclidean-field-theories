module

public import YMFlow.M2.Proofs.Start.Zero2
public import YMFlow.M2.Proofs.Start.Loc
public import YMFlow.M2.Proofs.Start.Summ

/-!
# l.start, Step 4: the third derivatives of the terms of `𝓡_m`

The supports `Y_i` and the bounds `B_i` of the third derivatives of the terms of `𝓡_m` (`famY`, `famB`):
for the blocks of local terms those of `Loc` (`locB`, at the scale `s = β_m^{-1/2}`), for the `E`-block
given ones. The weighted sum over the terms containing a link `e₁` is at most
`(q + 2) C β_m^{-1/2}` plus that of the `E`-block (`fam_SB`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The supports of the terms of `𝓡_m`. -/
def famY (F : Flow K) (m q : ℕ)
    (YE : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ) → Finset (Link ℤ)) : F.RemIdx m q → Finset (Link ℤ)
  | Sum.inl t => shiftLinks t.1 t.2
  | Sum.inr (Sum.inl i) => YE i
  | Sum.inr (Sum.inr p) => shiftLinks p.2.1 p.2.2

/-- The bounds of the third derivatives of the terms of `𝓡_m`. -/
def famB (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : Fin (q + 1) → LocalAction N c Cj) (Cm : ℝ)
    (BE : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ) → ℝ) : F.RemIdx m q → ℝ
  | Sum.inl t => locB (nD hNo F m hm).W (F.βs m) (F.βs m ^ (-(1 : ℝ) / 2)) Cm t
  | Sum.inr (Sum.inl i) => BE i
  | Sum.inr (Sum.inr p) =>
      locB (W p.1).toLocalTerms (-F.βs m ^ ((1 : ℝ) - p.1)) (F.βs m ^ (-(1 : ℝ) / 2)) Cm p.2

section

variable (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
  (W : Fin (q + 1) → LocalAction N c Cj)
  {YE : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ) → Finset (Link ℤ)}
  {BE : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ) → ℝ}

theorem remTerm_inl_loc (t : Pt ℤ × Finset (Link ℤ)) :
    F.remTerm m hm q W (Sum.inl t) =
      locTerm (nD hNo F m hm).W.a (F.βs m) (F.βs m ^ (-(1 : ℝ) / 2)) t := by
  rw [remTerm_inl hNo, locTerm_eq]

theorem remTerm_inrr_loc (p : Fin (q + 1) × (Pt ℤ × Finset (Link ℤ))) :
    F.remTerm m hm q W (Sum.inr (Sum.inr p)) =
      locTerm (W p.1).a (-F.βs m ^ ((1 : ℝ) - p.1)) (F.βs m ^ (-(1 : ℝ) / 2)) p.2 := by
  rw [remTerm_inrr, locTerm_eq]

include hNo in
theorem fam_dep (hYE : ∀ i, DependsOn (F.remTerm m hm q W (Sum.inr (Sum.inl i))) (YE i : Set (Link ℤ))) :
    ∀ i, DependsOn (F.remTerm m hm q W i) (famY F m q YE i : Set (Link ℤ)) := by
  rintro (t | i | p)
  · rw [remTerm_inl_loc hNo]; exact locTerm_dep _ _ _ t
  · exact hYE i
  · rw [remTerm_inrr_loc]; exact locTerm_dep (W p.1).toLocalTerms _ _ p.2

theorem fam_nonneg {Cm : ℝ} (hCm : 0 ≤ Cm) (hBE : ∀ i, 0 ≤ BE i) :
    ∀ i, 0 ≤ famB hNo F m hm W Cm BE i := by
  have hs : 0 ≤ F.βs m ^ (-(1 : ℝ) / 2) := by have := (F.adm m hm).three_le; positivity
  rintro (t | i | p)
  · exact locB_nonneg _ _ _ _ hs hCm t
  · exact hBE i
  · exact locB_nonneg _ _ _ _ hs hCm p.2

theorem fam_third {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s A) 0 ∧
        ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    (hBE3 : ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) A es Xs| ≤ BE i * R ^ 3) :
    ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (F.remTerm m hm q W i) A es Xs| ≤ famB hNo F m hm W Cm BE i * R ^ 3 := by
  have hβ : 1 ≤ F.βs m := by have := (F.adm m hm).three_le; linarith
  have hs0 : 0 < F.βs m ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hs1 : F.βs m ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num)
  rintro (t | i | p) A es Xs R hR hXs
  · rw [remTerm_inl_loc hNo]; exact loc_third _ _ hs0 hs1 hCm1 hCm t A es Xs hR hXs
  · exact hBE3 i A es Xs R hR hXs
  · rw [remTerm_inrr_loc]; exact loc_third (W p.1).toLocalTerms _ hs0 hs1 hCm1 hCm p.2 A es Xs hR hXs

theorem beta_s3 {β : ℝ} (hβ : 0 < β) : β * (β ^ (-(1 : ℝ) / 2)) ^ 3 = β ^ (-(1 : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← Real.rpow_one_add' hβ.le (by norm_num)]; norm_num

theorem loc_SB_le {c' : ℝ} {Cj' : ℕ → ℝ} (W' : LocalTerms N c' Cj') {β κ : ℝ} (hβ : 1 ≤ β)
    (hκ : |κ| ≤ β) {Cm : ℝ} (hCm : 0 ≤ Cm) {D : ℝ} (hD : 0 ≤ D) (e₁ : Link ℤ) :
    ∑' t : Pt ℤ × Finset (Link ℤ), (if e₁ ∈ shiftLinks t.1 t.2 then
        ENNReal.ofReal (locB W' κ (β ^ (-(1 : ℝ) / 2)) Cm t) *
          ENNReal.ofReal ((1 + (sdiam (shiftLinks t.1 t.2) : ℝ)) ^ D) *
          ((shiftLinks t.1 t.2).card : ℝ≥0∞) ^ 2 else 0) ≤
      ENNReal.ofReal (β ^ (-(1 : ℝ) / 2) * |locC c' (Cj' 3) Cm D|) := by
  have hβ0 : 0 < β := by linarith
  have hs : 0 ≤ β ^ (-(1 : ℝ) / 2) := by positivity
  refine (loc_SB W' κ hs hCm hD e₁).trans (ENNReal.ofReal_le_ofReal ?_)
  calc |κ| * (β ^ (-(1 : ℝ) / 2)) ^ 3 * locC c' (Cj' 3) Cm D
      ≤ |κ| * (β ^ (-(1 : ℝ) / 2)) ^ 3 * |locC c' (Cj' 3) Cm D| := by
        gcongr; exact le_abs_self _
    _ ≤ β * (β ^ (-(1 : ℝ) / 2)) ^ 3 * |locC c' (Cj' 3) Cm D| := by gcongr
    _ = _ := by rw [beta_s3 hβ0]

/-- **The weighted sum of the bounds `B_i`** over the terms of `𝓡_m` which contain `e₁`. -/
theorem fam_SB {Cm : ℝ} (hCm : 0 ≤ Cm) {D : ℝ} (hD : 0 ≤ D) {SE : ℝ≥0∞}
    (hSBE : ∀ e₁, ∑' i, (if e₁ ∈ YE i then ENNReal.ofReal (BE i) *
      ENNReal.ofReal ((1 + (sdiam (YE i) : ℝ)) ^ D) * ((YE i).card : ℝ≥0∞) ^ 2 else 0) ≤ SE)
    (e₁ : Link ℤ) :
    ∑' i, (if e₁ ∈ famY F m q YE i then ENNReal.ofReal (famB hNo F m hm W Cm BE i) *
      ENNReal.ofReal ((1 + (sdiam (famY F m q YE i) : ℝ)) ^ D) *
        ((famY F m q YE i).card : ℝ≥0∞) ^ 2 else 0) ≤
      ENNReal.ofReal (F.βs m ^ (-(1 : ℝ) / 2) * |locC K.c (nC hNo 3) Cm D|) + SE +
        ((q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (F.βs m ^ (-(1 : ℝ) / 2) * |locC c (Cj 3) Cm D|) := by
  have hβ : 1 ≤ F.βs m := by have := (F.adm m hm).three_le; linarith
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have hA := loc_SB_le (nD hNo F m hm).W (κ := F.βs m) hβ (by rw [abs_of_pos (by linarith)]) hCm hD e₁
  have hC : ∀ h : Fin (q + 1), ∑' t : Pt ℤ × Finset (Link ℤ), (if e₁ ∈ shiftLinks t.1 t.2 then
      ENNReal.ofReal (locB (W h).toLocalTerms (-F.βs m ^ ((1 : ℝ) - h)) (F.βs m ^ (-(1 : ℝ) / 2)) Cm t) *
        ENNReal.ofReal ((1 + (sdiam (shiftLinks t.1 t.2) : ℝ)) ^ D) *
        ((shiftLinks t.1 t.2).card : ℝ≥0∞) ^ 2 else 0) ≤
      ENNReal.ofReal (F.βs m ^ (-(1 : ℝ) / 2) * |locC c (Cj 3) Cm D|) := fun h => by
    refine loc_SB_le (W h).toLocalTerms hβ ?_ hCm hD e₁
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    calc F.βs m ^ ((1 : ℝ) - h) ≤ F.βs m ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hβ (by have : (0 : ℝ) ≤ h := Nat.cast_nonneg _; linarith)
      _ = F.βs m := Real.rpow_one _
  have hC' := Finset.sum_le_card_nsmul Finset.univ _ _ fun h _ => hC h
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC'
  have hCp : ∑' p : Fin (q + 1) × (Pt ℤ × Finset (Link ℤ)), (if e₁ ∈ shiftLinks p.2.1 p.2.2 then
      ENNReal.ofReal (locB (W p.1).toLocalTerms (-F.βs m ^ ((1 : ℝ) - p.1)) (F.βs m ^ (-(1 : ℝ) / 2)) Cm p.2) *
        ENNReal.ofReal ((1 + (sdiam (shiftLinks p.2.1 p.2.2) : ℝ)) ^ D) *
        ((shiftLinks p.2.1 p.2.2).card : ℝ≥0∞) ^ 2 else 0) ≤
      ((q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (F.βs m ^ (-(1 : ℝ) / 2) * |locC c (Cj 3) Cm D|) := by
    rw [ENNReal.tsum_prod', tsum_fintype]; exact hC'
  refine (add_le_add hA (add_le_add (hSBE e₁) hCp)).trans (le_of_eq ?_)
  rw [add_assoc]

end

end YMFlow.M2.Proofs.Start
