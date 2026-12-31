module

public import YMFlow.M2.Proofs.Start.Assemble

/-!
# l.start: the data `W_0 = W̃_m` are of order one

For the data `q = 0`, `W_0 = W̃_m` of Step 1 the terms `β_m W̃_m` of `S̄_m` and `-β_m W_0` of `𝓡` cancel term by
term, so the sums of the termwise derivatives of `𝓡` are those of its `E`-block (`tsum_wt_eq`), and (e.norm)
of the `E`-block is bounded as in `Assemble` (`normDOf_le`) from the bounds `EBlockBounds K 1`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem remTerm_wt_inrr (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m)
    (t : Pt ℤ × Finset (Link ℤ)) :
    F.remTerm m hm 0 (wtData hNo F m hm) (Sum.inr (Sum.inr ((0 : Fin 1), t))) =
      fun A => -F.remTerm m hm 0 (wtData hNo F m hm) (Sum.inl t) A := by
  funext A
  show -(F.βs m ^ ((1 : ℝ) - (((0 : Fin 1) : ℕ) : ℝ)) * (wtData hNo F m hm 0).a t.2 _) =
    -(F.βs m * F.Wterm m hm t.2 _)
  rw [wtData_a]; simp

theorem dirDeriv_neg' (g : Field ℤ (Lie N) → ℝ) {j : ℕ} (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ)
    (Xs : Fin j → Lie N) : dirDeriv (fun A => -g A) A es Xs = -dirDeriv g A es Xs := by
  unfold dirDeriv
  have h : (fun t : Fin j → ℝ => -g (A + ∑ i, t i • atLink (es i) (Xs i))) =
      -(fun t : Fin j → ℝ => g (A + ∑ i, t i • atLink (es i) (Xs i))) := rfl
  rw [h, iteratedFDeriv_neg_apply]
  rfl

/-- **The cancellation**: for `W_0 = W̃_m` the sum of the termwise derivatives of `𝓡` is that of its
`E`-block. -/
theorem tsum_wt_eq (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) {j : ℕ}
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N)
    (hs : Summable fun i => dirDeriv (F.remTerm m hm 0 (wtData hNo F m hm) i) A es Xs) :
    ∑' i, dirDeriv (F.remTerm m hm 0 (wtData hNo F m hm) i) A es Xs =
      ∑' i, dirDeriv (F.remTerm m hm 0 (wtData hNo F m hm) (Sum.inr (Sum.inl i))) A es Xs := by
  set f : F.RemIdx m 0 → ℝ := fun i => dirDeriv (F.remTerm m hm 0 (wtData hNo F m hm) i) A es Xs with hf
  have hL : Summable fun t => f (Sum.inl t) := hs.comp_injective Sum.inl_injective
  have hR : Summable fun j => f (Sum.inr j) := hs.comp_injective Sum.inr_injective
  have hE : Summable fun i => f (Sum.inr (Sum.inl i)) := hR.comp_injective Sum.inl_injective
  have hH : Summable fun p => f (Sum.inr (Sum.inr p)) := hR.comp_injective Sum.inr_injective
  have hP : ∑' p : Fin 1 × (Pt ℤ × Finset (Link ℤ)), f (Sum.inr (Sum.inr p)) = -∑' t, f (Sum.inl t) := by
    rw [← (Equiv.uniqueProd (Pt ℤ × Finset (Link ℤ)) (Fin 1)).symm.tsum_eq, ← tsum_neg]
    refine tsum_congr fun t => ?_
    show dirDeriv (F.remTerm m hm 0 (wtData hNo F m hm) (Sum.inr (Sum.inr ((0 : Fin 1), t)))) A es Xs = _
    rw [remTerm_wt_inrr, dirDeriv_neg']
  rw [Summable.tsum_sum (f := f) hL hR, Summable.tsum_sum (f := fun j => f (Sum.inr j)) hE hH, hP]
  ring

/-- `normDOf` depends only on the orders `1, 2, 3`. -/
theorem normDOf_congr {f g : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞} {β D : ℝ}
    (h : ∀ j ∈ Finset.range 3, ∀ A es, f (j + 1) A es = g (j + 1) A es) :
    normDOf f β D = normDOf g β D := by
  unfold normDOf
  refine iSup_congr fun j => iSup_congr fun hj => ?_
  simp only [h j hj]

theorem final_real_E {β ρ A ε₁ CE : ℝ} {d : ℕ} (hβ : 1 ≤ β) (hρ1 : 1 ≤ ρ)
    (hρ3 : ρ ^ 3 ≤ A * β ^ (ε₁ / 2)) :
    ((d : ℝ) + 1) * ρ * (|CE| * β ^ (-(1 : ℝ) + ε₁ / 2)) + ρ ^ 3 * (|CE| * β ^ (-(1 : ℝ) + ε₁ / 2)) ≤
      (((d : ℝ) + 1) * A + A) * |CE| * β ^ (-(1 : ℝ) + ε₁) := by
  have hβ0 : 0 < β := by linarith
  have hρρ : ρ ≤ ρ ^ 3 := le_self_pow₀ hρ1 (by norm_num)
  have hxb : β ^ (ε₁ / 2) * β ^ (-(1 : ℝ) + ε₁ / 2) = β ^ (-(1 : ℝ) + ε₁) := by
    rw [← Real.rpow_add hβ0]; ring_nf
  have hb : 0 ≤ |CE| * β ^ (-(1 : ℝ) + ε₁ / 2) := by positivity
  have hd : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  calc _ ≤ ((d : ℝ) + 1) * (A * β ^ (ε₁ / 2)) * (|CE| * β ^ (-(1 : ℝ) + ε₁ / 2)) +
        (A * β ^ (ε₁ / 2)) * (|CE| * β ^ (-(1 : ℝ) + ε₁ / 2)) := by
        gcongr
        exact hρρ.trans hρ3
    _ = _ := by rw [← hxb]; ring

/-- **The data `W_0 = W̃_m` of Step 1 are of order one**, given the bounds of the `E`-block with `u = 1`. -/
theorem wt_data (hNo : Normal.Stmt N ε K) (hRem : M2.Remainder.Stmt N ε K) (hEB : EBlockBounds K 1) :
    ∃ CR : ℝ → ℝ → ℝ, M2.OneStepDataWith K 0 (wtData hNo) 1 K.C CR := by
  obtain ⟨cR, CR', -, -, hEFall⟩ := hRem.2.2.2.2.2.2.1 0 K.c (nC hNo)
  have hDO : M2.DataOfOrder K 0 (wtData hNo) 1 := by
    refine ⟨zero_le_one, fun D hD ε₁ hε₁ => ?_⟩
    have hD0 : 0 ≤ D := by linarith
    obtain ⟨CE, hCE⟩ := hEB D hD0 (ε₁ / 2) (by linarith)
    obtain ⟨A, hA⟩ := rho_bound hD0 hε₁
    refine ⟨(((Fintype.card (LieIdx N) : ℝ) + 1) * A + A) * |CE|, fun F m hm => ?_⟩
    have hEF := hEFall F m hm (wtData hNo F m hm)
    obtain ⟨YE, BE, hYE, hBE, hBE3, hSBE, hZE⟩ := hCE 0 K.c (nC hNo) F m hm (wtData hNo F m hm)
    have hdep := fam_dep hNo F m hm (wtData hNo F m hm) hYE
    refine ⟨fun A' _ => ⟨fun i k es Xs => ((hEF.1 i).smoothSlicesAt A' k es Xs).of_le (by norm_num),
      fun j hj es Xs => summable_of_EF hEF hdep (by rw [Finset.mem_range] at hj; omega) A' es Xs⟩, ?_⟩
    have hinj : Function.Injective (fun i : (PointSym × {X : Finset (Link (Torus (F.side m))) //
        F.Retained m X}) × (Link (Torus (F.side m)) × Pt ℤ) => (Sum.inr (Sum.inl i) : F.RemIdx m 0)) :=
      Sum.inr_injective.comp Sum.inl_injective
    have hβ1 : 1 ≤ F.βs m := by have := (F.adm m hm).three_le; linarith
    have hL : 0 ≤ Real.log (F.βs m) ^ D := Real.rpow_nonneg (Real.log_nonneg hβ1) _
    set ρ : ℝ := 1 + Real.log (F.βs m) ^ D with hρ
    have hρ1 : 1 ≤ ρ := by linarith
    have hfirst : ∀ i (es : Fin 1 → Link ℤ) Xs,
        dirDeriv (F.remTerm m hm 0 (wtData hNo F m hm) (Sum.inr (Sum.inl i))) 0 es Xs = 0 := by
      intro i es Xs
      have h1 : es = ![es 0] := by funext k; fin_cases k; rfl
      have h2 : Xs = ![Xs 0] := by funext k; fin_cases k; rfl
      rw [h1, h2]; exact hRem.2.1 0 K.c (nC hNo) F m hm _ _ (es 0) (Xs 0)
    have hZ : ∀ e₁, ∑' fs : Fin 1 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm 0 (wtData hNo F m hm)
            (Sum.inr (Sum.inl i))) 0 (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) ≤
        ENNReal.ofReal (|CE| * F.βs m ^ (-(1 : ℝ) + ε₁ / 2)) := fun e₁ =>
      (hZE e₁).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
    have hn := normDOf_le hYE (fun i => hEF.1 _) hBE hBE3
      (fun A' es Xs => ((summable_of_EF hEF hdep (j' := 1) (by norm_num) A' es Xs).of_abs).comp_injective hinj)
      (fun A' es Xs => ((summable_of_EF hEF hdep (j' := 0) (by norm_num) A' es Xs).of_abs).comp_injective hinj)
      hfirst (fun e₁ => ne_top_of_le_ne_top (tsum_dirDerivSup_ne_top hEF 0 e₁ (j' := 1) (by norm_num))
        (ENNReal.tsum_comp_le_tsum_of_injective hinj _)) hD0 hρ1 (by linarith) (by positivity) hZ hSBE
      (β := F.βs m)
    unfold Flow.remNormD
    rw [normDOf_congr (g := fun _ A es => coordDerivMax fun Xs => ∑' i, dirDeriv (F.remTerm m hm 0
      (wtData hNo F m hm) (Sum.inr (Sum.inl i))) A es Xs) fun j hj A es => ?_]
    · refine hn.trans ?_
      calc _ ≤ ENNReal.ofReal (((Fintype.card (LieIdx N) : ℝ) + 1) * ρ * (|CE| * F.βs m ^ (-(1 : ℝ) + ε₁ / 2))) +
            ENNReal.ofReal (ρ ^ 3) * ENNReal.ofReal (|CE| * F.βs m ^ (-(1 : ℝ) + ε₁ / 2)) := by
            gcongr; exact le_abs_self _
        _ = ENNReal.ofReal (((Fintype.card (LieIdx N) : ℝ) + 1) * ρ * (|CE| * F.βs m ^ (-(1 : ℝ) + ε₁ / 2)) +
            ρ ^ 3 * (|CE| * F.βs m ^ (-(1 : ℝ) + ε₁ / 2))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (final_real_E hβ1 hρ1 (hA _ hβ1))
    · have hj3 : j < 3 := Finset.mem_range.1 hj
      congr 1
      funext Xs
      exact tsum_wt_eq hNo F m hm A es Xs
        (summable_of_EF hEF hdep (j' := j) (by omega) A es Xs).of_abs
  obtain ⟨CR, hCR⟩ := M2.dataOfOrder_iff.1 hDO
  exact ⟨CR, by norm_num, K.C_pos, fun F m hm => wtData_second hNo F m hm 0, hCR⟩

end YMFlow.M2.Proofs.Start
