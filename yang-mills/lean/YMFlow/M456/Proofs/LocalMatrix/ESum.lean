module

public import YMFlow.M456.Proofs.LocalMatrix.Hess
public import YMFlow.M2.Statements.Contraction

/-!
# l.localmatrix: the terms `E_X`

The block of the Hessian of `Σ_X E_X` at `(e, f)` is bounded by `Σ_X grpCoef(E_X)(e, f)` (`abs_phiE_le`),
and the sum over `f` of these is the sum `eTermSum` of x.omission at `D = 1`, `j = 2` (`sum_f_grp_le`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow YMFlow.M2

variable {N : ℕ} {L : ℕ+}

theorem rX_atLink_of_mem {X : Finset (Link (Torus L))} {e : Link (Torus L)} (he : e ∈ X) (Y : Lie N) :
    rX X (atLink e Y) = Pi.single (⟨e, he⟩ : X) Y := by
  funext l
  by_cases h : l.1 = e
  · have : l = ⟨e, he⟩ := Subtype.ext h
    subst this
    simp [rX, atLink]
  · have h' : l ≠ ⟨e, he⟩ := fun h'' => h (congrArg Subtype.val h'')
    simp [rX, atLink, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

theorem rX_atLink_of_not_mem {X : Finset (Link (Torus L))} {e : Link (Torus L)} (he : e ∉ X) (Y : Lie N) :
    rX X (atLink e Y) = 0 := by
  funext l
  have h : l.1 ≠ e := fun h => he (h ▸ l.2)
  simp [rX, atLink, Pi.single_eq_of_ne h]

theorem grpCoef_le_norm (f : Field (Torus L) (SU N) → ℝ) (X : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) (es : Fin 2 → Link (Torus L)) :
    grpCoef f X U es ≤ (‖derivX f X U 2‖₊ : ENNReal) := by
  unfold grpCoef
  refine iSup_le fun h => iSup_le fun Ys => iSup_le fun hYs => ?_
  rw [ENNReal.coe_le_coe]
  refine ((derivX f X U 2).le_opNNNorm _).trans ?_
  refine mul_le_of_le_one_right (by positivity) ?_
  refine Finset.prod_le_one' fun i _ => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases hj : j = ⟨es i, h i⟩
  · subst hj; simpa using hYs i
  · simp [Pi.single_eq_of_ne hj]

theorem grpCoef_ne_top (f : Field (Torus L) (SU N) → ℝ) (X : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) (es : Fin 2 → Link (Torus L)) : grpCoef f X U es ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (grpCoef_le_norm f X U es)

theorem abs_d2_le_grpCoef (f : Field (Torus L) (SU N) → ℝ) (X : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) (e e' : Link (Torus L)) {Y Y' : Lie N} (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1) :
    |d2 f X U (rX X (atLink e Y)) (rX X (atLink e' Y'))| ≤ (grpCoef f X U ![e, e']).toReal := by
  by_cases he : e ∈ X
  · by_cases he' : e' ∈ X
    · rw [rX_atLink_of_mem he, rX_atLink_of_mem he', d2_eq]
      have hle : (‖derivX f X U 2 ![Pi.single (⟨e, he⟩ : X) Y, Pi.single (⟨e', he'⟩ : X) Y']‖₊ : ENNReal) ≤
          grpCoef f X U ![e, e'] := by
        unfold grpCoef
        have hm : ∀ i, (![e, e'] : Fin 2 → Link (Torus L)) i ∈ X := fun i => by
          fin_cases i
          · exact he
          · exact he'
        refine le_iSup_of_le hm (le_iSup_of_le ![Y, Y'] (le_iSup_of_le (fun i => by
          fin_cases i
          · exact hY
          · exact hY') (le_of_eq ?_)))
        congr 3
        funext i
        fin_cases i <;> rfl
      have := ENNReal.toReal_mono (grpCoef_ne_top f X U _) hle
      rwa [ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs] at this
    · rw [rX_atLink_of_not_mem he', d2_zero_right, abs_zero]
      exact ENNReal.toReal_nonneg
  · rw [rX_atLink_of_not_mem he, d2_zero_left, abs_zero]
    exact ENNReal.toReal_nonneg

variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

theorem abs_phiE_le (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N)) (e f : Link (Torus L))
    {Y Y' : Lie N} (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1) :
    |phiE d U (atLink e Y) (atLink f Y')| ≤ ∑ X, (grpCoef (d.E X) X U ![e, f]).toReal :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_d2_le_grpCoef _ _ _ _ _ hY hY')

theorem grpCoef_eq_zero (f : Field (Torus L) (SU N) → ℝ) {X : Finset (Link (Torus L))}
    (U : Field (Torus L) (SU N)) {e : Link (Torus L)} (he : e ∉ X) (e' : Link (Torus L)) :
    grpCoef f X U ![e, e'] = 0 := by
  unfold grpCoef
  rw [iSup_neg (fun h => he (h 0)), bot_eq_zero]

theorem cons_fin1 (e f : Link (Torus L)) : (Fin.cons e (fun _ : Fin 1 => f) : Fin 2 → Link (Torus L)) = ![e, f] := by
  funext i; fin_cases i <;> rfl

/-- The sum over `f` of the bounds of the blocks of the Hessians of the `E_X` is `eTermSum`. -/
theorem sum_f_grp_le {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (U : Field (Torus (F.side m)) (SU N)) (e : Link (Torus (F.side m)))
    (hfin : eTermSum F m hm (fun X => (0 : ℝ) ≤ (sdiam X : ℝ)) U e 1 1 ≠ ⊤) :
    ∑ f, ∑ X, (grpCoef ((F.adm m hm).E X) X U ![e, f]).toReal ≤
      (eTermSum F m hm (fun X => (0 : ℝ) ≤ (sdiam X : ℝ)) U e 1 1).toReal := by
  have hG : ∀ X f, grpCoef ((F.adm m hm).E X) X U ![e, f] ≠ ⊤ := fun X f => grpCoef_ne_top _ _ _ _
  have e1 : ∑ f, ∑ X, (grpCoef ((F.adm m hm).E X) X U ![e, f]).toReal =
      (∑ f, ∑ X, grpCoef ((F.adm m hm).E X) X U ![e, f]).toReal := by
    rw [ENNReal.toReal_sum fun f _ => ENNReal.sum_ne_top.2 fun X _ => hG X f]
    exact Finset.sum_congr rfl fun f _ => (ENNReal.toReal_sum fun X _ => hG X f).symm
  rw [e1]
  refine ENNReal.toReal_mono hfin ?_
  unfold eTermSum
  rw [Finset.sum_comm, ← Finset.sum_filter_of_ne (p := fun X => e ∈ X ∧ (0 : ℝ) ≤ (sdiam X : ℝ))]
  · refine Finset.sum_le_sum fun X _ => ?_
    rw [tsum_fintype]
    have e2 : ∑ f, ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e (fun _ : Fin 1 => f) :
          Fin (1 + 1) → Link (Torus (F.side m))) : ℝ)) ^ (1 : ℝ)) *
          grpCoef ((F.adm m hm).E X) X U (Fin.cons e (fun _ : Fin 1 => f) : Fin (1 + 1) → Link (Torus (F.side m))) =
        ∑ es : Fin 1 → Link (Torus (F.side m)), ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es :
          Fin (1 + 1) → Link (Torus (F.side m))) : ℝ)) ^ (1 : ℝ)) *
          grpCoef ((F.adm m hm).E X) X U (Fin.cons e es : Fin (1 + 1) → Link (Torus (F.side m))) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Link (Torus (F.side m)))).symm _ _ fun f => rfl
    rw [← e2]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [cons_fin1]
    refine le_mul_of_one_le_left (zero_le) ?_
    rw [Real.rpow_one]
    exact ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · intro X _ hX
    refine ⟨?_, Nat.cast_nonneg _⟩
    by_contra he
    exact hX (Finset.sum_eq_zero fun f _ => grpCoef_eq_zero _ U he f)

end YMFlow.M456.Proofs.LocalMatrix
