module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.Paper.Defs.S9
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.SUChart.SUChart07

/-!
# Polynomials, helper: `𝓡` on the torus is continuous and bounded

`𝓡(A) = S̄_m(U) - Σ_h β_m^{1-h} W_h(U)`, `U = exp(β_m^{-1/2}A)`, is bounded: each term of a local action is
bounded by its `C⁰` norm (`‖a_X‖_∞ ≤ ‖a_X‖_{C^0}`, part (i) of d.admissible), and so is each `E_X` (part (iii),
`j = 0`). It is continuous: x.remainder (`Periodisation`) gives six derivatives along the slices, hence on the
finite-dimensional space of torus fields (`contDiff_of_smoothSlices`, copied from the HSEquation helper
`PReg`, renamed).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow
open scoped ENNReal

variable {N : ℕ}

/-! ## Smoothness along slices gives continuity (copied from `HSEquation/PReg`) -/

section RS

variable {L : ℕ+}

end RS

/-! ## Sup bounds from the `C⁰` norms -/

section Sup

variable {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] in
/-- `|f(U)| ≤ ‖D^0 f‖_∞`. -/
theorem ofReal_abs_le_supDeriv (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (U : Field R (SU N)) :
    ENNReal.ofReal |f U| ≤ supDeriv f X 0 := by
  unfold supDeriv
  refine le_iSup_of_le U ?_
  have h0 : extendZero X (0 : X → Lie N) = 0 := by
    funext e; simp [extendZero]
  have h1 : chart f X U 0 = f U := by
    simp only [chart, h0]
    congr 1
    funext e
    simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  have h2 : ‖derivX f X U 0‖ = |f U| := by
    rw [derivX, norm_iteratedFDeriv_zero, h1, Real.norm_eq_abs]
  rw [← h2]
  refine (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).2 ?_
  simp

omit [CommRing R] in
theorem supDeriv_le_cNorm (f : Field R (SU N) → ℝ) (X : Finset (Link R)) :
    supDeriv f X 0 ≤ cNorm f X 0 := by
  unfold cNorm
  exact le_iSup₂_of_le 0 (by simp) le_rfl

end Sup

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- `Σ_X ‖a_X‖_{C^0} ≤ C_0`. -/
private theorem tsum_cNorm_le (W : LocalTerms N c Cj) :
    ∑' X : Finset (Link ℤ), cNorm (W.a X) X 0 ≤ ENNReal.ofReal (Cj 0) := by
  refine le_trans (ENNReal.tsum_le_tsum fun X => ?_) (W.summable 0)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * dOrigin X)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg W.c_pos.le (Nat.cast_nonneg _)))
  calc cNorm (W.a X) X 0 = 1 * cNorm (W.a X) X 0 := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left h1 _

/-- `|Σ_X a_X(V)| ≤ max C_0 0`. -/
theorem abs_tsum_terms_le (W : LocalTerms N c Cj) (V : Field ℤ (SU N)) :
    |∑' X : Finset (Link ℤ), W.a X V| ≤ max (Cj 0) 0 := by
  have hT := tsum_cNorm_le W
  have hne : ∑' X : Finset (Link ℤ), cNorm (W.a X) X 0 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
  have hne' : ∀ X, cNorm (W.a X) X 0 ≠ ∞ := fun X =>
    ne_top_of_le_ne_top hne (ENNReal.le_tsum X)
  have hs := ENNReal.summable_toReal hne
  have hb : ∀ X, ‖W.a X V‖ ≤ (cNorm (W.a X) X 0).toReal := fun X => by
    rw [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_iff_le_toReal (hne' X)).1
      ((ofReal_abs_le_supDeriv _ X V).trans (supDeriv_le_cNorm _ X))
  have h := tsum_of_norm_bounded hs.hasSum hb
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [← ENNReal.tsum_toReal_eq hne']
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  rwa [ENNReal.toReal_ofReal'] at this

/-- `|W(U)| ≤ |Λ| max C_0 0` on a torus. -/
theorem abs_onTorus_le (W : LocalTerms N c Cj) {L : ℕ+} (U : Field (Torus L) (SU N)) :
    |W.onTorus U| ≤ (Fintype.card (Pt (Torus L)) : ℝ) * max (Cj 0) 0 := by
  unfold LocalTerms.onTorus
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x : Pt (Torus L), |∑' X : Finset (Link ℤ), W.a X (translate (liftPt x) (periodic L U))|
      ≤ ∑ _x : Pt (Torus L), max (Cj 0) 0 := Finset.sum_le_sum fun x _ => abs_tsum_terms_le W _
    _ = _ := by simp

/-- The terms `E_X` of an admissible energy are bounded by their `C⁰` norm, which is finite. -/
theorem abs_E_le {c₀ C₀ : ℝ} {Cj₀ : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (ad : AdmissibleData N c₀ C₀ Cj₀ L α H) (X : Finset (Link (Torus L))) (U : Field (Torus L) (SU N)) :
    |ad.E X U| ≤ (supDeriv (ad.E X) X 0).toReal := by
  rcases X.eq_empty_or_nonempty with hX | ⟨e, he⟩
  · subst hX
    have : ad.E ∅ U = ad.E ∅ 1 := ad.E_dep ∅ U 1 (by simp)
    rw [this, ad.E_flat]
    simp
  · have hb := ad.E_bound e 0 (by norm_num)
    have hmem : X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X) := by simp [he]
    have hle := (Finset.single_le_sum (f := fun X => ENNReal.ofReal (Real.exp (c₀ * sdiam X /
      Real.log α ^ 2) * ad.τ ^ 0) * supDeriv (ad.E X) X 0) (fun _ _ => bot_le) hmem).trans hb
    have hpos : ENNReal.ofReal (Real.exp (c₀ * sdiam X / Real.log α ^ 2) * ad.τ ^ 0) ≠ 0 := by
      simp [Real.exp_pos]
    have hne : supDeriv (ad.E X) X 0 ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.mul_top hpos] at hle
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
    exact (ENNReal.ofReal_le_iff_le_toReal hne).1 (ofReal_abs_le_supDeriv _ X U)

variable {ε : ℝ} {K : Construction N ε}

/-- `Ē_m` is bounded. -/
theorem exists_abs_Ebar_le (F : Flow K) (m : ℕ) (hm : F.Def m) :
    ∃ M : ℝ, ∀ U, |F.Ebar m hm U| ≤ M := by
  classical
  set k : ℝ := ((Fintype.card PointSym : ℝ) * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹
  refine ⟨|k| * ∑ _t : Pt (Torus (F.side m)), ∑ _σ : PointSym,
    ∑ X ∈ Finset.univ.filter (F.Retained m), (supDeriv ((F.adm m hm).E X) X 0).toReal, fun U => ?_⟩
  unfold Flow.Ebar
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  exact abs_E_le _ X _

/-- **`𝓡` is bounded on the torus.** -/
theorem exists_abs_remainderR_le (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) :
    ∃ M : ℝ, ∀ A, |remainderR F m hm W A| ≤ M := by
  obtain ⟨ME, hME⟩ := exists_abs_Ebar_le F m hm
  set n : ℝ := (Fintype.card (Pt (Torus (F.side m))) : ℝ)
  refine ⟨|F.βs m| * (2 * (n * max (K.Cj 0) 0)) + ME +
    ∑ h : Fin (q + 1), |F.βs m ^ ((1 : ℝ) - h)| * (n * max (Cj 0) 0), fun A => ?_⟩
  set U := expField (F.βs m ^ (-(1 : ℝ) / 2) • A)
  have hW : |F.Wt m hm U| ≤ 2 * (n * max (K.Cj 0) 0) := by
    unfold Flow.Wt
    have h1 := abs_onTorus_le (F.adm m hm).W U
    have h2 := abs_onTorus_le (F.adm m hm).W (1 : Field (Torus (F.side m)) (SU N))
    calc _ ≤ |(F.adm m hm).W.onTorus U| + |(F.adm m hm).W.onTorus 1| := abs_sub _ _
      _ ≤ _ := by linarith
  have hS : |F.Sbar m hm U| ≤ |F.βs m| * (2 * (n * max (K.Cj 0) 0)) + ME := by
    unfold Flow.Sbar
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hW (abs_nonneg _)) (hME U)
  have hsum : |∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus U| ≤
      ∑ h : Fin (q + 1), |F.βs m ^ ((1 : ℝ) - h)| * (n * max (Cj 0) 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_onTorus_le (W h).toLocalTerms U) (abs_nonneg _)
  unfold remainderR
  calc _ ≤ |F.Sbar m hm U| + |∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus U| :=
        abs_sub _ _
    _ ≤ _ := by linarith

/-- **`𝓡` is continuous on the torus** (x.remainder, `Periodisation`). -/
theorem continuous_remainderR (hR : M2.Remainder.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m)
    {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) : Continuous (remainderR F m hm W) :=
  (YMFlow.Lib.Taylor.contDiff_of_smoothSlices ((hR.2.2.2.2.2.2.2 q c Cj F m hm W 0).1)).continuous

end YMFlow.M2.Proofs.Polynomials
