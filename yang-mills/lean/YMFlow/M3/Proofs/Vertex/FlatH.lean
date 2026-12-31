module

public import YMFlow.M3.Proofs.Vertex.DA0
public import YMFlow.M1.Statements.Basics

/-!
# l.vertex, helper: the first and second derivatives at the flat field

`Σ_p D²T_p(0)` at `t = 0` is the Hessian of `W` (`hessian_eq`); by M1 DerivNorm (2) the derivative of `W.diff` at the flat field
vanishes (`flat_stationary`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Vertex

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem restr_zero_t (X : Lie N) (S : Finset (Link ℤ)) (e : Link ℤ) (Y : Lie N) :
    Lib.Taylor.restr X 0 S (atLink e Y) = fun f => if f.1 = e then Y else 0 := by
  refine (Lib.Taylor.restr_atI X 0 S e Y).trans ?_
  rw [Lib.Misc.Upsilon_zero, Lib.SUChart.matAct_one]

/-- The derivatives of one term at the flat field. -/
theorem dirDeriv_flat (W : LocalTerms N c Cj) (X : Lie N) (p : Pt ℤ × Finset (Link ℤ)) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    dirDeriv (Lib.Taylor.tTerm W X 0 p) 0 es Ys = derivX (W.a p.2) p.2 1 k
      (fun i f => if ((f.1.1 + p.1, f.1.2) : Link ℤ) = es i then Ys i else 0) := by
  rw [Lib.Taylor.dirDeriv_tTerm]
  unfold Lib.Taylor.chartT
  rw [Lib.Torus.chart_shift_DerivNorm, Lib.Laplace.magField_zero, show translate p.1 (1 : Field ℤ (SU N)) = 1 from rfl]
  let L : (shiftLinks p.1 p.2 → Lie N) →L[ℝ] (p.2 → Lie N) :=
    (Lib.Torus.piIso (N := N) (Lib.Torus.shiftEquiv p.1 p.2)).toContinuousLinearEquiv
  have hf : (chart (W.a p.2) p.2 1 ∘ Lib.Torus.piIso (Lib.Torus.shiftEquiv p.1 p.2)) =
      fun y => chart (W.a p.2) p.2 1 (0 + L y) := by
    funext y; rw [zero_add]; rfl
  have hc : ContDiffAt ℝ k (chart (W.a p.2) p.2 1) (0 + L 0) := by
    rw [map_zero, add_zero]
    exact (W.smooth p.2 1).of_le (by exact_mod_cast le_top)
  rw [hf, Lib.Taylor.iteratedFDeriv_comp_affine L hc, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
  unfold derivX
  congr 1
  funext i f
  rw [restr_zero_t]
  rfl

theorem hessTerm_eq (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (Y Y' : Lie N) (t : HessIdx e e') :
    W.hessTerm e e' Y Y' t = dirDeriv (Lib.Taylor.tTerm W X 0 t.1) 0 ![e, e'] ![Y, Y'] := by
  rw [dirDeriv_flat]
  unfold LocalTerms.hessTerm
  congr 1
  have hs : ∀ (g : Link ℤ) (hg : ((g.1 - t.1.1, g.2) : Link ℤ) ∈ t.1.2) (V : Lie N),
      (Pi.single (⟨(g.1 - t.1.1, g.2), hg⟩ : t.1.2) V : t.1.2 → Lie N) =
        fun f => if ((f.1.1 + t.1.1, f.1.2) : Link ℤ) = g then V else 0 := by
    intro g hg V
    funext f
    have hiff : f = (⟨(g.1 - t.1.1, g.2), hg⟩ : t.1.2) ↔ ((f.1.1 + t.1.1, f.1.2) : Link ℤ) = g := by
      rw [Subtype.ext_iff, Prod.ext_iff, Prod.ext_iff]
      exact and_congr_left fun _ => eq_sub_iff_add_eq
    rw [Pi.single_apply]
    exact if_congr hiff rfl rfl
  funext i
  fin_cases i
  · exact hs e t.2.1 Y
  · exact hs e' t.2.2 Y'

/-- **`Σ_p D²T_p(0) = D²W(1)`** at `t = 0`. -/
theorem hessian_eq (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (Y Y' : Lie N) :
    ∑' p, Lib.Taylor.dD (Lib.Taylor.tTerm W X 0 p) 0 [(e, Y), (e', Y')] = W.hessian e e' Y Y' := by
  unfold LocalTerms.hessian
  rw [tsum_congr (hessTerm_eq W X e e' Y Y')]
  simp only [← Lib.Taylor.dirDeriv_two_Ward]
  refine (tsum_subtype_eq_of_support_subset
    (f := fun p => dirDeriv (Lib.Taylor.tTerm W X 0 p) 0 ![e, e'] ![Y, Y'])
    (s := {t : Pt ℤ × Finset (Link ℤ) | (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2}) ?_).symm
  intro p hp
  by_contra hc
  apply hp
  simp only [Set.mem_setOf_eq, not_and_or] at hc
  show dirDeriv (Lib.Taylor.tTerm W X 0 p) 0 ![e, e'] ![Y, Y'] = 0
  rw [dirDeriv_flat]
  have hz : ∀ (g : Link ℤ) (V : Lie N), ((g.1 - p.1, g.2) : Link ℤ) ∉ p.2 →
      (fun f : p.2 => if ((f.1.1 + p.1, f.1.2) : Link ℤ) = g then V else 0) = 0 := by
    intro g V hg
    funext f
    refine if_neg fun h => hg ?_
    rw [← h]
    simp
  rcases hc with h | h
  · exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) (hz e Y h)
  · exact ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) (hz e' Y' h)

/-! ## Stationarity -/

theorem derivForm_one (W : LocalTerms N c Cj) (X : Lie N) (e : Link ℤ) (Y : Lie N) (t : Pt ℤ × Finset (Link ℤ)) :
    derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 1 ![e] ![Y] =
      fderiv ℝ (chart (Lib.Series.fT W t) (shiftLinks t.1 t.2) (expMul ((0 : ℝ) • atLink e Y) (magField X 0))) 0
        (Lib.Series.BY_Image (atLink e Y) (shiftLinks t.1 t.2)) := by
  have hU : expMul ((0 : ℝ) • atLink e Y) (magField X 0) = 1 := by
    rw [Lib.Laplace.magField_zero]; funext f; simp [expMul, Lib.SUChart.expSU_zero']
  rw [hU]
  unfold derivForm
  by_cases he : e ∈ shiftLinks t.1 t.2
  · have hm : ∀ i, (![e] : Fin 1 → Link ℤ) i ∈ shiftLinks t.1 t.2 := fun i => by fin_cases i; exact he
    rw [dif_pos hm, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    unfold derivX
    rw [iteratedFDeriv_one_apply]
    refine congrArg _ ?_
    funext f
    show (Pi.single (⟨e, he⟩ : shiftLinks t.1 t.2) Y : _ → Lie N) f = (Pi.single e Y : Field ℤ (Lie N)) f.1
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr Subtype.ext_iff rfl rfl
  · have hm : ¬ ∀ i, (![e] : Fin 1 → Link ℤ) i ∈ shiftLinks t.1 t.2 := fun h => he (h 0)
    rw [dif_neg hm]
    have : Lib.Series.BY_Image (atLink e Y) (shiftLinks t.1 t.2) = 0 := by
      funext f
      exact Pi.single_eq_of_ne (M := fun _ : Link ℤ => Lie N) (fun h : f.1 = e => he (h ▸ f.2)) Y
    rw [this, map_zero]
    rfl

/-- **The flat field is stationary** (M1 DerivNorm (2)). -/
theorem flat_stationary (hD : _root_.YMFlow.DerivNorm.Stmt N) (W : LocalTerms N c Cj) (X : Lie N) (e : Link ℤ)
    (Y : Lie N) :
    HasDerivAt (fun s : ℝ => W.diff (magField X 0) (expMul (s • atLink e Y) (magField X 0))) 0 0 := by
  have hu : Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      ‖Y‖ * (if e ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 1).toReal else 0) :=
    (Lib.Series.summable_mem_cNorm W e 1).mul_left _
  have hg0 : Summable fun t => Lib.Series.phi W (magField X 0) (atLink e Y) t 0 := by
    have : (fun t => Lib.Series.phi W (magField X 0) (atLink e Y) t 0) = fun _ => 0 := by
      funext t
      have h : expMul ((0 : ℝ) • atLink e Y) (magField X 0) = magField X 0 := by
        funext f; simp [expMul, Lib.SUChart.expSU_zero']
      simp only [Lib.Series.phi, h, sub_self]
    rw [this]; exact summable_zero
  have h := hasDerivAt_tsum hu (fun t y => Lib.Series.phi_hasDerivAt W (magField X 0) _ t y)
    (fun t y => Lib.Series.norm_deriv_phi_le W (magField X 0) e Y t y) hg0 0
  simp only [Lib.Series.diff_eq_tsum_Image]
  refine h.congr_deriv ?_
  obtain ⟨C, -, hC⟩ := hD.1 1 le_rfl c W.c_pos
  have hs : CoverFormSummable W.a 1 ![e] := (hC W.a W.dep (Lib.Taylor.isCk_one W) (Lib.OneStep.weighted_ne_top W 1)).1 ![e]
  have hsm := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Lie N) ℝ) hs
  have h0 : coverForm W.a 1 le_rfl ![e] ![Y] = 0 := by
    rw [(hD.2 W.a W.dep (Lib.Taylor.isCk_one W) W.gauge).1]; rfl
  refine Eq.trans ?_ h0
  unfold coverForm
  rw [ContinuousMultilinearMap.tsum_eval hsm]
  exact tsum_congr fun t => (derivForm_one W X e Y t).symm

end YMFlow.M3.Proofs.Vertex
