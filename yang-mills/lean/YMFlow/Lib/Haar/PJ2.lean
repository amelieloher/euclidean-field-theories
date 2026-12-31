module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc27
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Step

/-!
# YMFlow.Lib.Haar.PJ2

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M1.Proofs.Hessian.Bridge`: `muM`
- `YMFlow.M1.Proofs.Hessian.Geom`: `inCells_of_near`, `linkOfCells_near`
- `YMFlow.M1.Proofs.Hessian.QGauge`: `hol_le`, `Q_exp_eq`, `measurable_gaugeAct_right`, `ae_gQ`, `ae_gQ_prod`
-/

@[expose] public section

section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal

namespace YMFlow.Lib.Haar

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The product measure `dU ⊗ P(dω)`. -/
abbrev muM (F : Flow K) (m : ℕ) :
    Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) :=
  (haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))

section Slice

variable (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
  (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N)

end Slice

end YMFlow.Lib.Haar
end
end

section

noncomputable section

namespace YMFlow.Lib.Haar

variable {b : ℕ} {Lc Lf : ℕ+}

theorem inCells_of_near (h : (Lf : ℕ) = b * Lc) (hb : 2 < b) (o : Pt (Torus Lc)) (R : ℕ)
    {e1 : Pt (Torus Lc)} {Z : ℕ} (hZ : ∃ z : Pt ℤ, (∀ α, |z α| ≤ (Z : ℤ)) ∧ e1 = o + proj Lc z)
    (x : Pt (Torus Lf)) (δ : Pt ℤ) (R₀ : ℕ) (hδ : ∀ α, |δ α| ≤ (R₀ : ℤ) * b + 1)
    (hx : x = coarsePt h e1 + proj Lf δ) (hR : Z + R₀ + 1 ≤ R) : InCellsT h o R x := by
  obtain ⟨z, hz, he1⟩ := hZ
  have hb0 : (0 : ℤ) < b := by omega
  refine ⟨o + proj Lc (fun α => z α + δ α / b), ⟨_, fun α => ?_, rfl⟩,
    fun α => (δ α % b).toNat, fun α => ?_, ?_⟩
  · have h1 := hz α
    have h2 : |δ α / b| ≤ (R₀ : ℤ) + 1 := by
      have := hδ α
      rw [abs_le] at this ⊢
      have hb' : (3 : ℤ) ≤ b := by omega
      constructor
      · have : -((R₀ : ℤ) + 1) * b ≤ δ α := by nlinarith [this.1]
        have := (Int.le_ediv_iff_mul_le hb0).2 (show (-((R₀ : ℤ) + 1)) * b ≤ δ α by linarith)
        linarith
      · have : δ α < ((R₀ : ℤ) + 2) * b := by nlinarith [this.2]
        have := (Int.ediv_lt_iff_lt_mul hb0).2 (show δ α < ((R₀ : ℤ) + 2) * b by linarith)
        linarith
    calc |z α + δ α / b| ≤ |z α| + |δ α / b| := abs_add_le _ _
      _ ≤ (R : ℤ) := by
        have : ((Z + R₀ + 1 : ℕ) : ℤ) ≤ R := by exact_mod_cast hR
        push_cast at this
        linarith
  · show (δ α % b).toNat < b
    have : δ α % b < b := Int.emod_lt_of_pos _ hb0
    have h0 : 0 ≤ δ α % b := Int.emod_nonneg _ hb0.ne'
    omega
  · rw [hx, he1, YMFlow.Lib.Taylor.coarsePt_add_proj, YMFlow.Lib.Taylor.coarsePt_add_proj]
    funext α
    have h0 : 0 ≤ δ α % b := Int.emod_nonneg _ hb0.ne'
    have h1 : (((δ α % b).toNat : ℕ) : Torus Lf) = (((δ α % b : ℤ)) : Torus Lf) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have h2 : ((δ α : ℤ) : Torus Lf) = ((b * (δ α / b) : ℤ) : Torus Lf) + ((δ α % b : ℤ) : Torus Lf) := by
      rw [← Int.cast_add, Int.mul_ediv_add_emod]
    simp only [Pi.add_apply, proj, coarseZ]
    rw [h1, h2]
    push_cast
    ring

theorem linkOfCells_near (h : (Lf : ℕ) = b * Lc) (hb : 2 < b) (o : Pt (Torus Lc)) (R : ℕ)
    (e : Link (Torus Lc)) {Z : ℕ} (hZ : pdist e.1 o ≤ Z) (R₀ : ℕ) (hR : Z + R₀ + 1 ≤ R)
    (f : Link (Torus Lf)) (hf : ldist f (coarsePos h e) ≤ R₀ * b) : LinkOfCellsT h o R f := by
  have hZ' := YMFlow.Lib.LatticeSym.exists_lift hZ
  have hf' : pdist f.1 (coarsePt h e.1) ≤ R₀ * b := hf
  obtain ⟨δ, hδ, hx⟩ := YMFlow.Lib.LatticeSym.exists_lift hf'
  have hx' : f.1 = coarsePt h e.1 + proj Lf δ := hx
  refine ⟨inCells_of_near h hb o R hZ' f.1 δ R₀ (fun α => ?_) hx' hR,
    inCells_of_near h hb o R hZ' f.tgt (δ + unit f.2) R₀ (fun α => ?_) ?_ hR⟩
  · have := hδ α
    push_cast at this
    linarith
  · have h1 := hδ α
    have h2 : |(unit f.2 : Pt ℤ) α| ≤ 1 := by
      by_cases hα : α = f.2 <;> simp [unit, hα]
    calc |((δ + unit f.2 : Pt ℤ) α)| ≤ |δ α| + |(unit f.2 : Pt ℤ) α| := abs_add_le _ _
      _ ≤ (R₀ : ℤ) * b + 1 := by push_cast at h1; linarith
  · unfold Link.tgt
    rw [hx', YMFlow.Lib.LatticeSym.proj_add_unit]
    abel

end YMFlow.Lib.Haar
end
end

section

noncomputable section

namespace YMFlow.Lib.Haar

open MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `|U(p)| ≤ 4t` for `U = exp W`, `‖W‖ ≤ t`, from the library bounds on `|·|` (no hypothesis `Facts.SU.Stmt`; used for l.onevent). -/
theorem hol_le' {R : Type} [CommRing R] (hN : 2 ≤ N) (W : Field R (Lie N)) {t : ℝ} (hW : ∀ f, ‖W f‖ ≤ t) (p : Plaq R) :
    absSU (hol (expField W) p) ≤ 4 * t := by
  have h1 : ∀ f, absSU (expField W f) ≤ t := fun f =>
    (YMFlow.Lib.SUChart.absSU_expSU_le (by omega) (W f)).trans (hW f)
  have hm := YMFlow.Lib.Resolvent.absSU_mul (N := N) (by omega)
  unfold hol
  have a1 := hm (expField W (p.1, p.2.1.1) * expField W (p.1 + unit p.2.1.1, p.2.1.2) *
    (expField W (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) (expField W (p.1, p.2.1.2))⁻¹
  have a2 := hm (expField W (p.1, p.2.1.1) * expField W (p.1 + unit p.2.1.1, p.2.1.2))
    (expField W (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
  have a3 := hm (expField W (p.1, p.2.1.1)) (expField W (p.1 + unit p.2.1.1, p.2.1.2))
  rw [YMFlow.Lib.Resolvent.absSU_inv] at a1 a2
  linarith [h1 (p.1, p.2.1.1), h1 (p.1 + unit p.2.1.1, p.2.1.2), h1 (p.1 + unit p.2.1.2, p.2.1.1), h1 (p.1, p.2.1.2)]

/-- `Q_e(U') = Q_e(exp(sA))` where `χ ≠ 0`, without the hypothesis `Facts.SU.Stmt`. -/
theorem Q_exp_eq' (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m)) (hs : 0 < S.s)
    (hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹)
    (hδ : 4 * (S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7))) ≤ K.δ₀)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (hchi : S.chi U V ≠ 0) (e : Link (Torus (F.side (m + 1)))) {Z : ℕ} (hZ : pdist e.1 S.o ≤ Z)
    (hR : Z + K.R₀ + 1 ≤ S.RY) (ω : Ω (F.side (m + 1))) :
    K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S U V) ω e = F.Qf m hm1 (expField (S.s • S.Afld U V)) e := by
  have h1 : K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S U V) ω e =
      K.Q (F.side_succ hm1) (expField (S.s • S.Afld U V)) ω e := by
    refine K.Q_local (F.side_succ hm1) e _ _ ω ω (fun f hf => ?_) (fun _ _ => rfl)
    have hf' := linkOfCells_near (F.side_succ hm1) (by have := K.three_le_b; omega) S.o S.RY e hZ K.R₀ hR f hf
    exact ((YMFlow.Lib.Graphs.exp_Afld S hc hχ hL hs hbig S.Xstar_norm U V hchi f hf').2).symm
  rw [h1]
  refine K.Q_flat (F.side_succ hm1) _ ω e (fun p _ => ?_)
  refine (hol_le' K.two_le_N (S.s • S.Afld U V) (t := S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7)))
    (fun f => ?_) p).trans hδ
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (YMFlow.Lib.Graphs.norm_Afld_lt S hχ hL U V hchi f).le hs.le

theorem measurable_gaugeAct_right {L : ℕ+} (g : Gauge (Torus L) N) :
    Measurable (fun q : Field (Torus L) (SU N) => gaugeAct g q) := by
  refine measurable_pi_lambda _ fun e => ?_
  exact (measurable_const.mul (measurable_pi_apply e)).mul measurable_const

/-- `(gQ)_e = Q_e(exp(sA))` a.s. where `χ ≠ 0`, without `Facts.SU.Stmt`. -/
theorem ae_gQ' (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m)) (hs : 0 < S.s)
    (hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹)
    (hδ : 4 * (S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7))) ≤ K.δ₀)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (hchi : S.chi U V ≠ 0) (es : Fin 2 → Link (Torus (F.side (m + 1)))) {Z : ℕ}
    (hZ : ∀ i, pdist (es i).1 S.o ≤ Z) (hR : Z + K.R₀ + 1 ≤ S.RY) :
    ∀ᵐ ω ∂(omegaLaw (F.side (m + 1))), ∀ i, gaugeAct (S.g V) (K.Q (F.side_succ hm1) U ω) (es i) =
      F.Qf m hm1 (expField (S.s • S.Afld U V)) (es i) := by
  have hQg := K.Q_gauge (F.side_succ hm1) (S.gPrime U V) U
  have hg : (fun y => S.gPrime U V (coarsePt (F.side_succ hm1) y)) = S.g V :=
    funext fun y => YMFlow.Lib.Critical.gP_coarsePt (F.side_succ hm1) (S.g V) U y
  rw [hg] at hQg
  have hE : MeasurableSet {q : Field (Torus (F.side (m + 1))) (SU N) |
      ∀ i, q (es i) = F.Qf m hm1 (expField (S.s • S.Afld U V)) (es i)} := by
    have : {q : Field (Torus (F.side (m + 1))) (SU N) |
        ∀ i, q (es i) = F.Qf m hm1 (expField (S.s • S.Afld U V)) (es i)} =
        ⋂ i, (fun q : Field (Torus (F.side (m + 1))) (SU N) => q (es i)) ⁻¹'
          {F.Qf m hm1 (expField (S.s • S.Afld U V)) (es i)} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply (es i)) (measurableSet_singleton _)
  have hm1' : Measurable (fun ω => K.Q (F.side_succ hm1) (gaugeAct (S.gPrime U V) U) ω) :=
    (K.Q_meas (F.side_succ hm1)).comp measurable_prodMk_left
  have hm2 : Measurable (fun ω => gaugeAct (S.g V) (K.Q (F.side_succ hm1) U ω)) :=
    (measurable_gaugeAct_right (S.g V)).comp ((K.Q_meas (F.side_succ hm1)).comp measurable_prodMk_left)
  have h1 : ∀ᵐ y ∂(omegaLaw (F.side (m + 1))).map
      (fun ω => K.Q (F.side_succ hm1) (gaugeAct (S.gPrime U V) U) ω),
      ∀ i, y (es i) = F.Qf m hm1 (expField (S.s • S.Afld U V)) (es i) :=
    (ae_map_iff hm1'.aemeasurable hE).2
      (Filter.Eventually.of_forall fun ω i =>
        Q_exp_eq' S hc hχ hL hs hbig hδ U V hchi (es i) (hZ i) hR ω)
  rw [hQg] at h1
  exact (ae_map_iff hm2.aemeasurable hE).1 h1

/-- The same for the product measure `muM F m`, without `Facts.SU.Stmt` (l.onevent's `AsQ`). -/
theorem ae_gQ_prod' (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m)) (hs : 0 < S.s)
    (hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹)
    (hδ : 4 * (S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7))) ≤ K.δ₀)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (es : Fin 2 → Link (Torus (F.side (m + 1)))) {Z : ℕ}
    (hZ : ∀ i, pdist (es i).1 S.o ≤ Z) (hR : Z + K.R₀ + 1 ≤ S.RY) (hcont : Continuous χ₀) :
    ∀ᵐ p ∂(muM F m), S.chi p.1 V ≠ 0 → ∀ i,
      gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
        F.Qf m hm1 (expField (S.s • S.Afld p.1 V)) (es i) := by
  haveI := isProbabilityMeasure_haarField N (F.side m)
  let ω₀ : Ω (F.side (m + 1)) := fun _ => 0
  have hQm : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      K.Q (F.side_succ hm1) p.1 p.2) := K.Q_meas (F.side_succ hm1)
  have hmU : Measurable (fun U : Field (Torus (F.side m)) (SU N) =>
      K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S U V) ω₀) :=
    (K.Q_meas (F.side_succ hm1)).comp ((YMFlow.Lib.Misc.continuous_Up S V).measurable.prodMk measurable_const)
  have hset : MeasurableSet {p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) |
      S.chi p.1 V ≠ 0 → ∀ i, gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
        K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S p.1 V) ω₀ (es i)} := by
    have h1 : MeasurableSet {p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) | S.chi p.1 V ≠ 0} :=
      (((YMFlow.Lib.Misc.measurable_chi hc hcont S V).comp measurable_fst) (measurableSet_singleton (0 : ℝ)).compl)
    have h2 : MeasurableSet {p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) | ∀ i,
        gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
          K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S p.1 V) ω₀ (es i)} := by
      have : {p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) | ∀ i,
          gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
            K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S p.1 V) ω₀ (es i)} = ⋂ i, {p | 
          gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
            K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S p.1 V) ω₀ (es i)} := by ext p; simp
      rw [this]
      refine MeasurableSet.iInter fun i => measurableSet_eq_fun ?_ ?_
      · exact (measurable_pi_apply (es i)).comp
          ((measurable_gaugeAct_right (S.g V)).comp hQm)
      · exact (measurable_pi_apply (es i)).comp (hmU.comp measurable_fst)
    have : {p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) |
        S.chi p.1 V ≠ 0 → ∀ i, gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
          K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S p.1 V) ω₀ (es i)} = {p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) | S.chi p.1 V ≠ 0}ᶜ ∪
        {p | ∀ i, gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
          K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S p.1 V) ω₀ (es i)} := by
      ext p; simp [imp_iff_not_or]
    rw [this]
    exact h1.compl.union h2
  have key : ∀ᵐ p ∂(muM F m), S.chi p.1 V ≠ 0 → ∀ i,
      gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
        K.Q (F.side_succ hm1) (YMFlow.Lib.Graphs.Up S p.1 V) ω₀ (es i) := by
    refine (Measure.ae_prod_iff_ae_ae hset).2 (Filter.Eventually.of_forall fun U => ?_)
    by_cases hchi : S.chi U V ≠ 0
    · filter_upwards [ae_gQ' S hc hχ hL hs hbig hδ U V hchi es hZ hR] with ω hω _ i
      rw [hω i]
      exact (Q_exp_eq' S hc hχ hL hs hbig hδ U V hchi (es i) (hZ i) hR ω₀).symm
    · exact Filter.Eventually.of_forall fun ω h => absurd h hchi
  filter_upwards [key] with p hp hne i
  rw [hp hne i]
  exact Q_exp_eq' S hc hχ hL hs hbig hδ p.1 V hne (es i) (hZ i) hR ω₀

/-! The source forms, with the hypothesis `Facts.SU.Stmt N` (unused). -/

theorem ae_gQ_prod (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (_hSU : YMFlow.Facts.SU.Stmt N)
    (hL : 0 < Real.log (F.βs m)) (hs : 0 < S.s)
    (hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹)
    (hδ : 4 * (S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7))) ≤ K.δ₀)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (es : Fin 2 → Link (Torus (F.side (m + 1)))) {Z : ℕ}
    (hZ : ∀ i, pdist (es i).1 S.o ≤ Z) (hR : Z + K.R₀ + 1 ≤ S.RY) (hcont : Continuous χ₀) :
    ∀ᵐ p ∂(muM F m), S.chi p.1 V ≠ 0 → ∀ i,
      gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) =
        F.Qf m hm1 (expField (S.s • S.Afld p.1 V)) (es i) :=
  ae_gQ_prod' S hc hχ hL hs hbig hδ V es hZ hR hcont

end YMFlow.Lib.Haar
end
end
