module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Proofs.Data.WBound
import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Torus.Torus11

/-!
# Statement 6.4(d)
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ}

theorem torusTermwise_W {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) {L : ℕ+} (κ s : ℝ)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (f : Field (Torus L) (Lie N) → ℝ)
    (hf : ∀ A, f A = ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
      κ * torusTerm (W.a Y) x (expField (s • A))) :
    Data.TorusTermwise (torusDecompOf L W.a κ s) f := by
  have h := Lib.OneStep.coverTerms_torus L W.a κ s W.dep (fun Y V => Lib.OneStep.contDiffAt_of_isCk W Y V 6)
  have hreal := Lib.Torus.realizes_torusDecompOf W.a κ s f hf (by
    intro A
    have hle : ∀ i : Pt (Torus L) × Finset (Link ℤ),
        ENNReal.ofReal |κ * torusTerm (W.a i.2) i.1 (expField (s • A))| ≤
          ENNReal.ofReal |κ| * supDeriv (torusTerm (W.a i.2) i.1) (torusImage i.1 i.2) 0 := by
      intro i
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul' le_rfl (Lib.OneStep.abs_le_supDeriv_zero _ _ _)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lib.OneStep.W_fin W 0))
  exact (Lib.OneStep.CoverTerms.torusTermwise h) hS hC hs0 (hs1.trans one_le_two) f hreal (fun l _ => Lib.OneStep.W_fin W l)

theorem cover_formal {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) (lam : ℝ)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (hs0 : 0 < lam) (hs1 : lam ≤ 1) {j : ℕ}
    (hj : j + 1 ≤ 6) (A : Field ℤ (Lie N)) (e₁ : Link ℤ) (Xs : Fin (j + 1) → Lie N)
    (hXs : ∀ i, ‖Xs i‖ ≤ 1) (es : Fin j → Link ℤ) :
    (W.coverDecomp lam).FormalSummable A (Fin.cons e₁ es) Xs := by
  have hb := cover_core W lam hS hC hs0 hs1 hj 0 le_rfl A e₁
  have h1 : ∑' i, dirDerivSup ((W.coverDecomp lam).term i) A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hb)
    refine le_trans ?_ (ENNReal.le_tsum es)
    simp
  have h2 : ∑' i, ENNReal.ofReal |dirDeriv ((W.coverDecomp lam).term i) A (Fin.cons e₁ es) Xs| ≠ ⊤ := by
    refine ne_top_of_le_ne_top h1 (ENNReal.tsum_le_tsum fun i => ?_)
    rw [← Real.enorm_eq_ofReal_abs]
    exact Lib.OneStep.enorm_le_dirDerivSup _ A _ Xs hXs
  have := ENNReal.summable_toReal h2
  unfold Decomp.FormalSummable
  simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using this

theorem torus_bound_W {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) {L : ℕ+} (κ s : ℝ)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (f : Field (Torus L) (Lie N) → ℝ)
    (hf : ∀ A, f A = ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
      κ * torusTerm (W.a Y) x (expField (s • A)))
    {j : ℕ} (hj : j + 1 ≤ 6) (D : ℝ) (hD : 0 ≤ D) (A : Field (Torus L) (Lie N))
    (e₁ : Link (Torus L)) (Xs : Fin (j + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑ es : Fin j → Link (Torus L),
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) : ℝ)) ^ D) *
          ‖dirDeriv f A (Fin.cons e₁ es) Xs‖ₑ ≤
      ENNReal.ofReal (|κ| * s ^ (j + 1) * Lib.OneStep.CW c0 Cm D j 0 (Cj (j + 1))) := by
  have htw := torusTermwise_W W κ s hS hC hs0 hs1 f hf
  rw [Lib.Series.sum_eq_tsum]
  calc _ ≤ ∑' es : Fin j → Link (Torus L),
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) : ℝ)) ^ D) *
          ∑' i, (if True then dirDerivSup ((torusDecompOf L W.a κ s).term i) A
            (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) else 0) := by
        refine ENNReal.tsum_le_tsum fun es => mul_le_mul' le_rfl ?_
        refine (Lib.OneStep.enorm_le_tsum_of_formal _ A _ Xs hXs
          (htw.2.2.2 (j + 1) (by omega) hj A (Fin.cons e₁ es) Xs).2).trans (le_of_eq ?_)
        simp
    _ ≤ _ := W_sum_le W κ s hS hC hs0 hs1 hj D hD A e₁ 0 le_rfl (fun _ => True)
          (fun i _ => Nat.cast_nonneg _)

/-- **Statement 6.4(d)**. -/
theorem partD (hS : Facts.SU.Stmt N) (hE : Facts.Calc.ExpBoundsStmt N) : Data.PartD N := by
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  intro c Cj D hD
  refine ⟨∑ j ∈ Finset.range 6, |Lib.OneStep.CW c Cm D j 0 (Cj (j + 1))|, ?_⟩
  intro W lam hl0 hl1
  have hCW : ∀ j, j < 6 → Lib.OneStep.CW c Cm D j 0 (Cj (j + 1)) ≤ ∑ j ∈ Finset.range 6, |Lib.OneStep.CW c Cm D j 0 (Cj (j + 1))| :=
    fun j hj => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Lib.OneStep.CW c Cm D j 0 (Cj (j + 1))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hj))
  refine ⟨fun L => ⟨torusTermwise_W W 1 lam hS hC hl0 hl1 _ (Lib.Torus.onTorus_eq W lam), ?_⟩,
    fun i => (Lib.OneStep.CoverTerms.smoothSlices (Lib.OneStep.coverTerms_cover W lam)) hS hC hl0 (hl1.trans one_le_two) i, ?_⟩
  · intro j hj A e₁ Xs hXs
    refine (torus_bound_W W 1 lam hS hC hl0 hl1 _ (Lib.Torus.onTorus_eq W lam) (by omega) D hD A e₁ Xs hXs).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_one, one_mul]
    calc lam ^ (j + 1) * Lib.OneStep.CW c Cm D j 0 (Cj (j + 1)) ≤ lam ^ (j + 1) * _ :=
          mul_le_mul_of_nonneg_left (hCW j hj) (by positivity)
      _ = _ := mul_comm _ _
  · intro j hj A e₁ Xs hXs
    refine ⟨fun es => cover_formal W lam hS hC hl0 hl1 (by omega) A e₁ Xs hXs es, ?_⟩
    calc _ ≤ ∑' es : Fin j → Link ℤ,
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
            ∑' i, dirDerivSup ((W.coverDecomp lam).term i) A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) := by
          refine ENNReal.tsum_le_tsum fun es => mul_le_mul' le_rfl ?_
          unfold Decomp.formalDirDeriv
          exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i =>
            Lib.OneStep.enorm_le_dirDerivSup _ A _ Xs hXs)
      _ ≤ ENNReal.ofReal (lam ^ (j + 1) * Lib.OneStep.CW c Cm D j 0 (Cj (j + 1))) :=
          cover_core W lam hS hC hl0 hl1 (by omega) D hD A e₁
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc lam ^ (j + 1) * Lib.OneStep.CW c Cm D j 0 (Cj (j + 1)) ≤ lam ^ (j + 1) * _ :=
                mul_le_mul_of_nonneg_left (hCW j hj) (by positivity)
            _ = _ := mul_comm _ _

end YMFlow.M1.Data
