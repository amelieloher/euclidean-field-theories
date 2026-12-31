module

public import SigmaModel.Proofs.Spin.ErrorFields.Inverse
public import SigmaModel.Proofs.Spin.Divergence.SourceDerivative
public import SigmaModel.Statements.Spin.Errors

/-!
# Projection of the actual transferred field (L3588–L3591)
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open Bg LiftFlatScore
open scoped RealInnerProductSpace

/-- An envelope for the projected inverse in each ambient coordinate gives a bound
for the projected field after the chart differential and cutoff. -/
theorem projected_transfer_le {L r n l : ℕ} [NeZero L]
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (D : SpinAuxiliary L r n) (g : StepGrid) (T : Periods G) (T' : Periods G')
    (o : Lattice) (S' : Finset Lattice) (b' : ℝ) (J : ℕ)
    (F : Config ((spinAux L r).Grp 0) n → Tensor n l)
    (q : Config G n) (V : Config G' n) (E : Tensor n l) (x : G)
    (B : ℝ) (hB : 0 ≤ B) (hg : 0 ≤ spinNoise D.b)
    (hv : ∀ (e : Sph n) (z v : (spinAux L r).Grp 0 × Fin n → ℝ)
      (y : (spinAux L r).Grp 0),
      ‖fderiv ℝ (fun z => (spinChartReadAmbient e (spinNoise D.b) D.σ z y : Amb n)) z v‖ ≤
        B * |spinNoise D.b| * ‖siteVector y v‖)
    (C : ℝ) (hC : 0 ≤ C) :
    let X := spinAux L r
    let O := g.index o
    let v := SpinAuxiliary.pullOutput (L := L) (r := r) T' O V
    let e := SpinAuxiliary.pole v
    let label := fun y => T.proj (SpinAuxiliary.inputLift (L := L) (r := r) g O y)
    let z := fun i : X.Grp 0 × Fin n =>
      ((spinNoise D.b)⁻¹ • Bg.spinProj e (q (label i.1) : Amb n)) i.2
    let P := spinCovCoords n D.ops.cov
    let m := D.mean v
    let W := D.potential g v
    let f := fun j w => F (spinChartReadAmbient e (spinNoise D.b) D.σ w) j
    Function.Injective label →
    (spinGood b' 3 (spinRestrict T' S' V) →
      ∀ y : X.Grp 0, label y = x → ∀ k : Fin n,
        |∑ j, E j * spinInverse P m W (f j) J z (y,k)| ≤ C) →
    ‖spinFieldProject (fun y j => spinTransferredField D g T T' o S' b'
      (fun q => F q j) J q V y) E x‖ ≤ B * spinNoise D.b * Real.sqrt n * C := by
  classical
  intro X O v e label z P m W f hinj hbound
  let χ := ∏ y : X.Grp 0, Bg.descendingCutoff 1 2
    (‖(WithLp.toLp 2 fun j : Fin n => z (y,j) : Amb n)‖ / D.σ ^ 16)
  let u := fun j => spinInverse P m W (f j) J z
  let read := fun w : X.Grp 0 × Fin n → ℝ => spinChartReadAmbient e (spinNoise D.b) D.σ w
  let L := fun y : X.Grp 0 => fderiv ℝ (fun z => (read z y : Amb n)) z
  have he : ∀ j, spinTransferredField D g T T' o S' b' (fun q => F q j) J q V x =
      if spinGood b' 3 (spinRestrict T' S' V) ∧
        (∀ y, 0 < inner ℝ (e : Amb n) (q (label y) : Amb n)) then
        χ • ∑ y ∈ Finset.univ.filter (fun y => label y = x), L y (u j)
      else 0 := fun _ => rfl
  unfold spinFieldProject
  simp_rw [he]
  split
  · rename_i hgood
    have hχ : 0 ≤ χ ∧ χ ≤ 1 := by
      obtain ⟨_,_,h⟩ := RescaledCutoff.proof 0
      exact ⟨Finset.prod_nonneg fun y _ => (h 1 2 (by norm_num)).2.1 _ |>.1,
        Finset.prod_le_one₀ (fun y _ => (h 1 2 (by norm_num)).2.1 _ |>.1)
          (fun y _ => (h 1 2 (by norm_num)).2.1 _ |>.2)⟩
    by_cases hx : ∃ y, label y = x
    · obtain ⟨y,hy⟩ := hx
      have hfilt : Finset.univ.filter (fun y => label y = x) = {y} := by
        ext y'
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun h => hinj (h.trans hy.symm), fun h => h ▸ hy⟩
      simp only [hfilt,Finset.sum_singleton]
      have heq : (∑ j, E j • χ • L y (u j)) = χ • L y (∑ j, E j • u j) := by
        rw [map_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, smul_comm]
      rw [heq,norm_smul,Real.norm_of_nonneg hχ.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans ?_
      have hsite : ‖siteVector y (∑ j, E j • u j)‖ ≤ Real.sqrt n * C := by
        rw [EuclideanSpace.norm_eq]
        simp only [siteVector_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs]
        calc
          _ ≤ Real.sqrt (∑ _ : Fin n, C^2) := Real.sqrt_le_sqrt
            (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (abs_nonneg _) (hbound hgood.1 y hy k) _)
          _ = _ := by simp [Real.sqrt_mul,Real.sqrt_sq hC]
      calc
        _ ≤ B * |spinNoise D.b| * ‖siteVector y (∑ j, E j • u j)‖ := hv e z _ y
        _ ≤ B * spinNoise D.b * (Real.sqrt n * C) := by
          rw [abs_of_nonneg hg]
          exact mul_le_mul_of_nonneg_left hsite (mul_nonneg hB hg)
        _ = _ := by ring
    · have hfilt : Finset.univ.filter (fun y => label y = x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun y _ h => hx ⟨y,h⟩
      simp [hfilt]
      positivity
  · simp
    positivity

end SigmaModel.SpinErrorFieldsBounds
