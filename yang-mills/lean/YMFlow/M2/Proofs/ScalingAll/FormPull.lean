module

public import YMFlow.M2.Proofs.ScalingAll.Cov
public import YMFlow.M2.Proofs.ScalingAll.SymJ
public import YMFlow.M2.Proofs.ScalingAll.Pullback
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Series.Series06

/-!
# Properties of `J^*F` inherited by reindexing, and the scalar coefficient of `J^*F`

Translation invariance (from the covariance of `J`), symmetry and invariance under conjugation by
constants are inherited; for degree two, `formKern (J^*F) = J^*(formKern F)` (`pk`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

local instance (N l : ℕ) : NormSMulClass ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :=
  Lib.Resolvent.normSMulCML N l

variable {N : ℕ}

theorem pull_apply {l : ℕ} {J : Kern} {F : Form N l} (hA : M2.ScalingAll.AbsConv J F)
    (fs : Fin l → Link ℤ) (X : Fin l → Lie N) :
    formPullK J F fs X = ∑' es : Fin l → Link ℤ, (∏ s, J (es s) (fs s)) * F es X := by
  unfold formPullK
  rw [ContinuousMultilinearMap.tsum_eval (Lib.Series.summable_pull hA fs)]
  rfl

/-- The translation of all links of a tuple. -/
def shLs {l : ℕ} (w : Pt ℤ) : (Fin l → Link ℤ) ≃ (Fin l → Link ℤ) :=
  Equiv.piCongrRight fun _ => shL w

theorem pull_transInv {l L : ℕ} {J : Kern} (hJ : CovBy L J) {F : Form N l} (hF : F.TransInv) :
    (formPullK J F).TransInv := by
  intro x fs
  unfold formPullK
  rw [← (shLs (coarseZ L x)).tsum_eq]
  refine tsum_congr fun es => ?_
  have h1 : F ((shLs (coarseZ L x)) es) = F es := hF (coarseZ L x) es
  rw [h1]
  congr 1
  exact Finset.prod_congr rfl fun s _ => hJ x (es s) (fs s)

theorem pull_isSymm {l : ℕ} {J : Kern} {F : Form N l} (hA : M2.ScalingAll.AbsConv J F)
    (hF : F.IsSymm) : (formPullK J F).IsSymm := by
  intro σ fs X
  rw [pull_apply hA, pull_apply hA]
  let e : (Fin l → Link ℤ) ≃ (Fin l → Link ℤ) := Equiv.arrowCongr σ.symm (Equiv.refl (Link ℤ))
  have he : ∀ es : Fin l → Link ℤ, e es = es ∘ σ := fun es => by
    funext s; simp [e, Equiv.arrowCongr_apply]
  conv_lhs => rw [← e.tsum_eq]
  refine tsum_congr fun es => ?_
  rw [he, hF σ es X]
  congr 1
  exact Equiv.prod_comp σ (fun t => J (es t) (fs t))

theorem pull_conjInv {l : ℕ} {J : Kern} {F : Form N l} (hA : M2.ScalingAll.AbsConv J F)
    (hF : F.ConjInv) : (formPullK J F).ConjInv := by
  intro V fs X
  rw [pull_apply hA, pull_apply hA]
  exact tsum_congr fun es => by rw [hF V es X]

theorem tsum_fin2 {E : Type} [AddCommMonoid E] [TopologicalSpace E] (g : (Fin 2 → Link ℤ) → E) :
    ∑' es, g es = ∑' p : Link ℤ × Link ℤ, g ![p.1, p.2] := by
  rw [← (finTwoArrowEquiv (Link ℤ)).symm.tsum_eq]
  rfl

theorem summable_fin2 {E : Type} [AddCommMonoid E] [TopologicalSpace E]
    (g : (Fin 2 → Link ℤ) → E) :
    Summable g ↔ Summable fun p : Link ℤ × Link ℤ => g ![p.1, p.2] :=
  ((finTwoArrowEquiv (Link ℤ)).symm.summable_iff).symm

theorem pk_eq_tsum (J k : Kern) (f f' : Link ℤ) :
    pk J k f f' = ∑' e, J e f * ∑' e', k e e' * J e' f' := by
  unfold pk col Kern.act
  simp only [smul_eq_mul]

/-- The double series of `J^*k` is absolutely summable when `AbsConv` holds. -/
theorem summable_pk2 {J : Kern} {F : Form N 2} (hA : M2.ScalingAll.AbsConv J F) (f f' : Link ℤ) :
    Summable fun p : Link ℤ × Link ℤ => J p.1 f * J p.2 f' * QuadForm.formKern F p.1 p.2 := by
  have h := (summable_fin2 _).1 (hA ![f, f'])
  refine Summable.of_norm_bounded h fun p => ?_
  rw [norm_smul, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact Lib.Resolvent.abs_formKern_le F p.1 p.2)
    (by positivity)

/-- **The scalar coefficient of `J^*F`** is `J^*(formKern F)`. -/
theorem formKern_pull {J : Kern} {F : Form N 2} (hA : M2.ScalingAll.AbsConv J F) (f f' : Link ℤ) :
    QuadForm.formKern (formPullK J F) f f' = pk J (QuadForm.formKern F) f f' := by
  have hS := summable_pk2 hA f f'
  have hX : ∀ a, Summable fun es : Fin 2 → Link ℤ => (∏ s, J (es s) (![f, f'] s)) *
      F es ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] := fun a => by
    refine Summable.of_norm_bounded (hA ![f, f']) fun es => ?_
    have h := (F es).le_opNorm ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      OrthonormalBasis.norm_eq_one, mul_one] at h
    rw [norm_mul, norm_smul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have e1 : QuadForm.formKern (formPullK J F) f f' =
      ∑' es : Fin 2 → Link ℤ, (Module.finrank ℝ (Lie N) : ℝ)⁻¹ * ∑ a, (∏ s, J (es s) (![f, f'] s)) *
        F es ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] := by
    unfold QuadForm.formKern scalarPart
    simp only [pull_apply hA]
    rw [← Summable.tsum_finsetSum (fun a _ => hX a), tsum_mul_left]
  rw [e1, tsum_fin2, pk_eq_tsum]
  have e2 : ∀ p : Link ℤ × Link ℤ, (Module.finrank ℝ (Lie N) : ℝ)⁻¹ * ∑ a, (∏ s, J (![p.1, p.2] s)
      (![f, f'] s)) * F ![p.1, p.2] ![stdOrthonormalBasis ℝ (Lie N) a,
        stdOrthonormalBasis ℝ (Lie N) a] = J p.1 f * J p.2 f' * QuadForm.formKern F p.1 p.2 := by
    intro p
    unfold QuadForm.formKern scalarPart
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.mul_sum]
    ring
  rw [tsum_congr e2, hS.tsum_prod]
  refine tsum_congr fun e => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun e' => by ring

end YMFlow.M2.Proofs.ScalingAll
