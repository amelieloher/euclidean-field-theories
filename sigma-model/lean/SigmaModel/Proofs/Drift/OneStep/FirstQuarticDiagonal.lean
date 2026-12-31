module

public import SigmaModel.Proofs.Drift.OneStep.TimeCorrectionDerivative
public import SigmaModel.Proofs.Drift.OneStep.QuarticTimeFold

/-!
# The first quartic derivative's exact diagonal

L2400–L2402. At a common leading input and first scalar
direction, changing the first quartic coefficient adds
its finite linear prediction.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

@[expose] def withFirstQuartic {d : ℕ} (T : DriftSeries d Lattice)
    (V : DriftTensor d Lattice 4) : DriftSeries d Lattice :=
  ⟨T.K,![T.F 0,V],T.G⟩

theorem withFirstQuartic_local {d : ℕ} {h : ℝ} (T : DriftSeries d Lattice)
    (hT : IsDriftJetLocal h T) (V : DriftTensor d Lattice 4) (hV : IsDriftTensor h V) :
    IsDriftJetLocal h (withFirstQuartic T V) := by
  refine ⟨hT.1,fun j => ?_,hT.2.2⟩
  fin_cases j
  · exact hT.2.1 0
  · exact hV

theorem withFirstQuartic_zero {d : ℕ} (T : DriftSeries d Lattice) (V : DriftTensor d Lattice 4) :
    (withFirstQuartic T V).eval 0 = T.eval 0 := by
  simp [eval_zero_coefficients,withFirstQuartic]

theorem square_quartic_direction_diagonal {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε a R : ℝ} (hh : 0 < h) (hε : 0 < ε) (ha : 0 < a) (hR : 0 ≤ R)
    (hsetup : ∀ k, IsDriftScalar F h ε k →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol k p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance k C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-a * euclNorm (y-x)))
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hForm : IsForm F (T.K 0 0)) (hA₁ : driftAffine (T.K 1 0) = 0)
    (hA₂ : driftAffine (T.K 2 0) = 0)
    (C : Lattice → Lattice → ℝ) (hC : (ordinaryGrid φ L).IsCovariance (T.K 0 0) C)
    (V W : DriftTensor d Lattice 4) (hV : IsDriftTensor h V) (hW : IsDriftTensor h W)
    (s : ℕ)
    (hSym : ∀ I w (p : Equiv.Perm (Fin 4)),
      let P := Periods.square (L*(s+3)) (L*(s+3))
      driftFoldTensor P (V-W) (I ∘ p) (w ∘ p) = driftFoldTensor P (V-W) I w) :
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let U := squarePeriods s
    let D := squareCorrectionDerivative (L := L) φ s (T.eval 0)
    D (localized_series_direction T hT 1 hA₁ V hV) 4 0 -
      D (localized_series_direction T hT 1 hA₁ W hW) 4 0 =
      driftTensorPrediction (foldKernel P.lift U.proj ((ordinaryGrid φ L).pred C))
        (driftFoldTensor P (V-W)) := by
  intro P U D
  let T₁ := withFirstQuartic T V
  let T₂ := withFirstQuartic T W
  have hT₁ := withFirstQuartic_local T hT V hV
  have hT₂ := withFirstQuartic_local T hT W hW
  have hPos := time_path_positive hg hh hε ha hR hsetup T₁ hT₁ hForm hA₁ hA₂
  have h := first_quartic_time_fold hg hh T₁ T₂ hT₁ hT₂ rfl rfl
    (scalar_row_conv hT 0) hForm C hC s (hPos.mono fun t ht => ht s) hSym
  funext I w
  have h₁ := time_correction_derivative_eq hg hh hε ha hR hsetup T₁ hT₁ hForm hA₁ hA₂
    s 4 0 I w
  have h₂ := time_correction_derivative_eq hg hh hε ha hR hsetup T₂ hT₂ hForm hA₁ hA₂
    s 4 0 I w
  have he := congrFun (congrFun h I) w
  simp only [Pi.sub_apply] at he
  simp only [squareCorrections,ite_true] at h₁ h₂
  rw [h₁,h₂] at he
  change D _ 4 0 I w - D _ 4 0 I w = _
  simp only [T₁,T₂,withFirstQuartic_zero] at he
  simpa [withFirstQuartic,localized_series_direction,D,P,U] using he

end SigmaModel.DriftMapOneStepBounds
