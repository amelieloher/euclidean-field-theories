module

public import Phi44.Proofs.S1314.Cubic.ScoreEnvelope
public import Phi44.Proofs.S1314.Cubic.WickObservable

/-!
# Symmetries of the score correction

The scalar product of the nonlinear score and the gradient of
the Wick resolvent is odd and translation invariant, as used
before applying Lemma 8.20 in line 4813.
-/

open Matrix Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private noncomputable def fieldShift (a : TorusSite N) : TorusField N →L[ℝ] TorusField N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + a)

omit [NeZero N] in
private theorem fieldShift_single (a v : TorusSite N) :
    fieldShift a (Pi.single v 1) = Pi.single (v - a) 1 := by
  ext i
  simp only [fieldShift, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp only [show i + a = v ↔ i = v - a by exact eq_sub_iff_add_eq.symm]

/-- A translation-invariant scalar function has an equivariant
gradient under common field and site shifts. -/
public theorem cubic_sitePartial_translate {F : TorusField N → ℝ} (hF : Differentiable ℝ F)
    (hTr : ∀ a (φ : TorusField N), F (fun i => φ (i + a)) = F φ)
    (a v : TorusSite N) (φ : TorusField N) :
    sitePartial v F (fun i => φ (i + a)) = sitePartial (v + a) F φ := by
  let L := fieldShift a
  have he : F ∘ L = F := funext (hTr a)
  have hd := ((hF (L φ)).hasFDerivAt.comp φ L.hasFDerivAt).fderiv
  rw [he] at hd
  rw [sitePartial, sitePartial, hd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (L φ) (Pi.single v 1) = fderiv ℝ F (L φ) (L (Pi.single (v + a) 1))
  rw [fieldShift_single, add_sub_cancel_right]

/-- If a differentiable function has parity given by a scalar, its
gradient has the opposite parity. -/
public theorem cubic_sitePartial_neg {F : TorusField N → ℝ} (hF : Differentiable ℝ F)
    {c : ℝ} (hP : ∀ φ, F (-φ) = c * F φ) (v : TorusSite N) (φ : TorusField N) :
    sitePartial v F (-φ) = -c * sitePartial v F φ := by
  let L : TorusField N →L[ℝ] TorusField N := -ContinuousLinearMap.id ℝ _
  have he : F ∘ L = fun ψ => c * F ψ := funext hP
  have hd := ((hF (L φ)).hasFDerivAt.comp φ L.hasFDerivAt).fderiv
  rw [he, ((hF φ).hasFDerivAt.const_mul c).fderiv] at hd
  have hh := congrArg (fun M : TorusField N →L[ℝ] ℝ => M (Pi.single v (1 : ℝ))) hd
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul, L, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg, sitePartial] at hh ⊢
  linarith only [hh]

@[expose] public noncomputable def cubicScoreCorrection
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (H F : TorusField N → ℝ) (φ : TorusField N) : ℝ :=
  ∑ v, cubicScore A H v φ * sitePartial v F φ

/-- The smooth score correction has the parity and translation
character required of a zero-momentum odd observable. -/
public theorem cubic_scoreCorrection_symmetries
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (H F : TorusField N → ℝ)
    (hH : ContDiff ℝ ∞ H) (hF : ContDiff ℝ ∞ F)
    (hHp : ∀ φ, H (-φ) = H φ) (hFp : ∀ φ, F (-φ) = -F φ)
    (hHt : ∀ a (φ : TorusField N), H (fun x => φ (x + a)) = H φ)
    (hFt : ∀ a (φ : TorusField N), F (fun x => φ (x + a)) = F φ)
    (hAt : ∀ i j a, A (i + a) (j + a) = A i j) :
    let S := cubicScoreCorrection A H F
    ContDiff ℝ ∞ S ∧ (∀ φ, S (-φ) = -S φ) ∧ (∀ a φ, S (fun x => φ (x + a)) = S φ) := by
  intro S
  have hd (G : TorusField N → ℝ) (hG : ContDiff ℝ ∞ G) (v : TorusSite N) :
      ContDiff ℝ ∞ (sitePartial v G) :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hHd := hH.differentiable (by simp)
  have hFd := hF.differentiable (by simp)
  have hpH (v : TorusSite N) (φ : TorusField N) :
      sitePartial v H (-φ) = -sitePartial v H φ := by
    simpa only [one_mul, neg_one_mul] using
      cubic_sitePartial_neg hHd (c := 1) (fun ψ => by rw [hHp, one_mul]) v φ
  have hpF (v : TorusSite N) (φ : TorusField N) :
      sitePartial v F (-φ) = sitePartial v F φ := by
    simpa only [neg_neg, one_mul] using
      cubic_sitePartial_neg hFd (c := -1) (fun ψ => by rw [hFp, neg_one_mul]) v φ
  refine ⟨?_, ?_, ?_⟩
  · have hA (v : TorusSite N) : ContDiff ℝ ∞ (fun φ => (A *ᵥ φ) v) :=
      ((ContinuousLinearMap.proj v).comp A.mulVecLin.toContinuousLinearMap).contDiff
    exact ContDiff.sum fun v _ => ((hd H hH v).sub (hA v)).mul (hd F hF v)
  · intro φ
    unfold S cubicScoreCorrection
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [cubicScore, hpH, hpF, Matrix.mulVec_neg, Pi.neg_apply]
    ring
  · intro a φ
    let e : Equiv.Perm (TorusSite N) := Equiv.addRight a
    have hAP (v : TorusSite N) :
        (A *ᵥ fun x => φ (x + a)) v = (A *ᵥ φ) (v + a) := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        _ = ∑ x, A (v + a) (x + a) * φ (x + a) := by simp only [hAt]
        _ = _ := Equiv.sum_comp e (fun x => A (v + a) x * φ x)
    unfold S cubicScoreCorrection
    calc
      _ = ∑ v, cubicScore A H (v + a) φ * sitePartial (v + a) F φ := by
        simp only [cubicScore, hAP, cubic_sitePartial_translate hHd hHt a,
          cubic_sitePartial_translate hFd hFt a]
      _ = _ := Equiv.sum_comp e (fun v => cubicScore A H v φ * sitePartial v F φ)

end Phi44.Proofs
