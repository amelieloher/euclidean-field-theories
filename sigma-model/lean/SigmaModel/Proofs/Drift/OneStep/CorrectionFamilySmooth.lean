module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionFamilyLocal
import SigmaModel.Proofs.Drift.MapRegularity.CovarianceFold
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Joint smoothness in localized correction coordinates

L2341–L2348. The affine family representation gives finite
joint correction derivatives wherever the scalar precision
is locally positive.
-/

public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapOneStepBounds

private theorem affine_coeffs_sum {J : Type} [Fintype J] (u : J → ℝ) :
    (∑ j : Option J, (match j with | none => 1-∑ j,u j | some j => u j)) = 1 := by
  simp only [Fintype.sum_option]
  ring

theorem correction_family_smooth {d m : ℕ} {J B X Y : Type}
    [Fintype J] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (weight : B → ℝ) (hw : ∑ b, weight b = 1) (site : Y → B → X)
    (A : DriftTensors d X) (D : J → DriftTensors d X) (u : J → ℝ)
    (hAF : ∀ I, ∃ M : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, A.F I w = M w)
    (hAG : ∀ I, ∃ M : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, A.G I w = M w)
    (hDF : ∀ j I, ∃ M : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (D j).F I w = M w)
    (hDG : ∀ j I, ∃ M : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (D j).G I w = M w)
    (Q : Matrix Y X ℝ) (hQ : Q = (fun y x => ∑ b, if site y b = x then weight b else 0))
    (hCov : ∀ᶠ v in 𝓝 u,
      let H := Matrix.of (correctionFamily A D v).K + Qᵀ*Q
      IsUnit H ∧ H⁻¹.PosSemidef)
    (p : Fin 2) (I : Fin m → Y) (w : Fin m → Amb d) (n : ℕ) :
    ContDiffAt ℝ n (fun v =>
      let C := driftFiniteCorrections Q (correctionFamily A D v) m
      (if p = 0 then C.1 else C.2) I w) u := by
  let T (j : Option J) : DriftTensors d X := match j with
    | none => A
    | some j => ⟨A.K+(D j).K,A.F+(D j).F,A.G+(D j).G⟩
  let a (v : J → ℝ) (j : Option J) := match j with
    | none => 1-∑ j,v j
    | some j => v j
  have ha (j : Option J) : ContDiffAt ℝ n (fun v => a v j) u := by
    cases j with
    | none =>
      exact contDiffAt_const.sub (ContDiffAt.sum fun j _ =>
        (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt)
    | some j => exact (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  have he (v : J → ℝ) : correctionFamily A D v = tensorAffine T (a v) :=
    correctionFamily_affine A D v
  have hF (j : Option J) (I : Fin 4 → X) :
      ∃ M : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (T j).F I w = M w := by
    cases j with
    | none => exact hAF I
    | some j =>
      obtain ⟨A',hA'⟩ := hAF I
      obtain ⟨B',hB'⟩ := hDF j I
      exact ⟨A'+B', fun w => by simp only [T, Pi.add_apply, hA', hB', add_apply]⟩
  have hG (j : Option J) (I : Fin 6 → X) :
      ∃ M : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (T j).G I w = M w := by
    cases j with
    | none => exact hAG I
    | some j =>
      obtain ⟨A',hA'⟩ := hAG I
      obtain ⟨B',hB'⟩ := hDG j I
      exact ⟨A'+B', fun w => by simp only [T, Pi.add_apply, hA', hB', add_apply]⟩
  have hU : IsUnit (Matrix.of (tensorAffine T (a u)).K + Qᵀ*Q) :=
    he u ▸ (mem_of_mem_nhds hCov).1
  have hCov' : ∀ᶠ v in 𝓝 u, (∑ j, a v j = 1) ∧
      ((Matrix.of (tensorAffine T (a v)).K + Qᵀ*Q)⁻¹ : Matrix X X ℝ).PosSemidef :=
    hCov.mono fun v hv => ⟨affine_coeffs_sum v, he v ▸ hv.2⟩
  simp only [he]
  have h := affine_corrections_smooth weight hw site T a u ha hF hG p I w Q hU hCov' hQ
  by_cases hp : p = 0 <;> simpa only [hp, ite_true, ite_false] using h

end SigmaModel.DriftMapOneStepBounds
