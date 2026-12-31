import Adjoint

/-!
The unshifted Helffer–Sjöstrand equation on exact one-forms.
We test the quadratic form against every one-form with weak L²
divergence. The exterior derivative term is zero on exact forms.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open MeasureTheory Lattice Wilson RG Native
open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {G : Gauge} {m : Side}

section Tests

variable (μ : Measure (Config G m)) [IsFiniteMeasure μ]

def centered (F : Test G m) (X : Config G m) := F.f X - ∫ Y, F.f Y ∂μ

omit [IsFiniteMeasure μ] in
theorem center_cont (F : Test G m) : Continuous (centered μ F) :=
  F.cont.sub continuous_const

theorem centeredLp (F : Test G m) : MemLp (centered μ F) 2 μ :=
  (center_cont μ F).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The weak equation for u = A⁻¹ dF on the exact subspace. The
divergence B is unknown. The equation imposes no covariance identity. -/
def Inverse (F : Test G m) (u : Forms μ) : Prop :=
  Exact μ u ∧ ∃ B, MemLp B 2 μ ∧ Adj μ u B ∧
    ∀ (w : Forms μ) H, MemLp H 2 μ → Adj μ w H →
    (∫ X, B X * H X ∂μ) = ⟪w,grad μ F⟫_ℝ

private lemma drop {u : Forms μ} {B : Config G m → ℝ} (hb : MemLp B 2 μ)
    (hu : Adj μ u B) (F : Test G m) :
    (∫ X, B X * centered μ F X ∂μ) = ⟪u,grad μ F⟫_ℝ := by
  have int : Integrable (fun X => B X * F.f X) μ :=
    hb.integrable_mul (F.cont.memLp_of_hasCompactSupport (p:=2) (HasCompactSupport.of_compactSpace _))
  simp only [centered,mul_sub]
  rw [integral_sub int ((hb.integrable (by norm_num)).mul_const _),
      integral_mul_const,Adj.mean_zero μ hu,zero_mul,sub_zero,hu F]

lemma backwards {u : Forms μ} (F : Test G m)
    (h : Exact μ u ∧ Adj μ u (centered μ F)) :
    Inverse μ F u := by
  refine ⟨h.1,_,centeredLp μ F,h.2,fun w H hH hw => ?_⟩
  simp_rw [mul_comm (centered μ F _)]
  exact drop μ hH hw F

end Tests

variable {r : Rep G m}

theorem centered_zero (μ : Measure (Config G m)) [IsProbabilityMeasure μ] (F : Test G m) :
    ∫ X, centered μ F X ∂μ = 0 := by
  unfold centered
  rw [integral_sub (integrable F.cont) (integrable_const _),integral_const,probReal_univ,
    one_smul,sub_self]

section Solution

variable [PreconnectedSpace G.El] (g : Positive r) [IsProbabilityMeasure (law r)]

include g

theorem characterization (F : Test G m) (u : Forms (law r)) :
    Inverse (law r) F u ↔ Exact (law r) u ∧ Adj (law r) u (centered (law r) F) := by
  refine ⟨?_,backwards (law r) F⟩
  rintro ⟨exact_u,B,hb,hu,variational⟩
  refine ⟨exact_u,fun P => ?_⟩
  obtain ⟨w,⟨_,hw⟩,_⟩ := solve g (center_cont (law r) P) (centered_zero (law r) P)
  have he := variational w _ (centeredLp (law r) P) hw
  rw [drop (law r) hb hu, ← drop (law r) (centeredLp (law r) P) hw] at he
  rw [he]
  simp_rw [mul_comm (centered (law r) P _)]
  obtain ⟨v,⟨_,hv⟩,_⟩ := solve g (center_cont (law r) F) (centered_zero (law r) F)
  rw [drop (law r) (centeredLp (law r) F) hv, hv P]

theorem unique_inverse (F : Test G m) : ∃! u, Inverse (law r) F u := by
  simp only [characterization g]
  exact solve g (center_cont (law r) F) (centered_zero (law r) F)

theorem hs {F : Test G m} {u : Forms (law r)}
    (hu : Inverse (law r) F u) (P : Test G m) :
    ⟪u,grad (law r) P⟫_ℝ =
      ∫ X, centered (law r) F X * centered (law r) P X ∂law r :=
  (drop (law r) (centeredLp (law r) F) ((characterization g F u).mp hu).2 P).symm

theorem hs_diag {F : Test G m} {u : Forms (law r)}
    (hu : Inverse (law r) F u) :
    ⟪u,grad (law r) F⟫_ℝ = ∫ X, centered (law r) F X ^ 2 ∂law r := by
  simp only [sq,hs g hu]

theorem minimum {F : Test G m} {u : Forms (law r)}
    (hu : Inverse (law r) F u) (w : Forms (law r)) (H : Config G m → ℝ)
    (hH : MemLp H 2 (law r)) (hw : Adj (law r) w H) :
    2 * ⟪w,grad (law r) F⟫_ℝ - (∫ X, H X ^ 2 ∂law r) ≤ ⟪u,grad (law r) F⟫_ℝ := by
  have hc := centeredLp (law r) F
  have a : Integrable (fun X => H X * centered (law r) F X) (law r) :=
    hH.integrable_mul hc
  have b : Integrable (fun X => H X ^ 2) (law r) := by
    simp only [sq]
    exact hH.integrable_mul hH
  have d : Integrable (fun X => centered (law r) F X ^ 2) (law r) := by
    simp only [sq]
    exact hc.integrable_mul hc
  rw [← drop (law r) hH hw F, hs_diag g hu,← integral_const_mul,
      ← integral_sub (a.const_mul _) b]
  refine integral_mono ((a.const_mul _).sub b) d (fun X => ?_)
  change 2 * (H X * centered (law r) F X) - H X^2 ≤ centered (law r) F X^2
  nlinarith [sq_nonneg (H X - centered (law r) F X)]

end Solution

#print axioms unique_inverse
#print axioms hs
#print axioms minimum

end YM.HS.Weak
