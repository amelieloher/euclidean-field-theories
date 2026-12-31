import Poincare
import Riesz
import Densities
import Mathlib.MeasureTheory.Function.L2Space

/-!
One-forms with unit link mobility and weak adjoint of the gradient.
The right inverse takes values in the closed subspace of exact forms.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open Filter MeasureTheory Lattice Wilson RG Native
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {m : Side}

namespace Test

def const (c : ℝ) : Test G m where
  f _ := c
  d _ := 0
  cont := continuous_const
  first := continuous_const
  along X A := by rw [inner_zero_left]; exact hasDerivAt_const _ _

instance : Nonempty (Test G m) := ⟨const 0⟩

def plus (P Q : Test G m) : Test G m where
  f X := P.f X + Q.f X
  d X := P.d X + Q.d X
  cont := P.cont.add Q.cont
  first := P.first.add Q.first
  along X A := by
    rw [inner_add_left]
    exact (P.along X A).add (Q.along X A)

def scale (c : ℝ) (P : Test G m) : Test G m where
  f X := c * P.f X
  d X := c • P.d X
  cont := continuous_const.mul P.cont
  first := (continuous_const (y:=c)).smul P.first
  along X A := by
    rw [real_inner_smul_left]
    exact (P.along X A).const_mul c

end Test

abbrev Forms (μ : Measure (Config G m)) := Lp (Tangent G m) 2 μ

section Forms

variable (μ : Measure (Config G m)) [IsFiniteMeasure μ]

def grad (P : Test G m) : Forms μ :=
  ContinuousMap.toLp 2 μ ℝ ⟨P.d,P.first⟩

theorem grad_plus (P Q : Test G m) :
    grad μ (P.plus Q) = grad μ P + grad μ Q :=
  (ContinuousMap.toLp 2 μ ℝ).map_add (⟨P.d,P.first⟩ : C(_,Tangent G m)) ⟨Q.d,Q.first⟩

theorem grad_scale (c : ℝ) (P : Test G m) :
    grad μ (P.scale c) = c • grad μ P :=
  (ContinuousMap.toLp 2 μ ℝ).map_smul c (⟨P.d,P.first⟩ : C(_,Tangent G m))

theorem norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] (F : C(Config G m,E)) :
    ‖ContinuousMap.toLp 2 μ ℝ F‖ ^ 2 = ∫ X, ‖F X‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ F] with X hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem grad_energy (P : Test G m) : ‖grad μ P‖^2 = energy₁ μ P :=
  norm_sq μ (⟨P.d,P.first⟩ : C(Config G m,Tangent G m))

/-- Distributional adjoint against all C¹ tests. The witness is the
actual divergence with respect to the law, including its density. -/
def Adj (u : Forms μ) (H : Config G m → ℝ) : Prop :=
  ∀ P : Test G m, ⟪u,grad μ P⟫_ℝ = ∫ X, H X * P.f X ∂μ

def Exact (u : Forms μ) : Prop := u ∈ closure (Set.range (grad μ))

theorem Adj.mean_zero {u : Forms μ} {H} (h : Adj μ u H) :
    ∫ X, H X ∂μ = 0 := by
  have e := h (Test.const 1)
  have he : grad μ (Test.const 1) = 0 :=
    (ContinuousMap.toLp 2 μ ℝ).map_zero
  rw [he,inner_zero_right] at e
  simpa only [Test.const,mul_one] using e.symm

private theorem schwarz (F B : C(Config G m,ℝ)) :
    |∫ X, F X * B X ∂μ| ≤ ‖ContinuousMap.toLp 2 μ ℝ F‖ * ‖ContinuousMap.toLp 2 μ ℝ B‖ := by
  refine le_trans (le_of_eq ?_) (abs_real_inner_le_norm _ _)
  rw [L2.inner_def]
  apply congrArg abs
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ F,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ B] with X hx hy
  rw [hx,hy,Real.inner_apply]

end Forms

variable {r : Rep G m}

theorem weighted [PreconnectedSpace G.El] (g : Positive r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Test G m,
      ∫ X, (P.f X - ∫ Y, P.f Y ∂prior G m)^2 ∂law r ≤ C * energy₁ (law r) P := by
  obtain ⟨k,hk,h⟩ := poincare (G:=G) m
  obtain ⟨a,b,ha,hb,h₀⟩ := g.comparison
  refine ⟨b*k/a,by positivity, fun P => ?_⟩
  have h₁ := (h₀ (fun X => (P.f X - ∫ Y, P.f Y ∂prior G m)^2)
      ((P.cont.sub continuous_const).pow 2) (fun _ => sq_nonneg _)).2
  have h₂ : a * energy₁ (prior G m) P ≤ energy₁ (law r) P :=
    (h₀ _ (P.first.norm.pow 2) (fun _ => sq_nonneg _)).1
  refine h₁.trans ((mul_le_mul_of_nonneg_left (h P) hb.le).trans ?_)
  rw [← mul_assoc,div_mul_eq_mul_div,le_div_iff₀ ha,mul_assoc,mul_comm (energy₁ _ P)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

private theorem controlled [PreconnectedSpace G.El] (g : Positive r)
    [IsFiniteMeasure (law r)] (F : C(Config G m,ℝ)) (hF : ∫ X, F X ∂law r = 0) :
    ∃ C : ℝ, ∀ P : Test G m, |∫ X, F X * P.f X ∂law r| ≤ C * ‖grad (law r) P‖ := by
  obtain ⟨k,hk,h⟩ := weighted g
  let L := ContinuousMap.toLp (E:=ℝ) 2 (law r) ℝ
  refine ⟨‖L F‖ * Real.sqrt k,fun P => ?_⟩
  let c := ∫ X, P.f X ∂prior G m
  let B : C(Config G m,ℝ) := ⟨fun X => P.f X-c,P.cont.sub continuous_const⟩
  have center : (∫ X, F X * P.f X ∂law r) = ∫ X, F X * B X ∂law r := by
    change _ = ∫ X, F X * (P.f X - c) ∂law r
    simp only [mul_sub]
    rw [integral_sub (integrable (f:=fun X => F X * P.f X) (F.continuous.mul P.cont))
      ((integrable F.continuous).mul_const _),integral_mul_const,hF,zero_mul,sub_zero]
  have est : ‖L B‖ ≤ Real.sqrt k * ‖grad (law r) P‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,Real.sq_sqrt hk,grad_energy]
    refine (norm_sq (law r) B).trans_le ?_
    simp only [Real.norm_eq_abs,sq_abs]
    exact h P
  rw [center,mul_assoc]
  exact (schwarz (law r) F B).trans (mul_le_mul_of_nonneg_left est (norm_nonneg _))

/-- The unique primitive in the closure of gradients, for every
continuous zero-mean right hand side. -/
theorem solve [PreconnectedSpace G.El] (g : Positive r) [IsFiniteMeasure (law r)]
    {F : Config G m → ℝ} (hc : Continuous F) (hF : ∫ X, F X ∂law r = 0) :
    ∃! u, Exact (law r) u ∧ Adj (law r) u F := by
  refine represent (grad (law r)) (fun P => ∫ X, F X * P.f X ∂law r)
    ?_ ?_ (controlled g ⟨F,hc⟩ hF)
  · intro P Q
    refine ⟨P.plus Q,grad_plus _ _ _,?_⟩
    change (∫ X, F X * (P.f X + Q.f X) ∂law r) = _
    simp only [mul_add]
    exact integral_add (integrable (hc.mul P.cont)) (integrable (hc.mul Q.cont))
  intro c P
  refine ⟨P.scale c,grad_scale _ _ _,?_⟩
  change (∫ X, F X * (c*P.f X) ∂law r) = _
  simp only [mul_left_comm _ c,integral_const_mul]

#print axioms solve

end YM.HS.Weak
