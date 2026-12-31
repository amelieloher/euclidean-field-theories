module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.KernelRP.Reflection
import Phi44Eps.Proofs.S5.ReflectionPositivity.Approximation
import Phi44Eps.Proofs.S5.ReflectionPositivity.FiniteVolume
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Reflection positivity of the free laws in symmetric sets and of the free state

`paper/phi44eps.tex`, line 1073. The reflections in the planes of line 1065 are signed permutations of the coordinates up to a translation (`reflect_sub`), so they preserve the interaction. In a finite set `Λ`
with `ϑΛ = Λ` the claim is `FiniteVolume` with `KernelReflectionPositive`. The free laws converge weakly to the free state along all finite sets (`tendsto_boxLaw`), and the symmetric sets
`[-n,n]³ ∪ ϑ[-n,n]³` exhaust `ℤ³`. So the free state is invariant under `ϑ`, and the inequality holds for bounded continuous functions; `Approximation` gives it in `L²`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs

namespace ReflectedLaws

/-! ### The reflections -/

private theorem reflect_sub (P : MirrorPlane) : ∃ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ), ∀ x y : Site, P.reflect x - P.reflect y = signedPermutation σ s (x - y) := by
  rcases P with (⟨i, m⟩ | ⟨i, j, hij, m⟩) | ⟨i, j, hij, m⟩
  · refine ⟨1, fun k => if k = i then -1 else 1, fun x y => funext fun k => ?_⟩
    by_cases h : k = i <;> simp [MirrorPlane.reflect, LatticePlane.reflect, signedPermutation, h]
  · refine ⟨Equiv.swap i j, 1, fun x y => funext fun k => ?_⟩
    simp only [MirrorPlane.reflect, LatticePlane.reflect, signedPermutation, Pi.sub_apply, Pi.one_apply, Units.val_one, one_mul, Equiv.swap_apply_def]
    split_ifs <;> ring
  · refine ⟨Equiv.swap i j, fun k => if k = i ∨ k = j then -1 else 1, fun x y => funext fun k => ?_⟩
    simp only [MirrorPlane.reflect, signedPermutation, Pi.sub_apply, Equiv.swap_apply_def]
    by_cases h : k = i
    · simp [h]
    by_cases h' : k = j
    · simp [h', hij.symm]
    · simp [h, h']

private theorem reflect_fixed (P : MirrorPlane) (x : Site) (h : P.height x = 0) : P.reflect x = x := by
  rcases P with (⟨i, m⟩ | ⟨i, j, hij, m⟩) | ⟨i, j, hij, m⟩ <;> funext l <;>
    simp only [MirrorPlane.height, LatticePlane.height] at h <;> simp only [MirrorPlane.reflect, LatticePlane.reflect] <;>
    split_ifs <;> subst_vars <;> omega

variable {ε : ℝ} (P : MirrorPlane)

private theorem interaction_reflect (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (x y : Site) :
    cutInteraction ε lam ⊤ (P.reflect x - P.reflect y) = cutInteraction ε lam ⊤ (x - y) := by
  obtain ⟨σ, s, h⟩ := reflect_sub P
  rw [h, ((interactionIncreases ε hε lam).1 ⊤ ENNReal.zero_lt_top).2.2]

/-! ### Finite symmetric sets -/

variable {P} {Λ : Finset Site}

/-- The reflection of the sites of a symmetric set. -/
private def turnIn (hΛ : ∀ x ∈ Λ, P.reflect x ∈ Λ) (x : Λ) : Λ := ⟨P.reflect x, hΛ x x.2⟩

private theorem turnIn_turnIn (hΛ : ∀ x ∈ Λ, P.reflect x ∈ Λ) (x : Λ) : turnIn hΛ (turnIn hΛ x) = x := Subtype.ext (P.reflect_reflect x)

private theorem height_turnIn (hΛ : ∀ x ∈ Λ, P.reflect x ∈ Λ) (x : Λ) : P.height (turnIn hΛ x) = -P.height x := P.height_reflect x

private theorem extendZero_turnIn (hΛ : ∀ x ∈ Λ, P.reflect x ∈ Λ) (φ : Λ → ℝ) :
    (extendZero Λ fun x => φ (turnIn hΛ x)) = fun x => extendZero Λ φ (P.reflect x) := by
  funext x
  by_cases h : x ∈ Λ
  · simp only [extendZero, h, hΛ x h, dite_true]
    rfl
  · have h' : P.reflect x ∉ Λ := fun h' => h (P.reflect_reflect x ▸ hΛ _ h')
    simp only [extendZero, h, h', dite_false]

private theorem continuous_extendZero : Continuous (extendZero Λ) := by
  refine continuous_pi fun x => ?_
  by_cases h : x ∈ Λ
  · simp only [extendZero, h, dite_true]; fun_prop
  · simp only [extendZero, h, dite_false]; fun_prop

private theorem posSemidef_half (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hΛ : ∀ x ∈ Λ, P.reflect x ∈ Λ) :
    Matrix.PosSemidef fun x y : {x : Λ // 0 < P.height x} => kernelMatrix (cutInteraction ε lam ⊤) Λ x (turnIn hΛ y) := by
  classical
  have hev := ((interactionIncreases ε hε lam).1 ⊤ ENNReal.zero_lt_top).1.1
  refine .of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · ext x y
    change cutInteraction ε lam ⊤ (y.1.1 - P.reflect x.1.1) = cutInteraction ε lam ⊤ (x.1.1 - P.reflect y.1.1)
    rw [← interaction_reflect P hε, P.reflect_reflect, ← hev, neg_sub]
  · let v : {x : Λ // 0 < P.height x} → Site := fun x => x.1.1
    have hv : Function.Injective v := fun x y h => Subtype.ext (Subtype.ext h)
    have hpos := kernelReflectionPositive ε hε P (univ.image v) (Function.extend v a 0) fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact y.2
    rw [sum_image hv.injOn] at hpos
    refine hpos.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_image hv.injOn]
    refine sum_congr rfl fun y _ => ?_
    have hne : v x - P.reflect (v y) ≠ 0 := fun h => by
      have h1 := P.height_reflect (v y)
      rw [← sub_eq_zero.1 h] at h1
      have h2 : 0 < P.height (v x) := x.2
      have h3 : 0 < P.height (v y) := y.2
      omega
    have hk : kernelMatrix (cutInteraction ε lam ⊤) Λ x (turnIn hΛ y) = -kineticKernel ε (v x - P.reflect (v y)) := by
      change cutInteraction ε lam ⊤ (v x - P.reflect (v y)) = _
      simp only [cutInteraction, interactionKernel, cutKernelTop, hne, ite_true, ite_false, Pi.zero_apply, add_zero]
    rw [hv.extend_apply, hv.extend_apply, hk, mul_assoc]

variable {g : ℝ≥0∞} {b lam : ℝ}

private theorem measurePreserving_boxLaw (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hΛ : ∀ x ∈ Λ, P.reflect x ∈ Λ) :
    MeasurePreserving (fun (φ : Field) x => φ (P.reflect x)) (boxLaw g b (cutInteraction ε lam ⊤) Λ 0) (boxLaw g b (cutInteraction ε lam ⊤) Λ 0) := by
  have hm : Measurable fun (φ : Field) x => φ (P.reflect x) := by fun_prop
  have h := measurePreserving_reflect (turnIn_turnIn hΛ) (J := kernelMatrix (cutInteraction ε lam ⊤) Λ) (h := fun x => (0 : Field) x)
    (fun x y => interaction_reflect P hε lam x y) (fun _ => rfl) g b
  refine ⟨hm, ?_⟩
  rw [boxLaw, Measure.map_map hm (measurable_extendZero Λ)]
  conv_rhs => rw [finiteLaw, ← h.map_eq, Measure.map_map (measurable_extendZero Λ) h.measurable]
  exact congrArg (fun f => (finiteLaw g b (cutInteraction ε lam ⊤) Λ 0).map f) (funext fun φ => (extendZero_turnIn hΛ φ).symm)

private theorem integral_boxLaw_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hΛ : ∀ x ∈ Λ, P.reflect x ∈ Λ) (G : Field →ᵇ ℝ)
    (hG : DependsOnHalfSpace P G) : 0 ≤ ∫ φ, G φ * G (fun x => φ (P.reflect x)) ∂boxLaw g b (cutInteraction ε lam ⊤) Λ 0 := by
  classical
  have hm : Continuous fun φ : Field => G φ * G (fun x => φ (P.reflect x)) := by fun_prop
  rw [boxLaw, integral_map (measurable_extendZero Λ).aemeasurable hm.measurable.aestronglyMeasurable]
  simp only [← extendZero_turnIn hΛ]
  have hev := ((interactionIncreases ε hε lam).1 ⊤ ENNReal.zero_lt_top).1
  refine integral_reflect_nonneg (p := fun x : Λ => 0 < P.height x) (turnIn_turnIn hΛ) (fun x hx => ?_) (fun x h h' => ?_)
    (isFerromagnetic_kernelMatrix hev Λ).1 (fun x y => interaction_reflect P hε lam x y) (fun _ => rfl) (posSemidef_half hε lam hΛ) hg b
    (G.compContinuous ⟨extendZero Λ, continuous_extendZero⟩) fun φ φ' H => hG _ _ fun x hx => ?_
  · rw [height_turnIn]
    omega
  · rw [height_turnIn] at h'
    exact Subtype.ext (reflect_fixed P x (by omega))
  · change extendZero Λ φ x = extendZero Λ φ' x
    by_cases h : x ∈ Λ
    · simp only [extendZero, h, dite_true]
      refine H ⟨x, h⟩ ?_
      rw [height_turnIn]
      change ¬0 < -P.height x
      omega
    · simp only [extendZero, h, dite_false]

/-! ### The free state -/

/-- The free laws converge weakly to the free state, along all finite sets. -/
private theorem tendsto_boxLaw {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (G : Field →ᵇ ℝ) :
    Tendsto (fun Λ : Finset Site => ∫ φ, G φ ∂boxLaw g b J Λ 0) atTop (𝓝 (∫ φ, G φ ∂freeState g b J 0)) := by
  obtain ⟨-, -, -, hmom⟩ := FreeState.freeState_limit hgb hJ (h := 0) (H := 0) (fun _ => le_rfl) fun _ => le_rfl
  obtain ⟨ν, hν, -, hweak⟩ := localLimitExists (Finset Site) atTop (fun Λ => boxLaw g b J Λ 0)
    (FreeState.hasUniformExpMoments_boxLaw hgb hJ (h := 0) (H := 0) (fun _ => by simp) _) fun m x => ⟨_, hmom m x⟩
  have := hν.1
  have hfree : freeState g b J 0 = ν :=
    freeState_eq_of_tendsto (ν := ⟨ν, inferInstance⟩)
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (hweak F).comp FreeState.tendsto_box)
  rw [hfree]
  exact hweak G

/-- Symmetric finite sets that exhaust `ℤ³`. -/
private theorem exists_symmetric (P : MirrorPlane) : ∃ S : ℕ → Finset Site, (∀ n, ∀ x ∈ S n, P.reflect x ∈ S n) ∧ Tendsto S atTop atTop := by
  classical
  refine ⟨fun n => box n ∪ (box n).image P.reflect, fun n x hx => ?_, tendsto_atTop_mono (fun n => subset_union_left) FreeState.tendsto_box⟩
  rcases mem_union.1 hx with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    rw [P.reflect_reflect]
    exact mem_union_left _ hy

private theorem freeState_reflect (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g b) (P : MirrorPlane) :
    MeasurePreserving (fun (φ : Field) x => φ (P.reflect x)) (freeState g b (cutInteraction ε lam ⊤) 0) (freeState g b (cutInteraction ε lam ⊤) 0) ∧
    ∀ G : Field →ᵇ ℝ, DependsOnHalfSpace P G → 0 ≤ ∫ φ, G φ * G (fun x => φ (P.reflect x)) ∂freeState g b (cutInteraction ε lam ⊤) 0 := by
  have hJ := ((interactionIncreases ε hε lam).1 ⊤ ENNReal.zero_lt_top).1
  obtain ⟨S, hS, hlim⟩ := exists_symmetric P
  have hw (G : Field →ᵇ ℝ) := (tendsto_boxLaw hgb hJ G).comp hlim
  have hprob := (FreeState.freeState_limit hgb hJ (h := 0) (H := 0) (fun _ => le_rfl) fun _ => le_rfl).1.1
  have hc : Continuous fun (φ : Field) x => φ (P.reflect x) := by fun_prop
  let R (G : Field →ᵇ ℝ) : Field →ᵇ ℝ := G.compContinuous ⟨_, hc⟩
  refine ⟨⟨hc.measurable, ?_⟩, fun G hG => ge_of_tendsto' (hw (G * R G)) fun n => integral_boxLaw_nonneg hε hgb.1 (hS n) G hG⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := freeState g b (cutInteraction ε lam ⊤) 0) hc.measurable.aemeasurable).2 hprob
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  rw [integral_map hc.measurable.aemeasurable G.continuous.measurable.aestronglyMeasurable]
  refine tendsto_nhds_unique (hw (R G)) ((hw G).congr fun n => ?_)
  have h := measurePreserving_boxLaw (g := g) (b := b) (lam := lam) hε (hS n)
  change ∫ φ, G φ ∂boxLaw g b (cutInteraction ε lam ⊤) (S n) 0 = ∫ φ, G (fun x => φ (P.reflect x)) ∂boxLaw g b (cutInteraction ε lam ⊤) (S n) 0
  conv_lhs => rw [← h.map_eq]
  exact integral_map hc.measurable.aemeasurable G.continuous.measurable.aestronglyMeasurable

end ReflectedLaws

open ReflectedLaws

/-- **Reflection positivity** (e.ferro.rp, line 1073) of the free laws in symmetric sets and of the free state. -/
theorem reflectionPositivity : Phi44Eps.ReflectionPositivity.Stmt := by
  intro ε hε g lam hg P F hF hdep
  have hJ := ((interactionIncreases ε hε lam).1 ⊤ ENNReal.zero_lt_top).1
  have hfree := (FreeState.freeState_limit hg hJ (h := 0) (H := 0) (fun _ => le_rfl) fun _ => le_rfl).1
  have hker : cutInteraction ε lam ⊤ = interactionKernel ε lam 0 := by simp [cutInteraction, cutKernelTop]
  refine ⟨fun Λ hΛ hL => ?_, ?_, ?_⟩
  · exact integrable_and_nonneg_of_continuous (q := fun x => 0 ≤ P.height x) (measurePreserving_boxLaw hε hΛ)
      (fun G hG => integral_boxLaw_nonneg hε hg.1 hΛ G hG) hF hdep hL
  · rw [LatticeLawExists, ← hker]
    exact hfree
  · rw [latticeLaw, ← hker]
    intro hL
    have := hfree.1
    obtain ⟨h1, h2⟩ := freeState_reflect (lam := lam) hε hg P
    exact integrable_and_nonneg_of_continuous (q := fun x => 0 ≤ P.height x) h1 h2 hF hdep hL

end Phi44Eps.Proofs
