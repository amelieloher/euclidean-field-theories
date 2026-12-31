module

public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity
import SigmaModel.Proofs.Bg.Oper.Reflection.Torus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Reflection positivity for continuous local tests

`ReflectionPlaneContinuous` passes the site and bond inequalities on even tori to
the plane limit (L6582–L6585, L6599).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel.Bg

open ReflectionPositivity

private theorem project_reflect (r k : ℕ) (x : Site 0 0) :
    toTorus r (planeReflect k x) = torusReflect (k : ZMod r) k (toTorus r x) := by
  apply Prod.ext
  · change (((k : ℤ) - coordInt x.1 : ℤ) : ZMod r) =
      2 * (k : ZMod r) - (k : ZMod r) - (coordInt x.1 : ZMod r)
    rw [Int.cast_sub, Int.cast_natCast, two_mul, add_sub_cancel_right]
  · rfl

private theorem project_mem_half {r k : ℕ} [NeZero r] {x : Site 0 0}
    (hx : (k : ℤ) ≤ coordInt x.1) (hr : 2 * (coordInt x.1).toNat + 2 ≤ r) :
    toTorus r x ∈ torusHalf r r (k : ZMod r) k := by
  have hnonneg : 0 ≤ coordInt x.1 - (k : ℤ) := sub_nonneg.mpr hx
  have hlt : coordInt x.1 - (k : ℤ) < (r : ℤ) := by omega
  have hval : (((toTorus r x).1 - (k : ZMod r)).val : ℤ) = coordInt x.1 - (k : ℤ) := by
    change (((coordInt x.1 : ZMod r) - (k : ZMod r)).val : ℤ) = _
    rw [← Int.cast_natCast (R := ZMod r) k, ← Int.cast_sub, ZMod.val_intCast,
      Int.emod_eq_of_lt hnonneg hlt]
  change ((toTorus r x).1 - (k : ZMod r)).val < r / 2 + (1 - k)
  omega

private theorem eventually_project_mem_half {R : ℕ → ℕ} [∀ j, NeZero (R j)]
    (hR : Tendsto R atTop atTop) {k : ℕ} {A : Finset (Site 0 0)}
    (hA : PlaneTest k A) :
    ∀ᶠ j in atTop, ∀ x : A, toTorus (R j) x ∈ torusHalf (R j) (R j) (k : ZMod (R j)) k := by
  apply eventually_all.2
  intro x
  filter_upwards [hR.eventually_ge_atTop (2 * (coordInt x.1.1).toNat + 2)] with j hj
  exact project_mem_half (hA x x.2) hj

private theorem torus_test_positive {n r : ℕ} [NeZero r] {β : ℝ}
    (hn : 0 < n) (hβ : 0 ≤ β) (hr : 4 ≤ r) (he : Even r)
    {k : ℕ} (hk : k ≤ 1) {A : Finset (Site 0 0)}
    (hA : ∀ x : A, toTorus r x ∈ torusHalf r r (k : ZMod r) k)
    (F : C(Config A n, ℂ)) :
    let a := ∫ q, star (F (fun x => q (toTorus r (planeReflect k x)))) *
      F (fun x => q (toTorus r x)) ∂torusLaw β r r n
    0 ≤ a.re ∧ a.im = 0 := by
  let G : Config (Site r r) n → ℂ := fun q => F (fun x => q (toTorus r x))
  have hG : Measurable G := F.continuous.measurable.comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hbound (q : Config (Site r r) n) : ‖G q‖ ≤ ‖F‖ := F.norm_coe_le_norm _
  have hdep : DependsOn G (torusHalf r r (k : ZMod r) k) :=
    fun _ _ h => congrArg (fun f : Config A n => F f) (funext fun x => h _ (hA x))
  have hp :
      let a := ∫ q, star (G (q ∘ torusReflect (k : ZMod r) k)) * G q ∂torusLaw β r r n
      0 ≤ a.re ∧ a.im = 0 := by
    interval_cases k
    · simpa only [Nat.cast_zero] using
        (ReflectionTorusSite.proof n r r β hn hβ hr (by omega) he 0 G ‖F‖ hG hbound
          (by simpa only [Nat.cast_zero] using hdep))
    · simpa only [Nat.cast_one] using
        (ReflectionTorusBond.proof n r r β hn hβ hr (by omega) he 1 G ‖F‖ hG hbound
          (by simpa only [Nat.cast_one] using hdep))
  simpa only [G, Function.comp_apply, project_reflect] using hp

private theorem continuous_local_product {ι : Type*} {n : ℕ} {A : Finset (Site 0 0)}
    (F : C(Config A n, ℂ)) (a b : A → ι) :
    Continuous (fun q : Config ι n => star (F (fun x => q (a x))) * F (fun x => q (b x))) :=
  ((F.continuous.comp (continuous_pi fun x => continuous_apply (a x))).star).mul
    (F.continuous.comp (continuous_pi fun x => continuous_apply (b x)))

private theorem component_tendsto {n : ℕ} (hn : 0 < n) {β : ℝ}
    {R : ℕ → ℕ} [∀ j, NeZero (R j)] {μ : Measure (Config (Site 0 0) n)}
    [IsProbabilityMeasure μ] (hμ : IsTorusLimitAlong n β R μ) (k : ℕ)
    {A : Finset (Site 0 0)} (F : C(Config A n, ℂ)) (L : ℂ →L[ℝ] ℝ) :
    Tendsto (fun j => L (∫ q, star (F (fun x => q (toTorus (R j) (planeReflect k x)))) *
      F (fun x => q (toTorus (R j) x)) ∂torusLaw β (R j) (R j) n)) atTop
      (𝓝 (L (planeForm μ k A F))) := by
  classical
  let B := A ∪ A.image (planeReflect k)
  let a (x : A) : B := ⟨planeReflect k x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.2)⟩
  let b (x : A) : B := ⟨x, Finset.mem_union_left _ x.2⟩
  let test : C(Config B n, ℝ) :=
    ⟨fun q => L (star (F (fun x => q (a x))) * F (fun x => q (b x))),
      L.continuous.comp (continuous_local_product F a b)⟩
  have hi (j : ℕ) : Integrable (fun q => star (F (fun x => q (toTorus (R j) (planeReflect k x)))) *
      F (fun x => q (toTorus (R j) x))) (torusLaw β (R j) (R j) n) := by
    let := isProbabilityMeasure_torusLaw hn β (R j) (R j)
    exact (continuous_local_product F (fun x => toTorus (R j) (planeReflect k x))
      (fun x => toTorus (R j) x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  have hlim : Integrable (fun q : Config (Site 0 0) n =>
      star (F (fun x => q (planeReflect k x))) * F (fun x => q x)) μ :=
    (continuous_local_product F (fun x => planeReflect k x)
      Subtype.val).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [planeForm, ← L.integral_comp_comm (hi _), ← L.integral_comp_comm hlim]
  exact hμ B test

theorem ReflectionPlaneContinuous.proof : ReflectionPlaneContinuous.Stmt := by
  intro n β hn hβ R _ hR hE μ _ hμ k hk A hA F
  let a (j : ℕ) := ∫ q, star (F (fun x => q (toTorus (R j) (planeReflect k x)))) *
    F (fun x => q (toTorus (R j) x)) ∂torusLaw β (R j) (R j) n
  have hp : ∀ᶠ j in atTop, 0 ≤ (a j).re ∧ (a j).im = 0 := by
    filter_upwards [hR.eventually_ge_atTop 4, eventually_project_mem_half hR hA]
      with j hr hhalf
    exact torus_test_positive hn hβ hr (hE j) hk hhalf F
  have hre : Tendsto (fun j => (a j).re) atTop (𝓝 (planeForm μ k A F).re) :=
    component_tendsto hn hμ k F Complex.reCLM
  have him : Tendsto (fun j => (a j).im) atTop (𝓝 (planeForm μ k A F).im) :=
    component_tendsto hn hμ k F Complex.imCLM
  exact ⟨ge_of_tendsto hre (hp.mono fun _ h => h.1),
    tendsto_nhds_unique_of_eventuallyEq him tendsto_const_nhds (hp.mono fun _ h => h.2)⟩

end SigmaModel.Bg
