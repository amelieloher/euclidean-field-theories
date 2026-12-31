module

public import Phi44Eps.Defs.Core.Ferromagnet
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ReflectedCoupling.Inequality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection positivity of a finite ferromagnet

For `paper/phi44eps.tex`, lines 1066–1073. Let `ϑ` be an involution of the finite set `X` that preserves the symmetric matrix `J` and the field `h`, and let `p` be an open half: `p` and `ϑp` are disjoint, and
`ϑ` fixes every site outside both. If `J(x,ϑy)`, `x, y ∈ p`, is positive semidefinite, then `E[F(φ) F(φ∘ϑ)] ≥ 0` for the bounded continuous functions `F` of the spins outside `ϑp`
(`integral_reflect_nonneg`).

A configuration consists of the spins `t` on the fixed sites and of two configurations `u`, `v` of the half (`join`). At fixed `t` the exponent is `c(t) + a_t(u) + a_t(v) + ⟨u,Kv⟩` with `K(x,y) = J(x,ϑy)`
(`exponent_join`), so `ReflectedCoupling` applies. The sites on the plane are integrated at the end.
-/

public section

open Finset MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Phi44Eps.Proofs.ReflectedLaws

variable {X : Type} {ϑ : X → X} {p : X → Prop} [DecidablePred p]

/-- The configuration that is `t` on the fixed sites, `u` on the half `p`, and `v` on the half `ϑp`, read through the reflection. -/
private def join (ϑ : X → X) (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u v : {x // p x} → ℝ) (x : X) : ℝ :=
  if h : p x then u ⟨x, h⟩ else if h' : p (ϑ x) then v ⟨ϑ x, h'⟩ else t ⟨x, h, h'⟩

private theorem join_half (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u v : {x // p x} → ℝ) (x : {x // p x}) : join ϑ t u v x = u x := dite_eq_left x.2

private theorem join_fixed (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u v : {x // p x} → ℝ) (x : {x // ¬p x ∧ ¬p (ϑ x)}) : join ϑ t u v x = t x := by
  simp only [join, x.2.1, x.2.2, dite_false]

private theorem join_mirror (hϑ : ∀ x, ϑ (ϑ x) = x) (hp : ∀ x, p x → ¬p (ϑ x)) (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u v : {x // p x} → ℝ) (x : {x // p x}) :
    join ϑ t u v (ϑ x) = v x := by
  have h1 : p (ϑ (ϑ x)) := (hϑ x).symm ▸ x.2
  rw [join, dite_eq_right (hp _ x.2), dite_eq_left h1]
  exact congrArg v (Subtype.ext (hϑ x))

private theorem join_reflect (hϑ : ∀ x, ϑ (ϑ x) = x) (hp : ∀ x, p x → ¬p (ϑ x)) (hfix : ∀ x, ¬p x → ¬p (ϑ x) → ϑ x = x)
    (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u v : {x // p x} → ℝ) : (fun x => join ϑ t u v (ϑ x)) = join ϑ t v u := by
  funext x
  by_cases h : p x
  · exact (join_mirror hϑ hp t u v ⟨x, h⟩).trans (join_half t v u ⟨x, h⟩).symm
  by_cases h' : p (ϑ x)
  · have h1 := join_mirror hϑ hp t v u ⟨ϑ x, h'⟩
    simp only [hϑ] at h1
    exact (join_half t u v ⟨ϑ x, h'⟩).trans h1.symm
  · rw [hfix x h h']
    exact (join_fixed t u v ⟨x, h, h'⟩).trans (join_fixed t v u ⟨x, h, h'⟩).symm

private theorem continuous_join : Continuous fun q : ({x // ¬p x ∧ ¬p (ϑ x)} → ℝ) × ({x // p x} → ℝ) × ({x // p x} → ℝ) => join ϑ q.1 q.2.1 q.2.2 := by
  refine continuous_pi fun x => ?_
  by_cases h : p x
  · simp only [join, h, dite_true]; fun_prop
  by_cases h' : p (ϑ x)
  · simp only [join, h, h', dite_true, dite_false]; fun_prop
  · simp only [join, h, h', dite_false]; fun_prop

/-- The sites are the fixed sites and two copies of the half. -/
private noncomputable def siteEquiv (hϑ : ∀ x, ϑ (ϑ x) = x) (hp : ∀ x, p x → ¬p (ϑ x)) : {x // ¬p x ∧ ¬p (ϑ x)} ⊕ ({x // p x} ⊕ {x // p x}) ≃ X :=
  Equiv.ofBijective (Sum.elim (fun x => x.1) (Sum.elim (fun x => x.1) fun x => ϑ x.1)) <| by
    have hi {x y : X} (h : ϑ x = ϑ y) : x = y := by rw [← hϑ x, h, hϑ]
    refine ⟨?_, fun x => ?_⟩
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · subst h; rfl
      · subst h; exact absurd hy hx.1
      · subst h; exact absurd ((hϑ y).symm ▸ hy) hx.2
      · subst h; exact absurd hx hy.1
      · subst h; rfl
      · subst h; exact absurd hx (hp y hy)
      · subst h; exact absurd ((hϑ x).symm ▸ hx) hy.2
      · subst h; exact absurd hy (hp x hx)
      · obtain rfl := hi h; rfl
    · by_cases h : p x
      · exact ⟨.inr (.inl ⟨x, h⟩), rfl⟩
      by_cases h' : p (ϑ x)
      · exact ⟨.inr (.inr ⟨ϑ x, h'⟩), hϑ x⟩
      · exact ⟨.inl ⟨x, h, h'⟩, rfl⟩

variable [Fintype X]

private theorem prod_parts {M : Type*} [CommMonoid M] (hϑ : ∀ x, ϑ (ϑ x) = x) (hp : ∀ x, p x → ¬p (ϑ x)) (f : X → M) :
    ∏ x, f x = (∏ x : {x // ¬p x ∧ ¬p (ϑ x)}, f x) * ((∏ x : {x // p x}, f x) * ∏ x : {x // p x}, f (ϑ x)) := by
  rw [← (siteEquiv hϑ hp).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  rfl

private theorem sFinite_ferroRef (g : ℝ≥0∞) (b : ℝ) (Y : Type) [Fintype Y] : SFinite (ferroRef g b Y) := by
  unfold ferroRef
  infer_instance

private theorem map_join (hϑ : ∀ x, ϑ (ϑ x) = x) (hp : ∀ x, p x → ¬p (ϑ x)) (g : ℝ≥0∞) (b : ℝ) :
    ((ferroRef g b {x // ¬p x ∧ ¬p (ϑ x)}).prod ((ferroRef g b {x // p x}).prod (ferroRef g b {x // p x}))).map (fun q => join ϑ q.1 q.2.1 q.2.2) =
      ferroRef g b X := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply continuous_join.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : ({x // ¬p x ∧ ¬p (ϑ x)} → ℝ) × ({x // p x} → ℝ) × ({x // p x} → ℝ) => join ϑ q.1 q.2.1 q.2.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun x : {x // ¬p x ∧ ¬p (ϑ x)} => s x.1) ×ˢ (Set.univ.pi fun x : {x // p x} => s x.1) ×ˢ (Set.univ.pi fun x : {x // p x} => s (ϑ x.1)) := by
    ext ⟨t, u, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨fun x => join_fixed t u v x ▸ h x, fun x => join_half (ϑ := ϑ) t u v x ▸ h x, fun x => join_mirror hϑ hp t u v x ▸ h (ϑ x)⟩,
      fun ⟨h1, h2, h3⟩ x => ?_⟩
    obtain ⟨x | x | x, rfl⟩ := (siteEquiv hϑ hp).surjective x
    · exact (join_fixed t u v x).symm ▸ h1 x
    · exact (join_half t u v x).symm ▸ h2 x
    · exact (join_mirror hϑ hp t u v x).symm ▸ h3 x
  have := sFinite_ferroRef g b {x // p x}
  rw [hpre, Measure.prod_prod, Measure.prod_prod, ferroRef, ferroRef, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, prod_parts hϑ hp]

/-! ### The exponent -/

/-- The bilinear form of `J`. -/
private def form (J : Matrix X X ℝ) (φ ψ : X → ℝ) : ℝ := ∑ x, ∑ y, J x y * φ x * ψ y

/-- `⟨h,φ⟩`. -/
private def source (h φ : X → ℝ) : ℝ := ∑ x, h x * φ x

omit [DecidablePred p] in
private theorem sum_reflect (hϑ : ∀ x, ϑ (ϑ x) = x) (f : X → ℝ) : ∑ x, f (ϑ x) = ∑ x, f x := Equiv.sum_comp ⟨ϑ, ϑ, hϑ, hϑ⟩ f

/-- The part of the exponent that contains one of the copies of the half. -/
private noncomputable def halfExponent (ϑ : X → X) (J : Matrix X X ℝ) (h : X → ℝ) (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u : {x // p x} → ℝ) : ℝ :=
  form J (join ϑ 0 u 0) (join ϑ 0 u 0) / 2 + form J (join ϑ t 0 0) (join ϑ 0 u 0) + source h (join ϑ 0 u 0)

private theorem sum_mul_join (f : X → ℝ) (u : {x // p x} → ℝ) : ∑ x, f x * join ϑ 0 u 0 x = ∑ x : {x // p x}, f x * u x := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h : ∑ x : {x // ¬p x}, f x * join ϑ 0 u 0 x = 0 := sum_eq_zero fun x _ => by simp [join, x.2]
  rw [h, add_zero]
  exact sum_congr rfl fun x _ => by rw [join_half]

private theorem exponent_join (hϑ : ∀ x, ϑ (ϑ x) = x) (hp : ∀ x, p x → ¬p (ϑ x)) (hfix : ∀ x, ¬p x → ¬p (ϑ x) → ϑ x = x) {J : Matrix X X ℝ}
    (hs : J.IsSymm) (hJ : ∀ x y, J (ϑ x) (ϑ y) = J x y) {h : X → ℝ} (hh : ∀ x, h (ϑ x) = h x) (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u v : {x // p x} → ℝ) :
    ferroExponent J h (join ϑ t u v) = ferroExponent J h (join ϑ t 0 0) + halfExponent ϑ J h t u + halfExponent ϑ J h t v +
      ∑ x : {x // p x}, ∑ y : {x // p x}, u x * J x (ϑ y) * v y := by
  have hR := join_reflect hϑ hp hfix
  have hsplit : join ϑ t u v = join ϑ t 0 0 + join ϑ 0 u 0 + join ϑ 0 0 v := by
    funext x
    by_cases h1 : p x
    · simp [join, h1]
    by_cases h2 : p (ϑ x) <;> simp [join, h1, h2]
  have hE (φ : X → ℝ) : ferroExponent J h φ = form J φ φ / 2 + source h φ := rfl
  have hadd₁ (a b c : X → ℝ) : form J (a + b) c = form J a c + form J b c := by
    simp only [form, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  have hadd₂ (a b c : X → ℝ) : form J a (b + c) = form J a b + form J a c := by
    simp only [form, Pi.add_apply, mul_add, sum_add_distrib]
  have hadd₃ (a b : X → ℝ) : source h (a + b) = source h a + source h b := by
    simp only [source, Pi.add_apply, mul_add, sum_add_distrib]
  have hcomm (a b : X → ℝ) : form J a b = form J b a := by
    rw [form, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs.apply]; ring
  have hrefl (a b : X → ℝ) : form J (fun x => a (ϑ x)) (fun x => b (ϑ x)) = form J a b := by
    rw [form, form, ← sum_reflect hϑ]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_reflect hϑ]
    exact sum_congr rfl fun y _ => by rw [hJ, hϑ, hϑ]
  have hsrc (a : X → ℝ) : source h (fun x => a (ϑ x)) = source h a := by
    rw [source, source, ← sum_reflect hϑ]
    exact sum_congr rfl fun x _ => by rw [hh, hϑ]
  have h1 : form J (join ϑ t 0 0) (join ϑ 0 0 v) = form J (join ϑ t 0 0) (join ϑ 0 v 0) := by
    rw [← hrefl, hR, hR]
  have h2 : form J (join ϑ 0 0 v) (join ϑ 0 0 v) = form J (join ϑ 0 v 0) (join ϑ 0 v 0) := by
    rw [← hrefl, hR]
  have h3 : source h (join ϑ 0 0 v) = source h (join ϑ 0 v 0) := by rw [← hsrc, hR]
  have h4 : form J (join ϑ 0 u 0) (join ϑ 0 0 v) = ∑ x : {x // p x}, ∑ y : {x // p x}, u x * J x (ϑ y) * v y := by
    have e1 (x : X) : ∑ y, J x y * join ϑ 0 u 0 x * join ϑ 0 0 v y = (∑ y : {x // p x}, J x (ϑ y) * v y) * join ϑ 0 u 0 x := by
      rw [← sum_reflect hϑ, ← sum_mul_join (ϑ := ϑ) (fun y => J x (ϑ y)) v, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [← congrFun (hR 0 0 v) y]
      ring
    rw [form, sum_congr rfl fun x _ => e1 x, sum_mul_join]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by ring
  rw [hsplit, hE, hE]
  simp only [halfExponent, hadd₁, hadd₂, hadd₃]
  rw [h2, h3, hcomm (join ϑ 0 u 0) (join ϑ t 0 0), hcomm (join ϑ 0 0 v) (join ϑ t 0 0), h1, hcomm (join ϑ 0 0 v) (join ϑ 0 u 0), h4]
  ring

/-! ### Integrability in one half -/

private theorem quadWeight_join_le (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u : {x // p x} → ℝ) :
    quadWeight (join ϑ t u u) ≤ Fintype.card X * (1 + quadWeight t + quadWeight u) := by
  have hsq {Y : Type} [Fintype Y] (w : Y → ℝ) (y : Y) : w y ^ 2 ≤ quadWeight w := by
    have := single_le_sum (f := fun x => 1 + w x ^ 2) (fun y _ => by positivity) (mem_univ y)
    unfold quadWeight
    linarith
  have ht := quadWeight_nonneg t
  have hu := quadWeight_nonneg u
  rw [quadWeight, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun x _ => ?_
  unfold join
  split_ifs with h h'
  · linarith [hsq u ⟨x, h⟩]
  · linarith [hsq u ⟨ϑ x, h'⟩]
  · linarith [hsq t ⟨x, h, h'⟩]

private theorem continuous_halfExponent (J : Matrix X X ℝ) (h : X → ℝ) (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) :
    Continuous (halfExponent (p := p) ϑ J h t) := by
  have hc : Continuous fun u : {x // p x} → ℝ => join ϑ (0 : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) u 0 :=
    continuous_join.comp (g := fun q : ({x // ¬p x ∧ ¬p (ϑ x)} → ℝ) × ({x // p x} → ℝ) × ({x // p x} → ℝ) => join ϑ q.1 q.2.1 q.2.2)
      (f := fun u => (0, u, 0)) (by fun_prop)
  unfold halfExponent form source
  fun_prop

/-- **Reflection positivity in finite volume**, for bounded continuous functions. -/
theorem integral_reflect_nonneg (hϑ : ∀ x, ϑ (ϑ x) = x) (hp : ∀ x, p x → ¬p (ϑ x)) (hfix : ∀ x, ¬p x → ¬p (ϑ x) → ϑ x = x) {J : Matrix X X ℝ}
    (hs : J.IsSymm) (hJ : ∀ x y, J (ϑ x) (ϑ y) = J x y) {h : X → ℝ} (hh : ∀ x, h (ϑ x) = h x)
    (hK : Matrix.PosSemidef fun x y : {x // p x} => J x (ϑ y)) {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (F : (X → ℝ) →ᵇ ℝ)
    (hF : ∀ φ φ' : X → ℝ, (∀ x, ¬p (ϑ x) → φ x = φ' x) → F φ = F φ') :
    0 ≤ ∫ φ, F φ * F (fun x => φ (ϑ x)) ∂ferroLaw g b J h := by
  have := sFinite_ferroRef g b {x // p x}
  have := sFinite_ferroRef g b {x // ¬p x ∧ ¬p (ϑ x)}
  rw [integral_ferroLaw hg]
  refine div_nonneg ?_ (integral_exp_ferroExponent_pos hg b J h).le
  have hm : Continuous fun φ : X → ℝ => F φ * F (fun x => φ (ϑ x)) * Real.exp (ferroExponent J h φ) := by fun_prop
  rw [← map_join hϑ hp, integral_map continuous_join.measurable.aemeasurable hm.measurable.aestronglyMeasurable]
  set f : ({x // ¬p x ∧ ¬p (ϑ x)} → ℝ) → ({x // p x} → ℝ) → ℝ := fun t u => F (join ϑ t u 0) with hf
  have hFf (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) (u v : {x // p x} → ℝ) : F (join ϑ t u v) = f t u :=
    hF _ _ fun x hx => by simp only [join, hx, dite_false]
  have hfc (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) : Continuous (f t) :=
    F.continuous.comp (continuous_join.comp (g := fun q : ({x // ¬p x ∧ ¬p (ϑ x)} → ℝ) × ({x // p x} → ℝ) × ({x // p x} → ℝ) => join ϑ q.1 q.2.1 q.2.2)
      (f := fun u => (t, u, 0)) (by fun_prop))
  have hE := exponent_join hϑ hp hfix hs hJ hh
  -- the inequality at fixed spins on the plane
  have key (t : {x // ¬p x ∧ ¬p (ϑ x)} → ℝ) : 0 ≤ ∫ q : ({x // p x} → ℝ) × ({x // p x} → ℝ), F (join ϑ t q.1 q.2) * F (fun x => join ϑ t q.1 q.2 (ϑ x)) *
      Real.exp (ferroExponent J h (join ϑ t q.1 q.2)) ∂(ferroRef g b {x // p x}).prod (ferroRef g b {x // p x}) := by
    set M := (∑ x, ∑ y, |J x y|) + ∑ x, |h x| with hM
    have hM0 : 0 ≤ M := by positivity
    have hint : Integrable (fun u => f t u * Real.exp (halfExponent ϑ J h t u) * Real.exp ((∑ x : {x // p x}, ∑ y : {x // p x}, u x * J x (ϑ y) * u y) / 2))
        (ferroRef g b {x // p x}) := by
      have hc := continuous_halfExponent (p := p) (ϑ := ϑ) J h t
      have hc' := hfc t
      refine integrable_ferroRef_of_le hg b (by fun_prop)
        (‖F‖ * Real.exp (M * (Fintype.card X * (1 + quadWeight t)) / 2 - ferroExponent J h (join ϑ t 0 0) / 2)) (M * Fintype.card X / 2) fun u => ?_
      rw [mul_assoc, ← Real.exp_add, abs_mul, Real.abs_exp, mul_assoc, ← Real.exp_add]
      refine mul_le_mul (F.norm_coe_le_norm _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (norm_nonneg _)
      have h1 := (le_abs_self _).trans (abs_ferroExponent_le J h (join ϑ t u u))
      rw [← hM, hE t u u] at h1
      have h2 := mul_le_mul_of_nonneg_left (quadWeight_join_le (ϑ := ϑ) t u) hM0
      linarith
    have h1 := (reflectedCoupling {x // p x} (fun x y => J x (ϑ y)) hK (ferroRef g b {x // p x}) (ferroRef g b {x // p x}) _ _ hint hint).2.1
    refine (mul_nonneg (Real.exp_pos (ferroExponent J h (join ϑ t 0 0))).le h1).trans_eq ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [join_reflect hϑ hp hfix, hFf]
    rw [hE t q.1 q.2, Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  by_cases hi : Integrable (fun q : ({x // ¬p x ∧ ¬p (ϑ x)} → ℝ) × ({x // p x} → ℝ) × ({x // p x} → ℝ) => F (join ϑ q.1 q.2.1 q.2.2) *
      F (fun x => join ϑ q.1 q.2.1 q.2.2 (ϑ x)) * Real.exp (ferroExponent J h (join ϑ q.1 q.2.1 q.2.2)))
      ((ferroRef g b {x // ¬p x ∧ ¬p (ϑ x)}).prod ((ferroRef g b {x // p x}).prod (ferroRef g b {x // p x})))
  · rw [integral_prod _ hi]
    exact integral_nonneg key
  · rw [integral_undef hi]

omit [DecidablePred p] in
/-- The law is invariant under a bijection of the sites that preserves the matrix and the field. -/
theorem measurePreserving_reflect (hϑ : ∀ x, ϑ (ϑ x) = x) {J : Matrix X X ℝ} (hJ : ∀ x y, J (ϑ x) (ϑ y) = J x y) {h : X → ℝ} (hh : ∀ x, h (ϑ x) = h x)
    (g : ℝ≥0∞) (b : ℝ) : MeasurePreserving (fun (φ : X → ℝ) x => φ (ϑ x)) (ferroLaw g b J h) (ferroLaw g b J h) := by
  let e : X ≃ X := ⟨ϑ, ϑ, hϑ, hϑ⟩
  have hm : Measurable fun (φ : X → ℝ) x => φ (ϑ x) := by fun_prop
  have hp : MeasurePreserving (fun (φ : X → ℝ) x => φ (ϑ x)) (ferroRef g b X) (ferroRef g b X) := by
    have h1 := measurePreserving_piCongrLeft (fun _ : X => singleSpin g b) e
    refine ⟨hm, ?_⟩
    refine Eq.trans (congrArg (fun f => (ferroRef g b X).map f) ?_) h1.map_eq
    funext φ x
    have h2 := Equiv.piCongrLeft_apply_apply (fun _ : X => ℝ) e φ (ϑ x)
    exact (h2.symm.trans (congrArg (Equiv.piCongrLeft (fun _ : X => ℝ) e φ) (hϑ x)))
  have hE (φ : X → ℝ) : ferroExponent J h (fun x => φ (ϑ x)) = ferroExponent J h φ := by
    have h1 : ∑ x, ∑ y, J x y * φ (ϑ x) * φ (ϑ y) = ∑ x, ∑ y, J x y * φ x * φ y := by
      rw [← sum_reflect hϑ fun x => ∑ y, J x y * φ x * φ y]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_reflect hϑ fun y => J (ϑ x) y * φ (ϑ x) * φ y]
      exact sum_congr rfl fun y _ => by rw [hJ]
    have h2 : ∑ x, h x * φ (ϑ x) = ∑ x, h x * φ x := by
      rw [← sum_reflect hϑ fun x => h x * φ x]
      exact sum_congr rfl fun x _ => by rw [hh]
    rw [ferroExponent, ferroExponent, h1, h2]
  have hf : MeasurePreserving (fun (φ : X → ℝ) x => φ (ϑ x)) (ferroMeasure g b J h) (ferroMeasure g b J h) := by
    refine ⟨hm, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm hs, ferroMeasure_eq, withDensity_apply _ hs, withDensity_apply _ (hm hs),
      ← hp.setLIntegral_comp_preimage hs (by fun_prop)]
    simp only [hE]
  exact hf.smul_measure _

end Phi44Eps.Proofs.ReflectedLaws
