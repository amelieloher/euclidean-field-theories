module

public import SigmaModel.Proofs.Range.Local.LocalDivergence
public import SigmaModel.Proofs.Range.Local.BaseSlice
public import SigmaModel.Proofs.Range.Local.WedgeNorm
public import SigmaModel.Proofs.Range.Local.Reads
public import SigmaModel.Proofs.Range.Local.Labels
public import SigmaModel.Proofs.Range.Local.SmoothForms
import all SigmaModel.Proofs.FormCalc.Restrict.Adjoint
public import SigmaModel.Defs.Point.Range

/-!
# The local form is a limit of smooth forms (P2:L6497–L6499, L6523–L6541)

Let `Y = d_I φ` and `h = δY` depend only on the spins of `J`, which contains `I` and its neighbours. Let
`a_s` be the components of `Y`, with exterior gradients `d_{I^c} a_s`. Fix one good exterior
configuration. In its conditional law, `Y` has the exterior derivative `∑_s d_{J∖I} a_s ∧ dq_s`, and
the finite-volume approximation gives smooth forms. They converge in the ambient law, since the
marginal law on `J` has a bounded density. Their divergences are local.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel.RangeLocal

open Bg FormCalc FormCalc.Restrict Bg.FormSmoothing

variable {n t w : ℕ}

theorem cls_eq {ι : Type} [Fintype ι] {ν : Measure (Config ι n)} {p : ℕ} {V : FormSp ℂ ν p}
    {B : Config ι n → Idx ι n p → ℂ} (h : IsClass V B) : cls ν B = V := by
  have h1 : MemLp (fun q => arr (B q)) 2 ν := (memLp_congr_ae h).1 (Lp.memLp V.val)
  have h2 : ∀ᵐ q ∂ν, arr (B q) ∈ fibre ℂ q p := by
    filter_upwards [h, V.2] with q hq hq'
    rwa [show arr (B q) = V.val q from hq.symm]
  exact eq_of_isClass ((FieldClass.proof ℂ ι n p ν).1 B h1 h2) h

/-- The form with tangential components `A` is `∑_s A_s dq_s`. -/
theorem wedgeOne_tangential {ι : Type} [Fintype ι] (q : Config ι n) (A : ι × Fin n → ℂ)
    (h : arr (oneArr fun x i => A (x, i)) ∈ fibre ℂ q 1) :
    wedgeOne q A = oneArr fun x i => A (x, i) := by
  classical
  funext I
  have h1 := h.2 I 0 (I 0).1
  have h2 : ∑ l, ((q (I 0).1 : Amb n) l : ℂ) * A ((I 0).1, l) = 0 := by
    simpa [arr, oneArr] using h1
  rw [wedgeOne, Fintype.sum_prod_type, Finset.sum_eq_single (I 0).1]
  · have h3 (l : Fin n) : A ((I 0).1, l) * coordFrame q ((I 0).1, l) (I 0) =
        (if l = (I 0).2 then A ((I 0).1, l) else 0) -
          ((q (I 0).1 : Amb n) l : ℂ) * A ((I 0).1, l) * ((q (I 0).1 : Amb n) (I 0).2 : ℂ) := by
      rw [show coordFrame q ((I 0).1, l) (I 0) = coordFrame q ((I 0).1, l) ((I 0).1, (I 0).2) from rfl,
        coordFrame_eq, ite_eq_left rfl]
      split_ifs <;> ring
    simp_rw [h3, Finset.sum_sub_distrib, ← Finset.sum_mul, h2, zero_mul, sub_zero]
    simp [oneArr]
  · intro x _ hx
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show I 0 = ((I 0).1, (I 0).2) from rfl, coordFrame_eq, ite_eq_right hx, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- `exists_smooth_local_forms` for a law which equals `e^{-U}`. -/
private theorem smooth_forms_of_eq {ι : Type} [Fintype ι] (hn : 2 ≤ n) {ν : Measure (Config ι n)}
    {U : (ι → Amb n) → ℝ} (hν : ν = expLaw U) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    {s s' : ι → ℝ} (hs : ∀ x, s x + s' x = 1)
    {φ h : FormSp ℂ ν 0} {y : FormSp ℂ ν 1} {T : FormSp ℂ ν 2}
    (hφ : WithLp.toLp 2 (φ, y) ∈ extGraph ℂ ν s 0) (hT : WithLp.toLp 2 (y, T) ∈ extGraph ℂ ν s' 1)
    (hh : GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) y h) :
    ∃ a : ℕ → Smooth ℂ ι n 1, (∀ k q x i, s x = 0 → (a k).val q (fun _ => (x, i)) = 0) ∧
      (∀ k, IsClass (cls ν ((a k).codiff U fun _ => 1)) ((a k).codiff U fun _ => 1)) ∧
      Tendsto (fun k => cls ν (a k).val) atTop (𝓝 y) ∧
      Tendsto (fun k => cls ν ((a k).ext fun _ => 1)) atTop (𝓝 T) ∧
      Tendsto (fun k => cls ν ((a k).codiff U fun _ => 1)) atTop (𝓝 h) := by
  subst hν
  obtain ⟨a, h1, h2, h3, h4⟩ := exists_smooth_local_forms hn hU hs hφ hT hh
  exact ⟨a, h1, fun k => (codiff_class hU _ (a k)).1, h2, h3, h4⟩

/-- Convergence of smooth forms in the conditional law gives convergence in the ambient law. -/
private theorem ambient_limit (hn : 0 < n) {β : ℝ} {μ : Measure (Config (Site t w) n)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsLaw β μ) {I J : Finset (Site t w)} (hIJ : BondsInside I J)
    (η₀ : Config (Site t w) n) (a : ℕ → Smooth ℂ J n 1)
    (ha : ∀ k q (x : J) (i : Fin n), (x : Site t w) ∉ I → (a k).val q (fun _ => (x, i)) = 0)
    {y : FormSp ℂ (condLaw β J η₀) 1} {T₀ : FormSp ℂ (condLaw β J η₀) 2} {h₀ : FormSp ℂ (condLaw β J η₀) 0}
    {B₁ : Config J n → Idx J n 1 → ℂ} {B₂ : Config J n → Idx J n 2 → ℂ} {B₀ : Config J n → Idx J n 0 → ℂ}
    (hy : IsClass y B₁) (hT : IsClass T₀ B₂) (hh : IsClass h₀ B₀)
    (hc : ∀ k, IsClass (cls (condLaw β J η₀) ((a k).codiff (bondPotential β J η₀) fun _ => 1))
      ((a k).codiff (bondPotential β J η₀) fun _ => 1))
    (l₁ : Tendsto (fun k => cls (condLaw β J η₀) (a k).val) atTop (𝓝 y))
    (l₂ : Tendsto (fun k => cls (condLaw β J η₀) ((a k).ext fun _ => 1)) atTop (𝓝 T₀))
    (l₀ : Tendsto (fun k => cls (condLaw β J η₀) ((a k).codiff (bondPotential β J η₀) fun _ => 1))
      atTop (𝓝 h₀)) {Y : FormL2 μ} {h : FunL2 μ}
    (hY : Y =ᵐ[μ.prod Measure.count] fun z => oneRead J n z.2 (arr (B₁ (J.restrict z.1))))
    (hh' : h =ᵐ[μ] fun q => zeroRead J n (arr (B₀ (J.restrict q)))) :
    ∃ T : TwoFormL2 μ, (Y, T, h) ∈ rangeFormGraph μ I J ∧
      T =ᵐ[μ.prod Measure.count] fun z => twoRead J n z.2 (arr (B₂ (J.restrict z.1))) := by
  classical
  let ν := condLaw β J η₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β J η₀
  obtain ⟨c, hc', hle⟩ := marginal_comparable hn hμ J η₀
  have hcl (k : ℕ) := (SmoothFormClass.proof ℂ J n 1 (a k) fun _ => 1).2.2 ν
  have hm {p : ℕ} {V : FormSp ℂ ν p} {B : Config J n → Idx J n p → ℂ} (h : IsClass V B) :
      MemLp (fun q => arr (B q)) 2 ν := (memLp_congr_ae h).1 (Lp.memLp V.val)
  obtain ⟨G₁, g₁, hG₁, hg₁, t₁⟩ := labels_tendsto (μ := μ) J.measurable_restrict hc' hle J (oneRead J n)
    (fun x hx => oneRead_off hx) (fun k => hm (hcl k).1) (hm hy) (tendsto_arrays (fun k => (hcl k).1) hy l₁)
  obtain ⟨G₂, g₂, hG₂, hg₂, t₂⟩ := labels_tendsto (μ := μ) J.measurable_restrict hc' hle (J ×ˢ J)
    (twoRead J n) (fun x hx => twoRead_off fun h => hx (Finset.mem_product.2 h))
    (fun k => hm (hcl k).2.1) (hm hT) (tendsto_arrays (fun k => (hcl k).2.1) hT l₂)
  obtain ⟨G₀, g₀, hG₀, hg₀, t₀⟩ := restrict_tendsto (μ := μ) J.measurable_restrict hc' hle (zeroRead J n)
    (fun k => hm (hc k)) (hm hh) (tendsto_arrays hc hh l₀)
  have e₁ : g₁ = Y := Lp.ext (hg₁.trans hY.symm)
  have e₀ : g₀ = h := Lp.ext (hg₀.trans hh'.symm)
  refine ⟨g₂, ?_, hg₂⟩
  rw [← e₁, ← e₀]
  refine mem_closure_of_tendsto (t₁.prodMk_nhds (t₂.prodMk_nhds t₀)) (.of_forall fun k => ?_)
  have h1 : G₁ k =ᵐ[μ.prod Measure.count] rangeOneForm (a k) :=
    (hG₁ k).trans (.of_forall fun z => oneRead_arr _ _)
  refine ⟨a k, ha k, h1, (hG₂ k).trans (.of_forall fun z => twoRead_arr _ _), ?_⟩
  exact smooth_divergence hn hIJ (hμ.2 J) η₀ (a k) (ha k) h1
    ((hG₀ k).trans (.of_forall fun q => zeroRead_arr _))

end SigmaModel.RangeLocal
