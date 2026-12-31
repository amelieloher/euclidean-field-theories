module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Phi44Eps.Defs.P1b.Langevin
public import Phi44Eps.Defs.Core.Ferromagnet
import Phi44Eps.Proofs.Foundations.FiniteLangevin.Main
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy

/-!
# Correlations of a finite Langevin system and its semigroup

Paper `paper/phi44eps.tex`, lines 5731–5740. For functions `H, F ∈ L²(μ)` of the spins `𝔼[H(φ(0)) F(φ(t))] = ⟨H, e^{t𝓛} F⟩`. So the correlation depends on the law of the system only, it is symmetric in
`H` and `F`, and `c(t) = 𝔼[F(φ(0)) F(φ(t))] = |e^{t𝓛/2} F|²` is midpoint convex.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.Correlation

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} {m : ℝ} {g : ℝ≥0∞} {J : Matrix X X ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → X → ℝ}

/-- `𝔼[H(φ(0)) F(φ(t))] = ⟨H, e^{t𝓛} F⟩`. -/
theorem observableCorr_eq (hA : A.IsSymm) (hg : 0 < g) (hg' : g < ⊤) (hJ : J = -(A + Matrix.diagonal fun _ => m)) (h : IsLangevinFrom A m g.toReal (ferroLaw g 0 J 0) W φ P)
    {F H : (X → ℝ) → ℝ} (hF : MemLp F 2 (ferroLaw g 0 J 0)) (hH : MemLp H 2 (ferroLaw g 0 J 0)) (t : ℝ≥0) :
    Integrable (fun ω => H (φ 0 ω) * F (φ t ω)) P ∧ observableCorr φ P H F t = ⟪hH.toLp, diffusionSemigroup 1 (ferroLaw g 0 J 0) t hF.toLp⟫_ℝ := by
  subst hJ
  have hst := ((finiteLangevinReversible X A m g hA hg hg').1 Ω P W φ h).1
  have h0 := h.data.initial_law
  have ht : P.map (φ t) = ferroLaw g 0 (-(A + Matrix.diagonal fun _ => m)) 0 := by
    have hs := congrArg (fun ν : Measure (Fin 1 → X → ℝ) => ν.map fun u => u 0) (hst.map_shift t 1 fun _ => 0)
    simp only [zero_add] at hs
    have hm (r : ℝ≥0) : AEMeasurable (fun ω (_ : Fin 1) => φ r ω) P := AEMeasurable.of_eval fun _ => hst.aemeasurable r
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (hm t), AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (hm 0)] at hs
    exact hs.trans h0.map_eq
  obtain ⟨h1, h2⟩ := finiteLangevinSemigroup X A m g hA hg hg' Ω P W φ h hF.toLp hH.toLp t
  have e1 : ∀ᵐ ω ∂P, hF.toLp F (φ t ω) = F (φ t ω) := ae_of_ae_map (hst.aemeasurable t) (by rw [ht]; exact hF.coeFn_toLp)
  have e0 : ∀ᵐ ω ∂P, hH.toLp H (φ 0 ω) = H (φ 0 ω) := ae_of_ae_map (hst.aemeasurable 0) (by rw [h0.map_eq]; exact hH.coeFn_toLp)
  have e : (fun ω => hH.toLp H (φ 0 ω) * hF.toLp F (φ t ω)) =ᵐ[P] fun ω => H (φ 0 ω) * F (φ t ω) := by
    filter_upwards [e0, e1] with ω h3 h4
    rw [h3, h4]
  refine ⟨h1.congr e, h2 ▸ ?_⟩
  simp only [observableCorr, Real.toNNReal_coe]
  exact (integral_congr_ae e).symm

private theorem semigroup_properties (hJ : J.IsSymm) (hg : 0 < g) (hg' : g < ⊤) (f : Lp ℝ 2 (ferroLaw g 0 J 0)) :
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → diffusionSemigroup 1 (ferroLaw g 0 J 0) (s + t) f =
      diffusionSemigroup 1 (ferroLaw g 0 J 0) s (diffusionSemigroup 1 (ferroLaw g 0 J 0) t f)) ∧
    ∀ (t : ℝ) (h : Lp ℝ 2 (ferroLaw g 0 J 0)), 0 ≤ t →
      ⟪h, diffusionSemigroup 1 (ferroLaw g 0 J 0) t f⟫_ℝ = ⟪diffusionSemigroup 1 (ferroLaw g 0 J 0) t h, f⟫_ℝ := by
  obtain ⟨hU, hlaw, -⟩ := Phi44Eps.Proofs.spinEnergy X g 0 J 0 hg hg' hJ
  have hp := hU.isProbabilityMeasure
  rw [← hlaw] at hp
  have h := (diffusionSemigroupProperties X 1 _ (by simp) hU.contDiff (ferroLaw g 0 J 0) hlaw hp).2 f
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- The correlations are symmetric. -/
theorem observableCorr_symm (hA : A.IsSymm) (hg : 0 < g) (hg' : g < ⊤) (hJ : J = -(A + Matrix.diagonal fun _ => m)) (h : IsLangevinFrom A m g.toReal (ferroLaw g 0 J 0) W φ P)
    {F H : (X → ℝ) → ℝ} (hF : MemLp F 2 (ferroLaw g 0 J 0)) (hH : MemLp H 2 (ferroLaw g 0 J 0)) (t : ℝ≥0) :
    observableCorr φ P H F t = observableCorr φ P F H t := by
  have hJs : J.IsSymm := by
    rw [hJ]
    exact (hA.add (Matrix.isSymm_diagonal _)).neg
  rw [(observableCorr_eq hA hg hg' hJ h hF hH t).2, (observableCorr_eq hA hg hg' hJ h hH hF t).2, (semigroup_properties hJs hg hg' _).2 t _ t.2, real_inner_comm]

/-- `c(t) = 𝔼[F(φ(0)) F(φ(t))]` is midpoint convex. -/
theorem observableCorr_midpoint (hA : A.IsSymm) (hg : 0 < g) (hg' : g < ⊤) (hJ : J = -(A + Matrix.diagonal fun _ => m))
    (h : IsLangevinFrom A m g.toReal (ferroLaw g 0 J 0) W φ P) {F : (X → ℝ) → ℝ} (hF : MemLp F 2 (ferroLaw g 0 J 0)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2 * observableCorr φ P F F (s + t) ≤ observableCorr φ P F F (2 * s) + observableCorr φ P F F (2 * t) := by
  have hJs : J.IsSymm := by
    rw [hJ]
    exact (hA.add (Matrix.isSymm_diagonal _)).neg
  let T := diffusionSemigroup 1 (ferroLaw g 0 J 0)
  have key {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : observableCorr φ P F F (a + b) = ⟪T a hF.toLp, T b hF.toLp⟫_ℝ := by
    have h1 := (observableCorr_eq hA hg hg' hJ h hF hF (a + b).toNNReal).2
    rw [Real.coe_toNNReal _ (add_nonneg ha hb)] at h1
    rw [h1, (semigroup_properties hJs hg hg' _).1 a b ha hb, (semigroup_properties hJs hg hg' _).2 a _ ha]
  rw [key hs ht, two_mul s, two_mul t, key hs hs, key ht ht, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h1 := norm_sub_sq_real (T s hF.toLp) (T t hF.toLp)
  have h2 := sq_nonneg ‖T s hF.toLp - T t hF.toLp‖
  linarith only [h1, h2]

end Phi44Eps.Proofs.Correlation
