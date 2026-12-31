module

public import SigmaModel.Proofs.Euclid.VectorHeat.Moments
public import SigmaModel.Statements.Euclid.Covariance
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential decay of vector heat
EuclidResponseRepresentation, P2:L2568, L2584–2586.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Entrywise consequence of the block bound. -/
theorem propagator_entry {Ω : Type} [MeasurableSpace Ω] [PseudoMetricSpace ι]
    (hp : EuclidPropagatorBound.Stmt) {γ a M : ℝ} {W : EuclidCoords ι d → ℝ}
    {B : ι → ι → ℝ} {Y : Ω → ℝ → EuclidCoords ι d} {G : EuclidPropagator Ω ι d}
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M) (hG : G.IsSolution W Y)
    (ξ : Ω) {s t : ℝ} (hst : s ≤ t) (e c : EuclidCoord ι d) :
    |G ξ t s e c| ≤ Real.exp (-γ * (t - s) / 2) := by
  have h := hp d γ a M W B Y G hW hB hG ξ s t hst e.1 c.1
    (Pi.single e.2 1) (Pi.single c.2 1)
  have hs (i : Fin d) : ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) :
      EuclideanSpace ℝ (Fin d))‖ = 1 := by
    change ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
    simp
  simp only [hs, mul_one] at h
  have hsum : (∑ k, ∑ l, (Pi.single e.2 (1 : ℝ) : Fin d → ℝ) k * G ξ t s (e.1,k) (c.1,l) *
      (Pi.single c.2 (1 : ℝ) : Fin d → ℝ) l) = G ξ t s e c := by
    rcases e with ⟨x,i⟩
    rcases c with ⟨y,j⟩
    simp [Pi.single_apply, mul_ite, ite_mul]
  rw [hsum] at h
  have hr : 0 ≤ euclidRate γ a M := le_min hB.1.le (Real.sqrt_nonneg _)
  exact h.trans (Real.exp_le_exp.mpr (by nlinarith [dist_nonneg (x := e.1) (y := c.1)]))

omit [DecidableEq ι] in
/-- Polynomial jets admit one common growth bound over finitely many components. -/
theorem vector_source_bound {f : EuclidCoords ι d → EuclidCoords ι d}
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) :
    ∃ A : ℝ, ∃ k : ℕ, 0 ≤ A ∧ ∀ z e, ‖f z e‖ ≤ A * growth z ^ k := by
  choose C k hC hk using fun e => (hf e).2 0
  simp only [norm_iteratedFDeriv_zero] at hk
  let r := ∑ e, k e
  let A := ∑ e, C e * 2 ^ k e
  refine ⟨A, r, sum_nonneg (fun e _ => mul_nonneg (hC e) (by positivity)), fun z e => ?_⟩
  have hg := growth_one_le z
  calc
    _ ≤ C e * (1 + ‖z‖) ^ k e := hk e z
    _ ≤ C e * (2 * growth z) ^ k e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (norm_le_growth z) _) (hC e)
    _ = (C e * 2 ^ k e) * growth z ^ k e := by rw [mul_pow]; ring
    _ ≤ A * growth z ^ r := by
      apply mul_le_mul
      · exact single_le_sum (f := fun i => C i * 2 ^ k i)
          (fun i _ => mul_nonneg (hC i) (by positivity)) (mem_univ e)
      · exact pow_le_pow_right₀ hg (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ e))
      · exact pow_nonneg (zero_le_one.trans hg) _
      · exact sum_nonneg fun i _ => mul_nonneg (hC i) (by positivity)

/-- The heat expectation is jointly measurable in time and initial value. -/
theorem vector_heat_measurable {N : EuclidNoise ι d} {X : EuclidFlow N}
    {W : EuclidCoords ι d → ℝ} {f : EuclidCoords ι d → EuclidCoords ι d}
    (b : ℝ) (hN : N.IsBrownian b) (hX : X.IsSolution N W)
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ c, Measurable (fun p : ℝ × EuclidCoords ι d => euclidVectorHeat N X G f p.1 p.2 c) := by
  let _ := N.space
  intro G hG c
  let H : (ℝ × EuclidCoords ι d) → N.Ω → ℝ := fun p ξ =>
    ∑ e, G (ξ,p.2) p.1 0 e c * f (X ξ p.2 p.1) e
  have hm : Measurable (Function.uncurry H) := by
    apply Finset.measurable_sum
    intro e _
    apply Measurable.mul
    · exact (measurable_pi_apply c).comp ((measurable_pi_apply e).comp
        (hG.1.comp ((measurable_snd.prodMk measurable_fst.snd).prodMk
          (measurable_fst.fst.prodMk measurable_const))))
    · exact (hf e).1.continuous.measurable.comp
        (hX.1.comp (measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst)))
  have : IsProbabilityMeasure N.law := hN.1
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Exponential decay with a polynomial majorant, valid for every initial point. -/
theorem vector_heat_decay [PseudoMetricSpace ι]
    (hi : EuclidFlowInvariant.Stmt) (hp : EuclidPropagatorBound.Stmt)
    {γ a M b : ℝ} {W : EuclidCoords ι d → ℝ} {B : ι → ι → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hB : EuclidRange W B a M) (hX : X.IsSolution N W)
    {f : EuclidCoords ι d → EuclidCoords ι d}
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
        (∀ z c t, 0 ≤ t →
          Integrable (fun ξ => ∑ e, G (ξ,z) t 0 e c * f (X ξ z t) e) N.law ∧
          ‖euclidVectorHeat N X G f t z c‖ ≤
            C * Real.exp (-γ * t / 2) * growth z ^ k) ∧
        (∀ z c, IntegrableOn (fun t => euclidVectorHeat N X G f t z c) (Set.Ioi 0)) := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro G hG
  obtain ⟨A, k, hA, hAf⟩ := vector_source_bound hf
  obtain ⟨D, hD, hmom⟩ := uniform_flow_moments hi hb hN hW hX k
  let C := (Fintype.card (EuclidCoord ι d) : ℝ) * A * D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdecay : ∀ z c t, 0 ≤ t →
      Integrable (fun ξ => ∑ e, G (ξ,z) t 0 e c * f (X ξ z t) e) N.law ∧
      ‖euclidVectorHeat N X G f t z c‖ ≤ C * Real.exp (-γ * t / 2) * growth z ^ k := by
    intro z c t ht
    obtain ⟨hm, hmb⟩ := hmom z t ht
    let F := fun ξ => ∑ e, G (ξ,z) t 0 e c * f (X ξ z t) e
    let K := (Fintype.card (EuclidCoord ι d) : ℝ) * A * Real.exp (-γ * t / 2)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hFm : Measurable F := by
      apply Finset.measurable_sum
      intro e _
      exact ((measurable_pi_apply c).comp ((measurable_pi_apply e).comp
        (hG.1.comp ((measurable_id.prodMk measurable_const).prodMk
          (measurable_const.prodMk measurable_const))))).mul
        ((hf e).1.continuous.measurable.comp
          (hX.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))))
    have hFb (ξ : N.Ω) : ‖F ξ‖ ≤ K * growth (X ξ z t) ^ k := by
      calc
        _ ≤ ∑ e, ‖G (ξ,z) t 0 e c * f (X ξ z t) e‖ := norm_sum_le _ _
        _ ≤ ∑ _e : EuclidCoord ι d, Real.exp (-γ * t / 2) *
              (A * growth (X ξ z t) ^ k) := by
          apply sum_le_sum
          intro e _
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul
            (by simpa only [sub_zero] using propagator_entry hp hW hB hG (ξ,z) ht e c)
            (hAf _ _) (norm_nonneg _) (Real.exp_nonneg _)
        _ = _ := by simp [K]; ring
    have hKi : Integrable (fun ξ => K * growth (X ξ z t) ^ k) N.law := hm.const_mul K
    have hFi : Integrable F N.law := hKi.mono' hFm.aestronglyMeasurable (ae_of_all _ hFb)
    refine ⟨hFi, ?_⟩
    change ‖∫ ξ, F ξ ∂N.law‖ ≤ _
    calc
      _ ≤ ∫ ξ, ‖F ξ‖ ∂N.law := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, K * growth (X ξ z t) ^ k ∂N.law :=
        integral_mono hFi.norm hKi hFb
      _ ≤ K * (D * growth z ^ k) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hmb hK
      _ = _ := by dsimp [K, C]; ring
  refine ⟨C, k, hC, hdecay, ?_⟩
  intro z c
  have hm := (vector_heat_measurable b hN hX hf G hG c).comp
      (measurable_id.prodMk (measurable_const (a := z)))
  apply ((integrableOn_exp_mul_Ioi (a := -γ / 2) (by linarith [hW.1]) 0).const_mul
      (C * growth z ^ k)).mono' (hm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have h := (hdecay z c t ht.le).2
  change ‖euclidVectorHeat N X G f t z c‖ ≤ C * growth z ^ k * Real.exp (-γ / 2 * t)
  rw [show -γ / 2 * t = -γ * t / 2 by ring]
  exact h.trans_eq (by ring)

end
end SigmaModel.EuclidVectorHeatTools

