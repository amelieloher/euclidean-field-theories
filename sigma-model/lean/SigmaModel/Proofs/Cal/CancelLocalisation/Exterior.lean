module

public import SigmaModel.Proofs.Cal.ResidualAgreement.Stage
public import SigmaModel.Proofs.Cal.PinnedKernel.Proof
import SigmaModel.Proofs.Cal.ResidualAgreement.Compare
import SigmaModel.Proofs.Cal.ReverseMGF.Variation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The residual mean and a pinned mean of a local function, P2:L4898–4912 (for
`CalCancelLocalisation`)

A bounded function of the fine spins above a set of blocks has nearly the same mean under
the residual field and under the field pinned at the centres away from a larger set.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Cal

/-- Means of a bounded vector function differ by twice its bound times the distance of the
laws of what it reads. -/
theorem norm_integral_sub_le_of_read {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {read : Ω → Ω'} (hread : Measurable read) {G : Ω' → E} (hG : Measurable G)
    {M e : ℝ} (hM : 0 < M) (hb : ∀ u, ‖G u‖ ≤ M)
    (htv : (Bg.tv (μ.map read) (ν.map read)).toReal ≤ e) :
    ‖(∫ ω, G (read ω) ∂μ) - ∫ ω, G (read ω) ∂ν‖ ≤ 2*M*e := by
  have hint (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      Integrable (fun ω => G (read ω)) ρ :=
    Integrable.of_bound (hG.comp hread).aestronglyMeasurable M (ae_of_all _ fun ω => hb _)
  obtain ⟨L, hL, hLv⟩ := exists_dual_vector'' ℝ
    ((∫ ω, G (read ω) ∂μ) - ∫ ω, G (read ω) ∂ν)
  have hbound : ∀ u, |L (G u) / M| ≤ 1 := fun u => by
    rw [abs_div, abs_of_pos hM, div_le_one hM, ← Real.norm_eq_abs]
    refine (L.le_opNorm _).trans ?_
    exact (mul_le_mul hL (hb u) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hm : Measurable fun u => L (G u) / M := (L.continuous.measurable.comp hG).div_const M
  have h1 : IsProbabilityMeasure (μ.map read) :=
    (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure (ν.map read) :=
    (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).2 inferInstance
  have h := CalReverseMGF.abs_integral_sub_le_tv (μ.map read) (ν.map read) _ hm hbound
  rw [integral_map hread.aemeasurable hm.aestronglyMeasurable,
    integral_map hread.aemeasurable hm.aestronglyMeasurable, integral_div, integral_div,
    L.integral_comp_comm (hint μ), L.integral_comp_comm (hint ν), ← sub_div, ← map_sub,
    hLv, abs_div, abs_of_pos hM, RCLike.ofReal_real_eq_id, id_eq, abs_norm,
    div_le_iff₀ hM] at h
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left htv (show 0 ≤ 2*M by positivity)
  linarith

/-- The residual mean of a local function against the mean pinned at the centres. -/
theorem residual_pinned (r : Rules) (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
      ∀ (i : Fin s.J) (V : Level s true i.succ), V ∈ levelSupport D r.t true i.succ →
      ∀ (A B : Finset (s.grid hs true i).Y) (e : ℝ), 0 ≤ e →
      (∀ a a', pinnedAdmissible B r.t ((D.laws true).centres i) V a →
        pinnedAdmissible B r.t ((D.laws true).centres i) V a' →
        let read := fun (q : Level s true i.castSucc) (x : freeSites (s.grid hs true i) A) =>
          q x.val
        (Bg.tv ((pinned D r i B V a).map read)
          ((pinned D r i B V a').map read)).toReal ≤ e) →
      let a₀ := fun x : fixedSites (s.grid hs true i) B => (D.laws true).centres i V x.val
      IsProbabilityMeasure (pinned D r i B V a₀) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
        (G : Level s true i.castSucc → E) (M : ℝ), Measurable G → 0 < M → (∀ q, ‖G q‖ ≤ M) →
        (∀ q q', (∀ x ∈ freeSites (s.grid hs true i) A, q x = q' x) → G q = G q') →
        ‖(∫ q, G q ∂Cal.residual D r i V) - ∫ q, G q ∂pinned D r i B V a₀‖ ≤ 2*M*e := by
  obtain ⟨H₀, hH₀, hker⟩ := CalPinnedKernel.proof r hr
  refine ⟨H₀, hH₀, fun s hs D hH hD i V hV A B e he hE => ?_⟩
  intro a₀
  have S := CalResidualAgreement.stageFacts (D := D) hr hD i
  obtain ⟨K, hK, hKV⟩ := hker s hs D hH hD i B
  obtain ⟨hfib, hdis⟩ := hKV V hV
  have hσ : 0 ≤ r.t.σ := hr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1.le
  have ha₀ : pinnedAdmissible B r.t ((D.laws true).centres i) V a₀ := fun x => by
    simp only [a₀, sub_self, norm_zero]
    positivity
  have hprob : IsProbabilityMeasure (pinned D r i B V a₀) := by
    rw [← (hfib a₀ ha₀).2.2]
    exact hK.isProbabilityMeasure _
  refine ⟨hprob, fun E _ _ _ _ _ _ G M hG hM hb hloc => ?_⟩
  have htv := (CalResidualAgreement.exterior_fibre S hV K hfib hdis hσ he hE).2
  have hν := (S.residual V hV).1
  obtain ⟨q₀⟩ := nonempty_of_isProbabilityMeasure (Cal.residual D r i V)
  let read := fun (q : Level s true i.castSucc) (x : freeSites (s.grid hs true i) A) => q x.val
  let fill := fun u : Config (freeSites (s.grid hs true i) A) s.n =>
    pinnedFill (g := s.grid hs true i) A u (fun x => q₀ x.val)
  have hfill : Measurable fill := by
    refine Measurable.of_eval fun x => ?_
    simp only [fill, pinnedFill]
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hread : Measurable read := Measurable.of_eval fun x => measurable_pi_apply _
  have hGf : ∀ q, G (fill (read q)) = G q := fun q => by
    refine hloc _ _ fun x hx => ?_
    simp only [fill, read, pinnedFill]
    exact dite_eq_left hx
  have h := norm_integral_sub_le_of_read (μ := Cal.residual D r i V)
    (ν := pinned D r i B V a₀) hread (G := fun u => G (fill u)) (hG.comp hfill) hM
    (fun u => hb _) (ENNReal.toReal_le_of_le_ofReal he htv)
  simp only [hGf] at h
  exact h

end SigmaModel.CalCancelLocalisation
