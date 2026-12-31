module

public import Phi44.Proofs.S12.Transfers.Path
public import Phi44.Proofs.S12.Transfers.Posterior
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pairings against the joint law of field and transported vector

These identities justify the integrals in the conditional
Cauchy–Schwarz argument of Proposition 12.3, paper lines 4052–4068.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Transfers

variable (Ch : ObservationChain) (J : Ch.LinkFamily)
variable
  (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
  (hp : ∀ i (hi : i ≤ Ch.M) z, IsProbabilityMeasure (Ch.stepLaw i hi z))
  (hJ : ∀ i ≤ Ch.M, ∀ u v,
    Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v))
  (hDom : ∀ e d (h : e + (d + 1) ≤ Ch.M + 1) φ,
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.stepLawUp e (d + 1) h φ ≤ K • Ch.extLaw e)

include hJ hDom in
/-- The measured field marginal of the transported state. -/
public theorem vectorPath_map_field (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    (p : FieldVector Ch (e + d)) :
    (vectorPath Ch J hK hp e d h p).map Prod.fst = Ch.stepLawUp e d h p.1 := by
  ext s hs
  have hm : Measurable (s.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hs
  have hL := vectorPath_field Ch J hK hp hJ e d h p hm
  rw [condSq_eq_posterior Ch hK hDom e d h hm.aemeasurable] at hL
  rw [Measure.map_apply measurable_fst hs]
  simp only [← Set.indicator_comp_right] at hL
  change (∫⁻ q, (Prod.fst ⁻¹' s).indicator (fun _ => 1) q ∂vectorPath Ch J hK hp e d h p) = _ at hL
  simpa only [lintegral_indicator_const (measurable_fst hs), lintegral_indicator_const hs, one_mul] using hL

/-- Finite vector energy implies square integrability of each coordinate. -/
public theorem memLp_of_vectorSq {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} {v : X → I → ℂ}
    (hv : ∀ i, AEStronglyMeasurable (fun x => v x i) μ)
    (h : (∫⁻ x, vectorSq (v x) ∂μ) < ∞) (i : I) :
    MemLp (fun x => v x i) 2 μ := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := (2 : ℝ≥0∞)) (by norm_num) (by simp) (hv i)).mpr
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact (lintegral_mono fun x => Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_univ i)).trans_lt h

/-- The complex pairing is integrable when both vector energies are finite. -/
public theorem pairing_integrable {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} {v w : X → I → ℂ}
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ)
    (hw : ∀ i, MemLp (fun x => w x i) 2 μ) :
    Integrable (fun x => pairing (v x) (w x)) μ := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hi : MemLp (fun x => conj (v x i)) 2 μ := (hv i).star
  exact hi.integrable_mul (hw i)

include hJ in
/-- Moving the product to the conditional gradient gives the same pairing. -/
public theorem vectorPath_pairing (e : ℕ)
    (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
    (hG : ∀ i, Measurable (fun ψ => G ψ i))
    (hI : ∀ d (h : e + (d + 1) ≤ Ch.M + 1) φ y,
      Integrable (fun ψ => ∑ i, (J (e + d) φ ψ i y : ℂ) *
        Ch.linkUp J e d (by omega) (fun η (_ : Unit) => G η) ψ () i)
        (Ch.stepLaw (e + d) (by omega) φ)) :
    ∀ d (h : e + d ≤ Ch.M + 1) (p : FieldVector Ch (e + d)),
      Integrable (fun q => pairing q.2 (G q.1)) (vectorPath Ch J hK hp e d h p) →
      (∫ q, pairing q.2 (G q.1) ∂vectorPath Ch J hK hp e d h p) =
        pairing p.2 (Ch.linkUp J e d h (fun η (_ : Unit) => G η) p.1 ()) := by
  intro d
  induction d with
  | zero => intro h p _; rw [vectorPath, Kernel.id_apply, integral_dirac]; rfl
  | succ d ih =>
    intro h p hInt
    let U (q : FieldVector Ch e) := pairing q.2 (G q.1)
    let K := vectorPath Ch J hK hp e d (by omega : e + d ≤ Ch.M + 1)
    let L := vectorStep Ch J hK hp (e + d) (by omega : e + d ≤ Ch.M)
    let push (ψ : TorusField (Ch.extSide (e + d))) : FieldVector Ch (e + d) :=
      (ψ, act (J (e + d) p.1 ψ) p.2)
    let μ := Ch.stepLaw (e + d) (by omega) p.1
    have hpush : Measurable push := by
      refine measurable_id.prodMk (Measurable.of_eval fun i => Finset.measurable_sum _ fun y _ => ?_)
      exact (((hJ _ (by omega) i y).comp measurable_prodMk_left).complex_ofReal).mul_const (p.2 y)
    let : IsMarkovKernel K := vectorPath_markov Ch J hK hp hJ e d _
    let : IsMarkovKernel L := vectorStep_markov Ch J hK hp hJ (e + d) _
    have hmap : L p = μ.map push := vectorStep_apply Ch J hK hp hJ _ _ p
    have hcomp : Integrable U ((K ∘ₖ L) p) := hInt
    have hAE : ∀ᵐ q ∂μ.map push, Integrable U (K q) := hmap ▸ hcomp.ae_of_comp
    have hmU : AEStronglyMeasurable (fun q => ∫ r, U r ∂K q) (μ.map push) :=
      hmap ▸ hcomp.integral_comp.1
    have hU : Measurable U := by
      refine Finset.measurable_sum _ fun i _ => ?_
      exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp measurable_snd)).mul
        ((hG i).comp measurable_fst)
    have hM : MeasurableSet {q | Integrable U (K q)} := by
      have he : {q | Integrable U (K q)} = {q | (∫⁻ r, ‖U r‖ₑ ∂K q) < ∞} :=
        Set.ext fun q => ⟨fun h => hasFiniteIntegral_iff_enorm.mp h.2,
          fun h => ⟨hU.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr h⟩⟩
      rw [he]
      exact measurableSet_lt hU.enorm.lintegral_kernel measurable_const
    have hAE' : ∀ᵐ ψ ∂μ, Integrable U (K (push ψ)) := (ae_map_iff hpush.aemeasurable hM).mp hAE
    calc
      _ = ∫ q, (∫ r, U r ∂K q) ∂L p := Kernel.integral_comp hcomp
      _ = ∫ ψ, (∫ r, U r ∂K (push ψ)) ∂μ := by rw [hmap, integral_map hpush.aemeasurable hmU]
      _ = ∫ ψ, pairing (act (J (e + d) p.1 ψ) p.2)
          (Ch.linkUp J e d (by omega) (fun η (_ : Unit) => G η) ψ ()) ∂μ :=
            integral_congr_ae (hAE'.mono fun ψ hψ => ih (by omega) (push ψ) hψ)
      _ = _ := by
        have he (ψ : TorusField (Ch.extSide (e + d))) : pairing
            (act (J (e + d) p.1 ψ) p.2) (Ch.linkUp J e d (by omega) (fun η (_ : Unit) => G η) ψ ()) =
          pairing p.2 (fun y => ∑ i, (J (e + d) p.1 ψ i y : ℂ) *
            Ch.linkUp J e d (by omega) (fun η (_ : Unit) => G η) ψ () i) :=
          (pairing_transpose _ _ _).symm
        simp_rw [he]
        simp only [pairing, ObservationChain.linkUp, ObservationChain.linkStepExt]
        let V (y : TorusSite (Ch.extSide (e + (d + 1)))) (ψ : TorusField (Ch.extSide (e + d))) :=
          ∑ i, (J (e + d) p.1 ψ i y : ℂ) * Ch.linkUp J e d (by omega) (fun η (_ : Unit) => G η) ψ () i
        calc
          _ = ∑ y, ∫ ψ, conj (p.2 y) * V y ψ ∂μ :=
            integral_finsetSum _ (fun y _ => (hI d h p.1 y).const_mul (conj (p.2 y)))
          _ = _ := Finset.sum_congr rfl fun y _ => integral_const_mul _ _

end Phi44.Proofs.Transfers
