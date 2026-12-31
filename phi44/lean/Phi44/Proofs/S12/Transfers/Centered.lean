module

public import Phi44.Proofs.S12.Transfers.VectorEnergy

/-!
# Centered transfer Cauchy–Schwarz

The conditional square of the difference from the adjoint block sum
at paper lines 4057–4066.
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

private theorem pairing_sub_left {I : Type*} [Fintype I] (a b w : I → ℂ) :
    pairing (a - b) w = pairing a w - pairing b w := by
  simp only [pairing, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

include hK hp hJ hDom in
/-- A pointwise estimate for the centered pairing, in terms of its
uncentered Gram form and the pairing against a constant vector. -/
public theorem centered_transfer_bound (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (p : FieldVector Ch (e + (d + 1)))
    (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
    (hG : ∀ i, Measurable (fun ψ => G ψ i)) (hpG : ∀ i, MemLp (fun ψ => G ψ i) 2 (Ch.extLaw e))
    (hI : ∀ (V : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
      (∀ i, MemLp (fun ψ => V ψ i) 2 (Ch.extLaw e)) →
      ∀ n (hn : e + (n + 1) ≤ Ch.M + 1) φ y,
        Integrable (fun ψ => ∑ i, (J (e + n) φ ψ i y : ℂ) *
          Ch.linkUp J e n (by omega) (fun η (_ : Unit) => V η) ψ () i)
          (Ch.stepLaw (e + n) (by omega) φ))
    (B : Matrix (TorusSite (Ch.extSide (e + (d + 1)))) (TorusSite (Ch.extSide e)) ℝ)
    (v : TorusSite (Ch.extSide (e + (d + 1))) → ℂ)
    (hμ : IsProbabilityMeasure (Ch.extLaw e))
    {K L : ℝ} (hK₀ : 0 ≤ K) (hGram : gramC Ch J e (d + 1) h p.2 p.1 ≤ ENNReal.ofReal K)
    (hL : K + energy (act Bᵀ v) -
        2 * (pairing p.2 (Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) => act Bᵀ v) p.1 ())).re ≤ L) :
    ‖pairing p.2 (Ch.linkUp J e (d + 1) h (fun ψ (_ : Unit) => G ψ) p.1 ()) -
        pairing v (Ch.condExpUpField e (d + 1) h (fun ψ => act B (G ψ)) p.1)‖ₑ ^ 2 ≤
      ENNReal.ofReal L * Ch.condSqUp e (d + 1) h (fun ψ => vectorSq (G ψ)) p.1 := by
  let ρ := vectorPath Ch J hK hp e (d + 1) h p
  let b := act Bᵀ v
  let : IsMarkovKernel (vectorPath Ch J hK hp e (d + 1) h) :=
    vectorPath_markov Ch J hK hp hJ e (d + 1) h
  let : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (vectorPath Ch J hK hp e (d + 1) h p))
  let : IsProbabilityMeasure (Ch.extLaw e) := hμ
  let : IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h p.1) := (hDom e d h p.1).1
  have hm := vectorPath_map_field Ch J hK hp hJ hDom e (d + 1) h p
  change ρ.map Prod.fst = _ at hm
  have hq (i : TorusSite (Ch.extSide e)) : MemLp (fun q : FieldVector Ch e => q.2 i) 2 ρ := by
    refine memLp_of_vectorSq (fun i => ((measurable_pi_apply i).comp measurable_snd).aestronglyMeasurable) ?_ i
    change (∫⁻ q, vectorSq q.2 ∂vectorPath Ch J hK hp e (d + 1) h p) < ∞
    rw [vectorPath_gram Ch J hK hp hJ]
    exact hGram.trans_lt ENNReal.ofReal_lt_top
  have hVp (i : TorusSite (Ch.extSide e)) : MemLp (fun q : FieldVector Ch e => G q.1 i) 2 ρ := by
    refine (memLp_map_measure_iff (hG i).aestronglyMeasurable measurable_fst.aemeasurable).mp ?_
    rw [hm]
    exact posterior_memLp Ch hDom e d h (hpG i) p.1
  have hb (i : TorusSite (Ch.extSide e)) : MemLp (fun _ : FieldVector Ch e => b i) 2 ρ :=
    memLp_const _
  have hbq (i : TorusSite (Ch.extSide e)) : MemLp (fun q : FieldVector Ch e => (q.2 - b) i) 2 ρ :=
    (hq i).sub (hb i)
  have hGInt := pairing_integrable hq hVp
  have hBInt := pairing_integrable hq hb
  have hVInt := pairing_integrable hb hVp
  have hDiffInt := pairing_integrable hbq hVp
  have hAct (y : TorusSite (Ch.extSide (e + (d + 1)))) :
      MemLp (fun ψ => act B (G ψ) y) 2 (Ch.extLaw e) :=
    memLp_finsetSum _ fun i _ => (hpG i).const_mul _
  have hActM (y : TorusSite (Ch.extSide (e + (d + 1)))) : Measurable (fun ψ => act B (G ψ) y) :=
    Finset.measurable_sum _ fun i _ => (hG i).const_mul _
  have hBackward (y : TorusSite (Ch.extSide (e + (d + 1)))) :
      Ch.condExpUpField e (d + 1) h (fun ψ => act B (G ψ)) p.1 y =
        ∫ q : FieldVector Ch e, act B (G q.1) y ∂ρ := by
    change Ch.condExpUp e (d + 1) h (fun ψ => act B (G ψ) y) p.1 = _
    rw [condExp_eq_posterior Ch hK hDom e (d + 1) h (hAct y) p.1, ← hm]
    exact integral_map measurable_fst.aemeasurable (hActM y).aestronglyMeasurable
  have hPair : pairing v (Ch.condExpUpField e (d + 1) h (fun ψ => act B (G ψ)) p.1) =
      ∫ q : FieldVector Ch e, pairing b (G q.1) ∂ρ := by
    have he (q : FieldVector Ch e) : pairing b (G q.1) = pairing v (act B (G q.1)) := by
      exact (pairing_transpose Bᵀ v (G q.1)).symm
    simp_rw [he, pairing, hBackward, ← integral_const_mul]
    symm
    exact integral_finsetSum _ fun y _ => by
      have hi := (posterior_memLp Ch hDom e d h (hAct y) p.1).integrable (by norm_num)
      rw [← hm] at hi
      exact (hi.comp_measurable measurable_fst).const_mul _
  have hUp := vectorPath_pairing Ch J hK hp hJ e G hG (hI G hpG) (d + 1) h p hGInt
  have hCross := vectorPath_pairing Ch J hK hp hJ e (fun _ => b) (fun _ => measurable_const)
    (hI _ (fun _ => memLp_const _)) (d + 1) h p hBInt
  have hID : (∫ q : FieldVector Ch e, pairing (q.2 - b) (G q.1) ∂ρ) =
      pairing p.2 (Ch.linkUp J e (d + 1) h (fun ψ (_ : Unit) => G ψ) p.1 ()) -
        pairing v (Ch.condExpUpField e (d + 1) h (fun ψ => act B (G ψ)) p.1) := by
    simp only [pairing_sub_left]
    rw [integral_sub hGInt hVInt, ← hPair]
    exact congrArg (· - pairing v (Ch.condExpUpField e (d + 1) h (fun ψ => act B (G ψ)) p.1)) hUp
  have hEnergy : (∫ q : FieldVector Ch e, energy (q.2 - b) ∂ρ) =
      (∫ q : FieldVector Ch e, energy q.2 ∂ρ) + energy b -
        2 * (pairing p.2 (Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) => b) p.1 ())).re := by
    simp_rw [energy_sub]
    have h₀ : Integrable (fun q : FieldVector Ch e => energy q.2 + energy b) ρ :=
      (integrable_energy hq).add (integrable_const _)
    have h₁ : Integrable (fun q : FieldVector Ch e => 2 * (pairing q.2 b).re) ρ := hBInt.re.const_mul _
    rw [integral_sub h₀ h₁, integral_add (integrable_energy hq) (integrable_const _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hr : (∫ q : FieldVector Ch e, (pairing q.2 b).re ∂ρ) = _ := integral_re hBInt
    rw [hr]
    exact congrArg (fun z : ℂ => (∫ q : FieldVector Ch e, energy q.2 ∂ρ) + energy b - 2 * z.re) hCross
  have hS : (∫ q : FieldVector Ch e, energy q.2 ∂ρ) ≤ K := by
    have h := hGram
    rw [← vectorPath_gram Ch J hK hp hJ, ← integral_energy_eq hq] at h
    exact (ENNReal.ofReal_le_ofReal_iff hK₀).mp h
  have hbound : (∫⁻ q : FieldVector Ch e, vectorSq (q.2 - b) ∂ρ) ≤ ENNReal.ofReal L := by
    rw [← integral_energy_eq hbq]
    apply ENNReal.ofReal_le_ofReal
    rw [hEnergy]
    exact (sub_le_sub_right (add_le_add_left hS _) _).trans hL
  have hNm : Measurable (fun q : FieldVector Ch e => vectorSq (q.2 - b)) := by
    simp_rw [vectorSq_energy]
    exact (measurable_energy fun i => ((measurable_pi_apply i).comp measurable_snd).sub_const _).ennreal_ofReal
  have hN : Measurable (fun ψ => vectorSq (G ψ)) :=
    Finset.measurable_sum _ fun i _ => (hG i).enorm.pow_const _
  have hfield := vectorPath_field Ch J hK hp hJ e (d + 1) h p hN
  rw [← hID, ← hfield]
  exact (integral_sq_le ρ _ hDiffInt hNm.aemeasurable (hN.comp measurable_fst).aemeasurable
    (ae_of_all _ fun q => pairing_sq_le _ _)).trans (mul_le_mul_left hbound _)

end Phi44.Proofs.Transfers
