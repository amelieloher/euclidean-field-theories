module

public import Phi44.Proofs.S12.Bochner.Tests
import Phi44.Proofs.S12.OneForm.Smooth

/-! Closedness of the distributional gradient in weighted L². -/

public section

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace Phi44.Proofs.Bochner

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem test_limit {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    {a : (X → ℝ) → ℂ} {aN : ℕ → (X → ℝ) → ℂ}
    {ha : MemLp a 2 (gibbsLaw H)} {haN : ∀ n, MemLp (aN n) 2 (gibbsLaw H)}
    (ht : Tendsto (fun n => (haN n).toLp (aN n)) atTop (𝓝 (ha.toLp a)))
    {p : (X → ℝ) → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p) :
    Tendsto (fun n => ∫ z, p z • aN n z) atTop (𝓝 (∫ z, p z • a z)) := by
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  let t : (X → ℝ) → ℂ := fun z => ((Real.exp (H z) * p z : ℝ) : ℂ)
  have htS : Continuous t := Complex.continuous_ofReal.comp (hH.rexp.mul hp)
  have htc : HasCompactSupport t := hpc.mul_left.comp_left Complex.ofReal_zero
  have htL : MemLp t 2 (gibbsLaw H) := htS.memLp_of_hasCompactSupport htc
  have hl := tendstoIntegralInner (fun _ : ℕ => htL) haN htL ha tendsto_const_nhds ht
  simp only [t, Complex.conj_ofReal, ← Complex.real_smul, testChangeMeasure] at hl
  have hc : (∫ z, Real.exp (-H z)) ≠ 0 := hd.2.ne'
  have h := hl.const_smul (∫ z, Real.exp (-H z))
  simpa only [smul_smul, mul_inv_cancel₀ hc, one_smul] using h

/-- Weak derivatives pass to the limit under strong L² convergence of the functions and their gradients. -/
theorem weakGrad_closed {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    {a : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    {aN : ℕ → (X → ℝ) → ℂ} {GN : ℕ → (X → ℝ) → X → ℂ}
    (ha : MemLp a 2 (gibbsLaw H)) (hG : ∀ i, MemLp (fun z => G z i) 2 (gibbsLaw H))
    (hN : ∀ n, IsWeakGrad (gibbsLaw H) (aN n) (GN n))
    (ht : Tendsto (fun n => (hN n).1.toLp (aN n)) atTop (𝓝 (ha.toLp a)))
    (htG : ∀ i, Tendsto (fun n => ((hN n).2.1 i).toLp (fun z => GN n z i)) atTop
      (𝓝 ((hG i).toLp (fun z => G z i)))) :
    IsWeakGrad (gibbsLaw H) a G := by
  refine ⟨ha, hG, ?_⟩
  intro ψ hψ hψc i
  have hψd := smoothPartial hψ i
  have hψdc := compactPartial hψc i
  have h₁ := testIntegrable (locallyIntegrableGibbs hH hd ha) hψd.continuous hψdc
  have h₂ := testIntegrable (locallyIntegrableGibbs hH hd (hG i)) hψ.continuous hψc
  have hi := test_limit hH hd ht hψd.continuous hψdc
  have hj := (test_limit hH hd (htG i) hψ.continuous hψc).neg
  have he (n : ℕ) : (∫ z, partialAt ψ i z • aN n z) = -(∫ z, ψ z • GN n z i) := by
    simpa only [Complex.real_smul, mul_comm ((partialAt ψ i _ : ℝ) : ℂ), mul_comm ((ψ _ : ℝ) : ℂ)]
      using ((hN n).2.2 ψ hψ hψc i).2.2
  have hz := tendsto_nhds_unique hi (hj.congr fun n => (he n).symm)
  simp only [Complex.real_smul, mul_comm ((partialAt ψ i _ : ℝ) : ℂ), mul_comm ((ψ _ : ℝ) : ℂ)]
    at h₁ h₂ hz
  exact ⟨h₁, h₂, hz⟩

end Phi44.Proofs.Bochner
