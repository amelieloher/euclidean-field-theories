module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sanity
import Mathlib.Tactic.Linarith

/-!
# Laws and regional versions of the forecast heights

Vertices are measured using shear and time translation, and the marked lists use only the noise of
the corresponding side of the cut, as in Step 2 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The law of a fixed-endpoint height is the law of the zero-endpoint height at the same duration. -/
theorem heightLawByDuration (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (x y : Plane) :
    P.map (twoEndedHeight η d v ξ s t x y) = P.map (twoEndedHeight η d v ξ 0 (t - s) 0 0) := by
  let z : Plane := (t - s)⁻¹ • (y - x)
  have hz : (t - s) • z = y - x := by
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : t - s ≠ 0), one_smul]
  let a : Fin 1 → ℝ := fun _ => 0
  let b : Fin 1 → ℝ := fun _ => t - s
  let p : Fin 1 → Plane := fun _ => 0
  have hh := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ x z s
    1 a b p p (fun _ => by dsimp only [a, b]; linarith)).1
  have h₁ : (fun ω (k : Fin 1) => twoEndedHeight η d v ξ (a k + s) (b k + s)
      (p k + x + a k • z) (p k + x + b k • z) ω) =
      fun ω (_ : Fin 1) => twoEndedHeight η d v ξ s t x y ω := by
    funext ω k
    simp only [a, b, p, zero_add, sub_add_cancel, zero_smul, add_zero, hz, add_comm x (y - x), sub_add_cancel]
  rw [h₁] at hh
  have hF {a b : ℝ} (hab : a + 2 ≤ b) (x y : Plane) : Measurable (twoEndedHeight η d v ξ a b x y) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.1 x y
  have hleft : Measurable (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ s t x y ω) :=
    measurable_pi_iff.2 (fun _ => hF hst x y)
  have hright : Measurable (fun ω k => twoEndedHeight η d v ξ (a k) (b k) (p k) (p k) ω) :=
    measurable_pi_iff.2 (fun _ => hF (by dsimp only [a, b]; linarith) 0 0)
  have he := congrArg (Measure.map (fun f : Fin 1 → ℝ => f 0)) hh
  rw [Measure.map_map (measurable_pi_apply 0) hleft, Measure.map_map (measurable_pi_apply 0) hright]
    at he
  exact he

/-- At fixed endpoints the height has a version measurable for the noise on the enclosing slab. -/
theorem heightSlabVersion (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (x y : Plane) :
    ∃ G : Ω → ℝ, Measurable[noiseSigma ξ (timeSlab s t)] G ∧
      twoEndedHeight η d v ξ s t x y =ᵐ[P] G := by
  let I := Icc (s + 1) (t - 1)
  let R := {p : ℝ × Plane | p.1 ∈ I ∩ Icc s t ∧
    ∃ b ∈ (Set.univ : Set Plane), torusNorm ⊤ (p.2 - b) ≤ d / 8}
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
  obtain ⟨g, hg, hgν⟩ := Foundations.locality η d v ⊤ hd hv le_top Ω P ξ hξ I measurableSet_Icc
    s t (by linarith) (fun _ => Set.univ) (fun _ => isClosed_univ)
  have hsub : R ⊆ timeSlab s t := fun _ hp => ⟨hp.1.2, mem_univ _⟩
  have hgMeas : Measurable[noiseSigma ξ (timeSlab s t)] (fun ω => g ((x, y), ω)) := by
    have hgR : Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod (noiseSigma ξ R)] g :=
      hg
    refine (hgR.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (Foundations.Regional.noiseSigma_mono hsub))) le_rfl).comp ?_
    exact measurable_const.prodMk measurable_id
  refine ⟨fun ω => Real.log (g ((x, y), ω)).toReal, Real.measurable_log.comp hgMeas.ennreal_toReal, ?_⟩
  have he := hgν ν inferInstance
  rw [tubeMass_const, restrictedMass_univ] at he
  have he' : twoEndedMass η d v ξ s t x y =ᵐ[P] fun ω => g ((x, y), ω) := by
    filter_upwards [he] with ω hω
    change mass η d v ξ I s t ν ω = _
    simpa only [Kernel.const_apply, lintegral_dirac, ν] using hω
  have hconv := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise s t hst).1
  filter_upwards [he', hconv] with ω hω hω'
  rw [← hω, hω' x y, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

end KPZ.LongFlat
