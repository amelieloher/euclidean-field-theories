module

public import KPZ.Statements.Foundations.Killing
public import KPZ.Statements.Foundations.Interpolation
public import KPZ.Statements.Foundations.FlowMass
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Killing.Kernel
import KPZ.Proofs.Foundations.Flow.Killing.Cell
import KPZ.Proofs.Foundations.FeynmanKac.Duhamel
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Foundations.Flow.Killing.Transfer
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import KPZ.Proofs.Foundations.Flow.Killing.Start
import KPZ.Proofs.Foundations.Flow.Killing.Readout
import KPZ.Proofs.Foundations.Flow.Killing.Interpolate

/-!
# The attracted transfer and killing bounds

The mild equation follows from the torus Duhamel expansion of (5.1),
Section 5.1. The three fixed-time identities and inequalities
use the path-space interpolation calculus for the proof of Lemma 5.8.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

public theorem killingBound_of (h1 : Interpolation.Stmt) (h2 : FlowMass.Stmt)
    (h3 : FlowBasic.Stmt) : KillingBound.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ h hh s T hs hT
  rcases hT.eq_or_lt with rfl | hT
  · have he (ω : Ω) : flow η d v ξ 0 0 h ω = h := by
      have hr : evolve η d v ξ 0 0 h ω = h := by
        funext y
        rw [evolve, ite_eq_right (lt_irrefl _)]
      rw [flow, hr]
      exact ContinuousMap.ext (congrFun (toHeight_of_continuous h.continuous))
    simp only [he, intervalIntegral.integral_same, add_zero, sub_zero, valueAlong,
      sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, attractedTransfer, lt_irrefl, ite_false,
      integrable_const, integral_const, probReal_univ, smul_eq_mul, one_mul, le_refl,
      implies_true, and_true]
  let S := s+T
  let μ := Killing.initialBridge S h
  let m := fun t ω => maximiser (S-t) (flow η d v ξ 0 t h ω) 0
  let Y := fun ω => valueAlong η d v ξ S T h 0 ω
  let I := fun ω => ∫ t in (0 : ℝ)..T, pairing η d v l (m t ω) (m t ω)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hTS : T < S := by dsimp only [S]; linarith
  let := Killing.initialBridge_probability (add_pos hs hT) hl hlt hh
  have hread {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (p : ℝ) :
      (fun ω => killing η d v ξ (fun _ : Fin 1 => μ) (fun _ => p*(p-1)/2) T ω *
          (massAt η d v ξ T μ ω ^ p) *
          testAt η d v ξ T (Measure.pi fun _ : Fin n => μ) (Killing.tailTest η d v l T f T) ω)
        =ᵐ[P] (fun ω => Real.exp ((p+n) * Y ω - (p*(p-1)/2) * I ω) *
          ∫ X, f X ∂Measure.pi (fun _ : Fin n => m T ω)) := by
    filter_upwards [Killing.flow_readout h2 h3 hd hv hdl hlt hξ hT hTS hh hf] with ω hω
    rw [hω.1, hω.2.1, hω.2.2, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  constructor
  · intro n f hf hMb hfp
    obtain ⟨M, hM⟩ := hMb
    let start := ∫ Z, attractedTransfer η d v l s S f Z
      ∂Measure.pi (fun _ : Fin n => maximiser S h 0)
    have hstart : (∫ X, Killing.tailTest η d v l T f 0 X
        ∂Measure.pi (fun _ : Fin n => μ)) = start :=
      Killing.start_readout hd hv hdl hlt hs hT hh hf hfp hM
    have H₁ := Killing.interpolate_tail (η := η) h1 hd hv hdl hξ.toIsWhiteNoise μ hT.le hf hM (-(n : ℝ))
    have H₂ := Killing.interpolate_tail (η := η) h1 hd hv hdl hξ.toIsWhiteNoise μ hT.le hf hM 0
    have he₁ := hread hf (-(n : ℝ))
    have he₂ := hread hf 0
    have harg₁ (ω : Ω) :
        (-(n : ℝ)+n) * Y ω - (-(n : ℝ)* (-(n : ℝ)-1)/2) * I ω =
          -(n*(n+1)/2*I ω) := by ring
    have harg₂ (ω : Ω) :
        (0+(n : ℝ)) * Y ω - (0*(0-1)/2) * I ω = n * Y ω := by ring
    simp_rw [harg₁] at he₁
    simp_rw [harg₂] at he₂
    refine ⟨⟨H₁.1.congr he₁, ?_⟩, H₂.1.congr he₂, ?_⟩
    · intro hf₀
      calc
        _ = _ := integral_congr_ae he₁.symm
        _ ≤ _ := (H₁.2.2 (neg_nonpos.mpr (Nat.cast_nonneg n)) hf₀).trans_eq hstart
    · exact (integral_congr_ae he₂.symm).trans ((H₂.2.1 (Or.inl rfl)).trans hstart)
  · intro a
    let f : (Fin 0 → Plane) → ℝ := fun _ => 1
    have hf : Measurable f := measurable_const
    have H := Killing.interpolate_tail (η := η) h1 hd hv hdl hξ.toIsWhiteNoise μ hT.le hf
      (M := 1) (fun _ => by simp [f]) (-a)
    have htail (X : Fin 0 → Path) : Killing.tailTest η d v l T f 0 X = 1 := by
      simp [Killing.tailTest, pairSumPotential, f]
    have hstart : (∫ X, Killing.tailTest η d v l T f 0 X
        ∂Measure.pi (fun _ : Fin 0 => μ)) = 1 := by
      simp only [htail, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have he := hread hf (-a)
    have harg (ω : Ω) : (-a + ((0 : ℕ) : ℝ)) * Y ω - (-a * (-a-1)/2) * I ω =
        -(a * Y ω) - a * (a+1)/2 * I ω := by push_cast; ring
    have hu (ω : Ω) : (Measure.pi fun _ : Fin 0 => m T ω).real univ = 1 := by
      let : ∀ i : Fin 0, IsProbabilityMeasure (m T ω) := fun i => Fin.elim0 i
      exact probReal_univ
    simp only [harg, f, integral_const, smul_eq_mul, mul_one, hu] at he
    exact ⟨H.1.congr he, (integral_congr_ae he.symm).trans ((H.2.1 (Or.inr rfl)).trans hstart)⟩

end KPZ.Foundations
