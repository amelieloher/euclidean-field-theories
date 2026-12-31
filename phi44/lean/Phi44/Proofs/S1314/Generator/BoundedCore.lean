module

public import Phi44.Proofs.S1314.Generator.BoxTruncatedEquation
public import Phi44.Proofs.S1314.Generator.BoundaryL2
public import Phi44.Proofs.S1314.Generator.GeneratorApproximation
import all Phi44.Proofs.S1314.Generator.BoxAverage
import Phi44.Proofs.S1314.Generator.BoxGraphMoments

/-! The range approximation for bounded cylinders, combining lines 4495–4499. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction Topology

namespace Phi44.Proofs.Generator

/-- Bounded local tests with bounded derivatives are approximated by the range
of one minus the cylinder generator. -/
public theorem bounded_cylinder_range_approx (hwalk : WalkBounds.Stmt) {g B : ℝ} (hg : 0 < g)
    (hμ : CriticalLawWellDefined g) (hB₀ : 0 ≤ B)
    (hB : ∀ x : Site, eLpNorm (fun φ : Field => φ x) 2 (criticalLaw g) ≤ ENNReal.ofReal B)
    {n : ℕ} (sites : Fin n → Site) (f : (Fin n → ℝ) →ᵇ ℝ) (hf : ContDiff ℝ ∞ f)
    (hb : ∃ A, ∀ j ≤ 2, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Site) (F : Field → ℝ), IsBoundedSmoothCylinder F S ∧
      eLpNorm (fun φ => f (fun i => φ (sites i)) -
        (F φ - cylinderGenerator g S F φ)) 2 (criticalLaw g) < ENNReal.ofReal ε := by
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_criticalLaw
  obtain ⟨A, hA⟩ := hb
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 1 (by decide) 0)
  have hlip : LipschitzWith A.toNNReal f := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) fun x => ?_
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.coe_toNNReal _ hA₀]
    simpa only [norm_iteratedFDeriv_one] using hA 1 (by decide) x
  have htend : Tendsto (fun t : ℝ => Real.exp (-t) * ‖f‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖f‖
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨T, hT, hTail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_order.1 htend).2 _ hε₃)).exists
  let r := Finset.univ.sup fun i : Fin n => Finset.univ.sup fun j : Fin 4 => (sites i j).natAbs
  have hs (i : Fin n) : sites i ∈ box r := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have h₁ := Finset.le_sup (f := fun j : Fin 4 => (sites i j).natAbs) (Finset.mem_univ j)
    have h₂ := Finset.le_sup (f := fun i : Fin n =>
      Finset.univ.sup fun j : Fin 4 => (sites i j).natAbs) (Finset.mem_univ i)
    have h : (sites i j).natAbs ≤ r := h₁.trans h₂
    omega
  let ν (ρ : ℕ) := boxDriver (box (ρ + r))
  have hν (ρ : ℕ) : IsProbabilityMeasure (ν ρ) := inferInstanceAs (IsProbabilityMeasure (boxDriver _))
  let : ∀ ρ, IsProbabilityMeasure (ν ρ) := hν
  let τ (ρ : ℕ) (i : Fin n) : box (ρ + r) := ⟨sites i, box_mem_add (hs i) ρ⟩
  let U (ρ : ℕ) := fun x => boxTruncated (criticalMass g) g hg.le (τ ρ) (ν ρ) f x T
  let V (ρ : ℕ) := boxTest (criticalMass g) g hg.le (τ ρ) (ν ρ) f T
  let D (ρ : ℕ) (φ : Field) :=
    ∑ x ∈ box (ρ + r), (spinPartial (spinPartial (V ρ) x) x φ +
      langevinDrift (criticalMass g) g (zeroExterior (box (ρ + r)) φ) x * spinPartial (V ρ) x φ)
  have hlim : Tendsto (fun ρ => eLpNorm (D ρ - cylinderGenerator g (box (ρ + r)) (V ρ)) 2 μ) atTop (𝓝 0) :=
    box_test_boundary_vanishes hwalk μ hg.le r sites hs ν f hlip hT.le hB₀ hB
  obtain ⟨ρ, hρ⟩ := ((tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.mpr hε₃)).exists
  let S := box (ρ + r)
  have hbox := box_truncated_generator hwalk (m := criticalMass g) hg hT (τ ρ) f hf ⟨A, hA⟩
  have hUc : ContDiff ℝ 2 (U ρ) := hbox.1.1
  obtain ⟨C, hC, hbound⟩ := hbox.1.2
  obtain ⟨h₀, h₁, hd⟩ := critical_box_graph_moments S hμ C
  obtain ⟨F, hF, ha⟩ := cylinder_generator_approximation S g hUc _ hbound h₀ h₁ hd hε₃
  let E (φ : Field) :=
    Real.exp (-T) * boxAverage (criticalMass g) g hg.le (τ ρ) (ν ρ) f (spinVec S φ) T
  let R (φ : Field) := V ρ φ - cylinderGenerator g S (V ρ) φ
  have hV : V ρ = U ρ ∘ spinVec S := rfl
  have hR (φ : Field) : R φ = (U ρ) (spinVec S φ) - itoCylinderDrift S (criticalMass g) g (U ρ) φ := by
    unfold R
    rw [hV, ← ito_drift_eq_cylinderGenerator S g _ hUc]
    rfl
  have hb₀ (φ : Field) : V ρ φ - D ρ φ = f (fun i => φ (sites i)) - E φ :=
    hbox.2 φ
  have he (φ : Field) :
      f (fun i => φ (sites i)) - (F φ - cylinderGenerator g S F φ) =
        E φ - (D ρ φ - cylinderGenerator g S (V ρ) φ) -
          ((F φ - cylinderGenerator g S F φ) - R φ) := by
    simp only [R]
    linarith only [hb₀ φ]
  have hE (φ : Field) : ‖E φ‖ ≤ Real.exp (-T) * ‖f‖ := by
    rw [show E φ = _ from rfl, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (average_norm_le _ _ _ _ _ _ _ _) (Real.exp_nonneg _)
  have hMeas : AEStronglyMeasurable E μ := by
    apply Continuous.aestronglyMeasurable
    exact ((average_continuous_initial _ _ _ _ _ _ T).comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (i : Site)))).const_mul _
  have hTail' : eLpNorm E 2 μ < ENNReal.ofReal (ε / 3) := by
    refine (eLpNorm_mono_real hMeas hE).trans_lt ?_
    rw [eLpNorm_const' (μ := μ) (p := 2) (Real.exp (-T) * ‖f‖)
      (by norm_num) (by norm_num), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε₃).mpr hTail
  refine ⟨S, F, hF, ?_⟩
  simp_rw [he]
  have hneg (p q : Field → ℝ) : eLpNorm (p - q) 2 μ ≤ eLpNorm p 2 μ + eLpNorm q 2 μ := by
    rw [sub_eq_add_neg]
    exact (eLpNorm_add_le (by norm_num)).trans_eq (by rw [eLpNorm_neg])
  have ha' : eLpNorm (fun φ => (F φ - cylinderGenerator g S F φ) - R φ) 2 μ <
      ENNReal.ofReal (ε / 3) := by simpa only [hR] using ha
  change eLpNorm ((E - (D ρ - cylinderGenerator g S (V ρ))) -
    (fun φ => (F φ - cylinderGenerator g S F φ) - R φ)) 2 μ < _
  exact ((hneg (E - (D ρ - cylinderGenerator g S (V ρ)))
    (fun φ => (F φ - cylinderGenerator g S F φ) - R φ)).trans
    (add_le_add_left (hneg E (D ρ - cylinderGenerator g S (V ρ))) _)).trans_lt
    ((ENNReal.add_lt_add (ENNReal.add_lt_add hTail' hρ) ha').trans_eq (by
      rw [← ENNReal.ofReal_add hε₃.le hε₃.le, ← ENNReal.ofReal_add (by positivity) hε₃.le]
      congr 1
      ring))

end Phi44.Proofs.Generator
