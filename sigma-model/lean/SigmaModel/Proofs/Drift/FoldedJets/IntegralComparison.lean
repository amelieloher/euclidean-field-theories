module

public import SigmaModel.Proofs.Drift.FoldedJets.CutoffDifferentiation
public import SigmaModel.Proofs.Drift.FoldedJets.CutoffLimit

/-!
# Local graph-chart comparison before cutoff removal, L2217–2236.
Two smooth affine-noise representations with equal compactly cut off
integrals have equal Gaussian integrals of their derivatives at zero.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Filter Set LiftFlatScore
open scoped Topology

noncomputable section

variable {E W V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [HasContDiffBump V]

/-- Local representations with a cutoff coordinate dominating the affine
noise coordinate. -/
structure CutoffRepresentation (r : ℕ) where
  L : ℝ → E →L[ℝ] W
  m : ℝ → W
  F : ℝ × W → ℝ
  u : ℝ × W → V
  smoothL : ContDiff ℝ r L
  smoothm : ContDiff ℝ r m
  smoothF : ContDiff ℝ r F
  smoothu : ContDiff ℝ r u
  size : ∀ t w, ‖w‖ ≤ ‖u (t,w)‖

variable {r : ℕ} (D : CutoffRepresentation (E := E) (W := W) (V := V) r)

def CutoffRepresentation.eval (t : ℝ) (z : E) : ℝ :=
  D.F (t,D.L t z + D.m t)

def CutoffRepresentation.read (t : ℝ) (z : E) : V :=
  D.u (t,D.L t z + D.m t)

def CutoffRepresentation.cut (k : ℕ) (p : ℝ × W) : ℝ :=
  cutoff k (D.u p) * D.F p

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
theorem CutoffRepresentation.cut_smooth (k : ℕ) : ContDiff ℝ r (D.cut k) :=
  ((cutoff_smooth k).comp D.smoothu).mul D.smoothF

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
theorem CutoffRepresentation.cut_zero (k : ℕ) (t : ℝ) (w : W)
    (hw : 2 * ((k+1 : ℕ) : ℝ) < ‖w‖) : D.cut k (t,w) = 0 := by
  unfold CutoffRepresentation.cut
  rw [cutoff_zero k _ (hw.le.trans (D.size t w)),zero_mul]

omit [FiniteDimensional ℝ V] in
theorem CutoffRepresentation.cut_derivative_integral (μ : Measure E)
    (hm : Integrable (fun z : E => (1+‖z‖)^r) μ) (k j : ℕ) (hj : j ≤ r) :
    iteratedDeriv j (fun t => ∫ z, cutoff k (D.read t z) * D.eval t z ∂μ) 0 =
      ∫ z, iteratedDeriv j (fun t => cutoff k (D.read t z) * D.eval t z) 0 ∂μ :=
  affine_compact_integral_derivative μ r (D.cut k) (D.cut_smooth k)
    D.L D.smoothL D.m D.smoothm (δ := 1) (by norm_num)
    (fun t w _ hw => D.cut_zero k t w hw) hm j hj

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
private theorem CutoffRepresentation.cut_measurable (μ : Measure E) (k j : ℕ) (hj : j ≤ r) :
    AEStronglyMeasurable
      (fun z => iteratedDeriv j (fun t => cutoff k (D.read t z)*D.eval t z) 0) μ := by
  let G (t : ℝ) (z : E) := D.cut k (t,D.L t z + D.m t)
  have h (z : E) : ContDiff ℝ r (G · z) := by
    have he : ContDiff ℝ r (fun t => (D.L t) z) :=
      (ContinuousLinearMap.apply ℝ W z).contDiff.comp D.smoothL
    exact (D.cut_smooth k).comp (contDiff_id.prodMk (he.add D.smoothm))
  have hm (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : AEStronglyMeasurable (G t) μ := by
    unfold G
    exact ((D.cut_smooth k).continuous.comp
      (continuous_const.prodMk ((D.L t).continuous.add continuous_const))).aestronglyMeasurable
  have h' := Bg.IteratedFDerivMeasurable.proof μ r univ G isOpen_univ hm
    (ae_of_all _ fun z => (h z).contDiffOn) 0 (mem_univ _) j hj
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  exact (continuous_eval_const _).comp_aestronglyMeasurable h'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The cutoff can be removed from each of the Gaussian coefficient
integrals, by a polynomial majorant for the uncut derivatives at zero. -/
theorem CutoffRepresentation.derivative_limit (μ : Measure E) (j p q : ℕ) (hj : j ≤ r)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ z, JetAt r (D.read · z) 0 (A*(1+‖z‖)^p))
    (hF : ∀ z, JetAt r (D.eval · z) 0 (B*(1+‖z‖)^q))
    (hμ : Integrable (fun z : E => (1+‖z‖)^(p*r+q)) μ) :
    Tendsto (fun k : ℕ => ∫ z, iteratedDeriv j (fun t => cutoff k (D.read t z)*D.eval t z) 0 ∂μ)
      atTop (𝓝 (∫ z, iteratedDeriv j (D.eval · z) 0 ∂μ)) :=
  cutoff_derivative_limit μ r j p q hj D.read D.eval hA hB hu hF
    (fun k => D.cut_measurable μ k j hj) hμ

omit [FiniteDimensional ℝ V] in
theorem CutoffRepresentation.cut_integral_smooth (μ : Measure E)
    (hm : Integrable (fun z : E => (1+‖z‖)^r) μ) (k : ℕ) :
    ContDiffAt ℝ r (fun t => ∫ z, cutoff k (D.read t z) * D.eval t z ∂μ) 0 :=
  affine_compact_integral_smooth μ r (D.cut k) (D.cut_smooth k)
    D.L D.smoothL D.m D.smoothm (δ := 1) (by norm_num)
    (fun t w _ hw => D.cut_zero k t w hw) hm

/-- Ordinary jets of two locally smooth functions agree if their right
germs agree. -/
theorem right_jet_eq {f g : ℝ → ℝ} {j : ℕ}
    (hf : ContDiffAt ℝ j f 0) (hg : ContDiffAt ℝ j g 0)
    (he : f =ᶠ[𝓝[>] (0:ℝ)] g) : iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  have hft : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
    hf.continuousAt.continuousWithinAt
  have hgt : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) :=
    hg.continuousAt.continuousWithinAt
  have h0 : f 0 = g 0 := tendsto_nhds_unique (hft.congr' he) hgt
  have hj : ({0} : Set ℝ) ∪ Ioi 0 = Ici 0 := by
    ext x
    simp only [mem_union, mem_singleton_iff, mem_Ioi, mem_Ici]
    constructor
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
    · intro h
      exact h.eq_or_lt.elim (fun h => Or.inl h.symm) Or.inr
  have he' : f =ᶠ[𝓝[Ici 0] (0:ℝ)] g := by
    rw [← hj, nhdsWithin_union, nhdsWithin_singleton, Filter.EventuallyEq,
      eventually_sup, eventually_pure]
    exact ⟨h0,he⟩
  have hu : UniqueDiffOn ℝ (Ici (0:ℝ)) := uniqueDiffOn_Ici _
  rw [← iteratedDerivWithin_eq_iteratedDeriv hu hf (mem_Ici.mpr le_rfl),
    ← iteratedDerivWithin_eq_iteratedDeriv hu hg (mem_Ici.mpr le_rfl)]
  exact he'.iteratedDerivWithin_eq h0

/-- Equality of the two cutoff integrals on a right neighbourhood,
with the value at zero supplied by continuity, gives equality of their
uncut Gaussian derivatives. -/
theorem cutoff_comparison (D' : CutoffRepresentation (E := E) (W := W) (V := V) r)
    (μ : Measure E) (j p q : ℕ) (hj : j ≤ r)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ z, JetAt r (D.read · z) 0 (A*(1+‖z‖)^p))
    (hu' : ∀ z, JetAt r (D'.read · z) 0 (A*(1+‖z‖)^p))
    (hF : ∀ z, JetAt r (D.eval · z) 0 (B*(1+‖z‖)^q))
    (hF' : ∀ z, JetAt r (D'.eval · z) 0 (B*(1+‖z‖)^q))
    (hm : Integrable (fun z : E => (1+‖z‖)^r) μ)
    (hμ : Integrable (fun z : E => (1+‖z‖)^(p*r+q)) μ)
    (he : ∀ k, (fun t => ∫ z, cutoff k (D.read t z)*D.eval t z ∂μ) =ᶠ[𝓝[>] (0:ℝ)]
      fun t => ∫ z, cutoff k (D'.read t z)*D'.eval t z ∂μ) :
    (∫ z, iteratedDeriv j (D.eval · z) 0 ∂μ) =
      ∫ z, iteratedDeriv j (D'.eval · z) 0 ∂μ := by
  have h (k : ℕ) :
      (∫ z, iteratedDeriv j (fun t => cutoff k (D.read t z)*D.eval t z) 0 ∂μ) =
        ∫ z, iteratedDeriv j (fun t => cutoff k (D'.read t z)*D'.eval t z) 0 ∂μ := by
    rw [← D.cut_derivative_integral μ hm k j hj,
      ← D'.cut_derivative_integral μ hm k j hj]
    exact right_jet_eq ((D.cut_integral_smooth μ hm k).of_le (by exact_mod_cast hj))
      ((D'.cut_integral_smooth μ hm k).of_le (by exact_mod_cast hj)) (he k)
  exact tendsto_nhds_unique (D.derivative_limit μ j p q hj hA hB hu hF hμ)
    ((D'.derivative_limit μ j p q hj hA hB hu' hF' hμ).congr (fun k => (h k).symm))

end

end SigmaModel.DriftFoldedJets
