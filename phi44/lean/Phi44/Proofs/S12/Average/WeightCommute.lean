module

public import Phi44.Proofs.S12.Average.WeightedKernel
public import Phi44.Proofs.S12.Average.MeanCommutator
public import Phi44.Proofs.S12.Average.WeightedUnroll
import Phi44.Proofs.S12.Average.WeightedLink
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# Weighted links on the native chain

The difference between weighting after a link and linking after a weight
has the commutator bound of paper lines 4273–4282.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.Average

/-- Apply a spatial weight to a row at its own extended level. -/
@[expose] public noncomputable def spatialWeight (Ch : ObservationChain) (e : ℕ)
    (w : TorusSite (Ch.side 0) → ℝ) (F : rowSpace Ch e) : rowSpace Ch e :=
  ⟨fun z u => (w (levelEmbed (Ch.extEllNat e) u) : ℂ) * F.1 z u, fun u => (F.2 u).const_mul _⟩

private def castSites {A B : ℕ} (h : A = B) : TorusSite A ≃ TorusSite B := by subst B; exact Equiv.refl _

private theorem castSites_apply {A B : ℕ} (h : A = B) (x : TorusSite A) :
    castSites h x = castSite h x := by subst B; rfl

private theorem cast_site_cancel {A B : ℕ} (h : A = B) (x : TorusSite B) :
    castSite h (castSite h.symm x) = x := by subst B; rfl

private theorem bound_integrable_product {X U : Type*} [MeasurableSpace X] [Fintype U]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : X → U → ℝ)
    (hA : ∀ u, Measurable (fun z => A z u)) (C : U → ℝ) (hC : ∀ u, 0 ≤ C u)
    (hbound : ∀ z u, |A z u| ≤ C u) (F : X → U → ℂ) (hF : ∀ u, MemLp (fun z => F z u) 2 μ) :
    Integrable (fun z => ∑ u, (A z u : ℂ) * F z u) μ := by
  apply integrable_finsetSum
  intro u _
  have hh : MemLp (fun z => A z u) 2 μ :=
    (memLp_const (C u)).mono (hA u).aestronglyMeasurable (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs, Real.norm_of_nonneg (hC u)] using hbound z u)
  exact (Complex.ofRealCLM.comp_memLp' hh).integrable_mul (hF u)

/-- At the spin step the link is diagonal and both weights agree
pointwise, so no commutator is created. -/
public theorem spin_weight_commute (Ch : ObservationChain) (J : Ch.LinkFamily)
    (P : rowSpace Ch 0 →+ rowSpace Ch 1)
    (hP : ∀ F s y, (P F).1 s y = Ch.linkStepExt J 0 (Nat.zero_le Ch.M)
      (fun z (_ : Unit) u => F.1 z u) s () y)
    (hJ : ∀ s z u y, u ≠ y → J 0 s z u y = 0)
    (w : TorusSite (Ch.side 0) → ℝ) (F : rowSpace Ch 0) :
    spatialWeight Ch 1 w (P F) = P (spatialWeight Ch 0 w F) := by
  classical
  ext s y
  change (w (levelEmbed (Ch.extEllNat 1) y) : ℂ) * (P F).1 s y =
    (P (spatialWeight Ch 0 w F)).1 s y
  rw [hP, hP, ObservationChain.linkStepExt, ObservationChain.linkStepExt, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (w (levelEmbed (Ch.extEllNat 1) y) : ℂ) * (∑ u, (J 0 s z u y : ℂ) * F.1 z u) =
    ∑ u, (J 0 s z u y : ℂ) * (spatialWeight Ch 0 w F).1 z u
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u = y
  · subst u
    change _ = _ * (_ * _)
    have he : w (levelEmbed (Ch.extEllNat 1) y) = w (levelEmbed (Ch.extEllNat 0) y) := by
      simp [ObservationChain.extEllNat]
    rw [he]
    exact mul_left_comm (↑(w (levelEmbed (Ch.extEllNat 0) y)) : ℂ) _ _
  · simp [hJ s z u y hu]

/-- The commutator for an arbitrary row at the block step. The ratio
(t⁴) is the scale of that step divided by the response length. -/
public theorem block_weight_commutator (hS : SchurTest.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) :
    let Ch := depthChain b Q M mass g
    ∀ j (hj : j < M), ∀ J : Ch.LinkFamily,
    ∀ (P : rowSpace Ch (j + 1) →+ rowSpace Ch (j + 2)),
    (∀ F s y, (P F).1 s y =
      Ch.linkStepExt J (j + 1) (show j + 1 ≤ Ch.M from hj) (fun z (_ : Unit) u => F.1 z u) s () y) →
    ∀ C ρ : ℝ, 0 ≤ C → 0 < ρ →
    (∀ s z u y, |J (j + 1) s z u y| ≤ C * Real.exp (-ρ *
      torusDist (castSite (Ch.side_step j hj) u) (scaleSite b y))) →
    (∀ s u y, Measurable (fun z => J (j + 1) s z u y)) →
    ∀ R t : ℝ, 0 < R → 0 < t → t ≤ 1 → Ch.extEll (j + 1) = R * t ^ 4 →
    ∀ (x : TorusSite (Ch.side 0)) (F : rowSpace Ch (j + 1)), (∀ u, Measurable (fun z => F.1 z u)) →
    let w z := max (torusDist x z / R - 1) 0 ^ 4
    let W := spatialWeight Ch (j + 1) w F
    let E := spatialWeight Ch (j + 2) w (P F) - P W
    instantaneousRowNorm Ch (j + 2) E ≤ commutatorKernelBound C ρ *
      (t ^ 3 * instantaneousRowNorm Ch (j + 1) W + t ^ 7 * instantaneousRowNorm Ch (j + 1) F) := by
  intro Ch j hj J P hP C ρ hC hρ hJ hmJ R t hR ht ht₁ hscale x F hFm w W E
  let e := j + 1
  let he : e ≤ Ch.M := hj
  let N := Ch.side (j + 1)
  let heq := Ch.side_step j hj
  let i (u : TorusSite (b * N)) : TorusSite (Ch.side 0) :=
    levelEmbed (Ch.extEllNat e) (castSite heq.symm u)
  let f (y : TorusSite N) : TorusSite (Ch.side 0) := levelEmbed (Ch.extEllNat (e + 1)) y
  have hd (u : TorusSite (b * N)) (y : TorusSite N) :
      torusDist (i u) (f y) ≤ R * (2 * t ^ 4 * torusDist u (scaleSite b y)) := by
    have hh := adjacent_weight_distance Ch j hj (castSite heq.symm u) y
    change torusDist (i u) (f y) ≤
      2 * Ch.extEll e * torusDist (castSite heq (castSite heq.symm u)) (scaleSite b y) at hh
    have hp := congrArg (fun u' => 2 * Ch.extEll e * torusDist u' (scaleSite b y))
      (cast_site_cancel heq u)
    exact hh.trans_eq (hp.trans (by rw [hscale]; ring))
  obtain ⟨K, hKn, hKr, hKc, hKD⟩ := weighted_link_kernel hC hρ ht ht₁ hR x i f hd
  let Kn : Matrix (TorusSite (Ch.extSide (e + 1))) (TorusSite (Ch.extSide e)) ℝ :=
    fun y u => K y (castSite heq u)
  let ν := Ch.extLaw (e + 1)
  let L := Ch.stepLaw e he
  let Dlt (s : TorusField (Ch.extSide (e + 1))) (z : TorusField (Ch.extSide e)) :
      Matrix (TorusSite (Ch.extSide (e + 1))) (TorusSite (Ch.extSide e)) ℝ :=
    fun y u => (w (f y) - w (levelEmbed (Ch.extEllNat e) u)) * J e s z u y
  let w₀ (u : TorusSite (Ch.extSide e)) := w (levelEmbed (Ch.extEllNat e) u)
  have hw (u : TorusSite (Ch.extSide e)) : 0 ≤ w₀ u := pow_nonneg (le_max_right _ _) _
  have hD (s : TorusField (Ch.extSide (e + 1))) (z : TorusField (Ch.extSide e))
      (y : TorusSite (Ch.extSide (e + 1))) (u : TorusSite (Ch.extSide e)) :
      |Dlt s z y u| ≤ Kn y u * (t ^ 3 * w₀ u + t ^ 7) := by
    have hh := hKD (J e s z u y) (castSite heq u) y (hJ s z u y)
    have h' : castSite heq.symm (castSite heq u) = u := cast_site_cancel heq.symm u
    change |(w (f y) - w (levelEmbed (Ch.extEllNat e) (castSite heq.symm (castSite heq u)))) * J e s z u y| ≤
      Kn y u * (t ^ 3 * w (levelEmbed (Ch.extEllNat e) (castSite heq.symm (castSite heq u))) + t ^ 7) at hh
    rw [h'] at hh
    exact hh
  have hDm (s : TorusField (Ch.extSide (e + 1))) (y : TorusSite (Ch.extSide (e + 1)))
      (u : TorusSite (Ch.extSide e)) : Measurable (fun z => Dlt s z y u) :=
    measurable_const.mul (hmJ s u y)
  obtain ⟨hL, hμ⟩ := TwoGrad.backward_step_marginal hCons b Q M mass g hg e he
  have hdom (s : TorusField (Ch.extSide (e + 1))) :
      IsProbabilityMeasure (L s) ∧ ∃ k : ℝ≥0∞, k < ∞ ∧ L s ≤ k • Ch.extLaw e := by
    have hh := hDom b Q M mass g hg e 0 (by omega) s
    have heq : Ch.stepLawUp e 1 (by change e + 1 ≤ M + 1; omega) s = L s := Measure.bind_dirac
    exact heq ▸ hh
  have hE (s : TorusField (Ch.extSide (e + 1))) (y : TorusSite (Ch.extSide (e + 1))) :
      E.1 s y = ∫ z, ∑ u, (Dlt s z y u : ℂ) * F.1 z u ∂L s := by
    let : IsProbabilityMeasure (L s) := (hdom s).1
    obtain ⟨k, hk, hs⟩ := (hdom s).2
    have hF (u : TorusSite (Ch.extSide e)) : MemLp (fun z => F.1 z u) 2 (L s) :=
      (F.2 u).of_measure_le_smul hk.ne hs
    have hFW (u : TorusSite (Ch.extSide e)) : MemLp (fun z => W.1 z u) 2 (L s) :=
      (W.2 u).of_measure_le_smul hk.ne hs
    have hJ' (z : TorusField (Ch.extSide e)) (u : TorusSite (Ch.extSide e)) : |J e s z u y| ≤ C := by
      have hh := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (show 0 ≤ torusDist (castSite heq u) (scaleSite b y) from Real.sqrt_nonneg _))
      exact (hJ s z u y).trans ((mul_le_mul_of_nonneg_left hh hC).trans_eq (mul_one C))
    have hI := bound_integrable_product (L s) (fun z u => J e s z u y) (fun u => hmJ s u y)
      (fun _ => C) (fun _ => hC) hJ' W.1 hFW
    have hII := bound_integrable_product (L s) (fun z u => Dlt s z y u) (hDm s y)
      (fun u => Kn y u * (t ^ 3 * w₀ u + t ^ 7)) (fun u => by
        dsimp only [Kn]
        exact mul_nonneg (hKn _ _) (add_nonneg (mul_nonneg (pow_nonneg ht.le _) (hw u)) (pow_nonneg ht.le _)))
      (fun z u => hD s z y u) F.1 hF
    have he := weighted_link_step Ch J e he (fun z (_ : Unit) u => F.1 z u) (fun _ u => (w₀ u : ℂ))
      (fun _ y => (w (f y) : ℂ)) s () y hI (by simpa only [Dlt, Complex.ofReal_mul, Complex.ofReal_sub] using hII)
    change (w (f y) : ℂ) * (P F).1 s y - (P W).1 s y = _
    rw [hP, hP, he]
    change Ch.linkStepExt J e (show e ≤ Ch.M from hj) (fun z (_ : Unit) u => (w₀ u : ℂ) * F.1 z u) s () y + _ -
      Ch.linkStepExt J e (show e ≤ Ch.M from hj) (fun z (_ : Unit) u => (w₀ u : ℂ) * F.1 z u) s () y = _
    rw [add_sub_cancel_left]
    simp only [Dlt, Complex.ofReal_mul, Complex.ofReal_sub]
    rfl
  have hKr' (y : TorusSite (Ch.extSide (e + 1))) : ∑ u, |Kn y u| ≤ commutatorKernelBound C ρ := by
    have hh := Fintype.sum_equiv (castSites heq) (fun u => |Kn y u|) (fun u => |K y u|)
      (fun u => by rw [castSites_apply]; rfl)
    exact hh.le.trans (hKr y)
  have hμ' : ν.bind L = Ch.extLaw e := hμ
  have hF' (u : TorusSite (Ch.extSide e)) : MemLp (fun z => F.1 z u) 2 (ν.bind L) := hμ'.symm ▸ F.2 u
  have hh := mean_commutator_le hS ν L hL (fun s => (hdom s).1)
    (fun s => hμ'.symm ▸ (hdom s).2) F.1 hFm hF' Dlt hDm Kn (fun y u => hKn y (castSite heq u))
    (commutatorKernelBound_pos hC hρ).le hKr' (fun u => hKc (castSite heq u))
    (pow_nonneg ht.le _) (pow_nonneg ht.le _) w₀ hw hD E.1 E.2 hE
  change _ ≤ _ at hh
  rw [hμ'] at hh
  exact hh

end Phi44.Proofs.Average
