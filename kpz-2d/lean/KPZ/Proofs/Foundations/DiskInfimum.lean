module

public import KPZ.Statements.Foundations.Analysis
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import KPZ.Proofs.DiskProblem.IntegrationByParts
import KPZ.Proofs.Common.DiskVariation
import KPZ.Proofs.DiskProblem.Potential

/-!
# The infimum over smooth variations equals the infimum over their closure
`Foundations.DiskInfimum` (Section 2.2).

Proof:
1. the energies of the smooth variations are the energies of the smooth jets (`core = E '' J`);
2. `diskJetEnergy` is continuous on `DiskJet`: `‖q.2‖²` is the squared norm of the gradient jet and
   `∫ w (1 + f)²` is the inner product of `W • h` and `h`, with `h = 1 + f` and `W` the bounded
   weight `w` as an element of `L^∞`, using Hölder multiplication `L^∞ • L² → L²`;
3. hence `core ⊆ full ⊆ closure core`, and bounded-below-ness and `sInf` pass to the closure.
-/

open MeasureTheory
open scoped ContDiff

namespace KPZ.Foundations

open KPZ

private instance : IsFiniteMeasure diskVolume :=
  ⟨by simpa [diskVolume] using Metric.isBounded_ball.measure_lt_top⟩

/-- The weight is bounded on the disk. -/
private lemma exists_bound (η : Mollifier) (d v : ℝ) :
    ∃ C, ∀ z ∈ Metric.ball (0 : Plane) 1, |pairPotential η d v z| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    (KPZ.DiskProblem.pairPotential_continuous η d v).continuousOn
  exact ⟨C, fun z hz => by simpa using hC z (Metric.ball_subset_closedBall hz)⟩

/-- `diskJetEnergy` is continuous on `DiskJet`. -/
private lemma continuous_diskJetEnergy (η : Mollifier) (d v : ℝ) :
    Continuous (diskJetEnergy η d v) := by
  obtain ⟨C, hC⟩ := exists_bound η d v
  have hwm : MemLp (pairPotential η d v) ⊤ diskVolume :=
    memLp_top_of_bound (KPZ.DiskProblem.pairPotential_continuous η d v).aestronglyMeasurable C (by
      filter_upwards [ae_restrict_mem (μ := volume) (Metric.isOpen_ball (x := (0 : Plane))
        (ε := 1)).measurableSet] with z hz
      simpa using hC z hz)
  let W : Lp ℝ (⊤ : ENNReal) diskVolume := hwm.toLp _
  let one : Lp ℝ 2 diskVolume := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  have hone : (one : Plane → ℝ) =ᵐ[diskVolume] fun _ => 1 := MemLp.coeFn_toLp _
  have key : ∀ q : DiskJet, diskJetEnergy η d v q =
      ‖q.2‖ ^ 2 - inner ℝ (W • (one + q.1) : Lp ℝ 2 diskVolume) (one + q.1) := by
    intro q
    have hW : (W : Plane → ℝ) =ᵐ[diskVolume] pairPotential η d v := MemLp.coeFn_toLp _
    have hS := Lp.coeFn_lpSMul W (one + q.1) (r := 2)
    have hA := Lp.coeFn_add one q.1
    have hint₁ : Integrable (fun z => ‖q.2 z‖ ^ 2) diskVolume :=
      (Lp.memLp q.2).norm.integrable_sq
    have hint₂ := L2.integrable_inner (𝕜 := ℝ) (W • (one + q.1) : Lp ℝ 2 diskVolume) (one + q.1)
    have e₁ : ∫ z, ‖q.2 z‖ ^ 2 ∂diskVolume = ‖q.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp
    have e₂ : ∀ᵐ z ∂diskVolume, pairPotential η d v z * (1 + q.1 z) ^ 2 =
        inner ℝ ((W • (one + q.1) : Lp ℝ 2 diskVolume) z) ((one + q.1 : Lp ℝ 2 diskVolume) z) := by
      filter_upwards [hW, hS, hA, hone] with z h1 h2 h3 h4
      have hh : ((one + q.1 : Lp ℝ 2 diskVolume) : Plane → ℝ) z = 1 + q.1 z := by
        rw [h3, Pi.add_apply, h4]
      have hw : ((W • (one + q.1) : Lp ℝ 2 diskVolume) : Plane → ℝ) z =
          pairPotential η d v z * (1 + q.1 z) := by
        rw [h2, Pi.smul_apply', smul_eq_mul, h1, hh]
      rw [hw, hh]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    unfold diskJetEnergy
    rw [integral_sub hint₁ (hint₂.congr (by filter_upwards [e₂] with z hz using hz.symm)),
      e₁, L2.inner_def]
    congr 1
    exact integral_congr_ae e₂
  have : diskJetEnergy η d v = fun q => ‖q.2‖ ^ 2 -
      inner ℝ (W • (one + q.1) : Lp ℝ 2 diskVolume) (one + q.1) := funext key
  rw [this]
  have hS := KPZ.continuous_weight_smul W
  have hh : Continuous fun q : DiskJet => one + q.1 := continuous_const.add continuous_fst
  exact ((continuous_norm.comp continuous_snd).pow 2).sub ((hS.comp hh).inner hh)

/-- A smooth variation and its gradient are in `L²(B_1)`. -/
private lemma memLp_of_mem {φ : Plane → ℝ} (hφ : φ ∈ smoothDiskVariations) :
    MemLp φ 2 diskVolume ∧ MemLp (gradient φ) 2 diskVolume := by
  have hc := KPZ.DiskProblem.compactSupport_diskVariation hφ
  have hcont : Continuous φ := hφ.1.continuous
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hφ.1.continuous_fderiv (by simp))
  have hgc : HasCompactSupport (gradient φ) :=
    hc.fderiv (𝕜 := ℝ) |>.comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (map_zero _)
  exact ⟨hcont.memLp_of_hasCompactSupport hc, hg.memLp_of_hasCompactSupport hgc⟩

/-- A jet `q` of `(φ, ∇φ)` has the energy of `1 + φ`. -/
private lemma energy_eq {φ : Plane → ℝ} {q : DiskJet} (η : Mollifier) (d v : ℝ)
    (h1 : (q.1 : Plane → ℝ) =ᵐ[diskVolume] φ)
    (h2 : (q.2 : Plane → Plane) =ᵐ[diskVolume] gradient φ) :
    diskJetEnergy η d v q = diskEnergy η d v (1 + φ) := by
  have hg : gradient (1 + φ) = gradient φ := by
    funext z
    have : (1 + φ : Plane → ℝ) = fun x => 1 + φ x := rfl
    simp only [gradient, this, fderiv_const_add]
  unfold diskJetEnergy diskEnergy
  rw [hg]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with z e1 e2
  simp only [e1, e2, Pi.add_apply, Pi.one_apply]

/-- Every smooth variation has a jet. -/
private lemma exists_jet {φ : Plane → ℝ} (hφ : φ ∈ smoothDiskVariations) :
    ∃ q ∈ smoothDiskJets, (q.1 : Plane → ℝ) =ᵐ[diskVolume] φ ∧
      (q.2 : Plane → Plane) =ᵐ[diskVolume] gradient φ := by
  obtain ⟨h1, h2⟩ := memLp_of_mem hφ
  exact ⟨(h1.toLp φ, h2.toLp (gradient φ)), ⟨φ, hφ, h1.coeFn_toLp, h2.coeFn_toLp⟩,
    h1.coeFn_toLp, h2.coeFn_toLp⟩

/-- **The infimum over smooth variations equals the infimum over their closure.** -/
public theorem diskInfimum : DiskInfimum.Stmt := by
  intro η d v _ core full
  have hsub : core ⊆ full := by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨q, hq, h1, h2⟩ := exists_jet hφ
    exact ⟨q, subset_closure hq, energy_eq η d v h1 h2⟩
  have hcl : full ⊆ closure core := by
    rintro _ ⟨q, hq, rfl⟩
    have : diskJetEnergy η d v q ∈ closure (diskJetEnergy η d v '' smoothDiskJets) :=
      image_closure_subset_closure_image (continuous_diskJetEnergy η d v) ⟨q, hq, rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨q, ⟨φ, hφ, h1, h2⟩, rfl⟩
    exact ⟨φ, hφ, (energy_eq η d v h1 h2).symm⟩
  have hne : core.Nonempty :=
    ⟨_, 0, ⟨contDiff_const, by simp⟩, rfl⟩
  have hbdd : BddBelow core → BddBelow full := by
    rintro ⟨b, hb⟩
    refine ⟨b, fun x hx => ?_⟩
    have : closure core ⊆ Set.Ici b := closure_minimal (fun y hy => hb hy) isClosed_Ici
    exact this (hcl hx)
  have hb : BddBelow core ↔ BddBelow full := ⟨hbdd, fun h => h.mono hsub⟩
  refine ⟨hb, ?_⟩
  by_cases h : BddBelow core
  · have hf := hb.1 h
    apply le_antisymm
    · refine le_csInf (hne.mono hsub) fun x hx => ?_
      have : closure core ⊆ Set.Ici (sInf core) :=
        closure_minimal (fun y hy => csInf_le h hy) isClosed_Ici
      exact this (hcl hx)
    · exact csInf_le_csInf hf hne hsub
  · rw [Real.sInf_of_not_bddBelow h, Real.sInf_of_not_bddBelow (fun h' => h (hb.2 h'))]

end KPZ.Foundations
