module

public import SigmaModel.Proofs.Range.Local.AdjointSlices
public import SigmaModel.Proofs.FormCalc.Restrict.Potential
public import SigmaModel.Proofs.FormCalc.Restrict.Adjoint
import all SigmaModel.Proofs.FormCalc.Restrict.Adjoint
public import SigmaModel.Defs.Range.Local
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The divergence of a smooth form with labels in `I` is local (P2:L6536–L6541)

Let `J` contain `I` and its neighbours, and let `a` be a smooth one-form in the spins of `J` with labels
in `I`. The divergence for the conditional law given the spins off `J` contains only the derivatives
of the energy in the spins of `I`. All bonds which meet `I` lie in `J`. Hence this divergence does not
depend on the exterior spins, and it is the divergence of `a` in the ambient law.
-/

public section

open MeasureTheory

namespace SigmaModel.RangeLocal

open Bg FormCalc FormCalc.Restrict

variable {n t w : ℕ}

/-- All bonds which meet `I` lie in `J`. -/
@[expose] def BondsInside (I J : Finset (Site t w)) : Prop :=
  I ⊆ J ∧ ∀ x ∈ I, ∀ i, x + step t w i ∈ J ∧ x - step t w i ∈ J

open Classical in
theorem bondsInside_neighbours {I N : Finset (Site t w)} (hN : (N : Set (Site t w)) = exteriorNeighbours I) :
    BondsInside I (I ∪ N) := by
  refine ⟨Finset.subset_union_left, fun x hx i => ⟨?_, ?_⟩⟩
  all_goals
    rw [Finset.mem_union, or_iff_not_imp_left]
    intro h
    rw [← Finset.mem_coe, hN]
  · exact ⟨h, x, hx, i, Or.inl rfl⟩
  · exact ⟨h, x, hx, i, Or.inr (sub_add_cancel x _).symm⟩

private theorem glue_inside {J : Finset (Site t w)} (η η' : Config (Site t w) n) (u : J → Amb n)
    {x : Site t w} (hx : x ∈ J) : ambientGlue J η u x = ambientGlue J η' u x := by
  simp [ambientGlue, hx]

private theorem glue_agree {I J : Finset (Site t w)} (η : Config (Site t w) n) {u u' : J → Amb n}
    (hu : ∀ y : J, (y : Site t w) ∉ I → u y = u' y) {x : Site t w} (hx : x ∉ I) :
    ambientGlue J η u x = ambientGlue J η u' x := by
  by_cases h : x ∈ J
  · simp [ambientGlue, h, hu ⟨x, h⟩ hx]
  · simp [ambientGlue, h]

/-- The difference of the energies for two exteriors does not depend on the spins in `I`. -/
private theorem potential_difference {I J : Finset (Site t w)} (hIJ : BondsInside I J) (β : ℝ)
    (η η' : Config (Site t w) n) {u u' : J → Amb n} (hu : ∀ y : J, (y : Site t w) ∉ I → u y = u' y) :
    bondPotential β J η u - bondPotential β J η' u = bondPotential β J η u' - bondPotential β J η' u' := by
  simp only [bondPotential, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ I ∨ x + step t w i ∈ I
  · have hb : x ∈ J ∧ x + step t w i ∈ J := by
      rcases h with h | h
      · exact ⟨hIJ.1 h, (hIJ.2 x h i).1⟩
      · exact ⟨by simpa using (hIJ.2 _ h i).2, hIJ.1 h⟩
    rw [glue_inside η η' u hb.1, glue_inside η η' u hb.2, glue_inside η η' u' hb.1,
      glue_inside η η' u' hb.2, sub_self, sub_self]
  · rw [not_or] at h
    rw [glue_agree η hu h.1, glue_agree η hu h.2, glue_agree η' hu h.1, glue_agree η' hu h.2]

private theorem potential_fderiv {I J : Finset (Site t w)} (hIJ : BondsInside I J) (β : ℝ)
    (η η' : Config (Site t w) n) (q : Config J n) (x : J) (hx : (x : Site t w) ∈ I) (i : Fin n) :
    fderiv ℝ (bondPotential β J η) (ambient q) (frame q (x, i)) =
      fderiv ℝ (bondPotential β J η') (ambient q) (frame q (x, i)) := by
  have hd (ξ : Config (Site t w) n) : DifferentiableAt ℝ (bondPotential β J ξ) (ambient q) :=
    (bondPotential_smooth β J ξ).differentiable (by simp) _
  rw [← sub_eq_zero, ← sub_apply, ← fderiv_sub (hd η) (hd η'),
    ← ((hd η).sub (hd η')).lineDeriv_eq_fderiv, lineDeriv]
  have hc : (fun s : ℝ => (bondPotential β J η - bondPotential β J η') (ambient q + s • frame q (x, i))) =
      fun _ => (bondPotential β J η - bondPotential β J η') (ambient q) := by
    funext s
    refine potential_difference hIJ β η η' fun y hy => ?_
    have hyx : y ≠ x := fun h => hy (h ▸ hx)
    have h0 : frame q (x, i) y = 0 := by
      let : DecidableEq J := Classical.decEq _
      unfold frame ambFrame
      exact Pi.single_eq_of_ne (M := fun _ : J => Amb n) hyx _
    simp [h0]
  rw [hc, deriv_const]

/-- The divergence does not depend on the exterior spins. -/
theorem codiff_local {I J : Finset (Site t w)} (hIJ : BondsInside I J) (β : ℝ)
    (η η' : Config (Site t w) n) (a : Smooth ℂ J n 1)
    (ha : ∀ q (x : J) (i : Fin n), (x : Site t w) ∉ I → a.val q (fun _ => (x, i)) = 0) :
    a.codiff (bondPotential β J η) (fun _ => 1) = a.codiff (bondPotential β J η') fun _ => 1 := by
  funext q K
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (Fin.cons b K : Idx J n 1) = fun _ => b := by
    funext k
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    rfl
  by_cases h : (b.1 : Site t w) ∈ I
  · rw [potential_fderiv hIJ β η η' q b.1 h b.2]
  · rw [hb, show a.val q (fun _ => b) = 0 from ha q b.1 b.2 h, mul_zero, mul_zero]

/-- The ambient divergence of a smooth form with labels in `I`. -/
theorem smooth_divergence (hn : 0 < n) {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    {I J : Finset (Site t w)} (hIJ : BondsInside I J) (hμ : μ.bind (condUpdate β J) = μ)
    (η₀ : Config (Site t w) n) (a : Smooth ℂ J n 1)
    (ha : ∀ q (x : J) (i : Fin n), (x : Site t w) ∉ I → a.val q (fun _ => (x, i)) = 0)
    {Y : FormL2 μ} {h : FunL2 μ} (hY : Y =ᵐ[μ.prod Measure.count] rangeOneForm a)
    (hh : h =ᵐ[μ] fun q => a.codiff (bondPotential β J η₀) (fun _ => 1) (J.restrict q) fun k => k.elim0) :
    GraphAdjoint (gradGraph μ) Y h := by
  classical
  have hsupp : WaveLayer.siteMask (J : Set (Site t w)) Y = Y := by
    refine Lp.ext ?_
    filter_upwards [WaveLayer.siteMask_ae (J : Set (Site t w)) Y, hY] with z hz hz'
    rw [hz]
    by_cases hx : z.2 ∈ (J : Set (Site t w))
    · simp [hx]
    · have hx' : z.2 ∉ J := hx
      rw [ite_eq_right hx, hz']
      apply PiLp.ext
      intro i
      simp [rangeOneForm, hx']
  refine adjoint_of_slices J hn hμ hsupp ?_
  have hrestrict (η : Config (Site t w) n) (q : Config J n) : J.restrict (glue J q η) = q := by
    funext x
    exact glue_of_mem q η x.property
  filter_upwards [ConditionalWave.ae_glue hn J hμ ((Measure.ae_ae_of_ae_prod hY).mono
    fun q hq => Measure.ae_count_iff.mp hq), ConditionalWave.ae_glue hn J hμ hh] with η hη hη'
  obtain ⟨c, hc⟩ := condLaw_potential hn β J η
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => bondPotential β J η u + c) :=
    (bondPotential_smooth β J η).add contDiff_const
  have : IsFiniteMeasure (expLaw (n := n) fun u => bondPotential β J η u + c) :=
    Codifferential.finite_expLaw hU.continuous
  rw [hc] at hη hη' ⊢
  obtain ⟨hcl, -⟩ := codiff_class hU (fun _ => 1) a
  refine ⟨_, _, ?_, ?_, (SmoothFormCodiff.proof ℂ J n 0 _ hU (fun _ => 1) a).2⟩
  · have h1 := ((SmoothFormClass.proof ℂ J n 1 a fun _ => 1).2.2
      (expLaw fun u => bondPotential β J η u + c)).1
    filter_upwards [h1, hη] with q hq hq'
    rw [show (cls _ a.val).val q = _ from hq]
    congr 1
    funext K
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v (K 0).2) (hq' (K 0).1)
    change _ = Y (glue J q η, ((K 0).1 : Site t w)) (K 0).2
    rw [h2]
    have hK : K = fun _ => K 0 := funext fun k => congrArg K (Fin.fin_one_eq_zero k)
    simp only [rangeOneForm, hrestrict, Subtype.coe_eta, Subtype.prop, dite_true]
    exact congrArg (a.val q) hK
  · filter_upwards [hcl, hη'] with q hq hq'
    rw [show (cls _ (a.codiff _ _)).val q = _ from hq, codiff_shift]
    congr 1
    funext K
    rw [funArr, hq', hrestrict, codiff_local hIJ β η η₀ a ha]
    exact congrArg _ (funext fun k => k.elim0)

end SigmaModel.RangeLocal
