module

public import Phi44Eps.Statements.Foundations.P1a.FreeStates
public import Phi44Eps.Statements.S5.SourceStatements
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S5.Sources.Growing
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Symmetric
import Phi44Eps.Proofs.S5.Sources.Test

/-!
# Laws with a source

Paper `paper/phi44eps.tex`, lines 1058–1060 and 2820. The targets `spinFlip`, `freeStateFiniteSource` and `sourceWeight`. For a source of polynomial growth, `R < ∞` and `χ_R < ∞`,
the law `E_{R,h}` exists because `G_R` has polynomial moments (`exists_growingSource`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

/-- **For a source of finite support the free state with the source is the free state with the weight `e^{⟨h,φ⟩}`** (line 1058). -/
theorem freeStateFiniteSource : Phi44Eps.FreeStateFiniteSource.Stmt := fun g b J hg hb hJ hJ0 hJs h hh => by
  have H := freeStateExistence g b J hg hb hJ hJ0 hJs 0 le_rfl
  have key := Sources.freeState_add_source hg H hh
  have e : (fun _ : Site => (0 : ℝ)) + h = h := zero_add h
  rw [e] at key
  exact ⟨H, key⟩

/-- **Symmetry** under `φ ↦ -φ` (line 2820). -/
theorem spinFlip : Phi44Eps.SpinFlip.Stmt :=
  ⟨fun _ _ _ b J h hgb _ => Sources.ferroLaw_map_neg hgb.1 b J h,
    fun g b J hgb hJ => Sources.freeState_map_neg hgb.1 (freeStateLimit g b J hgb hJ).1⟩

/-- The law with a source of polynomial growth exists, for `R < ∞` and `χ_R < ∞` (line 1060). -/
private theorem exists_growingSource {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} (hgb : IsFerroParam g (-lam))
    (hR : 0 < R) (hRt : R < ⊤) (hχ : chiTop ε g lam R < ⊤) {h : Field} {a : ℝ} {p : ℕ} (hh : HasGrowth a p h) : CutLawTopExists ε g lam R h := by
  have hJ := Sources.isInteractionKernel_cut hε lam hR
  have hD : cutKernelTop ε R = cutKernel ε R.toReal := by simp [cutKernelTop, hRt.ne]
  have hm := Sources.summable_interactionKernel_mul_pow hε lam (ENNReal.toReal_pos hR.ne' hRt.ne) p
  rw [← hD] at hm
  have hG := Sources.summable_twoPoint_mul_pow hgb hJ hχ hm
  refine Sources.freeStateExists_of_summable hgb hJ fun z => ?_
  have h1 := ((Equiv.subLeft z).summable_iff.2 hG).mul_left (|a| * (1 + siteNorm z) ^ p)
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (Sources.pairMoment_freeState_nonneg hgb hJ x z) (abs_nonneg _)) (fun x => ?_) h1
  have hG0 := Sources.pairMoment_freeState_nonneg hgb hJ x z
  have hn (y : Site) : 0 ≤ siteNorm y := norm_nonneg _
  have h2 : (1 + siteNorm x) ^ p ≤ (1 + siteNorm z) ^ p * (1 + siteNorm (z - x)) ^ p := by
    have h3 := Sources.pow_weight_add_le zero_le_one p z (x - z)
    rw [add_sub_cancel, Sources.siteNorm_sub_comm x z] at h3
    simpa only [one_mul] using h3
  have h4 : |h x| ≤ |a| * ((1 + siteNorm z) ^ p * (1 + siteNorm (z - x)) ^ p) := by
    refine (hh x).trans (mul_le_mul (le_abs_self a) h2 ?_ (abs_nonneg a))
    have := hn x
    positivity
  calc _ ≤ pairMoment (freeState g (-lam) (interactionKernel ε lam (cutKernelTop ε R)) 0) x z *
        (|a| * ((1 + siteNorm z) ^ p * (1 + siteNorm (z - x)) ^ p)) := mul_le_mul_of_nonneg_left h4 hG0
    _ = _ := by
      rw [Sources.pairMoment_freeState_eq hgb hJ x z]
      simp only [Function.comp_apply, Equiv.subLeft_apply]
      ring

/-- **A change of the source is a weight** (lines 1058 and 2822). -/
theorem sourceWeight : Phi44Eps.SourceWeight.Stmt := by
  refine ⟨fun _ _ _ b J h q hgb _ => Sources.ferroLaw_add_source hgb.1 b J h q, fun ε hε g lam R h q hgb hR hh hq => ?_⟩
  have H : CutLawTopExists ε g lam R h := by
    rcases hh with hh | ⟨hRt, hχ, a, p, hh⟩
    · obtain ⟨hJ, hJ0, hJs⟩ := Sources.isInteractionKernel_cut hε lam hR
      exact (freeStateFiniteSource g (-lam) _ hgb.1 hgb.2 hJ hJ0 hJs h hh).2.1
    · exact exists_growingSource hε hgb hR hRt hχ hh
  exact ⟨H, Sources.freeState_add_source hgb.1 H hq⟩

end Phi44Eps.Proofs
