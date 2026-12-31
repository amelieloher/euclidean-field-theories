module

public import Phi44Eps.Statements.Foundations.P1a.FreeStates
public import Phi44Eps.Statements.S5.LimitStatements
public import Phi44Eps.Statements.S5.SourceStatements
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.BoxLaws
import Phi44Eps.Proofs.S5.GrowingSource.Influence
import Phi44Eps.Proofs.S5.GrowingSource.Lattice
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Growing
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Test

/-!
# Growing sources on `ℤ³`: existence, influence, continuity

Paper `paper/phi44eps.tex`, lines 1058–1060. For `R < ∞` and `χ_R < ∞` the two-point function `G_R` has all polynomial moments, so `∑_x G_R(x,z)|h(x)| < ∞` for every admissible source.
This gives the law `E_{R,h}`, and the limits of the inequalities in boxes give the four targets.

* `arbitraryFieldLattice`: Lemmas 5.5 and 5.6 on `ℤ³`.
* `sourceInfluence`: the influence of the source on the mean of a Lipschitz function.
* `sourceContinuous`: continuity in the source.
* `freeStateGrowingSource`: `E_{R,h}` is the limit of the laws in the fields `h 1_B`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace GrowingSource

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

/-- For `R < ∞` and `χ_R < ∞` the two-point function has all polynomial moments, from every site. -/
private theorem summable_pairMoment_mul_pow (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hRt : R < ⊤)
    (hχ : chiTop ε g lam R < ⊤) (a : ℝ) (p : ℕ) (z : Site) :
    Summable fun x => pairMoment (freeState g (-lam) (interactionKernel ε lam (cutKernelTop ε R)) 0) x z * (|a| * (1 + siteNorm x) ^ p) := by
  have hJ := Sources.isInteractionKernel_cut hε lam hR
  have hD : cutKernelTop ε R = cutKernel ε R.toReal := by simp [cutKernelTop, hRt.ne]
  have hm := Sources.summable_interactionKernel_mul_pow hε lam (ENNReal.toReal_pos hR.ne' hRt.ne) p
  rw [← hD] at hm
  have h1 := ((Equiv.subLeft z).summable_iff.2 (Sources.summable_twoPoint_mul_pow hgb hJ hχ hm)).mul_left (|a| * (1 + siteNorm z) ^ p)
  have hn (y : Site) : 0 ≤ siteNorm y := norm_nonneg _
  have hG0 (x : Site) := Sources.pairMoment_freeState_nonneg hgb hJ x z
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hG0 x) (by have := hn x; positivity)) (fun x => ?_) h1
  have h2 : (1 + siteNorm x) ^ p ≤ (1 + siteNorm z) ^ p * (1 + siteNorm (z - x)) ^ p := by
    have h3 := Sources.pow_weight_add_le zero_le_one p z (x - z)
    rw [add_sub_cancel, Sources.siteNorm_sub_comm x z] at h3
    simpa only [one_mul] using h3
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg a)) (hG0 x)).trans_eq ?_
  rw [Sources.pairMoment_freeState_eq hgb hJ x z]
  simp only [Function.comp_apply, Equiv.subLeft_apply]
  ring

private theorem abs_le_of_hasGrowth {a : ℝ} {p : ℕ} {h : Field} (hh : HasGrowth a p h) (x : Site) : |h x| ≤ |a| * (1 + siteNorm x) ^ p := by
  have hn : 0 ≤ siteNorm x := norm_nonneg _
  exact (hh x).trans (mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity))

/-- The law `E_{R,h}` exists for every admissible source. -/
private theorem exists_of_admissible (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {h : Field}
    (hh : AdmissibleSource ε g lam R h) : CutLawTopExists ε g lam R h := by
  have hJ := Sources.isInteractionKernel_cut hε lam hR
  refine Sources.freeStateExists_of_summable hgb hJ fun z => ?_
  rcases hh with hh | ⟨hRt, hχ, a, p, hh⟩
  · exact summable_of_hasFiniteSupport (hh.subset fun x hx hx' => hx (by simp only [hx', abs_zero, mul_zero]))
  · exact Summable.of_nonneg_of_le (fun x => mul_nonneg (Sources.pairMoment_freeState_nonneg hgb hJ x z) (abs_nonneg _))
      (fun x => mul_le_mul_of_nonneg_left (abs_le_of_hasGrowth hh x) (Sources.pairMoment_freeState_nonneg hgb hJ x z))
      (summable_pairMoment_mul_pow hε hgb hR hRt hχ a p z)

end GrowingSource

open Phi44Eps.Proofs.GrowingSource

/-- **Lemmas 5.5 and 5.6 on `ℤ³`** (lines 1058–1060). -/
theorem arbitraryFieldLattice : Phi44Eps.ArbitraryFieldLattice.Stmt := by
  intro ε hε g lam R h hgb hR hh
  have hJ := Sources.isInteractionKernel_cut hε lam hR
  have H : CutLawTopExists ε g lam R h := exists_of_admissible hε hgb hR hh
  have H₀ : CutLawTopExists ε g lam R 0 := (freeStateLimit g (-lam) _ hgb hJ).1
  exact ⟨H, Sources.hasExpMoments_freeState H, Sources.hasExpMoments_freeState H₀, freeState_positivelyCorrelated hgb hJ H, freeState_covarianceDominated hgb hJ H,
    freeState_lipschitz hgb hJ H, freeState_subgaussian hgb hJ H₀ H, freeState_thirdCumulant hgb hJ H₀ H⟩

/-- **The influence of the source** (line 1060). -/
theorem sourceInfluence : Phi44Eps.SourceInfluence.Stmt := by
  refine ⟨fun X _ g b J h h' hgb hJ F l hF => ?_, fun ε hε g lam R h h' hgb hR hh hh' s F l hF => ?_⟩
  · have hloc := isLocal_of_lipschitz hF
    exact ⟨hloc.integrable (hasExpMoments_ferroLaw hgb.1 b J h), hloc.integrable (hasExpMoments_ferroLaw hgb.1 b J h'), abs_integral_sub_le hgb hJ h h' hF⟩
  · have hJ := Sources.isInteractionKernel_cut hε lam hR
    have H := exists_of_admissible hε hgb hR hh
    have H' := exists_of_admissible hε hgb hR hh'
    have hloc := isLocal_of_lipschitz hF
    exact ⟨hloc.integrable (Sources.hasExpMoments_freeState H), hloc.integrable (Sources.hasExpMoments_freeState H'), ofReal_abs_integral_sub_le hgb hJ H H' hF⟩

/-- **Continuity in the source** (line 1060). -/
theorem sourceContinuous : Phi44Eps.SourceContinuous.Stmt := by
  intro ε hε g lam R hgb hR hRt hχ ι l hs h a p Hs hh hlim
  have hJ := Sources.isInteractionKernel_cut hε lam hR
  have hE {k : Field} (hk : HasGrowth a p k) : CutLawTopExists ε g lam R k := exists_of_admissible hε hgb hR (Or.inr ⟨hRt, hχ, a, p, hk⟩)
  exact ⟨hE hh, convergesLocally_of_dominated hgb hJ (summable_pairMoment_mul_pow hε hgb hR hRt hχ a p) (hE hh) (abs_le_of_hasGrowth hh)
    (Hs.mono fun i hi => ⟨hE hi, abs_le_of_hasGrowth hi⟩) hlim⟩

/-- **The law `E_{R,h}` for a growing source** is the limit of the laws in the fields `h 1_B` (line 1060). -/
theorem freeStateGrowingSource : Phi44Eps.FreeStateGrowingSource.Stmt := by
  intro ε g lam R hε0 hε1 hg hb hR hχ h ⟨C, k, hh⟩
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun ht => neg_pos.2 (hb ht)⟩
  have hD : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]
  have hR' : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  rw [← chiTop_ofReal ε g lam hR] at hχ
  have key := sourceContinuous ε ⟨hε0, hε1⟩ g lam (ENNReal.ofReal R) hgb hR' ENNReal.ofReal_lt_top hχ ℕ atTop
    (fun n x => if siteNorm x ≤ n then h x else 0) h C k (Eventually.of_forall fun n x => ?_) hh fun x => ?_
  · have H₀ : CutLawTopExists ε g lam (ENNReal.ofReal R) 0 :=
      (freeStateLimit g (-lam) _ hgb (Sources.isInteractionKernel_cut ⟨hε0, hε1⟩ lam hR')).1
    simp only [CutLawTopExists, cutLawTop, hD] at key H₀
    exact ⟨H₀, key.1, key.2⟩
  · change |if siteNorm x ≤ n then h x else 0| ≤ _
    split_ifs
    · exact hh x
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hh x)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (siteNorm x)] with n hn
    exact (ite_eq_left hn).symm

end Phi44Eps.Proofs
