module

public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Defs.P1a.Thermodynamics
import Phi44Eps.Proofs.S1314.LeeYang.Main
import Phi44Eps.Proofs.S1314.Magnetisation.TorusSums
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S7.Start.Sums
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The mean in a uniform field on `ℤ³`, up to the sixth cumulant

Paper `paper/phi44eps.tex`, lines 4685–4689: "As the side of the torus tends to infinity" the sums of the cumulants converge, by Lemma 5.8(ii). A cumulant on the torus is one of a law of fields
on `ℤ³` that vanish outside the cube.

* `tendsto_torus_cumulants`: `∑ V_n(0,x₂,…,x_{2n})` on the tori converges to the sum on `ℤ³`.
* `mean_bounds`: `h(χ_R - h²V₄/6) ≤ M_R(λ,h) ≤ h(χ_R - h²V₄/6 + h⁴V₆/120)`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CutMagnetisation

private theorem rep_zero {N : ℕ} [NeZero N] : torusRep (0 : TorusSite N) = 0 := by
  have h : InTorusCube N 0 := FiniteSet.inTorusCube_of_lt fun k => by
    have := NeZero.pos N
    simp only [Pi.zero_apply, abs_zero, mul_zero]
    exact_mod_cast this
  rwa [InTorusCube, FiniteSet.torusProj_zero] at h

/-- The sum over the families in the cube is the sum over the families on the torus. -/
private theorem hasSum_torus_cumulants {N : ℕ} [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (m : ℕ) :
    HasSum (fun x : PinnedFamily Site m => signedCumulant (torusFieldLaw N ε g lam R 0) x.1)
      (∑ x : PinnedFamily (TorusSite N) m, signedCumulant (torusCutLawTop N ε g lam R 0) x.1) := by
  let F : PinnedFamily (TorusSite N) m → PinnedFamily Site m := fun x => ⟨fun i => torusRep (x.1 i), fun i hi => (congrArg torusRep (x.2 i hi)).trans rep_zero⟩
  have hF : Function.Injective F := fun x y h => Subtype.ext (funext fun i => FiniteSet.torusRep_injective (congrFun (congrArg Subtype.val h) i))
  have h0 (x : PinnedFamily Site m) (hx : x ∉ Set.range F) : signedCumulant (torusFieldLaw N ε g lam R 0) x.1 = 0 := by
    by_cases hc : ∀ j, InTorusCube N (x.1 j)
    · exact absurd ⟨⟨fun i => torusProj N (x.1 i), fun i hi => (congrArg (torusProj N) (x.2 i hi)).trans FiniteSet.torusProj_zero⟩, Subtype.ext (funext hc)⟩ hx
    · obtain ⟨j, hj⟩ := not_forall.1 hc
      exact Limits.signedCumulant_torusFieldLaw_of_notMem hj
  refine (hF.hasSum_iff h0).1 ((hasSum_fintype _).congr_fun fun x => ?_)
  have h1 := Limits.signedCumulant_torusFieldLaw (N := N) (ε := ε) (g := g) (lam := lam) (R := R) (x := (F x).1) fun j => by
    simp only [F, InTorusCube, torusProj_torusRep]
  simp only [F, torusProj_torusRep] at h1
  exact h1

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem paramsConverge_const (hp : IsFlowParam ε g lam) (hR : 0 < R) :
    ParamsConverge atTop (fun _ : ℕ+ => ε) (fun _ => g) (fun _ => lam) (fun _ => ENNReal.ofReal R) ε g lam (ENNReal.ofReal R) := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hR' := ENNReal.ofReal_pos.2 hR
  exact ⟨.of_forall fun _ => ⟨hε, hp.2.2, hR'⟩, ⟨hε, hp.2.2, hR'⟩, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_const_nhds,
    fun hg => by simpa only [hg, ite_true] using tendsto_const_nhds⟩

/-- The sums of the cumulants on the tori converge. -/
theorem tendsto_torus_cumulants (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ+ => ∑ x : PinnedFamily (TorusSite N) (2 * n), signedCumulant (torusCutLawTop N ε g lam (ENNReal.ofReal R) 0) x.1) atTop
      (𝓝 (∑' x : PinnedFamily Site (2 * n), signedCumulant (cutLaw ε g lam R 0) x.1)) := by
  obtain ⟨hV, c', hc', hs'⟩ := (shapeSeries ε g lam R hp hR hχ).shape n hn
  have hs : Summable fun x : PinnedFamily Site (2 * n) => signedCumulant (cutLaw ε g lam R 0) x.1 :=
    Summable.of_nonneg_of_le (fun x => hV x.1) (fun x => le_mul_of_one_le_right (hV x.1) (Real.one_le_exp (mul_nonneg hc'.le (FixedLength.familyNorm_nonneg _)))) hs'
  rw [← chiTop_ofReal ε g lam hR] at hχ
  obtain ⟨c, hc, H⟩ := (freeLawLimitsParameters ε g lam _ hχ).2 ENNReal.ofReal_lt_top n hn
  have h1 := (H _ _ _ _ _ _ (paramsConverge_const hp hR)).2 (fun N => (N : ℕ)) tendsto_PNat_val_atTop_atTop
  rw [cutLawTop_ofReal ε g lam hR] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun N =>
    ENNReal.tsum_le_tsum fun x : PinnedFamily Site (2 * n) => le_mul_of_one_le_right' (a := ENNReal.ofReal
      |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal R) 0) x.1 - signedCumulant (cutLaw ε g lam R 0) x.1|)
      (ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hc.le (FixedLength.familyNorm_nonneg x.1)))))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h2)
  have ht := hasSum_torus_cumulants (N := N) ε g lam (ENNReal.ofReal R) (2 * n)
  have hd := (ht.summable.sub hs).abs
  rw [← ht.tsum_eq, ← ht.summable.tsum_sub hs, Function.comp_apply, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hd,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => abs_nonneg _)]
  exact norm_tsum_le_tsum_norm hd

/-- The susceptibilities on the tori converge. -/
private theorem tendsto_torus_chi (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    Tendsto (fun N : ℕ+ => ∑ x, twoPoint (torusCutLawTop N ε g lam (ENNReal.ofReal R) 0) x) atTop (𝓝 (cutChi ε g lam R)) := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  rw [← chiTop_ofReal ε g lam hR] at hχ
  have h1 := (((freeLawLimitsParameters ε g lam _ hχ).1 _ _ _ _ _ _ (paramsConverge_const hp hR)).2.2.2 (fun N => (N : ℕ)) tendsto_PNat_val_atTop_atTop).2.1
  rw [← chiTop_eq_lawSusceptibility] at h1
  have h := (ENNReal.tendsto_toReal hχ.ne).comp h1
  rw [chiTop_ofReal ε g lam hR] at h
  refine h.congr fun N => ?_
  have h2 (x : TorusSite N) : 0 ≤ twoPoint (torusCutLawTop N ε g lam (ENNReal.ofReal R) 0) x :=
    FiniteSet.torus_pairMoment_nonneg hε hp.2.2 (ENNReal.ofReal_pos.2 hR) 0 x
  rw [Function.comp_apply, Limits.lawSusceptibility_torusFieldLaw, ← ENNReal.ofReal_sum_of_nonneg fun x _ => h2 x, ENNReal.toReal_ofReal (sum_nonneg fun x _ => h2 x)]

/-- The magnetisation with the cutoff `R`, up to the sixth cumulant. -/
theorem mean_bounds (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {h : ℝ} (hh : 0 < h) :
    let V := fun n : ℕ => ∑' x : PinnedFamily Site (2 * n), signedCumulant (cutLaw ε g lam R 0) x.1
    h * (cutChi ε g lam R - h ^ 2 * V 2 / 6) ≤ magnetisation ε g lam (cutKernel ε R) h ∧
      magnetisation ε g lam (cutKernel ε R) h ≤ h * (cutChi ε g lam R - h ^ 2 * V 2 / 6 + h ^ 4 * V 3 / 120) := by
  intro V
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hR' := ENNReal.ofReal_pos.2 hR
  have hm := ((magnetisationDerivative ε hε.1 hε.2 g lam hp.2.2 _ hR').2.2 h hh).2
  have e : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]
  rw [e] at hm
  have l0 := tendsto_torus_chi hp hR hχ
  have l2 := tendsto_torus_cumulants hp hR hχ (n := 2) (by norm_num)
  have l3 := tendsto_torus_cumulants hp hR hχ (n := 3) (by norm_num)
  have l4 := l0.sub ((l2.const_mul (h ^ 2)).div_const 6)
  constructor
  · exact le_of_tendsto_of_tendsto' (l4.const_mul h) hm fun N => (torus_mean_bounds hε hp.2.2 hR' hh.le).1
  · exact le_of_tendsto_of_tendsto' hm ((l4.add ((l3.const_mul (h ^ 4)).div_const 120)).const_mul h) fun N => (torus_mean_bounds hε hp.2.2 hR' hh.le).2

end Phi44Eps.Proofs.CutMagnetisation
