module

public import Phi44.Proofs.S8b.FlowDiff.Bare
public import Phi44.Statements.Foundations.S7.ReferenceInvertible
public import Phi44.Statements.Foundations.S7.ReferenceSmooth
import Phi44.Proofs.S8b.FlowDiff.Gaussian
import Phi44.Proofs.S8b.FlowDiff.Laplace
import Phi44.Proofs.S8b.FlowDiff.Mixed
import Phi44.Proofs.S8b.FlowDiff.Remainder
import Mathlib.Analysis.Normed.Operator.Prod

/-!
The Gaussian field-derivative averages of the finite flow have the
joint regularity used at paper lines 2213, 2373–2381 and 2419–2444.
-/

open Filter MeasureTheory Set
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs

public theorem flowGaussianAverages_of (h1 : FlowDomain.Stmt) (h2 : FlowBareDerivative.Stmt)
    (h3 : FirstObservationPosterior.site.Stmt) (_h4 : ObservationPosterior.Stmt)
    (_h5 : StepImage.Derivatives.Stmt) (_h6 : TiltedMean.hasDerivWithinAt_family.Stmt)
    (_h7 : JointCumulant.hasDerivWithinAt_family.Stmt) (h8 : ReferenceMatrices.posDef.Stmt)
    (h9 : ReferenceMatrices.contDiff.Stmt) : FlowGaussianAverages.Stmt := by
  intro b Q M _ _ _ _ _ mass g hg m hm ν hν t ht k hk xs
  let N := levelSide Q b M m
  let E := TorusField N
  let P := ℝ × ℝ × ℝ
  let H (l : ℝ) : E → ℝ := flowEnergy b Q M l g m
  let Hdot (l : ℝ) := bareDeriv b m H l
  let A (l : ℝ) (x : E) := derivEntry k (H l) x xs
  let Bdot (l : ℝ) (x : E) := derivEntry k (Hdot l) x xs
  let s := ((b : ℝ) ^ m) ^ 2
  let μ := refLaw b m N ν t
  let n := (k + 1) * (k + 1)
  have hs : 0 ≤ s := sq_nonneg _
  have hkl : 2 ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with h | h | h <;> omega
  have hH : ContDiff ℝ ∞ (Function.uncurry H) :=
    flowEnergy_mass_field_contDiff h1 h3 b Q M hg m hm
  have hdot : ContDiff ℝ ∞ (Function.uncurry Hdot) :=
    flowEnergy_bareDeriv_contDiff h1 h3 b Q M hg m hm
  have hAs : ContDiff ℝ ∞ (Function.uncurry A) := flowDiff_entry_contDiff hH k xs
  have hBs : ContDiff ℝ ∞ (Function.uncurry Bdot) := flowDiff_entry_contDiff hdot k xs
  have hAcont (l : ℝ) : Continuous (A l) := hAs.continuous.comp (continuous_const.prodMk continuous_id)
  have hBcont (l : ℝ) : Continuous (Bdot l) := hBs.continuous.comp (continuous_const.prodMk continuous_id)
  have hD (l : ℝ) (x : E) : HasDerivAt (fun a => A a x) (s * Bdot l x) l :=
    flowDiff_entry_hasDerivAt_mass m hH k xs l x
  obtain ⟨B, hB, hpoly⟩ := flowEnergy_entries_le h1 h3 b Q M hg m hm mass k hkl
  let I := Ioo (mass - 1) (mass + 1)
  have hI : mass ∈ I := ⟨sub_lt_self _ zero_lt_one, lt_add_of_pos_right _ zero_lt_one⟩
  have hAint (l : ℝ) (hl : l ∈ I) : Integrable (A l) μ :=
    flowDiff_ref_integrable_of_poly m ν t (hAcont l) hB n
      (fun x => (hpoly l (Ioo_subset_Icc_self hl) x xs).1)
  have hBint : Integrable (Bdot mass) μ :=
    flowDiff_ref_integrable_of_poly m ν t (hBcont mass) hB n
      (fun x => (hpoly mass (Ioo_subset_Icc_self hI) x xs).2)
  have hscale : ContDiff ℝ k (Hdot mass) :=
    (hdot.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hmass := (h2 b Q M mass g hg m hm).1
  refine ⟨hmass, hAint mass hI, hscale, hBint, ?_, ?_⟩
  · let U : Set P := I ×ˢ (Ioi 0 ×ˢ Ioi 0)
    let p₀ : P := (mass, ν, t)
    let C (p : P) := refCov b m N p.2.1 p.2.2
    let fst := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let D (p : P) (x : E) := (s * Bdot p.1 x) • fst
    have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
    have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioi.prod isOpen_Ioi)
    have hU₀ : p₀ ∈ U := ⟨hI, hνpos, ht.1⟩
    have hC (p : P) (hp : p ∈ U) : (C p).PosDef :=
      ((h8 N).2 b m p.2.1 p.2.2 hp.2.1 hp.2.2).2
    have hS : ContDiffAt ℝ 1 (fun (p : P) x y => (C p)⁻¹ x y) p₀ := by
      refine contDiffAt_pi.mpr fun x => contDiffAt_pi.mpr fun y => ?_
      have ho : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
      have hp : (ν, t) ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := ⟨hνpos, ht.1⟩
      have hh := (((h9 b N m).1 x y).2.contDiffAt (ho.mem_nhds hp)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)
      exact hh.comp p₀ contDiff_snd.contDiffAt
    have hD' (p : P) (x : E) : HasFDerivAt (fun q : P => A q.1 x) (D p x) p := by
      have hh := (hD p.1 x).hasFDerivAt.comp p fst.hasFDerivAt
      have he : D p x = (ContinuousLinearMap.toSpanSingleton ℝ (s * Bdot p.1 x)).comp fst := by
        apply ContinuousLinearMap.ext
        intro d
        change (s * Bdot p.1 x) * d.1 = d.1 * (s * Bdot p.1 x)
        exact mul_comm _ _
      rw [← he] at hh
      exact hh
    have hF (p : P) (hp : p ∈ U) (x : E) : ‖A p.1 x‖ ≤ (s + 1) * B * (1 + ‖x‖ ^ 2) ^ n := by
      rw [Real.norm_eq_abs]
      refine ((hpoly p.1 (Ioo_subset_Icc_self hp.1) x xs).1).trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB (le_add_of_nonneg_left hs)) (by positivity)
    have hDb (p : P) (hp : p ∈ U) (x : E) : ‖D p x‖ ≤ (s + 1) * B * (1 + ‖x‖ ^ 2) ^ n := by
      unfold D
      rw [norm_smul, norm_mul, Real.norm_of_nonneg hs, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le ℝ ℝ (ℝ × ℝ))).trans ?_
      have hh := mul_le_mul_of_nonneg_left ((hpoly p.1 (Ioo_subset_Icc_self hp.1) x xs).2) hs
      change s * |Bdot p.1 x| ≤ s * (B * (1 + ‖x‖ ^ 2) ^ n) at hh
      exact hh.trans (by
        rw [← mul_assoc, add_mul, one_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
    have hBm (x : E) : ContinuousOn (D · x) U := by
      have hc : Continuous (fun p : P => Bdot p.1 x) :=
        hBs.continuous.comp (continuous_fst.prodMk continuous_const)
      exact ((continuous_const.mul hc).smul continuous_const).continuousOn
    change ContDiffAt ℝ 1 (fun p : P => ∫ x, A p.1 x ∂refLaw b m N p.2.1 p.2.2) p₀
    exact flowDiff_gaussian_average_contDiffAt hU hU₀ C hC hS (fun p => A p.1) D
      (fun p _ => ⟨hAcont p.1, ((continuous_const.mul (hBcont p.1)).smul continuous_const)⟩)
      (fun p _ => hD' p) hBm (by positivity) n hF hDb
  · let bound (x : E) := (s * B) * (1 + ‖x‖ ^ 2) ^ n
    have hb (l : ℝ) (hl : l ∈ I) (x : E) : ‖s * Bdot l x‖ ≤ bound x := by
      rw [norm_mul, Real.norm_of_nonneg hs, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hpoly l (Ioo_subset_Icc_self hl) x xs).2 hs).trans_eq
        (by unfold bound; ring)
    have hbi : Integrable bound μ := by
      refine flowDiff_ref_integrable_of_poly m ν t (by unfold bound; fun_prop) (mul_nonneg hs hB) n
        (fun x => ?_)
      exact (abs_of_nonneg (by unfold bound; positivity)).le
    have hi : I ∈ 𝓝 mass := isOpen_Ioo.mem_nhds hI
    have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hi
      (Eventually.of_forall fun l => (hAcont l).aestronglyMeasurable) (hAint mass hI)
      ((continuous_const.mul (hBcont mass)).aestronglyMeasurable)
      (ae_of_all _ fun x l hl => hb l hl x) hbi (ae_of_all _ fun x l _ => hD l x)).2
    rw [integral_const_mul] at hh
    exact hh

end Phi44.Proofs
