module

public import Phi44Eps.Proofs.S8.BlockSpin.Cover
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Length.Proof
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Products
import Phi44Eps.Proofs.S7.Scaled.Reindex

/-!
# The differential inequalities for the block sums

Paper `paper/phi44eps.tex`, lines 2690–2698. `blockSum ε g lam Q S r` is `R^{2(3+α)} B_m(r)`, where `S` is the set of the `m` labels whose points lie in `Q`. By Proposition 7.1, without the negative term,
`r ∂_r` of it is at most the sum over the four points of the terms in which this point is moved by the kernel `α y_r (P_r * K_r)`, which has the sum `α y_r` and is at most `α y_r sup K_r`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.BlockSpin

open Present

variable {ε : ℝ} {g : ℝ≥0∞} {lam r : ℝ} {Q : Finset Site} {S : Finset (Fin (2 * 2))}

/-- The fourth cumulants of the law `E_r`. -/
@[expose] noncomputable def quartic (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (x : Fin (2 * 2) → Site) : ℝ := signedCumulant (cutLaw ε g lam r 0) x

/-- The sum of the fourth cumulants over the configurations with the points `x_i`, `i ∈ S`, in `Q`. -/
@[expose] noncomputable def blockSum (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (Q : Finset Site) (S : Finset (Fin (2 * 2))) (r : ℝ) : ℝ := (pairing (quartic ε g lam r) Q S 0).toReal

theorem blockSum_nonneg : 0 ≤ blockSum ε g lam Q S r := ENNReal.toReal_nonneg

section Jumps

variable (hp : IsFlowParam ε g lam) (hr : 0 < r) (hχ : cutSusceptibility ε g lam r < ⊤)
include hp hr hχ

omit hχ in
theorem quartic_nonneg (x : Fin (2 * 2) → Site) : 0 ≤ quartic ε g lam r x := FlowRunning.cumulant_nonneg hp hr _ (by decide) (by decide) x

omit hχ in
theorem quartic_shift : Shift (quartic ε g lam r) := fun x c => Scaled.cumulant_translate hp hr x c

private theorem jump_facts : (∀ v, 0 ≤ jumpWeight ε g lam r v) ∧ HasSum (jumpWeight ε g lam r) 1 := by
  have hs := (runningEquations ε g lam r hp hr hχ).1
  exact ⟨siteConv_nonneg hs.profile.1 (FlowRunning.smoothingKernel_nonneg r),
    hasSum_siteConv hs.profile.1 (FlowRunning.smoothingKernel_nonneg r) hs.profile.2 (hasSum_kernel r)⟩

theorem jumpWeight_le {κ : ℝ} (hκ : ∀ v, smoothingKernel r v ≤ κ) (x : Site) : jumpWeight ε g lam r x ≤ κ := by
  have hs := (runningEquations ε g lam r hp hr hχ).1
  have h1 := hs.profile.2.mul_right κ
  have h2 (y : Site) : profileWeight ε g lam r y * smoothingKernel r (x - y) ≤ profileWeight ε g lam r y * κ := mul_le_mul_of_nonneg_left (hκ _) (hs.profile.1 y)
  refine (Summable.tsum_le_tsum h2 (h1.summable.of_nonneg_of_le (fun y => mul_nonneg (hs.profile.1 y) (FlowRunning.smoothingKernel_nonneg r _)) h2) h1.summable).trans_eq ?_
  rw [h1.tsum_eq, one_mul]

/-- Proposition 7.1 for `V₂` without the negative term (line 2690). -/
theorem insertionDeriv_le (x : Fin (2 * 2) → Site) : insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) x ≤
    alphaExp ε * runningMass ε g lam r * ∑ l, jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r) x := by
  have hs := (runningEquations ε g lam r hp hr hχ).1
  have hrun := runningEquations ε g lam r hp hr hχ
  have hX := hs.chi_pos
  have hA : 0 < Scaled.prefactor ε g lam 2 r := div_pos (Real.rpow_pos_of_pos hr _) (pow_pos hX _)
  have hy : 0 ≤ alphaExp ε * runningMass ε g lam r := hrun.2.1.trans hrun.2.2.1
  have h := Scaled.prefactor_insertion hp hr hχ hX le_rfl x
  have he : ({B | Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * 2 - 3} : Finset (Finset (Fin (2 * 2)))) = ∅ := by decide
  have hw : (shapeWeight ε g lam r : (Fin (2 * 2) → Site) → ℝ) = fun x => Scaled.prefactor ε g lam 2 r * quartic ε g lam r x := funext fun x => Scaled.weight_fin x
  have hj (l : Fin (2 * 2)) : jumpShape (jumpWeight ε g lam r) l (shapeWeight ε g lam r) x =
      Scaled.prefactor ε g lam 2 r * jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r) x := by
    rw [hw, jumpShape, jumpShape, ← tsum_mul_left]
    exact tsum_congr fun b => mul_left_comm _ _ _
  have hc : 0 ≤ contactShape r (shapeWeight ε g lam r) x := tsum_nonneg fun p =>
    mul_nonneg (mul_nonneg (pow_nonneg hr.le 3) (FlowRunning.smoothingKernel_nonneg r _)) (shapeWeight_nonneg (n := 3) hp hr (by norm_num) (by decide) _)
  have hχ0 : 0 ≤ scaledChi ε g lam r := mul_nonneg (Real.rpow_nonneg hr.le _) hX.le
  rw [he, sum_empty, zero_sub] at h
  simp only [hj, ← mul_sum] at h
  refine le_of_mul_le_mul_left ?_ hA
  rw [h, mul_left_comm (Scaled.prefactor ε g lam 2 r)]
  have := mul_nonneg (div_nonneg (mul_nonneg hy hχ0) zero_le_two) hc
  linarith

omit hp hr hχ in
private theorem tsum_ofReal_cover (hS : S.Nonempty) {w : (Fin (2 * 2) → Site) → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑' x : PinnedFamily Site (2 * 2), ENNReal.ofReal (w x.1 * (cover Q S x.1).toReal) = pairing w Q S 0 := by
  simp only [ENNReal.ofReal_mul (hw _), ENNReal.ofReal_toReal (cover_ne_top hS _)]
  exact tsum_pinned (by norm_num) fun x => ENNReal.ofReal (w x) * cover Q S x

private theorem derivative (hS : S.Nonempty) :
    (Summable fun x : PinnedFamily Site (2 * 2) => quartic ε g lam r x.1 * (cover Q S x.1).toReal) ∧
    (Summable fun x : PinnedFamily Site (2 * 2) => r⁻¹ * insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) x.1 * (cover Q S x.1).toReal) ∧
    HasDerivAt (fun t => ∑' x : PinnedFamily Site (2 * 2), quartic ε g lam t x.1 * (cover Q S x.1).toReal)
      (∑' x : PinnedFamily Site (2 * 2), r⁻¹ * insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) x.1 * (cover Q S x.1).toReal) r := by
  obtain ⟨c, hc, hl⟩ := NormFlow.cumulant_lipFamily hp hr hχ (n := 2) (by norm_num)
  have hF (x : PinnedFamily Site (2 * 2)) : |(cover Q S x.1).toReal| ≤ (#Q : ℝ) * NormFlow.expSize c x := by
    have h1 : (cover Q S x.1).toReal ≤ #Q := by
      have h2 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (cover_le (Q := Q) hS x.1)
      rwa [ENNReal.toReal_natCast] at h2
    have h3 : 1 ≤ NormFlow.expSize c x := Real.one_le_exp (mul_nonneg hc.le (NormFlow.familyNorm_nonneg _))
    exact (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h3))
  have hn : 1 ≤ 2 := one_le_two
  have hd (x : PinnedFamily Site (2 * 2)) : HasDerivAt (fun t => quartic ε g lam t x.1)
      (r⁻¹ * insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) x.1) r := flowEquationLength ε g lam r hp hr hχ 2 hn x.1
  have hl' : NormFlow.LipFamily r (NormFlow.expSize c) fun t (x : PinnedFamily Site (2 * 2)) => quartic ε g lam t x.1 := hl
  have hQ : (0 : ℝ) ≤ #Q := Nat.cast_nonneg _
  have key := hasDerivAt_pairing (F := fun x : PinnedFamily Site (2 * 2) => (cover Q S x.1).toReal) hl' hd hF hQ
  exact key

theorem pairing_ne_top (hS : S.Nonempty) : pairing (quartic ε g lam r) Q S 0 ≠ ⊤ := by
  rw [← tsum_ofReal_cover hS (quartic_nonneg hp hr)]
  exact (derivative hp hr hχ hS).1.tsum_ofReal_ne_top

omit hχ in
theorem blockSum_eq (hS : S.Nonempty) : blockSum ε g lam Q S r = ∑' x : PinnedFamily Site (2 * 2), quartic ε g lam r x.1 * (cover Q S x.1).toReal := by
  rw [blockSum, ← tsum_ofReal_cover hS (quartic_nonneg hp hr), ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun x => ENNReal.toReal_ofReal (mul_nonneg (quartic_nonneg hp hr _) ENNReal.toReal_nonneg)

/-- The differential inequality of line 2694. -/
theorem hasDerivAt_blockSum (hS : 2 ≤ #S) {κ : ℝ} (hκ : ∀ v, smoothingKernel r v ≤ κ) : ∃ d : ℝ, HasDerivAt (blockSum ε g lam Q S) (r⁻¹ * d) r ∧
    d ≤ alphaExp ε * runningMass ε g lam r * ∑ l, if l ∈ S then κ * #Q * blockSum ε g lam Q (S.erase l) r else blockSum ε g lam Q S r := by
  have hS1 : S.Nonempty := card_pos.1 (by omega)
  have hκ0 : 0 ≤ κ := (FlowRunning.smoothingKernel_nonneg r 0).trans (hκ 0)
  have hrun := runningEquations ε g lam r hp hr hχ
  have hy : 0 ≤ alphaExp ε * runningMass ε g lam r := hrun.2.1.trans hrun.2.2.1
  obtain ⟨hj0, hj1⟩ := jump_facts hp hr hχ
  obtain ⟨-, hs, hd⟩ := derivative (Q := Q) hp hr hχ hS1
  have hJ0 (l : Fin (2 * 2)) (x : Fin (2 * 2) → Site) : 0 ≤ jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r) x :=
    tsum_nonneg fun b => mul_nonneg (hj0 _) (quartic_nonneg hp hr _)
  have hnt : Nontrivial (Fin (2 * 2)) := Fin.nontrivial_iff_two_le.2 (by norm_num)
  have hJ (l : Fin (2 * 2)) : (Summable fun x : PinnedFamily Site (2 * 2) => jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r) x.1 * (cover Q S x.1).toReal) ∧
      ∑' x : PinnedFamily Site (2 * 2), jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r) x.1 * (cover Q S x.1).toReal ≤
        if l ∈ S then κ * #Q * blockSum ε g lam Q (S.erase l) r else blockSum ε g lam Q S r := by
    have h1 := pairing_jump_le (Q := Q) (S := S) hj0 hj1 (jumpWeight_le hp hr hχ hκ) (quartic_nonneg hp hr) (quartic_shift hp hr) l 0
    rw [← tsum_ofReal_cover hS1 (hJ0 l)] at h1
    have h2 : (if l ∈ S then ENNReal.ofReal κ * #Q * pairing (quartic ε g lam r) Q (S.erase l) 0 else pairing (quartic ε g lam r) Q S 0) ≠ ⊤ := by
      split_ifs with h
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
          (pairing_ne_top hp hr hχ (card_pos.1 (by rw [card_erase_of_mem h]; omega)))
      · exact pairing_ne_top hp hr hχ hS1
    obtain ⟨h3, h4⟩ := summable_of_ofReal (fun x : PinnedFamily Site (2 * 2) => mul_nonneg (hJ0 l x.1) ENNReal.toReal_nonneg) h2 h1
    refine ⟨h3, h4.trans_eq ?_⟩
    split_ifs
    · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ0, ENNReal.toReal_natCast, blockSum]
    · rfl
  have hs' : Summable fun x : PinnedFamily Site (2 * 2) => insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) x.1 * (cover Q S x.1).toReal := by
    refine (hs.mul_left r).congr fun x => ?_
    rw [mul_assoc, mul_inv_cancel_left₀ hr.ne']
  refine ⟨∑' x : PinnedFamily Site (2 * 2), insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) x.1 * (cover Q S x.1).toReal,
    (hd.congr_of_eventuallyEq ((lt_mem_nhds hr).mono fun t ht => blockSum_eq hp ht hS1)).congr_deriv ?_, ?_⟩
  · rw [← tsum_mul_left]
    exact tsum_congr fun x => mul_assoc _ _ _
  · have h5 := (summable_sum fun l (_ : l ∈ (univ : Finset (Fin (2 * 2)))) => (hJ l).1).mul_left (alphaExp ε * runningMass ε g lam r)
    refine (Summable.tsum_le_tsum (fun x => ?_) hs' h5).trans ?_
    · refine (mul_le_mul_of_nonneg_right (insertionDeriv_le hp hr hχ x.1) ENNReal.toReal_nonneg).trans_eq ?_
      rw [mul_assoc, sum_mul]
    · rw [tsum_mul_left, Summable.tsum_finsetSum fun l _ => (hJ l).1]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => (hJ l).2) hy

/-- One point in the block: the mass of `μ_{2,r}` is `6 g_r` (line 2700). -/
theorem blockSum_singleton (i : Fin (2 * 2)) :
    blockSum ε g lam Q {i} r = #Q * (6 * cutChi ε g lam r ^ 4 * r ^ (-ε) * runningCoupling ε g lam r) := by
  have hX := (runningEquations ε g lam r hp hr hχ).1.chi_pos
  have h1 : (pairing (quartic ε g lam r) Q {i} 0).toReal = #Q * FlowRunning.cumulantSum ε g lam 2 r := by
    have h2 : ∑' x : PinnedFamily Site (2 * 2), ENNReal.ofReal (quartic ε g lam r x.1) = ∑' x : Pin (0 : Fin (2 * 2)), ENNReal.ofReal (quartic ε g lam r x.1) :=
      tsum_pinned (by norm_num) fun x => ENNReal.ofReal (quartic ε g lam r x)
    rw [pairing_singleton, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← h2, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact congrArg _ (tsum_congr fun x => ENNReal.toReal_ofReal (quartic_nonneg hp hr _))
  rw [blockSum, h1, FlowRunning.coupling_eq, Real.rpow_neg hr.le]
  have := (Real.rpow_pos_of_pos hr ε).ne'
  field_simp

end Jumps

end Phi44Eps.Proofs.BlockSpin
