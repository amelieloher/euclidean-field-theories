module

public import SigmaModel.Proofs.Spin.Rough.Kernel
public import SigmaModel.Statements.Spin.Action
import SigmaModel.Proofs.Obs.Fold.LaplaceForm
import SigmaModel.Proofs.Loc.Near.Bare
import SigmaModel.Proofs.Loc.Rough.Energy
import Mathlib.Tactic.Ring

/-!
# The bare level of `SpinRoughAction`

L3263. Once the cutoff includes the four neighbours, the folded main action is the Gibbs energy.
-/

public section

namespace SigmaModel.SpinRough

open MeasureTheory
open scoped ENNReal

private theorem bare_stencil_sites {σ : ℝ} (hσ : 1 ≤ σ) :
    ({0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Finset Lattice) ⊆ spinActionSites σ := by
  intro z hz
  apply mem_actionSites.mpr
  refine le_trans ?_ (one_le_pow₀ hσ)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> norm_num [euclNorm]

open Classical in
private theorem bare_trunc_kernel {σ : ℝ} (hσ : 1 ≤ σ) :
    spinActionKernel σ laplaceForm = laplaceForm := by
  let S : Finset Lattice := {0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  have hS : S ⊆ spinActionSites σ := bare_stencil_sites hσ
  have hzero (z : Lattice) (hz : z ∉ S) : laplaceForm z = 0 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [ObsFold.laplace_coeff]
    simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
  have hsum : (∑ z ∈ S, laplaceForm z) = 0 := by
    simp_rw [ObsFold.laplace_coeff, Finset.sum_sub_distrib]
    have hmem (z : Lattice) (hz : z ∈ S) (c : ℝ) :
        (∑ x ∈ S, if x = z then c else 0) = c := by simp [hz]
    rw [hmem _ (by simp [S]), hmem _ (by simp [S]), hmem _ (by simp [S]),
      hmem _ (by simp [S]), hmem _ (by simp [S])]
    norm_num
  have h0 : (0 : Lattice) ∈ spinActionSites σ := hS (by simp [S])
  have hsum' : ∑ z ∈ spinActionSites σ, laplaceForm z = 0 :=
    (Finset.sum_subset hS (fun z _ hz => hzero z hz)).symm.trans hsum
  funext z
  unfold spinActionKernel
  split_ifs with hz hzs
  · subst z
    have h := Finset.sum_erase_add (spinActionSites σ) laplaceForm h0
    linarith only [h, hsum']
  · rfl
  · exact (hzero _ (fun h => hzs (hS h))).symm

private theorem inner_shift_neg {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (q : Config G n) (y : G) :
    (∑ x, inner ℝ (q x : Amb n) (q (x - y) : Amb n)) =
      ∑ x, inner ℝ (q x : Amb n) (q (x + y) : Amb n) := by
  calc
    _ = ∑ x, inner ℝ (q (x + y) : Amb n) (q (x + y - y) : Amb n) :=
      (Equiv.sum_comp (Equiv.addRight y) _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by rw [add_sub_cancel_right, real_inner_comm]

theorem bare_action {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (hp : K.poly 0 = 0)
    {σ : ℝ} (hσ : 1 ≤ σ) (β : ℝ) (q : Config G n) :
    spinActionFold T (spinActionMain K 0 σ β laplaceForm) q = periodEnergy T.proj β q := by
  classical
  have hS := bare_stencil_sites hσ
  let J (z : Lattice) (x : G) := inner ℝ (q x : Amb n) (q (x + T.proj z) : Amb n)
  have hproj (x : G) (z : Lattice) :
      T.proj (T.lift x + z) = x + T.proj z := by rw [map_add, T.proj_lift]
  have hj (x : G) :
      spinActionMain K 0 σ β laplaceForm (T.lift x) (fun y => q (T.proj y)) =
        β / 2 * ∑ z ∈ spinActionSites σ, laplaceForm z * J z x := by
    simp [spinActionMain, hp, bare_trunc_kernel hσ, hproj, T.proj_lift, J]
  have hval (x : G) :
      (∑ z ∈ spinActionSites σ, laplaceForm z * J z x) =
        4 - ∑ j : Fin 2, (J (unitStep j) x + J (-unitStep j) x) := by
    simp_rw [ObsFold.laplace_coeff, sub_mul, Finset.sum_sub_distrib]
    have hmem (z : Lattice) (hz : z ∈ spinActionSites σ) (c : ℝ) :
        (∑ y ∈ spinActionSites σ, (if y = z then c else 0) * J y x) = c * J z x := by
      simp_rw [ite_mul, zero_mul]
      simp [hz]
    rw [hmem _ (hS (by simp)), hmem _ (hS (by simp)), hmem _ (hS (by simp)),
      hmem _ (hS (by simp)), hmem _ (hS (by simp))]
    simp only [Fin.sum_univ_two, unitStep, one_mul, J, map_zero, add_zero,
      real_inner_self_eq_norm_sq]
    have hn : ‖(q x : Amb n)‖ = 1 := by simp
    rw [hn]
    have he₁ : (Pi.single (0 : Fin 2) 1 : Lattice) = ![1, 0] := by decide
    have he₂ : (Pi.single (1 : Fin 2) 1 : Lattice) = ![0, 1] := by decide
    have he₃ : (-(![1, 0] : Lattice)) = ![-1, 0] := by ext j; fin_cases j <;> rfl
    have he₄ : (-(![0, 1] : Lattice)) = ![0, -1] := by ext j; fin_cases j <;> rfl
    rw [he₁, he₂, he₃, he₄]
    ring
  unfold spinActionFold
  simp_rw [hj, hval, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := Finset.univ)]
  have hneg (j : Fin 2) : (∑ x, J (-unitStep j) x) = ∑ x, J (unitStep j) x := by
    simpa only [J, map_neg, ← sub_eq_add_neg] using inner_shift_neg q (T.proj (unitStep j))
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hneg]
  rw [LocRough.bare_energy_eq, Fintype.sum_prod_type, Finset.sum_comm]
  have he (j : Fin 2) (x : G) : ‖T.diff q (x, j)‖ ^ 2 = 2 - 2 * J (unitStep j) x := by
    rw [Periods.diff, norm_sub_sq_real, real_inner_comm]
    simp only [Periods.tip, Periods.step, J]
    norm_num [show ‖(q x : Amb n)‖ = 1 by simp]
    ring
  simp only [he, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [← Finset.mul_sum, Fintype.card_fin, Nat.cast_ofNat]
  ring

theorem score_zero {n : ℕ} (hn : 3 ≤ n) (K : StepRules) (X : TorusChain)
    (β : ℝ) (b : ℕ → ℝ) (hb : b 0 = β) (hp : K.poly 0 = 0) {σ : ℝ} (hσ : 1 ≤ σ)
    (p : NNReal) :
    SpinScoreLe (n := n) K X β b 0 (spinActionMain K 0 σ (b 0) laplaceForm) p 0 := by
  intro w hw _
  have h (q : Config (X.Grp 0) n) :
      spinActionFold (X.per 0) (spinActionMain K 0 σ (b 0) laplaceForm) q =
        periodEnergy (X.per 0).proj β q :=
    hb ▸ bare_action (X.per 0) K hp hσ β q
  simp only [h]
  have hz : locWordDeriv w (fun q => X.locAction K.grid b β 0 q -
      periodEnergy (X.per 0).proj β q) = 0 := funext fun q =>
    LocNear.bare_word_eq_zero hn X K.grid b β w (by omega) q
  rw [hz]
  exact ⟨stronglyMeasurable_const, by simp⟩

end SigmaModel.SpinRough

