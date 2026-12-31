module

public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Subordination
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The interaction `J_R` is that of a ferromagnet and increases with `R`

The target is `interactionIncreases` (`paper/phi44eps.tex`, lines 749–758). Off the diagonal `J_R` is an integral of the positive heat kernel over the times below `R²`; on the
diagonal and off it `J_{R'} - J_R = D_R - D_{R'}` is an integral of the heat kernel over `(R², R'²]`. The entries on the torus are sums over the periodic images, and no image of an
entry off the diagonal is the origin.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Interaction

private theorem integral_heat_pos {γ : ℝ} (x : Site) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hi : IntegrableOn (fun t : ℝ => heatKernel t x * t ^ γ) (Ioc a b)) : 0 < ∫ t in Ioc a b, heatKernel t x * t ^ γ := by
  rw [← intervalIntegral.integral_of_le hab.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi) (fun t ht => ?_) hab
  have ht0 : 0 < t := ha.trans_lt ht.1
  exact mul_pos (Kernels.heatKernel_pos ht0 x) (Real.rpow_pos_of_pos ht0 _)

private theorem cutKernel_lt {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R R' : ℝ} (hR : 0 < R) (hRR : R < R') (x : Site) :
    cutKernel ε R' x < cutKernel ε R x := by
  have hi := (cutKernelMass ε hε.1 (by linarith [hε.2]) R hR).1 x
  have hsq : R ^ 2 < R' ^ 2 := pow_lt_pow_left₀ hRR hR.le two_ne_zero
  have hpos := integral_heat_pos x (sq_nonneg R) hsq (hi.mono_set Ioc_subset_Ioi_self)
  refine mul_lt_mul_of_pos_left ?_ (subordConst_pos hε)
  rw [← Ioc_union_Ioi_eq_Ioi hsq.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hsq.le))]
  linarith

theorem cutKernelTop_lt {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R R' : ℝ≥0∞} (hR : 0 < R) (hRR : R < R') (x : Site) :
    cutKernelTop ε R' x < cutKernelTop ε R x := by
  have hRt : R ≠ ⊤ := hRR.ne_top
  have hR0 : 0 < R.toReal := ENNReal.toReal_pos hR.ne' hRt
  rw [cutKernelTop_of_ne_top ε hRt]
  by_cases h : R' = ⊤
  · have h1 := cutKernel_lt hε hR0 (lt_add_one R.toReal) x
    have h2 := ((kernelRowSums ε hε).2.2.1 (R.toReal + 1) (by linarith)).1 x
    simpa [cutKernelTop, h] using h2.trans_lt h1
  · rw [cutKernelTop_of_ne_top ε h]
    exact cutKernel_lt hε hR0 ((ENNReal.toReal_lt_toReal hRt h).mpr hRR) x

theorem cutInteraction_lt {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R R' : ℝ≥0∞} (hR : 0 < R) (hRR : R < R') (x : Site) :
    cutInteraction ε lam R x < cutInteraction ε lam R' x := by
  have h := cutKernelTop_lt hε hR hRR x
  unfold cutInteraction interactionKernel
  linarith

theorem cutInteraction_pos {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) {x : Site} (hx : x ≠ 0) :
    0 < cutInteraction ε lam R x := by
  have hfin (r : ℝ≥0∞) (hr : 0 < r) (hrt : r ≠ ⊤) : 0 < cutInteraction ε lam r x := by
    have hsq : 0 < r.toReal ^ 2 := pow_pos (ENNReal.toReal_pos hr.ne' hrt) 2
    rw [cutInteraction, cutKernelTop_of_ne_top ε hrt, interactionKernel_eq_integral hε lam hx]
    exact mul_pos (subordConst_pos hε)
      (integral_heat_pos x le_rfl hsq (((kernelRowSums ε hε).2.1 x hx).1.mono_set Ioc_subset_Ioi_self))
  by_cases h : R = ⊤
  · rw [h]
    exact (hfin 1 one_pos ENNReal.one_ne_top).trans (cutInteraction_lt hε lam one_pos ENNReal.one_lt_top x)
  · exact hfin R hR h

/-! ### Symmetries -/

private theorem signedPermutation_eq_zero_iff (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (x : Site) : signedPermutation σ s x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext k
    have hk := congrFun h (σ.symm k)
    simpa [signedPermutation] using hk
  · rintro rfl
    funext k
    simp [signedPermutation]

theorem cutInteraction_signedPermutation {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (R : ℝ≥0∞) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ)
    (x : Site) : cutInteraction ε lam R (signedPermutation σ s x) = cutInteraction ε lam R x := by
  have hsub := kineticSubordination ε hε.1 (by linarith [hε.2])
  have hA : kineticKernel ε (signedPermutation σ s x) = kineticKernel ε x := by
    rw [(hsub _).2, (hsub x).2]
    simp only [signedPermutation_eq_zero_iff, Kernels.heatKernel_signedPermutation]
  have hD : cutKernelTop ε R (signedPermutation σ s x) = cutKernelTop ε R x := by
    by_cases h : R = ⊤
    · simp [cutKernelTop, h]
    · simp only [cutKernelTop, h, ite_false, cutKernel, Kernels.heatKernel_signedPermutation]
  simp only [cutInteraction, interactionKernel, hA, hD, signedPermutation_eq_zero_iff]

theorem cutInteraction_neg {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (R : ℝ≥0∞) (x : Site) :
    cutInteraction ε lam R (-x) = cutInteraction ε lam R x := by
  have h : signedPermutation 1 (fun _ => -1) x = -x := by
    funext k
    simp [signedPermutation]
  rw [← h, cutInteraction_signedPermutation hε]

/-! ### The torus -/

private theorem torusProj_neg (N : ℕ) (z : Site) : torusProj N (-z) = -torusProj N z := by
  funext k
  simp [torusProj]

private theorem isFerromagnetic_torus (N : ℕ) [NeZero N] {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) :
    IsFerromagnetic (torusCutInteraction N ε lam R) := by
  refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => ?_⟩
  · have h1 := (Equiv.neg Site).hasSum_iff.mpr (hasSum_torusCutInteraction N hε lam hR y x)
    have h2 := h1.unique ((hasSum_torusCutInteraction N hε lam hR x y).congr_fun fun z => by
      simp only [Function.comp_apply, Equiv.neg_apply, torusProj_neg, cutInteraction_neg hε, neg_eq_iff_eq_neg, neg_sub])
    simp only [eq_comm (a := y) (b := x)] at h2
    linarith
  · have h := (hasSum_torusCutInteraction N hε lam hR x y).nonneg fun z => by
      split_ifs with hz
      · refine (cutInteraction_pos hε 0 hR fun h0 => hxy ?_).le
        rw [h0] at hz
        exact sub_eq_zero.mp (hz.symm.trans (by funext k; simp [torusProj]))
      · exact le_rfl
    simpa only [hxy, ite_false, add_zero] using h

private theorem torusCutInteraction_mono (N : ℕ) [NeZero N] {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R R' : ℝ≥0∞} (hR : 0 < R)
    (hRR : R ≤ R') (x y : TorusSite N) : torusCutInteraction N ε lam R x y ≤ torusCutInteraction N ε lam R' x y := by
  rcases hRR.eq_or_lt with rfl | hlt
  · exact le_rfl
  refine le_of_add_le_add_right (hasSum_le (fun z => ?_) (hasSum_torusCutInteraction N hε lam hR x y)
    (hasSum_torusCutInteraction N hε lam (hR.trans hlt) x y))
  split_ifs
  · exact (cutInteraction_lt hε 0 hR hlt z).le
  · exact le_rfl

end Interaction

open Interaction

/-- **The interaction `J_R` is that of a ferromagnet and increases with `R`** (`Phi44Eps.InteractionIncreases.Stmt`, lines 749–758). -/
theorem interactionIncreases : Phi44Eps.InteractionIncreases.Stmt := fun _ hε lam =>
  ⟨fun R hR => ⟨⟨cutInteraction_neg hε lam R, fun _ hx => (cutInteraction_pos hε lam hR hx).le, summable_cutInteraction hε lam hR⟩,
    fun _ hx => cutInteraction_pos hε lam hR hx, cutInteraction_signedPermutation hε lam R⟩,
    fun _ _ hR hRR x => cutInteraction_lt hε lam hR hRR x,
    fun N _ => ⟨fun _ hR => isFerromagnetic_torus N hε lam hR, fun _ _ hR hRR x y => torusCutInteraction_mono N hε lam hR hRR x y⟩⟩

end Phi44Eps.Proofs
