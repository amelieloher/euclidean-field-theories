module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.XS1
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Defs.Forms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.OneStep
import YMFlow.Lib.Graphs.Graphs07
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc20
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus08

/-!
# YMFlow.Lib.OneStep.XU1

Library subject `OneStep`: the derivative bounds of 6.4(e) for functions of `exp(sA)`, moved here from the M2 proof
`YMFlow.M2.Proofs.Remainder` (`Core`, `Slice`, `Terms`, `Cover`, `Bound`), unchanged except for the namespace and the name
`logExp_comp_bound` (there `core`). `YMFlow.M1.Proofs.Data` had the same declarations for orders at most `6` and `s ≤ 1`.

- the chain rule: `logExp s A t = log(exp(s(A+t)) exp(-sA))`; the slice of a function of `exp(sA)` equals near `0` the composite `g ∘ h` with
  `h t = (logExp s (A y) (ℓ_y t))_y` and `g = chart f Y (exp(sA))`; `‖D^j (g ∘ h)(0)‖ ≤ j! Σ_{i ≤ j} ‖D^i g(0)‖ (Cm ρ s)^j`;
- `slice_dep`: the slice of a function which depends on the links of `Y` only;
- `termFn κ f τ s`, the shape of every term of the decompositions of 6.4: smooth along slices, derivative bounds, zero off the support;
- `CoverTerms`: termwise differentiation on a torus, and the sum of the largest derivatives over the tuples of links and the terms.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.Lib.OneStep

open YMFlow

variable {N : ℕ}

/-! ## The constants of `Calc.ExpBoundsStmt` -/

theorem logExp_two_mul (s : ℝ) (A : Lie N) :
    Lib.Misc.logExp s A = Lib.Misc.logExp (s / 2) ((2 : ℝ) • A) ∘ ((2 : ℝ) • ContinuousLinearMap.id ℝ (Lie N)) := by
  funext t
  simp only [Function.comp, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, Lib.Misc.logExp]
  congr 3
  · rw [← smul_add, smul_smul]; norm_num
  · rw [smul_smul]; norm_num

theorem exists_Cm (hE : Facts.Calc.ExpBoundsStmt N) (n : ℕ) : ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n →
    ∀ s : ℝ, 0 < s → s ≤ 2 → ∀ A : Lie N,
      ContDiffAt ℝ i (Lib.Misc.logExp s A) 0 ∧ ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i := by
  choose! C hCpos hC using fun i (hi : 1 ≤ i) => (hE.2 i hi).2
  refine ⟨1 + ∑ i ∈ Finset.Icc 1 n, C i, ?_, fun i hi1 hi6 s hs0 hs1 A => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.Icc 1 n, C i :=
      Finset.sum_nonneg fun i hi => (hCpos i (Finset.mem_Icc.mp hi).1).le
    linarith
  · set L : Lie N →L[ℝ] Lie N := (2 : ℝ) • ContinuousLinearMap.id ℝ (Lie N) with hL
    obtain ⟨h1, h2⟩ := hC i hi1 (s / 2) (by positivity) (by linarith) ((2 : ℝ) • A)
    have hL0 : L 0 = 0 := by simp [hL]
    have h1' : ContDiffAt ℝ i (Lib.Misc.logExp (s / 2) ((2 : ℝ) • A)) (L 0) := by rw [hL0]; exact h1
    have hle : C i ≤ ∑ j ∈ Finset.Icc 1 n, C j :=
      Finset.single_le_sum (f := C) (fun j hj => (hCpos j (Finset.mem_Icc.mp hj).1).le)
        (Finset.mem_Icc.mpr ⟨hi1, hi6⟩)
    rw [logExp_two_mul s A]
    refine ⟨h1'.comp 0 L.contDiff.contDiffAt, ?_⟩
    rw [Lib.Taylor.iteratedFDeriv_comp_clm_right_of_contDiffAt L h1' le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hLn : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
      simp [hL, norm_smul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hL0]
    have h3 : ‖L‖ ^ i ≤ 2 ^ i := pow_le_pow_left₀ (norm_nonneg L) hLn i
    have h4 : 0 ≤ (s / 2) ^ i := by positivity
    have h5 : C i * (s / 2) ^ i * 2 ^ i = C i * s ^ i := by
      rw [mul_assoc, ← mul_pow]; congr 2; ring
    calc ‖iteratedFDeriv ℝ i (Lib.Misc.logExp (s / 2) ((2 : ℝ) • A)) 0‖ * ‖L‖ ^ i
        ≤ (C i * (s / 2) ^ i) * 2 ^ i :=
          mul_le_mul h2 h3 (by positivity) (by have := (hCpos i hi1).le; positivity)
      _ = C i * s ^ i := h5
      _ ≤ (1 + ∑ i ∈ Finset.Icc 1 n, C i) * s ^ i := by
          have : 0 ≤ s ^ i := by positivity
          nlinarith

/-! ## The chain rule -/

theorem logExp_comp_bound {n : ℕ} {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ s : ℝ, 0 < s → s ≤ 2 → ∀ A : Lie N,
      ContDiffAt ℝ i (Lib.Misc.logExp s A) 0 ∧ ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    (g : (ι → Lie N) → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ n) (hg : ContDiffAt ℝ j g 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2) (A : ι → Lie N) (ℓ : ι → E →L[ℝ] Lie N) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ∀ y, ‖ℓ y‖ ≤ ρ) :
    ContDiffAt ℝ j (g ∘ Lib.SUChart.hmap s A ℓ) 0 ∧
    ‖iteratedFDeriv ℝ j (g ∘ Lib.SUChart.hmap s A ℓ) 0‖ ≤
      j.factorial * (∑ i ∈ Finset.Icc 1 j, ‖iteratedFDeriv ℝ i g 0‖) * (Cm * ρ * s) ^ j := by
  have hh : ContDiffAt ℝ j (Lib.SUChart.hmap s A ℓ) 0 := by
    refine contDiffAt_pi.2 fun y => ?_
    have h1 := (hCm j hj1 hj6 s hs0 hs1 (A y)).1
    have h2 : ContDiffAt ℝ j (Lib.Misc.logExp s (A y)) (ℓ y 0) := by simpa using h1
    exact ContDiffAt.comp (g := Lib.Misc.logExp s (A y)) (f := ℓ y) 0 h2 ((ℓ y).contDiff.contDiffAt)
  have h0 : Lib.SUChart.hmap s A ℓ 0 = 0 := Lib.SUChart.hmap_zero hS s A ℓ
  have hg' : ContDiffAt ℝ j g (Lib.SUChart.hmap s A ℓ 0) := by rwa [h0]
  refine ⟨ContDiffAt.comp (g := g) (f := Lib.SUChart.hmap s A ℓ) 0 hg' hh, ?_⟩
  have hD0 : 0 ≤ Cm * ρ * s := by positivity
  refine Lib.Taylor.norm_iteratedFDeriv_comp_le_of_contDiffAt hj1 hg' hh (C := ∑ i ∈ Finset.Icc 1 j, ‖iteratedFDeriv ℝ i g 0‖)
    (D := Cm * ρ * s) (fun i hi1 hij => ?_) (fun i hi1 hij => ?_)
  · rw [h0]
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g 0‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_Icc.mpr ⟨hi1, hij⟩)
  · have hi6 : i ≤ n := hij.trans hj6
    have key : ∀ y, ‖iteratedFDeriv ℝ i (fun t => Lib.Misc.logExp s (A y) (ℓ y t)) 0‖ ≤ (Cm * ρ * s) ^ i := by
      intro y
      obtain ⟨c1, c2⟩ := hCm i hi1 hi6 s hs0 hs1 (A y)
      have c1' : ContDiffAt ℝ i (Lib.Misc.logExp s (A y)) (ℓ y 0) := by simpa using c1
      have e1 : iteratedFDeriv ℝ i (Lib.Misc.logExp s (A y) ∘ ℓ y) 0 =
          (iteratedFDeriv ℝ i (Lib.Misc.logExp s (A y)) (ℓ y 0)).compContinuousLinearMap fun _ => ℓ y :=
        Lib.Taylor.iteratedFDeriv_comp_clm_right_of_contDiffAt (ℓ y) c1' le_rfl
      have e2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ i (Lib.Misc.logExp s (A y)) (ℓ y 0)) fun _ => ℓ y
      show ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s (A y) ∘ ℓ y) 0‖ ≤ _
      rw [e1]
      refine e2.trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h3 : ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s (A y)) (ℓ y 0)‖ ≤ Cm * s ^ i := by simpa using c2
      have h4 : ‖ℓ y‖ ^ i ≤ ρ ^ i := pow_le_pow_left₀ (norm_nonneg (ℓ y)) (hρ y) i
      calc ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s (A y)) (ℓ y 0)‖ * ‖ℓ y‖ ^ i ≤ (Cm * s ^ i) * ρ ^ i := by
            gcongr
        _ ≤ (Cm * ρ * s) ^ i := by
            have : Cm ≤ Cm ^ i := by
              calc Cm = Cm ^ 1 := (pow_one _).symm
                _ ≤ Cm ^ i := pow_le_pow_right₀ hCm1 hi1
            rw [mul_pow, mul_pow]
            have h5 : 0 ≤ ρ ^ i * s ^ i := by positivity
            nlinarith
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => ?_
    have e3 := ContinuousLinearMap.iteratedFDeriv_comp_left (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => Lie N) y) hh (x := 0) (i := i) (by exact_mod_cast hij)
    have e4 : (iteratedFDeriv ℝ i (Lib.SUChart.hmap s A ℓ) 0 m) y =
        iteratedFDeriv ℝ i (fun t => Lib.Misc.logExp s (A y) (ℓ y t)) 0 m := by
      exact (congrArg (fun F => F m) e3).symm
    rw [e4]
    exact (ContinuousMultilinearMap.le_opNorm _ m).trans (by gcongr; exact key y)

/-- If the slice is near `0` equal to `g ∘ h`, the conclusion of `logExp_comp_bound` holds for the slice. -/
theorem slice_of_eventuallyEq {n : ℕ} (hS : Facts.SU.Stmt N) {ι : Type} [Fintype ι] {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ s : ℝ, 0 < s → s ≤ 2 → ∀ A : Lie N,
      ContDiffAt ℝ i (Lib.Misc.logExp s A) 0 ∧ ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    (g : (ι → Lie N) → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ n) (hg : ContDiffAt ℝ j g 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2) (A : ι → Lie N) {k : ℕ} (ℓ : ι → (Fin k → ℝ) →L[ℝ] Lie N)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ y, ‖ℓ y‖ ≤ ρ) (T : (Fin k → ℝ) → ℝ)
    (hT : T =ᶠ[nhds 0] g ∘ Lib.SUChart.hmap s A ℓ) :
    ContDiffAt ℝ j T 0 ∧ ‖iteratedFDeriv ℝ j T 0‖ ≤
      j.factorial * (∑ i ∈ Finset.Icc 1 j, ‖iteratedFDeriv ℝ i g 0‖) * (Cm * ρ * s) ^ j := by
  obtain ⟨h1, h2⟩ := logExp_comp_bound hS hCm1 hCm g hj1 hj6 hg hs0 hs1 A ℓ hρ0 hρ
  refine ⟨h1.congr_of_eventuallyEq hT, ?_⟩
  rwa [(hT.iteratedFDeriv ℝ j).eq_of_nhds]

/-- The slice of a function which depends on the links of `Y` only. -/
theorem slice_dep {n : ℕ} (hS : Facts.SU.Stmt N) {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ s : ℝ, 0 < s → s ≤ 2 → ∀ A : Lie N,
      ContDiffAt ℝ i (Lib.Misc.logExp s A) 0 ∧ ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S]
    (f : Field S (SU N) → ℝ) (Y : Finset (Link S)) (hY : DependsOn f (Y : Set (Link S)))
    (τ : Link S → Link R) {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2)
    (A : Field R (Lie N)) {k : ℕ} (es : Fin k → Link R) (Xs : Fin k → Lie N) {r : ℝ} (hr : 0 ≤ r)
    (hXs : ∀ i, ‖Xs i‖ ≤ r)
    (hf : ContDiffAt ℝ j (chart f Y (fun y => expField (s • A) (τ y))) 0) :
    ContDiffAt ℝ j (Lib.Misc.sliceFn f τ s A es Xs) 0 ∧
    ‖iteratedFDeriv ℝ j (Lib.Misc.sliceFn f τ s A es Xs) 0‖ ≤
      j.factorial * (∑ i ∈ Finset.Icc 1 j,
        ‖derivX f Y (fun y => expField (s • A) (τ y)) i‖) * (Cm * (k * r) * s) ^ j := by
  classical
  let V0 : Field S (SU N) := fun y => expField (s • A) (τ y)
  let A' : ↥Y → Lie N := fun y => A (τ y.1)
  let ℓ : ↥Y → (Fin k → ℝ) →L[ℝ] Lie N := fun y => Lib.Misc.ellMap τ es Xs y.1
  have hev : Lib.Misc.sliceFn f τ s A es Xs =ᶠ[nhds 0] (chart f Y V0) ∘ Lib.SUChart.hmap s A' ℓ := by
    have hall : ∀ᶠ t in nhds (0 : Fin k → ℝ), ∀ y : ↥Y, expSU (Lib.Misc.logExp s (A' y) (ℓ y t)) =
        expSU (s • (A' y + ℓ y t)) * expSU (-(s • A' y)) := by
      rw [Filter.eventually_all]
      intro y
      exact Lib.Misc.eventually_exp_logExp hS (fun t => ℓ y t) 0 (ℓ y).continuous.continuousAt (map_zero _) s
        (A' y)
    filter_upwards [hall] with t ht
    show f _ = f _
    apply hY
    intro y hy
    have hy' : y ∈ Y := hy
    have h1 := Lib.Misc.coord_eq (ht ⟨y, hy'⟩)
    have h2 : ℓ ⟨y, hy'⟩ t = (∑ i, t i • atLink (es i) (Xs i)) (τ y) := Lib.Misc.ellMap_apply τ es Xs y t
    simp only [expMul, extendZero, dif_pos hy', Lib.SUChart.hmap, V0, expField, Pi.smul_apply]
    rw [h1, h2]
    simp [A']
  have hρ : ∀ y, ‖ℓ y‖ ≤ k * r := fun y => Lib.Misc.norm_ellMap_le τ es Xs hXs y.1
  have hρ0 : (0 : ℝ) ≤ k * r := by positivity
  exact slice_of_eventuallyEq hS hCm1 hCm (chart f Y V0) hj1 hj6 hf hs0 hs1 A' ℓ hρ0 hρ _ hev

/-- The constants of `Calc.ExpBoundsStmt` in the form used here. -/
def CmProp (N n : ℕ) (Cm : ℝ) : Prop :=
  1 ≤ Cm ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ s : ℝ, 0 < s → s ≤ 2 → ∀ A : Lie N,
    ContDiffAt ℝ i (Lib.Misc.logExp s A) 0 ∧ ‖iteratedFDeriv ℝ i (Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i

theorem exists_CmProp (hE : Facts.Calc.ExpBoundsStmt N) (n : ℕ) : ∃ Cm : ℝ, CmProp N n Cm :=
  (exists_Cm hE n).imp fun _ h => h

/-- The slice of a term at any point: `C^j`, and the derivative of order `j` is bounded by
`|κ| j! (Cm k r s)^j Σ_{l ≤ j} ‖D^l f‖_∞`. -/
theorem termSlice_bound (hS : Facts.SU.Stmt N) {n : ℕ} {Cm : ℝ} (hC : CmProp N n Cm)
    {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] (κ : ℝ)
    (f : Field S (SU N) → ℝ) (Y : Finset (Link S)) (hY : DependsOn f (Y : Set (Link S)))
    (hf : ∀ U : Field S (SU N), ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (chart f Y U) 0)
    (τ : Link S → Link R) {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2)
    (A : Field R (Lie N)) {k : ℕ} (es : Fin k → Link R) (Xs : Fin k → Lie N) {r : ℝ} (hr : 0 ≤ r)
    (hXs : ∀ i, ‖Xs i‖ ≤ r) (t0 : Fin k → ℝ) :
    ContDiffAt ℝ j (fun t => κ * Lib.Misc.sliceFn f τ s A es Xs t) t0 ∧
    ENNReal.ofReal ‖iteratedFDeriv ℝ j (fun t => κ * Lib.Misc.sliceFn f τ s A es Xs t) t0‖ ≤
      ENNReal.ofReal (|κ| * (j.factorial * (Cm * (k * r) * s) ^ j)) * Lib.OneStep.Dsum f Y j := by
  set A0 : Field R (Lie N) := A + ∑ i, t0 i • atLink (es i) (Xs i) with hA0
  have hf' : ContDiffAt ℝ j (chart f Y (fun y => expField (s • A0) (τ y))) 0 :=
    (hf _).of_le (by exact_mod_cast hj6)
  obtain ⟨h1, h2⟩ := slice_dep hS hC.1 hC.2 f Y hY τ hj1 hj6 hs0 hs1 A0 es Xs hr hXs hf'
  have hG : ContDiffAt ℝ j (fun z => κ * Lib.Misc.sliceFn f τ s A0 es Xs z) 0 := contDiffAt_const.mul h1
  have hFG : (fun t => κ * Lib.Misc.sliceFn f τ s A es Xs t) =
      (fun z => κ * Lib.Misc.sliceFn f τ s A0 es Xs z) ∘ (fun t => t - t0) := by
    funext t
    simp only [Function.comp]
    rw [← Lib.Misc.sliceFn_shift, add_sub_cancel]
  have hFG' : (fun z => κ * Lib.Misc.sliceFn f τ s A0 es Xs z) =
      fun z => (fun t => κ * Lib.Misc.sliceFn f τ s A es Xs t) (t0 + z) := by
    funext z
    show κ * Lib.Misc.sliceFn f τ s A0 es Xs z = κ * Lib.Misc.sliceFn f τ s A es Xs (t0 + z)
    rw [Lib.Misc.sliceFn_shift]
  refine ⟨?_, ?_⟩
  · rw [hFG]
    have hG' : ContDiffAt ℝ j (fun z => κ * Lib.Misc.sliceFn f τ s A0 es Xs z) (t0 - t0) := by
      simpa using hG
    exact ContDiffAt.comp (g := fun z => κ * Lib.Misc.sliceFn f τ s A0 es Xs z) (f := fun t => t - t0) t0 hG'
      (contDiffAt_id.sub contDiffAt_const)
  · have e1 : iteratedFDeriv ℝ j (fun t => κ * Lib.Misc.sliceFn f τ s A es Xs t) t0 =
        iteratedFDeriv ℝ j (fun z => κ * Lib.Misc.sliceFn f τ s A0 es Xs z) 0 := by
      have := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
        (f := fun t => κ * Lib.Misc.sliceFn f τ s A es Xs t) j t0 0
      rw [add_zero] at this
      rw [hFG']
      exact this.symm
    have e2 : iteratedFDeriv ℝ j (fun z => κ * Lib.Misc.sliceFn f τ s A0 es Xs z) 0 =
        κ • iteratedFDeriv ℝ j (Lib.Misc.sliceFn f τ s A0 es Xs) 0 :=
      iteratedFDeriv_const_smul_apply' (a := κ) h1
    rw [e1, e2, norm_smul, Real.norm_eq_abs]
    set M := ‖iteratedFDeriv ℝ j (Lib.Misc.sliceFn f τ s A0 es Xs) 0‖
    have hD := Lib.OneStep.ofReal_sum_norm_le_Dsum f Y (fun y => expField (s • A0) (τ y)) j
    have hc : 0 ≤ |κ| * (j.factorial * (Cm * (k * r) * s) ^ j) := by
      have : 0 ≤ Cm := by linarith [hC.1]
      positivity
    calc ENNReal.ofReal (|κ| * M)
        ≤ ENNReal.ofReal (|κ| * (↑j.factorial * (∑ i ∈ Finset.Icc 1 j,
            ‖derivX f Y (fun y => expField (s • A0) (τ y)) i‖) * (Cm * (↑k * r) * s) ^ j)) := by
          gcongr
      _ = ENNReal.ofReal (|κ| * (j.factorial * (Cm * (k * r) * s) ^ j)) *
            ENNReal.ofReal (∑ i ∈ Finset.Icc 1 j,
              ‖derivX f Y (fun y => expField (s • A0) (τ y)) i‖) := by
          rw [← ENNReal.ofReal_mul hc]
          congr 1
          ring
      _ ≤ _ := by gcongr

/-- The terms are `C⁶` along every slice. -/
theorem smoothSlices_termFn (hS : Facts.SU.Stmt N) {n : ℕ} {Cm : ℝ} (hC : CmProp N n Cm)
    {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] (κ : ℝ)
    (f : Field S (SU N) → ℝ) (Y : Finset (Link S)) (hY : DependsOn f (Y : Set (Link S)))
    (hf : ∀ U : Field S (SU N), ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (chart f Y U) 0)
    (τ : Link S → Link R) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2) (hn : 1 ≤ n) :
    SmoothSlices n (Lib.OneStep.termFn κ f τ s : Field R (Lie N) → ℝ) := by
  intro k A es Xs
  have hr : ∀ i, ‖Xs i‖ ≤ ∑ i, ‖Xs i‖ := fun i =>
    Finset.single_le_sum (f := fun i => ‖Xs i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  rw [contDiff_iff_contDiffAt]
  intro t0
  have := (termSlice_bound hS hC κ f Y hY hf τ (j := n) hn le_rfl hs0 hs1 A es Xs
    (Finset.sum_nonneg fun i _ => norm_nonneg _) hr t0).1
  exact_mod_cast this

/-- The mixed derivative of a term in unit directions at links `e_1, …, e_k`: at most
`|κ| k! (Cm k s)^k Σ_{l ≤ k} ‖D^l f‖_∞` if all `e_i` lie in the support `Sset ⊇ τ(Y)`, and `0` otherwise. -/
theorem enorm_dirDeriv_termFn_le (hS : Facts.SU.Stmt N) {n : ℕ} {Cm : ℝ} (hC : CmProp N n Cm)
    {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] (κ : ℝ)
    (f : Field S (SU N) → ℝ) (Y : Finset (Link S)) (hY : DependsOn f (Y : Set (Link S)))
    (hf : ∀ U : Field S (SU N), ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (chart f Y U) 0)
    (τ : Link S → Link R) (Sset : Finset (Link R)) (hτ : ∀ y ∈ Y, τ y ∈ Sset) {k : ℕ} (hk1 : 1 ≤ k)
    (hk6 : k ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2) (A : Field R (Lie N))
    (es : Fin k → Link R) (Xs : Fin k → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖dirDeriv (Lib.OneStep.termFn κ f τ s : Field R (Lie N) → ℝ) A es Xs‖ₑ ≤
      if ∀ i, es i ∈ Sset then
        ENNReal.ofReal (|κ| * (k.factorial * (Cm * (k * 1) * s) ^ k)) * Lib.OneStep.Dsum f Y k else 0 := by
  have hb := termSlice_bound hS hC κ f Y hY hf τ hk1 hk6 hs0 hs1 A es Xs zero_le_one hXs 0
  have hd : dirDeriv (Lib.OneStep.termFn κ f τ s : Field R (Lie N) → ℝ) A es Xs =
      iteratedFDeriv ℝ k (fun t => κ * Lib.Misc.sliceFn f τ s A es Xs t) 0 (fun i => Pi.single i 1) := rfl
  split_ifs with h
  · rw [hd, Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal (Lib.Torus.abs_units_le _)).trans hb.2
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    have hz : dirDeriv (Lib.OneStep.termFn κ f τ s : Field R (Lie N) → ℝ) A es Xs = 0 := by
      rw [hd]
      apply Lib.Taylor.iteratedFDeriv_units_eq_zero _ i₀ _ hb.1
      intro t
      show κ * Lib.Misc.sliceFn f τ s A es Xs (Function.update t i₀ 0) = κ * Lib.Misc.sliceFn f τ s A es Xs t
      unfold Lib.Misc.sliceFn
      congr 1
      apply hY
      intro y hy
      have hne : es i₀ ≠ τ y := fun h => hi₀ (h ▸ hτ y hy)
      simp only [expField, Pi.smul_apply, Pi.add_apply, Finset.sum_apply]
      congr 3
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simp [atLink, hne]
      · simp [Function.update_of_ne hi]
    rw [hz]
    simp

section

variable {R : Type} [CommRing R] [DecidableEq R] {d : Decomp R N} {κ s : ℝ}
  {G : d.ι → Field R (SU N) → ℝ} {T : d.ι → Finset (Link R)}

theorem CoverTerms.smoothSlices (h : Lib.OneStep.CoverTerms d κ s G T) (hS : Facts.SU.Stmt N) {Cm : ℝ}
    (hC : CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 2) (i : d.ι) : SmoothSlices 6 (d.term i) := by
  rw [h.term_eq i]
  exact smoothSlices_termFn hS hC κ (G i) (T i) (h.dep i) (h.smooth i) id hs0 hs1 (by norm_num)

/-- The largest derivative of a term in unit directions. -/
theorem CoverTerms.dirDerivSup_le (h : Lib.OneStep.CoverTerms d κ s G T) (hS : Facts.SU.Stmt N) {Cm : ℝ}
    (hC : CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 2) (i : d.ι) {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (A : Field R (Lie N)) (es : Fin k → Link R) :
    dirDerivSup (d.term i) A es ≤ if ∀ l, es l ∈ T i then
      ENNReal.ofReal (|κ| * (k.factorial * (Cm * (k * 1) * s) ^ k)) * Lib.OneStep.Dsum (G i) (T i) k else 0 := by
  refine iSup₂_le fun Xs hXs => ?_
  rw [h.term_eq i]
  exact enorm_dirDeriv_termFn_le hS hC κ (G i) (T i) (h.dep i) (h.smooth i) id (T i)
    (fun y hy => hy) hk1 hk6 hs0 hs1 A es Xs hXs

/-- The sum over the tuples `(e_2, …, e_{j+1})` and the terms of the largest derivatives of the terms at
`(e₁, e_2, …, e_{j+1})`, with a weight `w` which is at most `Wt i` on the tuples in the support of the
term `i`: the supports contribute `|T_i|^j`. -/
theorem CoverTerms.tsum_le (h : Lib.OneStep.CoverTerms d κ s G T) (hS : Facts.SU.Stmt N) {Cm : ℝ}
    (hC : CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 2) {j : ℕ} (hj : j + 1 ≤ 6) (A : Field R (Lie N))
    (e₁ : Link R) (w : (Fin j → Link R) → ℝ≥0∞) (Wt : d.ι → ℝ≥0∞) (Q : d.ι → Prop)
    [DecidablePred Q] (hw : ∀ i es, e₁ ∈ T i → (∀ l, es l ∈ T i) → w es ≤ Wt i) :
    ∑' es : Fin j → Link R, w es * ∑' i, (if Q i then
        dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0) ≤
      ∑' i, if (Q i ∧ e₁ ∈ T i) then ((T i).card : ℝ≥0∞) ^ j * (Wt i *
        (ENNReal.ofReal (|κ| * ((j + 1).factorial * (Cm * ((j + 1 : ℕ) * 1) * s) ^ (j + 1))) *
          Lib.OneStep.Dsum (G i) (T i) (j + 1))) else 0 :=
  Lib.OneStep.tsum_dirDerivSup_le A e₁
    (fun i => ENNReal.ofReal (|κ| * ((j + 1).factorial * (Cm * ((j + 1 : ℕ) * 1) * s) ^ (j + 1))) * Lib.OneStep.Dsum (G i) (T i) (j + 1))
    (fun i es => (Lib.OneStep.CoverTerms.dirDerivSup_le h) hS hC hs0 hs1 i
    (k := j + 1) (by omega) hj A es) w Wt Q hw

/-- Termwise differentiation on a torus. -/
theorem CoverTerms.torusTermwise {L : ℕ+} {d : Decomp (Torus L) N} {κ s : ℝ}
    {G : d.ι → Field (Torus L) (SU N) → ℝ} {T : d.ι → Finset (Link (Torus L))}
    (h : Lib.OneStep.CoverTerms d κ s G T) (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : CmProp N 6 Cm) (hs0 : 0 < s)
    (hs1 : s ≤ 2) (f : Field (Torus L) (Lie N) → ℝ) (hreal : d.RealizesOn Set.univ f)
    (hfin : ∀ l, l ≤ 6 → ∑' i, supDeriv (G i) (T i) l ≠ ⊤) : Data.TorusTermwise d f := by
  refine Lib.Torus.torusTermwise_of_bounds d f hreal ((Lib.OneStep.CoverTerms.smoothSlices h) hS hC hs0 hs1) ?_
  intro k A es Xs
  set r : ℝ := ∑ i, ‖Xs i‖ with hr_def
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hr : ∀ i, ‖Xs i‖ ≤ r := fun i =>
    Finset.single_le_sum (f := fun i => ‖Xs i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  let b : ℕ → d.ι → ℝ≥0∞ := fun j i => if j = 0 then ENNReal.ofReal |κ| * supDeriv (G i) (T i) 0 else
    ENNReal.ofReal (|κ| * (j.factorial * (Cm * (k * r) * s) ^ j)) * Lib.OneStep.Dsum (G i) (T i) j
  have hbfin : ∀ j, j ≤ 6 → ∑' i, b j i ≠ ⊤ := by
    intro j hj
    by_cases hj0 : j = 0
    · simp only [b, if_pos hj0]
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin 0 (Nat.zero_le _))
    · simp only [b, if_neg hj0]
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lib.OneStep.tsum_Dsum_ne_top G T j hfin hj)
  refine ⟨fun j i => (b j i).toReal, fun j hj => ENNReal.summable_toReal (hbfin j hj),
    fun j hj i t => ?_⟩
  have hbi : b j i ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top (hbfin j hj) i
  have hterm : (fun t : Fin k → ℝ => d.term i (A + ∑ l, t l • atLink (es l) (Xs l))) =
      fun t => κ * Lib.Misc.sliceFn (G i) id s A es Xs t := by
    funext t
    rw [h.term i]
    rfl
  rw [hterm]
  refine (ENNReal.ofReal_le_iff_le_toReal hbi).1 ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp only [b, if_true]
    exact Lib.Misc.termSlice_bound0 κ (G i) (T i) id s A es Xs t
  · simp only [b, if_neg hj1.ne']
    exact (termSlice_bound hS hC κ (G i) (T i) (h.dep i) (h.smooth i) id hj1 hj hs0 hs1 A es Xs hr0
      hr t).2

end

section

variable {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] {d : Decomp R N} {κ s : ℝ}
  {G : d.ι → Field R (SU N) → ℝ} {T : d.ι → Finset (Link R)}

theorem CoverTerms.sum_le (h : Lib.OneStep.CoverTerms d κ s G T) (hS : Facts.SU.Stmt N) {Cm : ℝ}
    (hC : CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 2) {j : ℕ} (hj : j + 1 ≤ 6) (D : ℝ) (hD : 0 ≤ D)
    (A : Field R (Lie N)) (e₁ : Link R) (Q : d.ι → Prop) [DecidablePred Q] (u : d.ι → ℕ)
    (hu : ∀ i, sdiam (T i) ≤ u i) (hcard : ∀ i, (T i).card ≤ 4 * (2 * u i + 1) ^ 4) :
    ∑' es : Fin j → Link R, ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link R) : ℝ)) ^ D) *
        ∑' i, (if Q i then dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0) ≤
      ∑' i, if (Q i ∧ e₁ ∈ T i) then
        ENNReal.ofReal (Lib.OneStep.Mconst κ Cm j * (1 + (u i : ℝ)) ^ (D + 4 * (j : ℝ)) * s ^ (j + 1)) *
          Lib.OneStep.Dsum (G i) (T i) (j + 1) else 0 := by
  have hCm : 0 ≤ Cm := by linarith [hC.1]
  refine ((Lib.OneStep.CoverTerms.tsum_le h) hS hC hs0 hs1 hj A e₁ _ (fun i => ENNReal.ofReal ((1 + (u i : ℝ)) ^ D)) Q ?_).trans ?_
  · intro i es he hes
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link R) ≤ u i := by
      refine (Lib.Graphs.tupleDiam_le _ ?_).trans (hu i)
      intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using he
      · simpa using hes l
    have h2 : (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link R) : ℝ) ≤ u i := by exact_mod_cast h1
    gcongr
  · refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hq : Q i ∧ e₁ ∈ T i
    · rw [if_pos hq, if_pos hq]
      exact Lib.OneStep.weight_le (G i) (T i) κ Cm s D hCm hs0.le j (u i) (hcard i)
    · rw [if_neg hq, if_neg hq]

end

end YMFlow.Lib.OneStep
