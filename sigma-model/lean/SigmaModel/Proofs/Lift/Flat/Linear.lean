module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Lift.Flat.Geometry
import SigmaModel.Proofs.Lift.Flat.Kernels
import SigmaModel.Proofs.Lift.Flat.Matrix
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# LiftFlatLinear (L3883–L3890)

In the common pole coordinates the first frame variation is normal. The kinetic
row sum cancels the common part of the drift before division by the noise scale.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology
open Filter Set

namespace SigmaModel.LiftFlatLinear

noncomputable section

private def ScalarJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (C : ℝ) (f : E → ℝ) : Prop :=
  ∀ x ∈ W, ContDiffAt ℝ 4 f x ∧ ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j f x‖ ≤ C

private theorem scalarJet_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {C : ℝ} {f h : E → ℝ} (hf : ScalarJet W C f)
    (he : ∀ x ∈ W, h =ᶠ[𝓝 x] f) : ScalarJet W C h := by
  intro x hx
  refine ⟨(hf x hx).1.congr_of_eventuallyEq (he x hx), fun j hj => ?_⟩
  rw [((he x hx).iteratedFDeriv ℝ j).eq_of_nhds]
  exact (hf x hx).2 j hj

private theorem scalarJet_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {C : ℝ} {f : E → ℝ} (hf : ScalarJet W C f) (b : ℝ) :
    ScalarJet W (|b| * C) (fun x => b * f x) := by
  intro x hx
  refine ⟨contDiffAt_const.mul (hf x hx).1, fun j hj => ?_⟩
  have hc := (hf x hx).1.of_le (show (j : WithTop ℕ∞) ≤ 4 by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (b • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (a := b) hc, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hf x hx).2 j hj) (abs_nonneg _)

private theorem scalarJet_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {C D : ℝ} {f h : E → ℝ} (hf : ScalarJet W C f) (hh : ScalarJet W D h) :
    ScalarJet W (C + D) (fun x => f x + h x) := by
  intro x hx
  refine ⟨(hf x hx).1.add (hh x hx).1, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (f + h) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf x hx).1.of_le hj') ((hh x hx).1.of_le hj')]
  exact (norm_add_le _ _).trans (add_le_add ((hf x hx).2 j hj) ((hh x hx).2 j hj))

private theorem scalarJet_sum {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {C : I → ℝ} {f : I → E → ℝ} (hf : ∀ i, ScalarJet W (C i) (f i)) :
    ScalarJet W (∑ i, C i) (fun x => ∑ i, f i x) := by
  intro x hx
  refine ⟨ContDiffAt.sum (fun i _ => (hf i x hx).1), fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hf i x hx).1.of_le hj')]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hf i x hx).2 j hj)

private theorem scalarJet_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (c : ℝ) : ScalarJet W |c| (fun _ => c) := by
  intro x _
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  by_cases hj : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne hj c]
    simp

private theorem pi_jet {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {C : ℝ} (hC : 0 ≤ C) {f : E → I → ℝ}
    (hf : ∀ i, ScalarJet W C (fun x => f x i)) : LiftJetLe 4 W C f := by
  have hs x hx : ContDiffAt ℝ 4 f x := contDiffAt_pi.mpr fun i => (hf i x hx).1
  refine ⟨fun x hx => (hs x hx).contDiffWithinAt, fun j hj x hx => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro m
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let P : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := congrArg (fun A : E [×j]→L[ℝ] ℝ => A m)
    (P.iteratedFDeriv_comp_left (hs x hx) (by exact_mod_cast hj))
  change iteratedFDeriv ℝ j (fun y => f y i) x m = (iteratedFDeriv ℝ j f x m) i at he
  rw [← he]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hf i x hx).2 j hj) (by positivity))

private theorem matrix_jet {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {C : ℝ} (hC : 0 ≤ C) {f : E → Matrix I I ℝ}
    (hf : ∀ i j, ScalarJet W C (fun x => f x i j)) : LiftJetLe 4 W C f := by
  have hs x hx : ContDiffAt ℝ 4 f x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (hf i j x hx).1
  refine ⟨fun x hx => (hs x hx).contDiffWithinAt, fun j hj x hx => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro m
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i k => ?_
  let R : (I → I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.proj i
  let Q : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let P : Matrix I I ℝ →L[ℝ] ℝ := Q.comp R
  have he := congrArg (fun A : E [×j]→L[ℝ] ℝ => A m)
    (P.iteratedFDeriv_comp_left (hs x hx) (by exact_mod_cast hj))
  change iteratedFDeriv ℝ j (fun y => f y i k) x m = (iteratedFDeriv ℝ j f x m) i k at he
  rw [← he]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hf i k x hx).2 j hj) (by positivity))

private theorem jet_affine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U S : Set F} {f : F → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 4 f U) (hSU : S ⊆ U) {C : ℝ}
    (hC : ∀ j : ℕ, j ≤ 4 → ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ C)
    (a : F) (B : E →L[ℝ] F) (hB : ‖B‖ ≤ 1) {W : Set E}
    (hW : ∀ x ∈ W, a + B x ∈ S) :
    ScalarJet W C (fun x => f (a + B x)) := by
  let T := (fun y : F => a + y) ⁻¹' U
  have hT : IsOpen T := hU.preimage (continuous_const.add continuous_id)
  let f' : F → ℝ := fun y => f (a + y)
  have hf' : ContDiffOn ℝ 4 f' T :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx => hx)
  have hTB : IsOpen (B ⁻¹' T) := hT.preimage B.continuous
  have hBW (x) (hx : x ∈ W) : B x ∈ T := hSU (hW x hx)
  intro x hx
  refine ⟨(hf'.contDiffAt (hT.mem_nhds (hBW x hx))).comp x B.contDiff.contDiffAt, ?_⟩
  intro j hj
  have hbxt : x ∈ B ⁻¹' T := hBW x hx
  change ‖iteratedFDeriv ℝ j (f' ∘ B) x‖ ≤ C
  rw [← iteratedFDerivWithin_of_isOpen j hTB hbxt,
    B.iteratedFDerivWithin_comp_right hf' hT.uniqueDiffOn hTB.uniqueDiffOn (hBW x hx)
      (by exact_mod_cast hj),
    iteratedFDerivWithin_of_isOpen j hT (hBW x hx)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  change ‖iteratedFDeriv ℝ j (fun y => f (a + y)) (B x)‖ * (∏ _ : Fin j, ‖B‖) ≤ C
  rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg B) hB)).trans
    (hC j hj _ (hW x hx))

private theorem compact_bounds {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S U : Set F} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) (f : I → F → ℝ)
    (hf : ∀ i, ContDiffOn ℝ 4 (f i) U) :
    ∃ B : ℝ, 0 < B ∧ ∀ i (j : ℕ), j ≤ 4 → ∀ x ∈ S, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B := by
  classical
  have he (q : I × Fin 5) : ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ q.2 (f q.1) x‖ ≤ C := by
    have hq : (q.2.val : WithTop ℕ∞) ≤ 4 := by
      exact_mod_cast (Nat.le_of_lt_succ q.2.isLt)
    exact hS.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (hf q.1) hU hq).mono hSU)
  choose C hC using he
  refine ⟨1 + ∑ q, |C q|, by positivity, ?_⟩
  intro i j hj x hx
  let q : I × Fin 5 := (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact (hC q x hx).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ q)).trans
      (le_add_of_nonneg_left zero_le_one)))

private def localVector {Y : Type} [Fintype Y] {n : ℕ} (y : Y) :
    (Y × Fin n → ℝ) →L[ℝ] Amb n :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm : _ →L[ℝ] _).comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (y, i))

private theorem localVector_norm {Y : Type} [Fintype Y] {n : ℕ} (y : Y) :
    ‖(localVector y : (Y × Fin n → ℝ) →L[ℝ] Amb n)‖ ≤ n + 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      change w (y, i) ^ 2 ≤ ‖w‖ ^ 2
      rw [← sq_abs (w (y, i))]
      have hz : |w (y, i)| ≤ ‖w‖ := norm_le_pi_norm w (y, i)
      exact pow_le_pow_left₀ (abs_nonneg _) hz _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

private def frameLinear {Y : Type} [Fintype Y] {n : ℕ} (r : ℝ) (x y : Y) :
    (Y × Fin n → ℝ) →L[ℝ] FrameParams n :=
  (0 : (Y × Fin n → ℝ) →L[ℝ] Amb n).prod
    ((0 : (Y × Fin n → ℝ) →L[ℝ] ℝ).prod ((r⁻¹ • localVector x).prod (r⁻¹ • localVector y)))

private theorem frameLinear_norm {Y : Type} [Fintype Y] {n : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (x y : Y) :
    ‖(frameLinear ((n + 1 : ℝ) * s) x y : (Y × Fin n → ℝ) →L[ℝ] FrameParams n)‖ ≤ 1 := by
  let r := (n + 1 : ℝ) * s
  have hr : 0 < r := mul_pos (by positivity) (zero_lt_one.trans_le hs)
  have hn : (n + 1 : ℝ) ≤ r := le_mul_of_one_le_right (by positivity) hs
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  have ho (z : Y) : ‖r⁻¹ • (localVector z w : Amb n)‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ r⁻¹ * (‖localVector z‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ r⁻¹ * (r * ‖w‖) := by
        gcongr
        exact (localVector_norm z).trans hn
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  change ‖((0 : Amb n), (0 : ℝ), r⁻¹ • localVector x w, r⁻¹ • localVector y w)‖ ≤ _
  simp only [Prod.norm_def, norm_zero, max_le_iff, one_mul]
  exact ⟨norm_nonneg _, norm_nonneg _, ho x, ho y⟩

private def frameInput {Y : Type} [Fintype Y] {n : ℕ} (e : Sph n) (k r : ℝ) (x y : Y)
    (w : Y × Fin n → ℝ) : FrameParams n :=
  ((e : Amb n), k, 0, 0) + frameLinear r x y w

private theorem frameInput_eq {Y : Type} [Fintype Y] {n : ℕ} (e : Sph n) (k r : ℝ)
    (x y : Y) (w : Y × Fin n → ℝ) :
    frameInput e k r x y w = ((e : Amb n), k, r⁻¹ • localVector x w, r⁻¹ • localVector y w) := by
  simp [frameInput, frameLinear]

private theorem frameInput_box {Y : Type} [Fintype Y] {n : ℕ} (e : Sph n) {k s : ℝ}
    (hk : |k| ≤ 1 / 4) (hs : 1 ≤ s) (x y : Y) {w : Y × Fin n → ℝ} (hw : ‖w‖ ≤ s) :
    frameInput e k ((n + 1 : ℝ) * s) x y w ∈ frameBox n := by
  let r := (n + 1 : ℝ) * s
  have hr : 0 < r := mul_pos (by positivity) (zero_lt_one.trans_le hs)
  have hlocal (z : Y) : ‖r⁻¹ • (localVector z w : Amb n)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')
    exact mul_le_mul (localVector_norm z) hw (norm_nonneg _) (by positivity)
  rw [frameInput_eq]
  exact ⟨by simp, abs_le.mp hk,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hlocal x,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hlocal y⟩

private theorem frameInput_jet {Y : Type} [Fintype Y] {n : ℕ} (e : Sph n)
    {k s B : ℝ} (hk : |k| ≤ 1 / 4) (hs : 1 ≤ s) (x y : Y) {f : FrameParams n → ℝ}
    (hf : ContDiffOn ℝ 4 f (frameDomain n))
    (hB : ∀ j : ℕ, j ≤ 4 → ∀ u ∈ frameBox n, ‖iteratedFDeriv ℝ j f u‖ ≤ B) :
    ScalarJet {w | ‖w‖ ≤ s} B (fun w => f (frameInput e k ((n + 1 : ℝ) * s) x y w)) :=
  jet_affine (isOpen_frameDomain n) hf (frameBox_subset_domain n) hB _
    (frameLinear _ x y) (frameLinear_norm hs x y) (fun _ hw => frameInput_box e hk hs x y hw)

private def goodInputs {Y : Type} [Fintype Y] {n : ℕ} (e : Sph n) (k r : ℝ) :
    Set (Y × Fin n → ℝ) :=
  ⋂ y : Y, frameInput e k r y y ⁻¹' frameDomain n

private theorem isOpen_goodInputs {Y : Type} [Fintype Y] {n : ℕ} (e : Sph n) (k r : ℝ) :
    IsOpen (goodInputs (Y := Y) e k r) := by
  apply isOpen_iInter_of_finite
  intro y
  exact (isOpen_frameDomain n).preimage (continuous_const.add (frameLinear r y y).continuous)

private theorem box_subset_goodInputs {Y : Type} [Fintype Y] {n : ℕ} (e : Sph n) {k s : ℝ}
    (hk : |k| ≤ 1 / 4) (hs : 1 ≤ s) :
    {w | ‖w‖ ≤ s} ⊆ goodInputs (Y := Y) e k ((n + 1 : ℝ) * s) := by
  intro w hw
  exact Set.mem_iInter.mpr fun y =>
    frameBox_subset_domain n (frameInput_box e hk hs y y hw)

private theorem goodInputs_small {Y : Type} [Fintype Y] {n : ℕ} {e : Sph n} {k r : ℝ}
    {w : Y × Fin n → ℝ} (hw : w ∈ goodInputs e k r) (y : Y) :
    ‖k • Bg.spinProj (e : Amb n) (r⁻¹ • localVector y w)‖ < 1 := by
  have h : frameInput e k r y y w ∈ frameDomain n := Set.mem_iInter.mp hw y
  rw [frameInput_eq] at h
  exact h.1

private theorem normalized_output {X Y : Type} [Fintype Y] {n : ℕ} (D : LiftChart X Y n)
    (e : Sph n) {r : ℝ} (hr : 0 < r) {w : Y × Fin n → ℝ}
    (hw : w ∈ goodInputs e (spinNoise D.strength * r) r) (y : Y) :
    (D.outputAt e w y : Amb n) =
      framePoint e (spinNoise D.strength * r) (r⁻¹ • localVector y w) := by
  apply outputAt_framePoint D
  · change _ • Bg.spinProj (e : Amb n) (localVector y w) = _
    rw [Bg.ZonalWeighted.proj_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  · exact goodInputs_small hw y

private theorem precision_formula {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (D : LiftChart X Y n) (M : Matrix X X ℝ) (e : Sph n) {r : ℝ} (hr : 0 < r)
    {w : Y × Fin n → ℝ} (hw : w ∈ goodInputs e (spinNoise D.strength * r) r)
    (i j : LiftChart.Coord X n) :
    let V := D.outputAt e w
    let R := D.commonFrame e V
    let k := spinNoise D.strength * r
    (Rᵀ * D.precision V * R - D.flatPrecision e M) i j =
      ((D.kinetic + D.avgᵀ * D.avg) i.1 j.1 * k ^ 2) *
        precisionCoeff i.2 j.2 (frameInput e k r (D.parent i.1) (D.parent j.1) w) +
      (D.kinetic i.1 j.1 - M i.1 j.1) * inner ℝ (poleAxis e i.2) (poleAxis e j.2) := by
  dsimp only
  have hv y := normalized_output D e hr hw y
  have h x : -1 < inner ℝ (e : Amb n) (D.outputAt e w (D.parent x) : Amb n) := by
    rw [hv]
    exact framePoint_nonantipodal e _ _
  rw [precision_entry D e _ h, frameInput_eq]
  dsimp only
  simp only [hv]
  have he := precisionCoeff_spec e (spinNoise D.strength * r)
    (r⁻¹ • localVector (D.parent i.1) w) (r⁻¹ • localVector (D.parent j.1) w) i.2 j.2
  simp only [poleAxis] at he ⊢
  rw [he]
  ring

private theorem drift_formula {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (D : LiftChart X Y n) (M : Matrix X X ℝ) (e : Sph n) {r : ℝ} (hr : 0 < r)
    (hg : 0 < spinNoise D.strength)
    (hrow : ∀ x, ∑ y, D.kinetic x y = 0)
    {w : Y × Fin n → ℝ} (hw : w ∈ goodInputs e (spinNoise D.strength * r) r)
    (i : LiftChart.Coord X n) :
    let V := D.outputAt e w
    let R := D.commonFrame e V
    let g := spinNoise D.strength
    let k := g * r
    ((Rᵀ *ᵥ D.drift V) - D.flatDrift e M w) i =
      ∑ y, ((D.kinetic i.1 y * (g ^ 2 * r ^ 3)) *
          driftCoeff i.2 (frameInput e k r (D.parent i.1) (D.parent y) w) +
        ((D.kinetic i.1 y - M i.1 y) * r) *
          linearCoeff i.2 (frameInput e k r (D.parent i.1) (D.parent y) w)) := by
  let g := spinNoise D.strength
  let k := g * r
  let V := D.outputAt e w
  let u (y : X) := r⁻¹ • localVector (D.parent y) w
  let t := poleAxis e i.2
  let R := Bg.shortestRotation (e : Amb n) (V (D.parent i.1) : Amb n)
  let ℓ (y : X) := inner ℝ t (u y)
  let f (y : X) := driftCoeff i.2 (e, k, u i.1, u y)
  have hv (y : X) : (V (D.parent y) : Amb n) = framePoint e k (u y) :=
    normalized_output D e hr hw _
  have h x : -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n) := by
    rw [hv]
    exact framePoint_nonantipodal e _ _
  dsimp only
  rw [drift_entry D e _ h]
  have h₁ (y : X) : inner ℝ (R t) (V (D.parent y) : Amb n) =
      k * (ℓ y - ℓ i.1) + k ^ 3 * f y := by
    dsimp only [R]
    rw [hv, hv]
    exact driftCoeff_spec e k (u i.1) (u y) i.2 (goodInputs_small hw _)
  have h₂ (y : X) : inner ℝ t (localVector (D.parent y) w) = r * ℓ y := by
    dsimp only [ℓ, u]
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  change g⁻¹ * (∑ y, D.kinetic i.1 y * inner ℝ (R t) (V (D.parent y) : Amb n)) -
    (∑ y, M i.1 y * inner ℝ t (localVector (D.parent y) w)) = _
  simp only [h₁, h₂, frameInput_eq]
  have hz : ∑ y, D.kinetic i.1 y * (r * ℓ i.1) = 0 := by
    rw [← Finset.sum_mul, hrow, zero_mul]
  rw [Finset.mul_sum]
  have he (y : X) : g⁻¹ * (D.kinetic i.1 y * (k * (ℓ y - ℓ i.1) + k ^ 3 * f y)) =
      D.kinetic i.1 y * (g ^ 2 * r ^ 3) * f y + D.kinetic i.1 y * (r * ℓ y) -
        D.kinetic i.1 y * (r * ℓ i.1) := by
    have hgne : g ≠ 0 := hg.ne'
    dsimp only [k]
    field_simp [hgne]
    ring
  simp only [he, Finset.sum_sub_distrib, hz, sub_zero]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  change _ = D.kinetic i.1 y * (g ^ 2 * r ^ 3) * f y +
    (D.kinetic i.1 y - M i.1 y) * r * ℓ y
  ring

private theorem eventually_frame_scale (n : ℕ) :
    ∀ᶠ b : ℝ in atTop, spinNoise b * ((n + 1 : ℝ) * Real.log b ^ 45) ≤ 1 / 4 := by
  have h := (isLittleO_log_rpow_rpow_atTop 45 (show 0 < (1 / 2 : ℝ) by norm_num)).def
    (show 0 < 1 / (4 * (n + 1 : ℝ)) by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop
    (1 : ℝ)] with b hb hb₁ hs
  rw [← show ((45 : ℕ) : ℝ) = 45 by norm_num, Real.rpow_natCast (Real.log b) 45,
    ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans hs) _), abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  have hsqrt : 0 < Real.sqrt b := Real.sqrt_pos.2 (zero_lt_one.trans_le hb₁)
  calc
    _ ≤ spinNoise b * ((n + 1 : ℝ) * (1 / (4 * (n + 1 : ℝ)) * Real.sqrt b)) := by
      gcongr
      unfold spinNoise
      positivity
    _ = _ := by unfold spinNoise; field_simp

private theorem b_inv_eq_noise_sq {b : ℝ} (hb : 0 < b) : b⁻¹ = spinNoise b ^ 2 := by
  rw [spinNoise, inv_pow, Real.sq_sqrt hb.le]

private theorem poleAxis_inner_le {n : ℕ} (e : Sph n) (i j : Fin n) :
    |inner ℝ (poleAxis e i) (poleAxis e j)| ≤ 1 := by
  have h (k : Fin n) : ‖poleAxis e k‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [poleAxis, Bg.ZonalWeighted.norm_sq_proj, PiLp.norm_single, norm_one, one_pow]
    exact sub_le_self _ (sq_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans (by
    simpa using (mul_le_mul (h i) (h j) (norm_nonneg _) zero_le_one))

private theorem coeff_bounds (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ (i j : Fin n) (m : ℕ), m ≤ 4 → ∀ p ∈ frameBox n,
        ‖iteratedFDeriv ℝ m (precisionCoeff i j) p‖ ≤ B) ∧
      (∀ (i : Fin n) (m : ℕ), m ≤ 4 → ∀ p ∈ frameBox n,
        ‖iteratedFDeriv ℝ m (driftCoeff i) p‖ ≤ B) ∧
      (∀ (i : Fin n) (m : ℕ), m ≤ 4 → ∀ p ∈ frameBox n,
        ‖iteratedFDeriv ℝ m (linearCoeff i) p‖ ≤ B) := by
  have h (I : Type) [Fintype I] (f : I → FrameParams n → ℝ)
      (hf : ∀ i, ContDiffOn ℝ 4 (f i) (frameDomain n)) :=
    compact_bounds (isCompact_frameBox n) (isOpen_frameDomain n) (frameBox_subset_domain n) f hf
  obtain ⟨BP, hp, hP⟩ := h _ (fun i : Fin n × Fin n => precisionCoeff i.1 i.2)
    (fun i => smooth_precisionCoeff i.1 i.2)
  obtain ⟨BD, hd, hD⟩ := h _ (fun i : Fin n => driftCoeff i) smooth_driftCoeff
  obtain ⟨BL, hl, hL⟩ := h _ (fun i : Fin n => linearCoeff i)
    (fun i => (smooth_linearCoeff i).contDiffOn)
  let B := 1 + BP + BD + BL
  refine ⟨B, by dsimp [B]; linarith, ?_, ?_, ?_⟩
  · intro i j m hm p h
    exact (hP (i, j) m hm p h).trans (by dsimp [B]; linarith)
  · intro i m hm p h
    exact (hD i m hm p h).trans (by dsimp [B]; linarith)
  · intro i m hm p h
    exact (hL i m hm p h).trans (by dsimp [B]; linarith)

private theorem scalarJet_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {C D : ℝ} {f : E → ℝ} (h : ScalarJet W C f) (hle : C ≤ D) :
    ScalarJet W D f := fun x hx => ⟨(h x hx).1, fun j hj => ((h x hx).2 j hj).trans hle⟩

private theorem abs_entry_le_row {I J : Type} [Fintype J] {M : I → J → ℝ} {r : ℝ}
    (h : ∀ i, ∑ j, |M i j| ≤ r) (i : I) (j : J) : |M i j| ≤ r :=
  (Finset.single_le_sum (fun j _ => abs_nonneg (M i j)) (Finset.mem_univ j)).trans (h i)

private theorem apply_precision_jet {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (D : LiftChart X Y n) (M : Matrix X X ℝ) (e : Sph n) {s g B K C A : ℝ}
    (hs : 1 ≤ s) (hge : g = spinNoise D.strength) (hg : 0 < g)
    (hB : 1 ≤ B) (hK : 0 < K) (hC : 0 < C) (hA : 0 ≤ A)
    (hCut : ∀ x, ∑ y, |D.kinetic x y| ≤ K)
    (hDif : ∀ x, ∑ y, |D.kinetic x y - M x y| ≤ C * g ^ 2)
    (hAvg : ∀ x y, |(D.avgᵀ * D.avg) x y| ≤ A)
    (hP : ∀ (i j : Fin n) (m : ℕ), m ≤ 4 → ∀ p ∈ frameBox n,
      ‖iteratedFDeriv ℝ m (precisionCoeff i j) p‖ ≤ B)
    (hk : |g * ((n + 1 : ℝ) * s)| ≤ 1 / 4) :
    let r := (n + 1 : ℝ) * s
    let V := D.outputAt e
    let R := fun w => D.commonFrame e (V w)
    LiftJetLe 4 {w | ‖w‖ ≤ s} (B * (K + A + C) * (g ^ 2 * r ^ 3))
      (fun w => (R w)ᵀ * D.precision (V w) * R w - D.flatPrecision e M) := by
  dsimp only
  let r := (n + 1 : ℝ) * s
  let k := g * r
  let q := g ^ 2 * r ^ 3
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hg0 : 0 ≤ g ^ 2 := sq_nonneg _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hka : 0 ≤ K + A := add_nonneg hK.le hA
  have hkq : k ^ 2 ≤ q := by
    dsimp [k, q]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) hg0
  have hgq : g ^ 2 ≤ q := le_mul_of_one_le_right hg0 (one_le_pow₀ hr)
  refine matrix_jet (mul_nonneg (mul_nonneg hB0 (add_nonneg hka hC.le)) hq) ?_
  intro i j
  let H := (D.kinetic + D.avgᵀ * D.avg) i.1 j.1
  let E := D.kinetic i.1 j.1 - M i.1 j.1
  let c := inner ℝ (poleAxis e i.2) (poleAxis e j.2)
  have hH : |H| ≤ K + A := (abs_add_le _ _).trans (add_le_add
    (abs_entry_le_row (M := fun x y => D.kinetic x y) hCut i.1 j.1) (hAvg _ _))
  have hE : |E| ≤ C * g ^ 2 :=
    abs_entry_le_row (M := fun x y => D.kinetic x y - M x y) hDif i.1 j.1
  have he (w) (hw : ‖w‖ ≤ s) :
      (fun z => ((D.commonFrame e (D.outputAt e z))ᵀ * D.precision (D.outputAt e z) *
        D.commonFrame e (D.outputAt e z) - D.flatPrecision e M) i j)
        =ᶠ[𝓝 w] (fun z => H * k ^ 2 *
          precisionCoeff i.2 j.2 (frameInput e k r (D.parent i.1) (D.parent j.1) z) + E * c) := by
    filter_upwards [(isOpen_goodInputs e k r).mem_nhds (box_subset_goodInputs e hk hs hw)] with z hz
    subst g
    exact precision_formula D M e hr0 hz i j
  apply scalarJet_congr _ (fun w hw => he w hw)
  have hF := frameInput_jet e hk hs (D.parent i.1) (D.parent j.1)
    (smooth_precisionCoeff i.2 j.2) (hP i.2 j.2)
  have h₁ := scalarJet_mul hF (H * k ^ 2)
  have h₂ := scalarJet_mul (scalarJet_const {w : Y × Fin n → ℝ | ‖w‖ ≤ s} c) E
  apply scalarJet_mono (scalarJet_add h₁ h₂)
  rw [abs_mul, abs_of_nonneg (sq_nonneg k)]
  calc
    _ ≤ (K + A) * q * B + (C * q) * B := by
      have heq : |E| ≤ C * q := hE.trans (mul_le_mul_of_nonneg_left hgq hC.le)
      gcongr
      exact (poleAxis_inner_le e i.2 j.2).trans hB
    _ = _ := by ring

private theorem apply_drift_jet {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (D : LiftChart X Y n) (M : Matrix X X ℝ) (e : Sph n) {s g B K C A : ℝ}
    (hs : 1 ≤ s) (hge : g = spinNoise D.strength) (hg : 0 < g)
    (hB : 1 ≤ B) (hK : 0 < K) (hC : 0 < C) (hA : 0 ≤ A)
    (hRow : ∀ x, ∑ y, D.kinetic x y = 0)
    (hCut : ∀ x, ∑ y, |D.kinetic x y| ≤ K)
    (hDif : ∀ x, ∑ y, |D.kinetic x y - M x y| ≤ C * g ^ 2)
    (hD : ∀ (i : Fin n) (m : ℕ), m ≤ 4 → ∀ p ∈ frameBox n,
      ‖iteratedFDeriv ℝ m (driftCoeff i) p‖ ≤ B)
    (hL : ∀ (i : Fin n) (m : ℕ), m ≤ 4 → ∀ p ∈ frameBox n,
      ‖iteratedFDeriv ℝ m (linearCoeff i) p‖ ≤ B)
    (hk : |g * ((n + 1 : ℝ) * s)| ≤ 1 / 4) :
    let r := (n + 1 : ℝ) * s
    let V := D.outputAt e
    let R := fun w => D.commonFrame e (V w)
    LiftJetLe 4 {w | ‖w‖ ≤ s} (B * (K + A + C) * (g ^ 2 * r ^ 3))
      (fun w => (R w)ᵀ *ᵥ D.drift (V w) - D.flatDrift e M w) := by
  dsimp only
  let r := (n + 1 : ℝ) * s
  let k := g * r
  let q := g ^ 2 * r ^ 3
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hka : 0 ≤ K + A := add_nonneg hK.le hA
  refine pi_jet (mul_nonneg (mul_nonneg hB0 (add_nonneg hka hC.le)) hq) ?_
  intro i
  let P := fun y w => frameInput e k r (D.parent i.1) (D.parent y) w
  let Krow := fun y => D.kinetic i.1 y
  let E := fun y => D.kinetic i.1 y - M i.1 y
  let f := fun y w => Krow y * q * driftCoeff i.2 (P y w) +
    E y * r * linearCoeff i.2 (P y w)
  have he (w) (hw : ‖w‖ ≤ s) :
      (fun z => ((D.commonFrame e (D.outputAt e z))ᵀ *ᵥ D.drift (D.outputAt e z) -
        D.flatDrift e M z) i) =ᶠ[𝓝 w] (fun z => ∑ y, f y z) := by
    filter_upwards [(isOpen_goodInputs e k r).mem_nhds (box_subset_goodInputs e hk hs hw)] with z hz
    subst g
    exact drift_formula D M e hr0 hg hRow hz i
  apply scalarJet_congr _ (fun w hw => he w hw)
  have hF (y : X) := frameInput_jet e hk hs (D.parent i.1) (D.parent y)
    (smooth_driftCoeff i.2) (hD i.2)
  have hG (y : X) := frameInput_jet e hk hs (D.parent i.1) (D.parent y)
    (smooth_linearCoeff i.2).contDiffOn (hL i.2)
  have hf (y : X) : ScalarJet {w | ‖w‖ ≤ s}
      (|Krow y * q| * B + |E y * r| * B) (f y) :=
    scalarJet_add (scalarJet_mul (hF y) (Krow y * q)) (scalarJet_mul (hG y) (E y * r))
  apply scalarJet_mono (scalarJet_sum hf)
  simp only [abs_mul, abs_of_nonneg hq, abs_of_nonneg hr0.le, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  calc
    _ ≤ K * q * B + (C * g ^ 2) * r * B := by
      gcongr
      · exact hCut i.1
      · exact hDif i.1
    _ ≤ K * q * B + C * q * B := by
      dsimp [q]
      rw [mul_assoc C (g ^ 2) r]
      gcongr
      exact le_self_pow₀ hr (by decide)
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hB0 hA) hq]

private theorem flat_linear : LiftFlatLinear.Stmt := by
  intro n _ φ A F L _ _
  obtain ⟨K, C, hK, hC, bK, hbK, hkernel⟩ := kinetic_budgets F
  obtain ⟨B, hB, hP, hD, hL⟩ := coeff_bounds n
  obtain ⟨bS, hbS⟩ := eventually_atTop.mp (eventually_frame_scale n)
  let b₀ := max bK bS
  let a := (max (A 0) 0) ^ 2
  have hpos : 0 < B * (K + a + C) * (n + 1 : ℝ) ^ 3 := by
    have : 0 < B := zero_lt_one.trans_le hB
    have : 0 ≤ a := sq_nonneg _
    positivity
  have hb₀ : Real.exp 1 < b₀ := hbK.trans_le (le_max_left _ _)
  refine ⟨B * (K + a + C) * (n + 1 : ℝ) ^ 3, b₀, 135, hpos, hb₀, ?_⟩
  intro D hb hgrid hreg hform _ e
  obtain ⟨hRow, hCut, hDif⟩ := hkernel D ((le_max_left _ _).trans hb) hform
  let b := D.strength
  let g := spinNoise b
  let r := (n + 1 : ℝ) * Real.log b ^ 45
  have hbpos : 0 < b := (Real.exp_pos 1).trans (hb₀.trans_le hb)
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.2 hbpos)
  have hs : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hbpos).mpr (hb₀.le.trans hb)
  have hk : |g * r| ≤ 1 / 4 := by
    rw [abs_of_nonneg (mul_nonneg hg.le (by dsimp [r]; positivity))]
    exact hbS b ((le_max_right _ _).trans hb)
  rw [b_inv_eq_noise_sq hbpos] at hDif
  have hprec := apply_precision_jet D.chart D.fullKinetic e (one_le_pow₀ hs (n := 45))
    rfl hg hB hK hC (sq_nonneg _) hCut hDif (averaging_gram_bound D hgrid hreg) hP hk
  have hdrift := apply_drift_jet D.chart D.fullKinetic e (one_le_pow₀ hs (n := 45))
    rfl hg hB hK hC (show 0 ≤ a from sq_nonneg _) hRow hCut hDif hD hL hk
  have hh : B * (K + a + C) * (g ^ 2 * r ^ 3) =
      B * (K + a + C) * (n + 1 : ℝ) ^ 3 * b⁻¹ * Real.log b ^ 135 := by
    rw [b_inv_eq_noise_sq hbpos]
    dsimp [r]
    rw [mul_pow, ← pow_mul]
    ring
  dsimp only at hprec hdrift ⊢
  rw [← hh]
  exact ⟨hprec, hdrift⟩

end

end SigmaModel.LiftFlatLinear

namespace SigmaModel

theorem LiftFlatLinear.proof : LiftFlatLinear.Stmt := LiftFlatLinear.flat_linear

end SigmaModel

