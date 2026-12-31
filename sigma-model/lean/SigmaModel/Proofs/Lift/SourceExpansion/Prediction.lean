module

public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Defs.Lift.One
import SigmaModel.Proofs.Tools.Kernels.BlockColumns
import SigmaModel.Proofs.Tools.Kernels.Folding
import SigmaModel.Proofs.Tools.TorusDist.Distance
import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra
import SigmaModel.Proofs.Lift.FlatCost.PolySupport
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Spin.Planar.Step
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Uniform free prediction for a fixed side (L4003, L4028–L4042)

The covariance estimate at the fixed side supplies the exponential sums even at
the smaller admissible block sides.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftSource

open ObsFold

theorem avg_weighted {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {a : ℝ} (ha : 0 ≤ a) :
    KernelLe (fun x Y => g.centreDist x Y) a (kerT g.avg)
      (Real.exp (a * g.side)) (Real.exp (a * g.side)) := by
  have hzero (k : Lattice) (hk : k ∉ g.block) : g.weight k = 0 := by
    have hi : g.index k ≠ 0 := fun h => hk ((ObsFold.mem_block hg.lawful k).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]
  have hw : Summable (fun k => ‖g.weight k‖) :=
    summable_of_ne_finset_zero (s := g.block) (fun k hk => by simp [hzero k hk])
  have hsum : (∑' k, ‖g.weight k‖) = 1 := by
    rw [tsum_eq_sum (s := g.block) (fun k hk => by simp [hzero k hk])]
    simp only [Real.norm_eq_abs, abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg _)]
    exact FreeStep.weight_sum hg
  have hrow (x : Lattice) : Summable (fun Y => ‖g.avg Y x‖) ∧
      (∑' Y, ‖g.avg Y x‖) ≤ 1 := by
    have hz (Y : Lattice) (hY : Y ≠ g.index x) : ‖g.avg Y x‖ = 0 := by
      rw [avg_eq_zero_of_index_ne hg.lawful hY.symm, norm_zero]
    refine ⟨summable_of_ne_finset_zero (s := {g.index x}) (by simpa using hz), ?_⟩
    rw [tsum_eq_single (g.index x) hz, ← hsum]
    exact hw.le_tsum _ (fun _ _ => norm_nonneg _)
  have hcol (Y : Lattice) : Summable (fun x => ‖g.avg Y x‖) ∧
      (∑' x, ‖g.avg Y x‖) ≤ 1 := by
    let e := Equiv.subRight (g.mat *ᵥ Y)
    simpa only [StepGrid.avg, Function.comp_def, e, Equiv.subRight_apply, hsum] using
      And.intro (e.summable_iff.mpr hw) ((e.tsum_eq _).le.trans hsum.le)
  have hle (x Y : Lattice) :
      Real.exp (a * g.centreDist x Y) * ‖g.avg Y x‖ ≤
        Real.exp (a * g.side) * ‖g.avg Y x‖ := by
    by_cases h : g.index x = Y
    · rw [← h]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((IndexSpread.proof g hg.lawful x x).2.1) ha)) (norm_nonneg _)
    · rw [avg_eq_zero_of_index_ne hg.lawful h, norm_zero, mul_zero, mul_zero]
  constructor
  · intro x
    have hsum := (hrow x).1.mul_left (Real.exp (a * g.side))
    have hs := hsum.of_nonneg_of_le (fun _ => by positivity) (hle x)
    refine ⟨hs, (hs.tsum_le_tsum (hle x) hsum).trans ?_⟩
    rw [tsum_mul_left]
    simpa using mul_le_mul_of_nonneg_left (hrow x).2 (Real.exp_pos (a * g.side)).le
  · intro Y
    have hsum := (hcol Y).1.mul_left (Real.exp (a * g.side))
    have hs := hsum.of_nonneg_of_le (fun _ => by positivity) (fun x => hle x Y)
    refine ⟨hs, (hs.tsum_le_tsum (fun x => hle x Y) hsum).trans ?_⟩
    rw [tsum_mul_left]
    simpa using mul_le_mul_of_nonneg_left (hcol Y).2 (Real.exp_pos (a * g.side)).le

/-- Uniform two-sided prediction sums at every fixed side, without a large-side
hypothesis. -/
theorem fixed_side_prediction (A : ℕ → ℝ) (F : FormClass) (L : ℕ) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ {g : StepGrid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ},
        g.IsRegular A → g.side = L → IsForm F κ → g.IsCovariance κ C →
          KernelLe g.centreDist a (g.pred C) B B := by
  obtain ⟨a, B, ha, hB, hcov⟩ := Covariance.proof A F L
  refine ⟨a, B * Real.exp (a * L) + 1, ha, by positivity, ?_⟩
  intro g κ C hg hL hκ hc
  obtain ⟨C', hC', huniq, hkernel, _⟩ := (hcov g hg hL κ hκ).2
  rw [← huniq C hc] at hkernel
  have hQ := avg_weighted hg ha.le
  rw [hL] at hQ
  let M := Real.exp (a * L)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hh := Bg.KernelProduct.proof Lattice Lattice Lattice ℝ
    (fun x y => euclNorm (x - y)) (fun y Y => g.centreDist y Y) g.centreDist a
    C (kerT g.avg) B B M M ha.le hB.le hB.le hM hM
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun x y Y => by
      have he := LiftFlat.centreDist_add_le g y (x - y) Y
      rw [show y + (x - y) = x by abel, add_comm] at he
      exact he) hkernel hQ
  rw [pred_eq hg.lawful]
  exact ObsEnergy.kernel_mono hh.2 (by linarith) (by linarith)

/-- Compensating the truncation at the parent preserves a uniform weighted row
budget, with exponentially small error in absolute row mass. -/
theorem compensated_prediction_row {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {a B : ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hc : g.IsCovariance κ C)
    (ha : 0 ≤ a) (hP : KernelLe g.centreDist a (g.pred C) B B)
    (s : ℝ) (x : Lattice) :
    (Summable (fun Y => Real.exp (a * g.centreDist x Y) *
        ‖liftTruncatedPred g C s x Y‖) ∧
      (∑' Y, Real.exp (a * g.centreDist x Y) * ‖liftTruncatedPred g C s x Y‖) ≤
        (1 + Real.exp (a * g.side)) * B) ∧
    (Summable (fun Y => ‖liftTruncatedPred g C s x Y - g.pred C x Y‖) ∧
      (∑' Y, ‖liftTruncatedPred g C s x Y - g.pred C x Y‖) ≤
        2 * (Real.exp (-a * s ^ 6) * B)) := by
  classical
  let kept (Y : Lattice) := if g.centreDist x Y ≤ s ^ 6 then g.pred C x Y else 0
  let tail (Y : Lattice) := if s ^ 6 < g.centreDist x Y then g.pred C x Y else 0
  have he (Y : Lattice) : kept Y + tail Y = g.pred C x Y := by
    by_cases h : g.centreDist x Y ≤ s ^ 6 <;> simp [kept, tail, h, not_lt.mpr]
  have hker := hP.1 x
  have hpabs := (SpinPlanar.pred_abs hg hc).row x
  have hk : Summable (fun Y => ‖kept Y‖) :=
    hpabs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun Y => by
      by_cases h : g.centreDist x Y ≤ s ^ 6 <;> simp [kept, h])
  have ht : Summable (fun Y => ‖tail Y‖) :=
    hpabs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun Y => by
      by_cases h : s ^ 6 < g.centreDist x Y <;> simp [tail, h])
  have ht' : (∑' Y, ‖tail Y‖) ≤ Real.exp (-a * s ^ 6) * B := by
    have h := Bg.KernelTruncation.proof Lattice Lattice ℝ g.centreDist a 0 (s ^ 6) B B
      (g.pred C) ha hP
    simpa only [tail, zero_mul, Real.exp_zero, one_mul, sub_zero, neg_mul] using (h.1 x).2
  have htB : (∑' Y, ‖tail Y‖) ≤ B := by
    refine (ht.tsum_le_tsum (fun Y => ?_) hker.1).trans hker.2
    by_cases h : s ^ 6 < g.centreDist x Y
    · simp only [tail, h, ite_true]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg ha (Real.sqrt_nonneg _)))
    · simp [tail, h]
      positivity
  have hm : 1 - ∑' Y, kept Y = ∑' Y, tail Y := by
    have h := hk.of_norm.tsum_add ht.of_norm
    simp_rw [he] at h
    rw [SpinPlanar.pred_mass hg hκ hc] at h
    linarith
  let corr (Y : Lattice) := if Y = g.index x then ∑' Z, tail Z else 0
  have hcabs : Summable (fun Y => ‖corr Y‖) :=
    summable_of_ne_finset_zero (s := {g.index x}) (fun Y hY => by
      simp [corr, Finset.mem_singleton.not.mp hY])
  have hcweighted : Summable (fun Y => Real.exp (a * g.centreDist x Y) * ‖corr Y‖) :=
    summable_of_ne_finset_zero (s := {g.index x}) (fun Y hY => by
      simp [corr, Finset.mem_singleton.not.mp hY])
  have hnorm : (∑' Y, ‖corr Y‖) ≤ ∑' Y, ‖tail Y‖ := by
    rw [tsum_eq_single (g.index x)]
    · simpa [corr] using norm_tsum_le_tsum_norm ht
    · intro Y hY
      simp [corr, hY]
  have hnormw : (∑' Y, Real.exp (a * g.centreDist x Y) * ‖corr Y‖) ≤
      Real.exp (a * g.side) * B := by
    rw [tsum_eq_single (g.index x)]
    · simp only [corr, ite_true]
      exact mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (IndexSpread.proof g hg.lawful x x).2.1 ha))
        ((norm_tsum_le_tsum_norm ht).trans htB) (norm_nonneg _) (Real.exp_pos _).le
    · intro Y hY
      simp [corr, hY]
  have htrunc (Y : Lattice) : liftTruncatedPred g C s x Y = kept Y + corr Y := by
    unfold liftTruncatedPred
    simp only [kept, corr, hm]
  constructor
  · have hkw : Summable (fun Y => Real.exp (a * g.centreDist x Y) * ‖kept Y‖) :=
      hker.1.of_nonneg_of_le (fun _ => by positivity) (fun Y => by
        by_cases h : g.centreDist x Y ≤ s ^ 6 <;> simp [kept, h]
        positivity)
    have hl (Y : Lattice) : Real.exp (a * g.centreDist x Y) *
        ‖liftTruncatedPred g C s x Y‖ ≤ Real.exp (a * g.centreDist x Y) * ‖kept Y‖ +
          Real.exp (a * g.centreDist x Y) * ‖corr Y‖ := by
      rw [htrunc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
    have hh := hkw.add hcweighted
    have hs := hh.of_nonneg_of_le (fun _ => by positivity) hl
    refine ⟨hs, (hs.tsum_le_tsum hl hh).trans ?_⟩
    rw [hkw.tsum_add hcweighted, add_mul, one_mul]
    refine add_le_add ((hkw.tsum_le_tsum (fun Y => ?_) hker.1).trans hker.2) hnormw
    by_cases h : g.centreDist x Y ≤ s ^ 6 <;> simp [kept, h]
    positivity
  · have hl (Y : Lattice) : ‖liftTruncatedPred g C s x Y - g.pred C x Y‖ ≤
        ‖corr Y‖ + ‖tail Y‖ := by
      rw [htrunc, ← he Y, show kept Y + corr Y - (kept Y + tail Y) = corr Y - tail Y by abel]
      exact norm_sub_le _ _
    have hh := hcabs.add ht
    have hs := hh.of_nonneg_of_le (fun _ => norm_nonneg _) hl
    refine ⟨hs, (hs.tsum_le_tsum hl hh).trans ?_⟩
    rw [hcabs.tsum_add ht]
    linarith

/-- The compensation at the parent is covariant under block translations. -/
theorem compensated_prediction_translate {g : StepGrid} {C : Lattice → Lattice → ℝ}
    (hg : g.IsLawful) (hp : ∀ x Y z, g.pred C (x + g.mat *ᵥ z) (Y + z) = g.pred C x Y)
    (s : ℝ) (x Y z : Lattice) :
    liftTruncatedPred g C s (x + g.mat *ᵥ z) (Y + z) = liftTruncatedPred g C s x Y := by
  classical
  have hk (Z : Lattice) :
      (if g.centreDist (x + g.mat *ᵥ z) (Z + z) ≤ s ^ 6 then
        g.pred C (x + g.mat *ᵥ z) (Z + z) else 0) =
      if g.centreDist x Z ≤ s ^ 6 then g.pred C x Z else 0 := by
    rw [LiftFlat.centreDist_shift, hp]
  unfold liftTruncatedPred
  dsimp only
  rw [hk Y, hg.index_add]
  have hsum :
      (∑' Z, if g.centreDist (x + g.mat *ᵥ z) Z ≤ s ^ 6 then
        g.pred C (x + g.mat *ᵥ z) Z else 0) =
      ∑' Z, if g.centreDist x Z ≤ s ^ 6 then g.pred C x Z else 0 := by
    rw [← (Equiv.addRight z).tsum_eq]
    exact tsum_congr hk
  rw [hsum]
  simp

/-- On an ordinary compatible torus the compensated prediction has a weighted
row and column budget, and the unfolded prediction differs by an exponentially
small absolute row mass. -/
theorem folded_compensated_prediction {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    {F : FormClass} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {a B : ℝ} (hg : (ordinaryGrid φ L).IsRegular A)
    (hκ : IsForm F κ) (hc : (ordinaryGrid φ L).IsCovariance κ C)
    (ha : 0 ≤ a) (hP : KernelLe (ordinaryGrid φ L).centreDist a
      ((ordinaryGrid φ L).pred C) B B)
    (X : TorusChain) (i : ℕ)
    (hT : (X.per i).IsCoarse (ordinaryGrid φ L) (X.per (i + 1))) (s : ℝ) :
    let g := ordinaryGrid φ L
    let P := foldKernel (X.per i).lift (X.per (i + 1)).proj (liftTruncatedPred g C s)
    let P₀ := foldKernel (X.per i).lift (X.per (i + 1)).proj (g.pred C)
    let d := X.liftParentDist g i
    let B' := (1 + Real.exp (a * L)) * B
    KernelLe d a P B' ((L : ℝ) ^ 2 * B') ∧
      ∀ x, ∑ Y, ‖P x Y - P₀ x Y‖ ≤ 2 * (Real.exp (-a * s ^ 6) * B) := by
  classical
  intro g P P₀ d B'
  let T := X.per i
  let U := X.per (i + 1)
  have hpred := DriftSchur.prediction_translate hg.lawful (precision_abs hg hκ) hc
  have hcov : ∀ x Y z, P (x + T.proj (g.mat *ᵥ z)) (Y + U.proj z) = P x Y :=
    Tools.foldKernel_covariant hT _
      (compensated_prediction_translate hg.lawful (fun x Y z => hpred z x Y) s)
  refine ⟨Tools.ordinary_kernelLe_of_covariant_row_sums hg.lawful hT d P
    (fun x Y z => by
      change Real.exp (a * d (x + T.proj (g.mat *ᵥ z)) (Y + U.proj z)) *
        ‖P (x + T.proj (g.mat *ᵥ z)) (Y + U.proj z)‖ = _
      rw [hcov]
      dsimp only [d, T, U]
      rw [Tools.parentDist_translate X g i hT] ) ?_, ?_⟩
  · intro x
    exact Tools.fold_weighted_row_bound T.lift U.proj _ g.centreDist d x
      (fun y => mul_le_mul_of_nonneg_left
        (Tools.parentDist_le X g i x (U.proj y) y rfl) ha)
      (by simpa only [g, ordinaryGrid, B'] using
        (compensated_prediction_row hg hκ hc ha hP s (T.lift x)).1)
  · intro x
    have he (Y : X.Grp (i + 1)) : P x Y - P₀ x Y =
        foldKernel T.lift U.proj (fun v Z => liftTruncatedPred g C s v Z - g.pred C v Z) x Y := by
      have hp := (SpinPlanar.pred_abs hg hc).row (T.lift x)
      have ht := (compensated_prediction_row hg hκ hc ha hP s (T.lift x)).1.1
      have ht' : Summable (fun Y => ‖liftTruncatedPred g C s (T.lift x) Y‖) :=
        ht.of_nonneg_of_le (fun _ => norm_nonneg _) fun Y =>
          le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
            (mul_nonneg ha (Real.sqrt_nonneg _)))
      exact ((ht'.of_norm.subtype _).tsum_sub (hp.of_norm.subtype _)).symm
    simp_rw [he]
    have hh := Tools.fold_abs_row_bound T.lift U.proj
      (fun v Z => liftTruncatedPred g C s v Z - g.pred C v Z) x
      (compensated_prediction_row hg hκ hc ha hP s (T.lift x)).2
    exact (tsum_fintype _).symm.le.trans hh.2

/-- The untruncated prediction retains its weighted row and column bounds
after folding on an ordinary compatible torus. -/
theorem folded_full_prediction {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    {F : FormClass} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {a B : ℝ} (hg : (ordinaryGrid φ L).IsRegular A)
    (hκ : IsForm F κ) (hc : (ordinaryGrid φ L).IsCovariance κ C)
    (ha : 0 ≤ a) (hP : KernelLe (ordinaryGrid φ L).centreDist a
      ((ordinaryGrid φ L).pred C) B B)
    (X : TorusChain) (i : ℕ)
    (hT : (X.per i).IsCoarse (ordinaryGrid φ L) (X.per (i + 1))) :
    let g := ordinaryGrid φ L
    let P := foldKernel (X.per i).lift (X.per (i + 1)).proj (g.pred C)
    KernelLe (X.liftParentDist g i) a P B ((L : ℝ) ^ 2 * B) := by
  intro g P
  have hpred := DriftSchur.prediction_translate hg.lawful (precision_abs hg hκ) hc
  refine Tools.ordinary_kernelLe_of_covariant_row_sums hg.lawful hT (X.liftParentDist g i) P
    (fun x Y z => by
      rw [Tools.parentDist_translate X g i hT]
      rw [show P (x + (X.per i).proj (g.mat *ᵥ z)) (Y + (X.per (i + 1)).proj z) = P x Y from
        Tools.foldKernel_covariant hT _ (fun x Y z => hpred z x Y) x Y z]) ?_
  intro x
  exact Tools.fold_weighted_row_bound (X.per i).lift (X.per (i + 1)).proj _
    g.centreDist (X.liftParentDist g i) x
    (fun y => mul_le_mul_of_nonneg_left
      (Tools.parentDist_le X g i x ((X.per (i + 1)).proj y) y rfl) ha)
    (hP.1 _)

/-- The transposed averaging matrix has weighted row and column bounds in
the parent distance, with constants depending only on the side and rate. -/
theorem folded_avg_weighted {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) {a : ℝ} (ha : 0 ≤ a)
    (X : TorusChain) (i : ℕ)
    (hT : (X.per i).IsCoarse (ordinaryGrid φ L) (X.per (i + 1))) :
    let g := ordinaryGrid φ L
    let Q : Matrix (X.Grp (i + 1)) (X.Grp i) ℝ :=
      foldKernel (X.per (i + 1)).lift (X.per i).proj g.avg
    KernelLe (X.liftParentDist g i) a Qᵀ (Real.exp (a * L)) ((L : ℝ) ^ 2 * Real.exp (a * L)) := by
  intro g Q
  let T := X.per i
  let U := X.per (i + 1)
  let V := ObsTorus.fineSites T U hg.lawful hT
  let W := ObsTorus.coarseSites U
  have hQinv : W.Invariant V g.avg := by
    intro γ Y x
    change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = _
    rw [add_comm _ Y, add_comm _ x, avg_translate]
  have hQt : V.fold W (kerT g.avg) = Qᵀ := W.fold_transpose V hQinv
  rw [← hQt]
  let P := foldKernel T.lift U.proj (kerT g.avg)
  change KernelLe (X.liftParentDist g i) a P _ _
  have hPcov (x Y z) : P (x + T.proj (g.mat *ᵥ z)) (Y + U.proj z) = P x Y :=
    Tools.foldKernel_covariant hT _ (fun x Y z => avg_translate g z Y x) x Y z
  refine Tools.ordinary_kernelLe_of_covariant_row_sums hg.lawful hT (X.liftParentDist g i) P
    (fun x Y z => by
      rw [Tools.parentDist_translate X g i hT]
      exact congrArg (fun r : ℝ => Real.exp (a * X.liftParentDist g i x Y) * ‖r‖)
        (hPcov x Y z)) ?_
  intro x
  exact Tools.fold_weighted_row_bound T.lift U.proj _ g.centreDist (X.liftParentDist g i) x
    (fun y => mul_le_mul_of_nonneg_left
      (Tools.parentDist_le X g i x (U.proj y) y rfl) ha)
    (avg_weighted hg ha |>.1 _)

end SigmaModel.LiftSource

