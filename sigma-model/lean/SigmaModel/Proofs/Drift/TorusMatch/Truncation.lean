module

public import SigmaModel.Statements.Step.Formal
import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Statements.Obs.Assembly
import SigmaModel.Proofs.Step.FormalBounds.Assembly
import SigmaModel.Proofs.Step.FormalBounds.Parts

/-!
# Truncation of the Step kernels, L1962–L1963 and L2238

Discarding entries outside a fixed distance for all seven kernels gives a
uniform exponentially small input to the formal coefficient comparison.
-/

public section

namespace SigmaModel.DriftTorusMatch

private theorem kernel_keep {X Y : Type} {d : X → Y → ℝ} {K : X → Y → ℝ}
    {a B : ℝ} (h : KernelLe d a K B B) (R : ℝ) :
    KernelLe d a (fun x y => if d x y ≤ R then K x y else 0) B B := by
  classical
  have hle (x : X) (y : Y) :
      Real.exp (a*d x y) * ‖if d x y ≤ R then K x y else 0‖ ≤
        Real.exp (a*d x y) * ‖K x y‖ := by
    split_ifs
    · exact le_rfl
    · simp
      positivity
  constructor
  · intro x
    have hs := (h.1 x).1.of_nonneg_of_le (fun y => by positivity) (hle x)
    exact ⟨hs, (hs.tsum_le_tsum (hle x) (h.1 x).1).trans (h.1 x).2⟩
  · intro y
    have hs := (h.2 y).1.of_nonneg_of_le (fun x => by positivity) (hle · y)
    exact ⟨hs, (hs.tsum_le_tsum (hle · y) (h.2 y).1).trans (h.2 y).2⟩

private theorem kernel_tail {X Y : Type} {d : X → Y → ℝ} {K : X → Y → ℝ}
    {a B : ℝ} (h : KernelLe d a K B B) (ha : 0 ≤ a) (R : ℝ) :
    KernelLe d (a/2) (fun x y => K x y - if d x y ≤ R then K x y else 0)
      (Real.exp (-(a/2)*R)*B) (Real.exp (-(a/2)*R)*B) := by
  have h' := Bg.KernelTruncation.proof X Y ℝ d a (a/2) R B B K (by linarith) h
  have he : (fun x y => K x y - if d x y ≤ R then K x y else 0) =
      fun x y => if R < d x y then K x y else 0 := by
    funext x y
    by_cases h : d x y ≤ R <;> simp [h, not_lt.mpr, lt_of_not_ge]
  rw [he]
  convert h' using 2 <;> ring_nf

/-- Truncate each primitive kernel in its own SmallOn metric. -/
noncomputable def cutOps {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (T : Periods X) (U : Periods Y) (O : StepOps X Y) (R : ℝ) :
    StepOps X Y where
  cov x y := if T.dist x y ≤ R then O.cov x y else 0
  pred x y := if T.dist x (T.blockBase g U y) ≤ R then O.pred x y else 0
  avg y x := if T.dist (T.blockBase g U y) x ≤ R then O.avg y x else 0
  root e f := if T.dist e.1 f.1 ≤ R then O.root e f else 0
  root' e f := if U.dist e.1 f.1 ≤ R then O.root' e f else 0
  isoM x y := if T.dist (Sum.elim rowSite (T.blockBase g U) x)
    (T.blockBase g U (rowSite y)) ≤ R then O.isoM x y else 0
  isoN x y := if U.dist (Sum.elim rowSite id x) (rowSite y) ≤ R then O.isoN x y else 0

theorem cutOps_small {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} {T : Periods X} {U : Periods Y} {O : StepOps X Y} {a B : ℝ}
    (h : O.SmallOn g T U a B) (R : ℝ) :
    (cutOps g T U O R).SmallOn g T U a B := by
  exact ⟨kernel_keep h.cov R, kernel_keep h.pred R, kernel_keep h.avg R,
    kernel_keep h.root R, kernel_keep h.root' R, kernel_keep h.isoM R, kernel_keep h.isoN R⟩

theorem cutOps_tail {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} {T : Periods X} {U : Periods Y} {O : StepOps X Y} {a B : ℝ}
    (h : O.SmallOn g T U a B) (ha : 0 ≤ a) (R : ℝ) :
    (O.sub (cutOps g T U O R)).SmallOn g T U (a/2) (Real.exp (-(a/2)*R)*B) := by
  exact ⟨kernel_tail h.cov ha R, kernel_tail h.pred ha R, kernel_tail h.avg ha R,
    kernel_tail h.root ha R, kernel_tail h.root' ha R, kernel_tail h.isoM ha R,
    kernel_tail h.isoN ha R⟩

private theorem smallOn_rate {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} {T : Periods X} {U : Periods Y} {O : StepOps X Y} {a b B : ℝ}
    (h : O.SmallOn g T U a B) (hb : b ≤ a) :
    O.SmallOn g T U b B := by
  exact ⟨kernelLe_mono (ObsEnergy.dist_nonneg T) hb le_rfl le_rfl h.cov,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg T _ _) hb le_rfl le_rfl h.pred,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg T _ _) hb le_rfl le_rfl h.avg,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg T _ _) hb le_rfl le_rfl h.root,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg U _ _) hb le_rfl le_rfl h.root',
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg T _ _) hb le_rfl le_rfl h.isoM,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg U _ _) hb le_rfl le_rfl h.isoN⟩

end SigmaModel.DriftTorusMatch
