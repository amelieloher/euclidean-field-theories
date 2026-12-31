module

public import SigmaModel.Proofs.Drift.TorusMatch.InputFold
public import SigmaModel.Proofs.Step.LowExpansion.NumeratorTaylor

/-!
# Periodic fields in the Step graph chart, L2219–L2236

Before the Gaussian expectation, all the graph chart vector fields are
compatible with periodic readouts. Only the closed matrix traces require
a separate short-period check.
-/

public section

namespace SigmaModel.DriftTorusMatch

open ObsTorus ObsTorus.PeriodQuotient LowExpansionAux

/-- Pull the output and noise legs back along their period projections. -/
def pullLegs {Γ X Y : Type} [AddGroup Γ] {n : ℕ}
    (P : PeriodQuotient Γ Lattice X) (Q : PeriodQuotient Γ Lattice Y)
    (φ : Leg X Y → Amb n) : Leg Lattice Lattice → Amb n
  | .pole => φ .pole
  | .out y => φ (.out (Q.proj y))
  | .noise x => φ (.noise (P.proj x))

private theorem apply_path {Γ A B A' B' : Type} [AddGroup Γ] [Fintype B'] {n : ℕ}
    {P : PeriodQuotient Γ A A'} {Q : PeriodQuotient Γ B B'}
    {K : A → B → ℝ} {L : A' → B' → ℝ} (h : KernelFoldData P Q K L)
    {f : B → ℝ → Amb n} {j : B' → ℝ → Amb n} (t : ℝ)
    (hf : ∀ b, j (Q.proj b) t = f b t) (x : A) :
    pathApply L j (P.proj x) t = pathApply K f x t := by
  unfold pathApply
  rw [h.action_eq x (fun y => j y t)]
  simp_rw [hf]

section Fields

variable {Γ X Y : Type} [AddGroup Γ] [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y]
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y} (h : InputFoldData P Q I J)
    {n : ℕ} (φ : Leg X Y → Amb n) (t : ℝ)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem out_fold (y : Lattice) :
    pathOut φ (Q.proj y) t = pathOut (pullLegs P Q φ) y t := by
  simp [pathOut, pullLegs]

omit [Fintype X] [Fintype Y] in
include h in
theorem ref_fold (x : Lattice) :
    FormalInput.pathRef J φ (P.proj x) t = FormalInput.pathRef I (pullLegs P Q φ) x t := by
  unfold FormalInput.pathRef
  rw [h.parent x]
  rfl

omit [Fintype X] in
include h in
theorem dual_fold (r : RowOf Lattice) :
    FormalInput.pathDual J φ (Q.rows.proj r) t =
      FormalInput.pathDual I (pullLegs P Q φ) r t := by
  exact apply_path h.rows' t (out_fold φ t) r

omit [Fintype X] in
include h in
theorem carry_fold (r : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathCarry J φ ((P.rows.sum Q).proj r) t =
      FormalInput.pathCarry I (pullLegs P Q φ) r t := by
  exact apply_path h.isoM t (dual_fold h φ t) r

include h in
theorem physicalAt_fold {q : Lattice → ℝ → Amb n} {q' : X → ℝ → Amb n}
    {d : Lattice → ℝ → Amb n} {d' : Y → ℝ → Amb n}
    (hq : ∀ x, q' (P.proj x) t = q x t) (hd : ∀ y, d' (Q.proj y) t = d y t)
    (r : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathPhysicalAt J φ q' d' ((P.rows.sum Q).proj r) t =
      FormalInput.pathPhysicalAt I (pullLegs P Q φ) q d r t := by
  cases r with
  | inl r =>
    change pathApply J.rows q' (P.rows.proj r) t -
        FormalInput.pathCarry J φ ((P.rows.sum Q).proj (.inl r)) t =
      pathApply I.rows q r t - FormalInput.pathCarry I (pullLegs P Q φ) (.inl r) t
    rw [apply_path h.rows t hq r, carry_fold h φ t (.inl r)]
  | inr y =>
    change pathOut φ (Q.proj y) t - d' (Q.proj y) t -
        FormalInput.pathCarry J φ ((P.rows.sum Q).proj (.inr y)) t =
      pathOut (pullLegs P Q φ) y t - d y t -
        FormalInput.pathCarry I (pullLegs P Q φ) (.inr y) t
    rw [out_fold φ t y, hd y, carry_fold h φ t (.inr y)]

include h in
theorem offset_fold (r : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathOffset J φ ((P.rows.sum Q).proj r) t =
      FormalInput.pathOffset I (pullLegs P Q φ) r t :=
  physicalAt_fold h φ t (ref_fold h φ t) (out_fold φ t) r

include h in
theorem mean_fold (x : Lattice) :
    FormalInput.pathMean J φ (P.proj x) t =
      FormalInput.pathMean I (pullLegs P Q φ) x t := by
  have hfull (y : Lattice) :
      pathApply (kerT J.full) (FormalInput.pathOffset J φ) (P.proj y) t =
        pathApply (kerT I.full) (FormalInput.pathOffset I (pullLegs P Q φ)) y t :=
    apply_path h.full.transpose t (offset_fold h φ t) y
  have hcov : pathApply J.ops.cov (fun y t => SigmaModel.tang
      (FormalInput.pathRef J φ y t)
      (pathApply (kerT J.full) (FormalInput.pathOffset J φ) y t)) (P.proj x) t =
      pathApply I.ops.cov (fun y t => SigmaModel.tang
        (FormalInput.pathRef I (pullLegs P Q φ) y t)
        (pathApply (kerT I.full) (FormalInput.pathOffset I (pullLegs P Q φ)) y t)) x t :=
    apply_path h.cov t (fun y => by rw [ref_fold h φ t y, hfull y]) x
  unfold FormalInput.pathMean
  rw [ref_fold h φ t x, hcov]

include h in
theorem chart_fold (x : Lattice) :
    FormalInput.pathChart J φ (P.proj x) t =
      FormalInput.pathChart I (pullLegs P Q φ) x t := by
  unfold FormalInput.pathChart
  rw [mean_fold h φ t x, ref_fold h φ t x]
  rfl

include h in
theorem fineSpin_fold (x : Lattice) :
    FormalInput.pathFineSpin J φ (P.proj x) t =
      FormalInput.pathFineSpin I (pullLegs P Q φ) x t := by
  unfold FormalInput.pathFineSpin
  rw [ref_fold h φ t x, chart_fold h φ t x]

include h in
theorem blockMean_fold (y : Lattice) :
    FormalInput.pathBlockMean J φ (Q.proj y) t =
      FormalInput.pathBlockMean I (pullLegs P Q φ) y t :=
  apply_path h.avg t (fineSpin_fold h φ t) y

include h in
theorem blockDir_fold (y : Lattice) :
    FormalInput.pathBlockDir J φ (Q.proj y) t =
      FormalInput.pathBlockDir I (pullLegs P Q φ) y t := by
  unfold FormalInput.pathBlockDir
  rw [blockMean_fold h φ t y]

include h in
theorem physical_fold (z : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathPhysical J φ ((P.rows.sum Q).proj z) t =
      FormalInput.pathPhysical I (pullLegs P Q φ) z t :=
  physicalAt_fold h φ t (fineSpin_fold h φ t) (blockDir_fold h φ t) z

include h in
theorem cross_fold (f : RowOf Lattice) :
    FormalInput.pathCross J φ (Q.rows.proj f) t =
      FormalInput.pathCross I (pullLegs P Q φ) f t := by
  let A := Sum.elim (pathApply J.rows (FormalInput.pathFineSpin J φ))
    (fun y => pathOut φ y - FormalInput.pathBlockDir J φ y)
  let B := Sum.elim (pathApply I.rows (FormalInput.pathFineSpin I (pullLegs P Q φ)))
    (fun y => pathOut (pullLegs P Q φ) y - FormalInput.pathBlockDir I (pullLegs P Q φ) y)
  have hAB (z : RowOf Lattice ⊕ Lattice) :
      A ((P.rows.sum Q).proj z) t = B z t := by
    cases z with
    | inl r => exact apply_path h.rows t (fineSpin_fold h φ t) r
    | inr y =>
      change pathOut φ (Q.proj y) t - FormalInput.pathBlockDir J φ (Q.proj y) t =
        pathOut (pullLegs P Q φ) y t - FormalInput.pathBlockDir I (pullLegs P Q φ) y t
      rw [out_fold (P := P) φ t y, blockDir_fold h φ t y]
  have hA := apply_path h.isoM.transpose t hAB f
  unfold FormalInput.pathCross
  rw [dual_fold h φ t f]
  change inner ℝ _ (pathApply (kerT J.ops.isoM) A (Q.rows.proj f) t - _) =
    inner ℝ _ (pathApply (kerT I.ops.isoM) B f t - _)
  rw [hA]

omit [Fintype X] in
include h in
theorem normal_fold (z : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathNormal J φ ((Q.rows.sum Q).proj z) t =
      FormalInput.pathNormal I (pullLegs P Q φ) z t := by
  unfold FormalInput.pathNormal
  rw [apply_path h.isoN t (dual_fold h φ t) z]

include h in
theorem defect_fold (f : RowOf Lattice) :
    FormalInput.pathDefect J φ (Q.rows.proj f) t =
      FormalInput.pathDefect I (pullLegs P Q φ) f t := by
  have hN (z : RowOf Lattice ⊕ Lattice) :=
    apply_path h.isoN t (dual_fold h φ t) z
  have hNt := apply_path h.isoN.transpose t hN f
  unfold FormalInput.pathDefect
  rw [dual_fold h φ t f, apply_path h.isoM.transpose t (carry_fold h φ t) f, hNt]

include h in
theorem affine_fold (z : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathAffine J φ ((P.rows.sum Q).proj z) t =
      FormalInput.pathAffine I (pullLegs P Q φ) z t := by
  unfold FormalInput.pathAffine
  simp only [Pi.add_apply, apply_path h.full t (chart_fold h φ t) z, offset_fold h φ t z]

include h in
theorem residual_fold (z : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathResidual J φ ((P.rows.sum Q).proj z) t =
      FormalInput.pathResidual I (pullLegs P Q φ) z t := by
  unfold FormalInput.pathResidual
  simp only [Pi.add_apply, apply_path h.full t (mean_fold h φ t) z, offset_fold h φ t z]

include h in
theorem squares_fold (z : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathSquares J φ ((P.rows.sum Q).proj z) t =
      FormalInput.pathSquares I (pullLegs P Q φ) z t := by
  unfold FormalInput.pathSquares
  rw [physical_fold h φ t z, affine_fold h φ t z, residual_fold h φ t z]

include h in
theorem area_fold (x : Lattice) :
    FormalInput.pathArea J φ (P.proj x) t =
      FormalInput.pathArea I (pullLegs P Q φ) x t := by
  unfold FormalInput.pathArea
  rw [chart_fold h φ t x]

end Fields

end SigmaModel.DriftTorusMatch
