module

public import SigmaModel.Proofs.Drift.TorusMatch.NumeratorFold
public import SigmaModel.Proofs.Drift.TorusMatch.FiniteStencils
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Obs.FreeStep.Grid
import SigmaModel.Proofs.Step.FormalContraction.Adapted
import all SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import all SigmaModel.Proofs.Step.Symmetry.Bounds
import all SigmaModel.Proofs.Drift.TorusMatch.Truncation
import all SigmaModel.Proofs.Drift.TorusMatch.Trace

/-!
# The finite-stencil sample on a square torus, L2231–L2238

For a cutoff radius larger than the block-average support and smaller
than the shortest trace winding, the sample Taylor terms agree exactly
for periodic deterministic output and noise vectors.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient LowExpansionAux

private theorem cut_avg_eq {g : StepGrid} (hg : g.IsLawful)
    (O : StepOps Lattice Lattice) (ha : O.avg = g.avg) {R : ℝ} (hR : 2*g.side ≤ R) :
    (cutOps g Periods.plane Periods.plane O R).avg = g.avg := by
  funext y x
  change (if Periods.plane.dist (Periods.plane.blockBase g Periods.plane y) x ≤ R
    then O.avg y x else 0) = g.avg y x
  rw [ha]
  split_ifs with h
  · rfl
  · by_contra hn
    have ha' : foldKernel Periods.plane.lift Periods.plane.proj g.avg y x ≠ 0 := by
      rw [foldKernel_id (lift := Periods.plane.lift) (proj := Periods.plane.proj)
        (fun _ => rfl) (fun _ => rfl)]
      exact Ne.symm hn
    exact h ((ObsEnergy.avg_range hg (FormalContraction.plane_coarse g) y x ha').trans hR)

private theorem cut_avg_one {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (O : StepOps Lattice Lattice) (ha : O.avg = g.avg) {R : ℝ} (hR : 2*g.side ≤ R)
    (y : Lattice) : ∑' x, (cutOps g Periods.plane Periods.plane O R).avg y x = 1 := by
  rw [cut_avg_eq hg.lawful O ha hR]
  have he := DriftMapFold.avg_row_sum hg.lawful y (fun _ => 1)
  simp only [one_mul] at he
  rw [he]
  exact FreeStep.weight_sum hg

theorem finite_field_stencils {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Finite X] [Finite Y] (I : FormalInput X Y) : FiniteFieldStencils I := by
  constructor <;> intro _ <;> exact Set.toFinite _

private theorem row_mass_finite {X : Type} [AddCommGroup X] [Fintype X]
    (s : Fin 2 → X) (c : ℝ) (A : EdgeOf X → EdgeOf X → ℝ) (r : RowOf X) :
    ∑' y, rowKer s c A r y = 0 := by
  have hg (e : EdgeOf X) : ∑ y, gradKer s e y = 0 := by
    unfold gradKer
    rw [Finset.sum_sub_distrib]
    simp
  rw [tsum_fintype]
  unfold rowKer
  by_cases hr : r.1 = 0
  · simp [hr, ← Finset.mul_sum, hg]
  · simp only [hr, ite_false, kerMul, tsum_fintype]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hg]

theorem finite_field_mass {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] (I : FormalInput X Y) (h : I.AvgOne) :
    FormalInput.FieldMass I :=
  ⟨row_mass_finite _ _ _, row_mass_finite _ _ _, h⟩

theorem finite_origin_stencils {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Finite X] [Finite Y] (I : FormalInput X Y)
    (h : ∀ p ∈ polyOrders, {r : Fin p.2 → Site 0 0 × Site 0 0 |
      I.poly p.1 p.2 r ≠ 0}.Finite) : OriginStencils I := by
  refine ⟨?_,?_,?_,?_, h⟩ <;> intro _ <;> exact Set.toFinite _

private theorem cut_trace_fold {s : ℕ} [NeZero s] {Y : Type} [AddCommGroup Y]
    (g : StepGrid) (hg : g.IsLawful) (O : StepOps Lattice Lattice)
    (n : ℕ) (c₀ : ℝ) (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef)
    (U : Periods Y) (hTU : (Periods.square s s).IsCoarse g U)
    {R : ℝ} (hR : 0 ≤ R) (hs : 2*(R+2*(R+1)) < s)
    (h : InputFoldData (fineSites (Periods.square s s) U hg hTU) (coarseSites U)
      ⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O R,c₀,sym,a⟩
      (formalInput n c₀ sym g (cutOps g Periods.plane Periods.plane O R) a
        (Periods.square s s) U))
    {d : ℕ} (φ : Leg (Site s s) Y → Amb d) (t : ℝ) (x : Lattice) :
    let I : FormalInput Lattice Lattice :=
      ⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O R,c₀,sym,a⟩
    let J := formalInput n c₀ sym g (cutOps g Periods.plane Periods.plane O R) a
      (Periods.square s s) U
    FormalInput.pathTrace J φ ((Periods.square s s).proj x) t =
      FormalInput.pathTrace I
        (pullLegs (fineSites (Periods.square s s) U hg hTU) (coarseSites U) φ) x t := by
  exact trace_fold h rfl rfl hR hs
    (KernelRange.cut O.root R) (KernelRange.cut O.avg R) (KernelRange.cut O.cov R)
    φ t x

/-- All retained sample coefficients agree when the same deterministic
periodic noise and output fields are used. -/
theorem cut_term_eval {s : ℕ} [NeZero s] {Y : Type} [AddCommGroup Y] [Fintype Y]
    (g : StepGrid) {A : ℕ → ℝ} (hg : g.IsRegular A) (O : StepOps Lattice Lattice)
    (ha : O.avg = g.avg) (n : ℕ) (c₀ : ℝ) (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef)
    (U : Periods Y) (hTU : (Periods.square s s).IsCoarse g U)
    {r B R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (havg : 2*g.side ≤ R)
    (hs : 2*(R+2*(R+1)) < s)
    (hInv : FoldInvariant (fineSites (Periods.square s s) U hg.lawful hTU)
      (coarseSites U) O) (hsmall : O.SmallOn g Periods.plane Periods.plane r B)
    {d : ℕ} (φ : Leg (Site s s) Y → Amb d)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)
    (y : Lattice) (j : ℕ) (hj : j ≤ 5) :
    let P := fineSites (Periods.square s s) U hg.lawful hTU
    let Q := coarseSites U
    let O' := cutOps g Periods.plane Periods.plane O R
    let a' := cutPoly a R
    let I : FormalInput Lattice Lattice :=
      ⟨n,g,Periods.plane,Periods.plane,O',c₀,sym,a'⟩
    let J := formalInput n c₀ sym g O' a' (Periods.square s s) U
    (J.term j (Q.proj y)).eval φ = (I.term j y).eval (pullLegs P Q φ) := by
  let T := Periods.square s s
  let P := fineSites T U hg.lawful hTU
  let Q := coarseSites U
  let O' := cutOps g Periods.plane Periods.plane O R
  let a' := cutPoly a R
  let I : FormalInput Lattice Lattice :=
    ⟨n,g,Periods.plane,Periods.plane,O',c₀,sym,a'⟩
  let J := formalInput n c₀ sym g O' a' T U
  have hSI : FiniteFieldStencils I := cut_field_stencils g hg.lawful O n c₀ sym a' R
  have hI : I.AvgOne := by
    intro z
    have hf := hSI.avg z
    have hs : Summable (I.ops.avg z) := summable_of_ne_finset_zero (s := hf.toFinset)
      (fun x hx => by_contra fun hn => hx ((Set.Finite.mem_toFinset hf).mpr hn))
    have heq := cut_avg_one hg O ha havg z
    exact heq ▸ hs.hasSum
  have hInv' : FoldInvariant P Q O' := cutOps_invariant hg.lawful T U hTU hInv R
  have h := input_fold_data g hg.lawful O' n c₀ sym a' T U hTU hInv' hr
    (cutOps_small hsmall R)
  have hJ : J.AvgOne := by
    intro z
    have heq := h.avg.action_eq (Q.lift z) (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at heq
    change (∑' x, J.ops.avg (Q.proj (Q.lift z)) x) = ∑' x, I.ops.avg (Q.lift z) x at heq
    rw [Q.proj_lift] at heq
    have hsum := heq.trans (hI (Q.lift z)).tsum_eq
    exact hsum ▸ (Summable.of_finite (f := J.ops.avg z)).hasSum
  have hO := origin_fold_data g hg.lawful O' n c₀ sym a' T U hTU
  have hOI : OriginStencils I := cut_origin_stencils g hg.lawful O' n c₀ sym a R
  have hOJ : OriginStencils J := finite_origin_stencils J hOI.templates
  have hEq : FormalInput.pathNumerator J φ (Q.proj y) =
      FormalInput.pathNumerator I (pullLegs P Q φ) y := by
    funext t
    exact numerator_fold h hO rfl rfl rfl rfl φ t
      (cut_trace_fold g hg.lawful O n c₀ sym a' U hTU hR hs h φ t) y
  exact term_eval_of_numerator_eq φ
    hSI
    (cut_field_mass g hg.lawful O n c₀ sym a' R hI) hOI
    (finite_field_stencils J) (finite_field_mass J hJ) hOJ he ht y hEq j hj

end SigmaModel.DriftTorusMatch
