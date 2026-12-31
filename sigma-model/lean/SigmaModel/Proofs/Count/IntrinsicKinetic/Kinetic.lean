module

public import SigmaModel.Statements.Count.Intrinsic
import SigmaModel.Proofs.Count.IntrinsicKinetic.CosineHessian
import SigmaModel.Proofs.Drift.FiniteSide.Alignment
import SigmaModel.Proofs.Drift.FiniteSide.KernelTail
import SigmaModel.Proofs.Drift.FiniteSide.Moment
import SigmaModel.Proofs.Drift.FiniteSide.SquareWeights
import SigmaModel.Proofs.Lift.FlatKinetic.Kernel
import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# CountIntrinsicKinetic

L334–L337, L2664–L2676 and L6944. Near alignment the bond masks drop out.
The mixed angle Hessian is the folded form, and its centered second moment
converges to the normalized plane moment.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel
namespace CountIntrinsicKinetic

open DriftFiniteSide

private theorem moment_eq_angleHessian {n w : ℕ} [NeZero w] {e v : Amb n}
    (h : IsFrame e v) (f : Config (Site w w) n → ℝ)
    (hf : ContDiffAt ℝ 2 (fun a : Site w w → ℝ => f (fun x => tilt h (a x))) 0) :
    countMoment h f = -(1 / 4) * ∑ x : Site w w, sqNorm x *
      angleHessian (fun a : Site w w → ℝ => f (fun y => tilt h (a y)))
        (Pi.single 0 1) (Pi.single x 1) := by
  classical
  unfold countMoment
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · subst x
    simp [sqNorm_zero]
  congr 1
  rw [← mixed_deriv_eq_angleHessian hf]
  congr 1
  funext s
  congr 1
  funext t
  congr 1
  funext y
  by_cases hy : y = 0
  · subst y
    simp [twoTilt, Ne.symm hx]
  by_cases hyx : y = x
  · subst y
    simp [twoTilt, hx]
  · simp [twoTilt, hy, hyx]

private theorem folded_cosine_hessian {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G]
    (T : Periods G) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (b : ℝ) (x y : G) :
    angleHessian (fun a : G → ℝ => b * ((1 / 2) *
      ∑ z, ∑ v, LiftFlatProof.foldConv T κ z v * Real.cos (a z - a v)))
      (Pi.single x 1) (Pi.single y 1) = b * LiftFlatProof.foldConv T κ x y := by
  classical
  let K := LiftFlatProof.foldConv T κ
  have hs (x y : G) : K x y = K y x :=
    LiftChartBounds.fold_conv_symmetric T (FreeStep.even_of_turn hκ.turn) x y
  have hm : (∑' z, κ z) = 0 := by
    have ⟨hl, hu⟩ := hκ.elliptic 0 (by simp [Real.pi_pos.le])
    have hz : latticeSymbol 0 = 0 := by simp [latticeSymbol]
    rw [hz, mul_zero] at hl hu
    simpa [formSymbol] using le_antisymm hu hl
  have hr (x : G) : ∑ y, K x y = 0 := by
    simpa only [K, mul_one, hm] using
      (LiftFlatProof.foldConv_row T (LiftFlatProof.form_abs_summable hκ) x (fun _ => 1))
  have hc : ContDiffAt ℝ 2
      (fun a : G → ℝ => (1 / 2) * ∑ z, ∑ v, K z v * Real.cos (a z - a v)) 0 := by
    fun_prop
  change angleHessian (fun a : G → ℝ => b * ((1 / 2) *
      ∑ z, ∑ v, K z v * Real.cos (a z - a v)))
      (Pi.single x 1) (Pi.single y 1) = _
  rw [angleHessian_scale hc, cosine_sum_hessian K hs hr]
  simp [Pi.single_apply, mul_ite, K]

private theorem kinetic_moment_eq {n w : ℕ} [NeZero w] (hw : 3 ≤ w)
    (hRoot : CountRootCosine.Stmt) {Cl : StepClass} {κ : Lattice → ℝ}
    {ε : ℕ → EdgeCoef} {i : ℕ} (hCl : Cl.IsValid) (hκ : IsForm Cl.F κ)
    (hε : (ε i).IsRoot κ Cl.c₀ Cl.c Cl.B) {b u : ℝ} (hu : 0 < u)
    {e v : Amb n} (h : IsFrame e v) :
    let T := Periods.square w w
    let S := StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R ε
    countMoment h (fun q => b * T.energy S i u q) =
      -(1 / 4) * ∑ x : Site w w, sqNorm x * (b * LiftFlatProof.foldConv T κ 0 x) := by
  classical
  intro T S
  let K := LiftFlatProof.foldConv T κ
  let f := fun a : Site w w → ℝ => b * T.energy S i u (fun x => tilt h (a x))
  let g := fun a : Site w w → ℝ =>
    b * ((1 / 2) * ∑ x, ∑ y, K x y * Real.cos (a x - a y))
  have hR : 0 < S.rStar := by
    change 0 < Cl.R
    have hpos : 0 < Cl.c * Cl.R :=
      (by positivity : (0 : ℝ) < 2 * √2).trans_le hCl.radius
    exact pos_of_mul_pos_right hpos hCl.c_pos.le
  have he : f =ᶠ[𝓝 0] g := by
    filter_upwards [chords_eventually_short T hu h] with a ha
    dsimp only [f, g]
    rw [energy_eq_bareEnergy T S i hu.le hR _ (fun z => (ha z).le)]
    have hcos := hRoot n w hw Cl κ (ε i) hCl hκ hε e v h a
    change bareEnergy T S i (fun x => tilt h (a x)) =
      (∑ x, ∑' z, κ z * Real.cos (a x - a (x + T.proj z))) / 2 at hcos
    rw [hcos]
    have hfib (x : Site w w) : (∑ y, K x y * Real.cos (a x - a y)) =
        ∑' z, κ z * Real.cos (a x - a (x + T.proj z)) :=
      LiftFlatProof.foldConv_row T (LiftFlatProof.form_abs_summable hκ) x _
    simp_rw [hfib]
    ring
  have hg : ContDiffAt ℝ 2 g 0 := by
    dsimp [g]
    fun_prop
  have hf : ContDiffAt ℝ 2 f 0 := hg.congr_of_eventuallyEq he
  rw [moment_eq_angleHessian h _ hf]
  change -(1 / 4) * ∑ x : Site w w, sqNorm x *
    angleHessian f (Pi.single 0 1) (Pi.single x 1) = _
  rw [angleHessian_eventuallyEq he]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (sqNorm x * ·) (folded_cosine_hessian T hκ b 0 x)

private theorem folded_trace_tendsto {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) :
    Tendsto (fun w : ℕ => ∑ x : Site (w + 3) (w + 3), sqNorm x *
      LiftFlatProof.foldConv (Periods.square (w + 3) (w + 3)) κ 0 x) atTop (𝓝 (-4)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  let C := (2 / (F.rate / 2) ^ 2) * F.upper
  have hcast : Tendsto (fun w : ℕ => ((w + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hexp : Tendsto (fun w : ℕ => -(F.rate * (w + 3 : ℕ) / 4)) atTop atBot := by
    simpa only [div_mul_eq_mul_div, neg_div, neg_mul] using
      hcast.const_mul_atTop_of_neg
        (div_neg_of_neg_of_pos (neg_neg_of_pos F.rate_pos) (by norm_num : (0 : ℝ) < 4))
  have hlim : Tendsto (fun w : ℕ => C * Real.exp (-(F.rate * (w + 3 : ℕ) / 4)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hexp).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  apply Eventually.of_forall
  intro w
  have hdec (A : Finset Lattice) :
      ∑ x ∈ A, |κ x| * Real.exp (F.rate * euclNorm x) ≤ F.upper := by
    simpa only [mul_comm] using hκ.decay A
  have hbound := folded_weight_error (w := w + 3) F.rate_pos κ hdec
  rw [form_trace_moment hκ] at hbound
  let T := Periods.square (w + 3) (w + 3)
  have hf (x : Site (w + 3) (w + 3)) : LiftFlatProof.foldConv T κ 0 x =
      ∑' z : {z : Lattice // T.proj z = x}, κ z := by
    change foldKernel T.lift T.proj (convKer κ) 0 x = _
    rw [LiftChartBounds.fold_conv_displacement, sub_zero]
  simpa only [hf, T, C] using hbound

end CountIntrinsicKinetic

open CountIntrinsicKinetic in
theorem CountIntrinsicKinetic.proof : CountIntrinsicKinetic.Stmt := by
  intro hRoot n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  have hlim := (folded_trace_tendsto hκ).const_mul (-(1 / 4 : ℝ) * b)
  have hscale : -(1 / 4 : ℝ) * b * (-4) = b := by ring
  rw [hscale] at hlim
  refine hlim.congr' (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [kinetic_moment_eq (w := w + 3) (b := b) (by omega) hRoot hCl hκ hε hu h]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end SigmaModel
