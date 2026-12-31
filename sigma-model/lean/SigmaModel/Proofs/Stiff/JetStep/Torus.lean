module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Stiff.JetStep.Kernel
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.OneStep.QuarticDifferenceInput
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Entry bounds on a square torus

Part of `ReferenceJetStep` (P2:L2983–3024). The entry norms of the statement
use the graph distance and those of Paper 1 the periodic Euclidean distance;
both are compared with a pointwise bound in the graph diameter.
-/

public section

open scoped ENNReal Matrix
open SigmaModel.Compact SigmaModel.Pred

namespace SigmaModel.ReferenceJetStep

variable {s d m : ℕ}

theorem natAbs_valMinAbs_le_intCast [NeZero s] (z : ℤ) :
    (z : ZMod s).valMinAbs.natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two s _ z (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

theorem siteDist_le_stepNorm [NeZero s] (x y : Site s s) (z : Lattice)
    (hz : (Periods.square s s).proj z = y - x) : siteDist x y ≤ stepNorm z := by
  have h0 : ((z 0 : ℤ) : ZMod s) = y.1 - x.1 := congrArg Prod.fst hz
  have h1 : ((z 1 : ℤ) : ZMod s) = y.2 - x.2 := congrArg Prod.snd hz
  have he0 : x.1 - y.1 = -((z 0 : ℤ) : ZMod s) := by rw [h0, neg_sub]
  have he1 : x.2 - y.2 = -((z 1 : ℤ) : ZMod s) := by rw [h1, neg_sub]
  unfold siteDist stepNorm
  rw [he0, he1, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
  exact add_le_add (natAbs_valMinAbs_le_intCast _) (natAbs_valMinAbs_le_intCast _)

theorem dist_le_siteDist (x y : Site s s) :
    (Periods.square s s).dist x y ≤ siteDist x y := by
  let z : Lattice := ![(y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs]
  have hz : (Periods.square s s).proj z = y - x := by
    apply Prod.ext
    · exact ZMod.coe_valMinAbs _
    · exact ZMod.coe_valMinAbs _
  have hn : stepNorm z = siteDist x y := by
    unfold siteDist stepNorm
    change (y.1 - x.1).valMinAbs.natAbs + (y.2 - x.2).valMinAbs.natAbs = _
    rw [← neg_sub x.1, ← neg_sub x.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
  have hle : (Periods.square s s).dist x y ≤ euclNorm z := by
    unfold Periods.dist
    refine ciInf_le ⟨0, ?_⟩ (⟨z, hz⟩ : {z // (Periods.square s s).proj z = y - x})
    rintro _ ⟨w, rfl⟩
    exact Real.sqrt_nonneg _
  exact hle.trans ((ObsLoads.euclNorm_le_stepNorm z).trans_eq (by rw [hn]))

theorem siteDist_le_two_dist [NeZero s] (x y : Site s s) :
    (siteDist x y : ℝ) ≤ 2 * (Periods.square s s).dist x y := by
  obtain ⟨z, hz, he⟩ := ObsTorus.exists_shortest (Periods.square s s) x y
  rw [← he]
  exact (Nat.cast_le.mpr (siteDist_le_stepNorm x y z hz)).trans
    (DriftHighPrediction.stepNorm_le_two_eucl z)

/-- Entry bounds with exponential decay in the graph diameter. -/
@[expose] def TensorLe (T : DriftTensor d (Site s s) m) (ρ M : ℝ) : Prop :=
  ∀ I w, (∀ a, ‖w a‖ ≤ 1) → |T I w| ≤ M * Real.exp (-ρ * diameter I)

private theorem diameter_cast_le (I : Fin m → Site s s) (f : Fin m → Fin m → ℝ)
    (hf : ∀ a b, (siteDist (I a) (I b) : ℝ) ≤ f a b) (h0 : 0 ≤ ⨆ a, ⨆ b, f a b) :
    (diameter I : ℝ) ≤ ⨆ a, ⨆ b, f a b := by
  rcases isEmpty_or_nonempty (Fin m) with he | hne
  · have : diameter I = 0 := by simp [diameter]
    rw [this, Nat.cast_zero]
    exact h0
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => ⨆ b, siteDist (I a) (I b))
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun b => siteDist (I a) (I b))
  have : diameter I = siteDist (I a) (I b) := by
    unfold diameter
    rw [← ha, ← hb]
  rw [this]
  exact (hf a b).trans ((le_ciSup (Finite.bddAbove_range (f a)) b).trans
    (le_ciSup (Finite.bddAbove_range fun a => ⨆ b, f a b) a))

private theorem sup_le_diameter (I : Fin m → Site s s) (f : Fin m → Fin m → ℝ)
    (hf : ∀ a b, f a b ≤ siteDist (I a) (I b)) :
    (⨆ a, ⨆ b, f a b) ≤ (diameter I : ℝ) := by
  have h0 : (0 : ℝ) ≤ diameter I := Nat.cast_nonneg _
  refine Real.iSup_le (fun a => Real.iSup_le (fun b => (hf a b).trans ?_) h0) h0
  exact_mod_cast (le_ciSup (Finite.bddAbove_range fun b => siteDist (I a) (I b)) b).trans
    (le_ciSup (Finite.bddAbove_range fun a => ⨆ b, siteDist (I a) (I b)) a)

/-- Read a pointwise bound from an entry norm with a weight that dominates the diameter. -/
private theorem abs_le_of_norm {dist : Site s s → Site s s → ℝ} {h ρ M : ℝ}
    {T : DriftTensor d (Site s s) m} (hM : 0 ≤ M)
    (hT : driftTensorNorm dist h T ≤ ENNReal.ofReal M) (I : Fin m → Site s s)
    (w : Fin m → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1)
    (hρ : ρ * diameter I ≤ h * ⨆ a, ⨆ b, dist (I a) (I b)) :
    |T I w| ≤ M * Real.exp (-ρ * diameter I) := by
  have h1 : ENNReal.ofReal (Real.exp (h * ⨆ a, ⨆ b, dist (I a) (I b)) * |T I w|) ≤
      ENNReal.ofReal M := by
    refine le_trans ?_ hT
    unfold driftTensorNorm
    exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
  rw [ENNReal.ofReal_le_ofReal_iff hM] at h1
  have h2 : Real.exp (ρ * diameter I) * |T I w| ≤ M :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hρ) (abs_nonneg _)).trans h1
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h2

theorem tensorLe_of_graph {h M : ℝ} {T : DriftTensor d (Site s s) m} (hh : 0 ≤ h)
    (hM : 0 ≤ M)
    (hT : driftTensorNorm (fun x y => (siteDist x y : ℝ)) h T ≤ ENNReal.ofReal M) :
    TensorLe T h M := by
  intro I w hw
  refine abs_le_of_norm hM hT I w hw (mul_le_mul_of_nonneg_left ?_ hh)
  refine diameter_cast_le I _ (fun _ _ => le_rfl) ?_
  exact Real.iSup_nonneg fun a => Real.iSup_nonneg fun b => Nat.cast_nonneg _

theorem tensorLe_of_periods [NeZero s] {c M : ℝ} {T : DriftTensor d (Site s s) m}
    (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hT : driftTensorNorm (Periods.square s s).dist c T ≤ ENNReal.ofReal M) :
    TensorLe T (c / 2) M := by
  intro I w hw
  refine abs_le_of_norm hM hT I w hw ?_
  have h0 : 0 ≤ ⨆ a, ⨆ b, 2 * (Periods.square s s).dist (I a) (I b) := by
    refine Real.iSup_nonneg fun a => Real.iSup_nonneg fun b => ?_
    exact le_trans (Nat.cast_nonneg _) (siteDist_le_two_dist (I a) (I b))
  have h1 := diameter_cast_le I _ (fun a b => siteDist_le_two_dist (I a) (I b)) h0
  have h2 : (⨆ a, ⨆ b, 2 * (Periods.square s s).dist (I a) (I b)) =
      2 * ⨆ a, ⨆ b, (Periods.square s s).dist (I a) (I b) := by
    simp only [Real.mul_iSup_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [h2] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

private theorem norm_le_of_tensorLe {dist : Site s s → Site s s → ℝ} {h ρ M : ℝ}
    {T : DriftTensor d (Site s s) m} (hh : 0 ≤ h) (hhρ : h ≤ ρ)
    (hT : TensorLe T ρ M) (hd : ∀ x y, dist x y ≤ siteDist x y) :
    driftTensorNorm dist h T ≤ ENNReal.ofReal M := by
  unfold driftTensorNorm
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  have h1 : h * (⨆ a, ⨆ b, dist (I a) (I b)) ≤ ρ * diameter I :=
    (mul_le_mul_of_nonneg_left (sup_le_diameter I _ fun a b => hd _ _) hh).trans
      (mul_le_mul_of_nonneg_right hhρ (Nat.cast_nonneg _))
  refine (mul_le_mul (Real.exp_le_exp.mpr h1) (hT I w hw) (abs_nonneg _)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

theorem norm_periods_of_tensorLe {h ρ M : ℝ} {T : DriftTensor d (Site s s) m} (hh : 0 ≤ h)
    (hhρ : h ≤ ρ) (hT : TensorLe T ρ M) :
    driftTensorNorm (Periods.square s s).dist h T ≤ ENNReal.ofReal M :=
  norm_le_of_tensorLe hh hhρ hT dist_le_siteDist

theorem norm_graph_of_tensorLe {h ρ M : ℝ} {T : DriftTensor d (Site s s) m} (hh : 0 ≤ h)
    (hhρ : h ≤ ρ) (hT : TensorLe T ρ M) :
    driftTensorNorm (fun x y => (siteDist x y : ℝ)) h T ≤ ENNReal.ofReal M :=
  norm_le_of_tensorLe hh hhρ hT fun _ _ => le_rfl

namespace TensorLe

variable {ρ ρ' M N : ℝ} {T U : DriftTensor d (Site s s) m}

theorem mono (hT : TensorLe T ρ M) (hM : 0 ≤ M) (hρ : ρ' ≤ ρ) (hMN : M ≤ N) :
    TensorLe T ρ' N := by
  intro I w hw
  refine (hT I w hw).trans (mul_le_mul hMN (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (hM.trans hMN))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hρ) (Nat.cast_nonneg _)

theorem add (hT : TensorLe T ρ M) (hU : TensorLe U ρ N) : TensorLe (T + U) ρ (M + N) := by
  intro I w hw
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hT I w hw) (hU I w hw))

theorem sub (hT : TensorLe T ρ M) (hU : TensorLe U ρ N) : TensorLe (T - U) ρ (M + N) := by
  intro I w hw
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hT I w hw) (hU I w hw))

theorem smul (hT : TensorLe T ρ M) (c : ℝ) : TensorLe (fun I w => c * T I w) ρ (|c| * M) := by
  intro I w hw
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT I w hw) (abs_nonneg _)

end TensorLe

/-- Exponential entries of a finite matrix in the graph distance. -/
@[expose] def MatrixLe (D : Matrix (Site s s) (Site s s) ℝ) (ρ M : ℝ) : Prop :=
  ∀ x y, |D x y| ≤ M * Real.exp (-ρ * siteDist x y)

theorem diameter_pair (x y : Site s s) : diameter ![x, y] = siteDist x y := by
  have hs : ∀ a b : Site s s, siteDist a b = siteDist b a := by
    intro a b
    unfold siteDist
    rw [← neg_sub b.1, ← neg_sub b.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
  have h0 : ∀ a : Site s s, siteDist a a = 0 := by
    intro a
    simp [siteDist]
  apply le_antisymm
  · unfold diameter
    refine ciSup_le fun a => ciSup_le fun b => ?_
    fin_cases a <;> fin_cases b <;> simp [h0, hs y x]
  · unfold diameter
    exact (le_ciSup (Finite.bddAbove_range fun b => siteDist (![x, y] 0) (![x, y] b)) 1).trans
      (le_ciSup (Finite.bddAbove_range fun a => ⨆ b, siteDist (![x, y] a) (![x, y] b)) 0)

/-- The scalar tensor of a matrix has the matrix bound. -/
theorem tensorLe_scalar {D : Matrix (Site s s) (Site s s) ℝ} {ρ M : ℝ} (hM : 0 ≤ M)
    (hD : MatrixLe D ρ M) :
    TensorLe (d := d) (m := 2)
      (fun I w => D (I 0) (I 1) * inner ℝ (w 0) (w 1)) ρ M := by
  intro I w hw
  have hI : I = ![I 0, I 1] := by
    funext i
    fin_cases i <;> rfl
  have hd : diameter I = siteDist (I 0) (I 1) := by
    conv_lhs => rw [hI]
    exact diameter_pair _ _
  have hi : |inner ℝ (w 0) (w 1)| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hw 0) (hw 1) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  rw [hd, abs_mul]
  have := mul_le_mul (hD (I 0) (I 1)) hi (abs_nonneg _)
    (mul_nonneg hM (Real.exp_pos _).le)
  simpa only [mul_one] using this

/-- A fold of a plane kernel with faster decay keeps the graph-distance decay. -/
theorem matrixLe_planeFold [NeZero s] {f : Lattice → ℝ} {r ρ B : ℝ} (hρ : 0 ≤ ρ)
    (hr : ρ < r)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B * Real.exp (-r * stepNorm x)) :
    MatrixLe (planeFold s (convKer f)) ρ (B * latticeMass (r - ρ)) := by
  intro x y
  let P := Periods.square s s
  have hm := (summable_latticeMass (sub_pos.mpr hr)).mul_left
    (B * Real.exp (-ρ * siteDist x y))
  let e := Equiv.subRight (P.lift x)
  have hm' : Summable (fun z : Lattice => B * Real.exp (-ρ * siteDist x y) *
      Real.exp (-(r - ρ) * stepNorm (z - P.lift x))) := e.summable_iff.mpr hm
  have htot : (∑' z : Lattice, B * Real.exp (-ρ * siteDist x y) *
      Real.exp (-(r - ρ) * stepNorm (z - P.lift x))) =
      B * latticeMass (r - ρ) * Real.exp (-ρ * siteDist x y) := by
    refine (e.tsum_eq (fun z : Lattice => B * Real.exp (-ρ * siteDist x y) *
      Real.exp (-(r - ρ) * stepNorm z))).trans ?_
    rw [tsum_mul_left]
    unfold latticeMass
    ring
  have hb (z : {z : Lattice // P.proj z = y}) : ‖f (z.val - P.lift x)‖ ≤
      B * Real.exp (-ρ * siteDist x y) *
        Real.exp (-(r - ρ) * stepNorm (z.val - P.lift x)) := by
    have hd : siteDist x y ≤ stepNorm (z.val - P.lift x) := by
      apply siteDist_le_stepNorm
      rw [map_sub, z.property, P.proj_lift]
    rw [Real.norm_eq_abs]
    refine (hf _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hd) hρ
    nlinarith
  have h1 := tsum_of_norm_bounded (hm'.subtype {z | P.proj z = y}).hasSum hb
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (le_trans ?_ htot.le)
  exact Summable.tsum_subtype_le (fun z : Lattice => B * Real.exp (-ρ * siteDist x y) *
    Real.exp (-(r - ρ) * stepNorm (z - P.lift x))) {z | P.proj z = y}
    (fun _ => by positivity) hm'

/-- Folding is linear on absolutely summable kernels. -/
theorem planeFold_conv_add {f g : Lattice → ℝ} (hf : Summable (fun x => |f x|))
    (hg : Summable (fun x => |g x|)) :
    planeFold s (convKer (f + g)) = planeFold s (convKer f) + planeFold s (convKer g) := by
  funext x y
  let e := Equiv.subRight ((Periods.square s s).lift x)
  have h₁ : Summable (fun z => f (z - (Periods.square s s).lift x)) :=
    e.summable_iff.mpr hf.of_abs
  have h₂ : Summable (fun z => g (z - (Periods.square s s).lift x)) :=
    e.summable_iff.mpr hg.of_abs
  exact (h₁.subtype _).tsum_add (h₂.subtype _)

theorem planeFold_conv_smul (c : ℝ) (f : Lattice → ℝ) :
    planeFold s (convKer (fun x => c * f x)) = c • planeFold s (convKer f) := by
  funext x y
  exact tsum_mul_left

theorem planeFold_conv_sub {f g : Lattice → ℝ} (hf : Summable (fun x => |f x|))
    (hg : Summable (fun x => |g x|)) :
    planeFold s (convKer (f - g)) = planeFold s (convKer f) - planeFold s (convKer g) :=
  DriftMapOneStepBounds.fold_conv_sub (Periods.square s s) hf hg

end SigmaModel.ReferenceJetStep
