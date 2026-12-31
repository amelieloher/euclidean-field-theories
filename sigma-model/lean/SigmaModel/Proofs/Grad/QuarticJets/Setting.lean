module

public import SigmaModel.Proofs.Grad.QuarticJets.Geometry
public import SigmaModel.Proofs.Stiff.Taylor.Setting

/-!
# Mixed derivative coordinates for GradQuarticJets, P2:L2523–2536

Adapted from `SigmaModel/Proofs/Stiff/Taylor/Setting.lean` in the sigma-model
repository. The local coordinate expressions use the
fine chart supplied at the base point.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.GradQuarticJets

open SigmaModel.Compact SigmaModel.Stiff
open ConditionalTaylor (Consts JetData cutMap cutMap_smooth norm_spin norm_hat norm_cutCoord_le)

/-- One base point with labelled unit directions. -/
structure Pt (K : Consts) (d : ℕ) extends Geo K d where
  z : EuclidCoords g.X d
  m : ℕ
  I : Fin m → g.X ⊕ g.Y
  v : Fin m → Amb d × Amb (d+1)
  unit : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1

namespace Pt

variable {K : Consts} {d : ℕ} (P : Pt K d)

abbrev Par := (P.g.Y → Amb (d+1)) × EuclidCoords P.g.X d

noncomputable def p₀ : P.Par := (fun Y => (P.V Y : Amb (d+1)), P.z)

/-- The direction of the statement's mixed jet. -/
noncomputable def dir (i : Fin P.m) : P.Par :=
  match P.I i with
  | .inl x => (0, fun c => if c.1 = x then (P.v i).1 c.2 else 0)
  | .inr Y => (Pi.single Y (P.v i).2, 0)

noncomputable def lab (i : Fin P.m) : P.g.Y := blockLabel P.g (P.I i)

noncomputable def Vh (Y : P.g.Y) (p : P.Par) : Amb (d+1) := hat (p.1 Y)

noncomputable def PV (x : P.g.X) (p : P.Par) : Amb (d+1) :=
  ∑ Y, P.g.P P.D.φ P.D.incoming.K x Y • P.Vh Y p

noncomputable def Th (x : P.g.X) (p : P.Par) : Amb (d+1) := hat (P.PV x p)

/-- One fine coordinate as a linear map. -/
noncomputable def read (x : P.g.X) : P.Par →L[ℝ] Amb d :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm :
      (Fin d → ℝ) →L[ℝ] Amb d).comp
    ((ContinuousLinearMap.pi fun k =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P.g.X × Fin d => ℝ) (x, k)).comp
      (ContinuousLinearMap.snd ℝ (P.g.Y → Amb (d+1)) (EuclidCoords P.g.X d)))

theorem read_apply (x : P.g.X) (p : P.Par) : P.read x p = euclidSite p.2 x := rfl

noncomputable def uu (x : P.g.X) (p : P.Par) : Amb d :=
  cutCoord P.D.trunc P.D.tests.τ (euclidSite p.2 x)

noncomputable def hh (x : P.g.X) (p : P.Par) : ℝ := Real.sqrt (1 - ‖P.uu x p‖ ^ 2)

noncomputable def T0 (x : P.g.X) : Amb (d+1) := P.D.pred P.V x

noncomputable def ex (x : P.g.X) (p : P.Par) : Amb (d+1) :=
  transport (P.T0 x) (P.Th x p) (P.frameMap x (P.uu x p))

noncomputable def qx (x : P.g.X) (p : P.Par) : Amb (d+1) :=
  P.hh x p • P.Th x p + P.ex x p

noncomputable def mY (Y : P.g.Y) (p : P.Par) : Amb (d+1) :=
  ∑ x, P.g.Q P.D.φ Y x • P.qx x p

theorem uu_eq (x : P.g.X) (p : P.Par) :
    P.uu x p = P.τ • cutMap P.D.trunc (P.τ⁻¹ • P.read x p) := by
  have hτ : 0 < P.τ := P.τ_pos
  unfold uu cutCoord cutMap
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, ← div_eq_inv_mul, smul_comm, smul_smul P.τ,
    mul_inv_cancel₀ hτ.ne', one_smul]
  rfl

theorem uu_smooth (x : P.g.X) : ContDiff ℝ (⊤ : ℕ∞) (P.uu x) := by
  have h : P.uu x = fun p => P.τ • cutMap P.D.trunc (P.τ⁻¹ • P.read x p) :=
    funext (P.uu_eq x)
  rw [h]
  exact ((cutMap_smooth _).comp ((P.read x).contDiff.const_smul _)).const_smul _

theorem Vh_base (Y : P.g.Y) : P.Vh Y P.p₀ = P.V Y := by
  change hat (P.V Y : Amb (d+1)) = P.V Y
  rw [hat, norm_spin, inv_one, one_smul]

theorem PV_base (x : P.g.X) : P.PV x P.p₀ = P.PV0 x := by
  unfold PV
  simp only [Vh_base]
  rfl

theorem Th_base (x : P.g.X) : P.Th x P.p₀ = P.T0 x := by
  unfold Th
  rw [PV_base]
  rfl

theorem uu_base (x : P.g.X) : P.uu x P.p₀ = P.u0 P.z x := rfl

theorem norm_T0 (x : P.g.X) : ‖P.T0 x‖ = 1 := P.norm_pred x

theorem tangent_frame (x : P.g.X) (u : Amb d) : inner ℝ (P.T0 x) (P.frameMap x u) = 0 :=
  P.inner_frameMap x u

theorem ex_base (x : P.g.X) : P.ex x P.p₀ = P.frameMap x (P.u0 P.z x) := by
  unfold ex
  rw [Th_base, uu_base]
  exact ConditionalFrameTransport.transport_self (P.tangent_frame x _)

theorem qx_base (x : P.g.X) : P.qx x P.p₀ = P.D.q P.V P.E P.z x := by
  unfold qx hh
  rw [ex_base, Th_base, uu_base, P.q_eq]
  rfl

theorem mY_base (Y : P.g.Y) : P.mY Y P.p₀ = P.m0 P.z Y := by
  unfold mY
  simp only [qx_base]

/-- The open conditions under which all the variables are smooth. -/
def good (p : P.Par) : Prop :=
  (∀ Y, ‖p.1 Y‖ ∈ Ioo (1/2 : ℝ) 2) ∧ (∀ x, ‖P.PV x p‖ ∈ Ioo (1/2 : ℝ) 2) ∧
  (∀ x, 1 + inner ℝ (P.T0 x) (P.Th x p) ∈ Ioo (1 : ℝ) 3) ∧
  (∀ Y, ‖P.mY Y p‖ ∈ Ioo (1/2 : ℝ) 2) ∧
  ∀ x μ, ‖P.qx x p - P.qx (x + step P.g.fine P.g.fine μ) p‖ < P.τ

theorem eventually_good : ∀ᶠ p in 𝓝 P.p₀, P.good p := by
  have hhat (v : Amb (d+1)) (hv : v ≠ 0) : ContinuousAt (hat : Amb (d+1) → Amb (d+1)) v :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id
  have hV (Y : P.g.Y) : ContinuousAt (fun p : P.Par => p.1 Y) P.p₀ :=
    ((continuous_apply Y).comp continuous_fst).continuousAt
  have hVh (Y : P.g.Y) : ContinuousAt (P.Vh Y) P.p₀ := by
    have h0 : P.p₀.1 Y ≠ 0 := by
      rw [← norm_ne_zero_iff]
      change ‖(P.V Y : Amb (d+1))‖ ≠ 0
      rw [norm_spin]; exact one_ne_zero
    exact ContinuousAt.comp (g := hat) (f := fun p : P.Par => p.1 Y) (hhat _ h0) (hV Y)
  have hPV (x : P.g.X) : ContinuousAt (P.PV x) P.p₀ :=
    tendsto_finsetSum _ fun Y _ => Tendsto.const_smul (hVh Y) _
  have hTh (x : P.g.X) : ContinuousAt (P.Th x) P.p₀ := by
    have h0 : P.PV x P.p₀ ≠ 0 := by rw [PV_base]; exact P.PV0_ne x
    exact ContinuousAt.comp (g := hat) (f := P.PV x) (hhat _ h0) (hPV x)
  have hin (x : P.g.X) : ContinuousAt (fun p => inner ℝ (P.T0 x) (P.Th x p)) P.p₀ :=
    continuousAt_const.inner (hTh x)
  have h11 (x : P.g.X) : 1 + inner ℝ (P.T0 x) (P.Th x P.p₀) = 2 := by
    rw [Th_base, real_inner_self_eq_norm_sq, norm_T0]; norm_num
  have huu (x : P.g.X) : ContinuousAt (P.uu x) P.p₀ := (P.uu_smooth x).continuous.continuousAt
  have hex (x : P.g.X) : ContinuousAt (P.ex x) P.p₀ := by
    have hfu : ContinuousAt (fun p => P.frameMap x (P.uu x p)) P.p₀ :=
      (P.frameMap x).continuous.continuousAt.comp (huu x)
    have hden : ContinuousAt (fun p => 1 + inner ℝ (P.T0 x) (P.Th x p)) P.p₀ :=
      continuousAt_const.add (hin x)
    have hne : 1 + inner ℝ (P.T0 x) (P.Th x P.p₀) ≠ 0 := by rw [h11]; norm_num
    have hsum : ContinuousAt (fun p => P.T0 x + P.Th x p) P.p₀ :=
      continuousAt_const.add (hTh x)
    exact hfu.sub (ContinuousAt.smul (ContinuousAt.div₀ ((hTh x).inner hfu) hden hne) hsum)
  have hqx (x : P.g.X) : ContinuousAt (P.qx x) P.p₀ :=
    ((Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub ((huu x).norm.pow 2))).smul (hTh x)).add (hex x)
  have hm (Y : P.g.Y) : ContinuousAt (P.mY Y) P.p₀ :=
    tendsto_finsetSum _ fun x _ => Tendsto.const_smul (hqx x) _
  have hch : ∀ᶠ p in 𝓝 P.p₀, ∀ x μ,
      ‖P.qx x p - P.qx (x + step P.g.fine P.g.fine μ) p‖ < P.τ := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun μ => ?_
    refine ((hqx x).sub (hqx _)).norm.eventually_mem (isOpen_Iio.mem_nhds ?_)
    change ‖P.qx x P.p₀ - P.qx (x + step P.g.fine P.g.fine μ) P.p₀‖ < P.τ
    rw [qx_base, qx_base]
    have h := P.q_chord P.z x μ
    have : 0 < P.τ := P.τ_pos
    linarith
  refine Eventually.and (eventually_all.mpr fun Y => ?_) (Eventually.and
    (eventually_all.mpr fun x => ?_) (Eventually.and (eventually_all.mpr fun x => ?_)
      (Eventually.and (eventually_all.mpr fun Y => ?_) hch)))
  · refine (hV Y).norm.eventually_mem (isOpen_Ioo.mem_nhds ?_)
    change ‖(P.V Y : Amb (d+1))‖ ∈ _
    rw [norm_spin]; norm_num
  · refine (hPV x).norm.eventually_mem (isOpen_Ioo.mem_nhds ?_)
    rw [PV_base]
    have := P.PV0_norm x
    constructor <;> linarith
  · have hden : ContinuousAt (fun p => 1 + inner ℝ (P.T0 x) (P.Th x p)) P.p₀ :=
      continuousAt_const.add (hin x)
    refine hden.eventually_mem (isOpen_Ioo.mem_nhds ?_)
    rw [h11]; norm_num
  · refine (hm Y).norm.eventually_mem (isOpen_Ioo.mem_nhds ?_)
    rw [mY_base]
    have := P.m0_norm P.z Y
    constructor <;> linarith

/-- The jet data of the statement at this base point. -/
noncomputable def Q : JetData P.Par P.g.Y where
  U := interior {p | P.good p}
  isOpen := isOpen_interior
  p := P.p₀
  mem := mem_interior_iff_mem_nhds.mpr P.eventually_good
  m := P.m
  dir := P.dir
  lab := P.lab
  δ := P.dist
  δ_nonneg _ _ := Nat.cast_nonneg _
  δ_triangle a b c := by
    change (siteDist a c : ℝ) ≤ siteDist a b + siteDist b c
    exact_mod_cast Bg.PathGeometry.dist_triangle a b c
  τ := P.τ
  τ_pos := P.τ_pos
  τ_le := P.τ_le.trans (by norm_num)
  r := K.r
  r_nonneg := K.r_nonneg

theorem good_of {p : P.Par} (hp : p ∈ P.Q.U) : P.good p :=
  interior_subset (s := {p | P.good p}) hp

theorem V_ne {p : P.Par} (hp : p ∈ P.Q.U) (Y : P.g.Y) : p.1 Y ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) ((P.good_of hp).1 Y).1)

theorem PV_ne {p : P.Par} (hp : p ∈ P.Q.U) (x : P.g.X) : P.PV x p ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) ((P.good_of hp).2.1 x).1)

theorem mY_ne {p : P.Par} (hp : p ∈ P.Q.U) (Y : P.g.Y) : P.mY Y p ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) ((P.good_of hp).2.2.2.1 Y).1)

theorem qx_chord {p : P.Par} (hp : p ∈ P.Q.U) (x : P.g.X) (μ : Fin 2) :
    ‖P.qx x p - P.qx (x + step P.g.fine P.g.fine μ) p‖ < P.τ :=
  (P.good_of hp).2.2.2.2 x μ

theorem norm_Vh {p : P.Par} (hp : p ∈ P.Q.U) (Y : P.g.Y) : ‖P.Vh Y p‖ = 1 :=
  norm_hat (P.V_ne hp Y)

theorem norm_Th {p : P.Par} (hp : p ∈ P.Q.U) (x : P.g.X) : ‖P.Th x p‖ = 1 :=
  norm_hat (P.PV_ne hp x)

theorem den_ne {p : P.Par} (hp : p ∈ P.Q.U) (x : P.g.X) :
    1 + inner ℝ (P.T0 x) (P.Th x p) ≠ 0 :=
  (lt_trans one_pos ((P.good_of hp).2.2.1 x).1).ne'

theorem uu_sq_le (x : P.g.X) (p : P.Par) : ‖P.uu x p‖ ^ 2 ≤ P.τ ^ 2 / 256 := by
  have h : ‖P.uu x p‖ ≤ P.τ / 16 := norm_cutCoord_le _ P.τ_pos _
  have h0 := norm_nonneg (P.uu x p)
  nlinarith

theorem uu_sq_half (x : P.g.X) (p : P.Par) : ‖P.uu x p‖ ^ 2 ≤ 1/2 := by
  have h := P.uu_sq_le x p
  have h1 := P.τ_le
  have h0 : 0 < P.τ := P.τ_pos
  nlinarith

theorem inner_Th_ex {p : P.Par} (hp : p ∈ P.Q.U) (x : P.g.X) :
    inner ℝ (P.Th x p) (P.ex x p) = 0 :=
  ConditionalFrameTransport.inner_transport_base (P.norm_Th hp x) (P.den_ne hp x) _

theorem norm_ex {p : P.Par} (hp : p ∈ P.Q.U) (x : P.g.X) : ‖P.ex x p‖ = ‖P.uu x p‖ := by
  have h := ConditionalFrameTransport.inner_transport_transport (P.norm_T0 x) (P.norm_Th hp x)
    (P.den_ne hp x) (P.tangent_frame x (P.uu x p)) (P.tangent_frame x (P.uu x p))
  have he : ‖P.ex x p‖ ^ 2 = ‖P.frameMap x (P.uu x p)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact h
  rw [P.norm_frameMap] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem norm_qx {p : P.Par} (hp : p ∈ P.Q.U) (x : P.g.X) : ‖P.qx x p‖ = 1 := by
  have h : ‖P.qx x p‖ ^ 2 = 1 := by
    have h1 := P.uu_sq_half x p
    rw [qx, norm_add_sq_real, norm_smul, real_inner_smul_left, P.inner_Th_ex hp,
      P.norm_Th hp, P.norm_ex hp, mul_one, hh, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (P.qx x p)]

end Pt

end SigmaModel.GradQuarticJets
