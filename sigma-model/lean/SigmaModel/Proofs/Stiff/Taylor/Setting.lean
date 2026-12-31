module

public import SigmaModel.Proofs.Stiff.Taylor.Geometry
public import SigmaModel.Proofs.Stiff.Taylor.JetOrder
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The variables of the conditional step and the fixed functions (ConditionalTaylor, P2:L2532–2536)

The functions of the external field `v` and of the fine coordinate `z` which enter the
potential, the neighbourhood on which they are smooth, and uniform bounds for the jets of the
fixed functions composed with them.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.ConditionalTaylor

open SigmaModel.Compact SigmaModel.Stiff

/-- The truncation as a map on one fine coordinate. -/
noncomputable def cutMap {d : ℕ} (χ : PassProfile (1/32) (1/16)) (w : Amb d) : Amb d :=
  χ.f ‖w‖ • w

theorem cutMap_smooth {d : ℕ} (χ : PassProfile (1/32) (1/16)) :
    ContDiff ℝ (⊤ : ℕ∞) (cutMap (d := d) χ) := by
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  by_cases hw : w = 0
  · have he : cutMap (d := d) χ =ᶠ[𝓝 w] id := by
      have h : ∀ᶠ y : Amb d in 𝓝 w, ‖y‖ < 1/32 :=
        (continuous_norm.tendsto w).eventually (Iio_mem_nhds (by rw [hw, norm_zero]; norm_num))
      filter_upwards [h] with y hy
      rw [cutMap, χ.one _ hy.le, one_smul, id_eq]
    exact contDiffAt_id.congr_of_eventuallyEq he
  · exact (χ.smooth.contDiffAt.comp w (contDiffAt_norm ℝ hw)).smul contDiffAt_id

theorem cutMap_support {d : ℕ} (χ : PassProfile (1/32) (1/16)) :
    HasCompactSupport (cutMap (d := d) χ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (1/16)) fun w hw => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
  rw [cutMap, χ.zero _ hw.le, zero_smul]

/-- Bounds through order four for the fixed functions, uniform in the grid. -/
structure Funs (d : ℕ) (χ : PassProfile (1/32) (1/16)) where
  Γ : ℝ
  one_le : 1 ≤ Γ
  hatB : ∀ v : Amb (d+1), v ∈ {v : Amb (d+1) | 1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2} →
    ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (hat : Amb (d+1) → Amb (d+1)) v‖ ≤ Γ
  invB : ∀ s ∈ Icc (1/2 : ℝ) 4, ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (fun s : ℝ => s⁻¹) s‖ ≤ Γ
  subB : ∀ s ∈ Icc (0 : ℝ) (1/2), ∀ k ≤ 4,
    ‖iteratedFDeriv ℝ k (fun s : ℝ => Real.sqrt (1 - s) - 1) s‖ ≤ Γ
  addB : ∀ s ∈ Icc (-(1/2) : ℝ) 1, ∀ k ≤ 4,
    ‖iteratedFDeriv ℝ k (fun s : ℝ => Real.sqrt (1 + s) - 1) s‖ ≤ Γ
  logB : ∀ s ∈ Icc (0 : ℝ) (1/2), ∀ k ≤ 4,
    ‖iteratedFDeriv ℝ k (fun s : ℝ => Real.log (1 - s)) s‖ ≤ Γ
  cutB : ∀ w : Amb d, ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (cutMap χ) w‖ ≤ Γ

theorem hat_contDiffOn (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (hat : Amb n → Amb n) {v | v ≠ 0} := fun _ hv =>
  (((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id).contDiffWithinAt

theorem sub_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (1 - s) - 1) (Iio 1) := fun s hs =>
  (((contDiffAt_const.sub contDiffAt_id).sqrt
    (by change (1 : ℝ) - s ≠ 0; have : s < 1 := hs; linarith)).sub
    contDiffAt_const).contDiffWithinAt

theorem add_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (1 + s) - 1) (Ioi (-1)) := fun s hs =>
  (((contDiffAt_const.add contDiffAt_id).sqrt
    (by change (1 : ℝ) + s ≠ 0; have : -1 < s := hs; linarith)).sub
    contDiffAt_const).contDiffWithinAt

theorem log_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.log (1 - s)) (Iio 1) := fun s hs =>
  ((contDiffAt_const.sub contDiffAt_id).log
    (by change (1 : ℝ) - s ≠ 0; have : s < 1 := hs; linarith)).contDiffWithinAt

theorem inv_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => s⁻¹) (Ioi 0) := fun s hs =>
  (contDiffAt_id.inv (show s ≠ 0 from ne_of_gt hs)).contDiffWithinAt

theorem funs_exist (d : ℕ) (χ : PassProfile (1/32) (1/16)) : Nonempty (Funs d χ) := by
  have hA : IsCompact {v : Amb (d+1) | 1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2} := by
    refine (isCompact_closedBall (0 : Amb (d+1)) 2).of_isClosed_subset ?_ fun v hv => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa using hv.2
  obtain ⟨Γ₁, h₁, b₁⟩ := JetData.compact_jets (isOpen_ne (x := (0 : Amb (d+1)))) hA
    (fun v hv => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hv.1))
    (hat_contDiffOn (d+1)) 4
  obtain ⟨Γ₂, h₂, b₂⟩ := JetData.compact_jets isOpen_Ioi (isCompact_Icc (a := (1/2 : ℝ)) (b := 4))
    (fun s hs => lt_of_lt_of_le (show (0 : ℝ) < 1/2 by norm_num) hs.1) inv_contDiffOn 4
  obtain ⟨Γ₃, h₃, b₃⟩ := JetData.compact_jets isOpen_Iio
    (isCompact_Icc (a := (0 : ℝ)) (b := 1/2))
    (fun s hs => lt_of_le_of_lt hs.2 (show (1/2 : ℝ) < 1 by norm_num)) sub_contDiffOn 4
  obtain ⟨Γ₄, h₄, b₄⟩ := JetData.compact_jets isOpen_Ioi
    (isCompact_Icc (a := (-(1/2) : ℝ)) (b := 1))
    (fun s hs => lt_of_lt_of_le (show (-1 : ℝ) < -(1/2) by norm_num) hs.1) add_contDiffOn 4
  obtain ⟨Γ₅, h₅, b₅⟩ := JetData.compact_jets isOpen_Iio
    (isCompact_Icc (a := (0 : ℝ)) (b := 1/2))
    (fun s hs => lt_of_le_of_lt hs.2 (show (1/2 : ℝ) < 1 by norm_num)) log_contDiffOn 4
  have h₆ : ∀ k : ℕ, ∃ C : ℝ, ∀ w : Amb d, k ≤ 4 → ‖iteratedFDeriv ℝ k (cutMap χ) w‖ ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := ((cutMap_support χ).iteratedFDeriv k).exists_bound_of_continuous
      ((cutMap_smooth χ).continuous_iteratedFDeriv
        (by exact_mod_cast le_top (a := (k : ℕ∞))))
    exact ⟨C, fun w _ => hC w⟩
  choose C hC using h₆
  let Γ₆ := ∑ k ∈ Finset.range 5, |C k|
  have h6 : 0 ≤ Γ₆ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum : 1 + Γ₁ + Γ₂ + Γ₃ + Γ₄ + Γ₅ + Γ₆ = 1 + Γ₁ + Γ₂ + Γ₃ + Γ₄ + Γ₅ + Γ₆ := rfl
  refine ⟨⟨1 + Γ₁ + Γ₂ + Γ₃ + Γ₄ + Γ₅ + Γ₆, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun v hv k hk => (b₁ v hv k hk).trans (by linarith)
  · exact fun v hv k hk => (b₂ v hv k hk).trans (by linarith)
  · exact fun v hv k hk => (b₃ v hv k hk).trans (by linarith)
  · exact fun v hv k hk => (b₄ v hv k hk).trans (by linarith)
  · exact fun v hv k hk => (b₅ v hv k hk).trans (by linarith)
  · intro w k hk
    have h : |C k| ≤ Γ₆ := Finset.single_le_sum (f := fun k => |C k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    exact (hC k w hk).trans ((le_abs_self _).trans (h.trans (by linarith)))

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

end SigmaModel.ConditionalTaylor
