module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.SUChart.SUChart01

/-!
# YMFlow.Lib.Torus.Torus01

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Analytic.Holo`
- `YMFlow.M1.Proofs.Chessboard.PullComp`
- `YMFlow.M1.Proofs.CondExp.Dist`
- `YMFlow.M1.Proofs.CondExp.Field`
- `YMFlow.M1.Proofs.Covariance.Decay`
- `YMFlow.M1.Proofs.DerivNorm.Dom`
- `YMFlow.M1.Proofs.F2_1`
- `YMFlow.M1.Proofs.KForm.Shift`
- `YMFlow.M1.Proofs.Km.Alias`
- `YMFlow.M1.Proofs.Legendre.Symbol`
- `YMFlow.M1.Proofs.Sbar.Lattice`
- `YMFlow.M1.Proofs.Symbols.Dirichlet`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow Matrix

theorem differentiable_dirichletAvg (ℓ : ℕ) : Differentiable ℂ (dirichletAvg ℓ) := by
  unfold dirichletAvg
  fun_prop

theorem differentiable_sigmaA (ℓ : ℕ) (z : ℤ) : Differentiable ℂ (sigmaA ℓ z) := by
  unfold sigmaA
  have := differentiable_dirichletAvg ℓ
  fun_prop

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {R : Type} [CommRing R]

theorem perm_one_symm (k : Dir) : (1 : Equiv.Perm Dir).symm k = k := rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

variable {s : ℕ+}

theorem cabs_torus_neg (a : Torus s) : CoordAbs.cabs (-a) = CoordAbs.cabs a :=
  ZMod.natAbs_valMinAbs_neg a

theorem cabs_torus_natCast (n : ℕ) : CoordAbs.cabs ((n : ℕ) : Torus s) ≤ n := by
  change (ZMod.valMinAbs ((n : ℕ) : ZMod (s : ℕ))).natAbs ≤ n
  rw [ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  rw [ZMod.val_natCast]
  exact Nat.mod_le _ _

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory
variable {N : ℕ}

theorem periodic_gaugeAct (L : ℕ+) (g : Gauge (Torus L) N) (V : Field (Torus L) (SU N)) :
    periodic L (gaugeAct g V) = gaugeAct (fun x : Pt ℤ => g (proj L x)) (periodic L V) := by
  funext e
  simp [periodic, gaugeAct, YMFlow.Lib.Misc.projLink_tgt]
  rfl

theorem periodic_translate (L : ℕ+) (y : Pt ℤ) (V : Field (Torus L) (SU N)) :
    periodic L (translate (proj L y) V) = translate y (periodic L V) := by
  funext e
  simp [periodic, translate, projLink, YMFlow.Lib.Misc.proj_add]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

/-- The rows of `A` are absolutely summable with sum at most `R`. -/
def RowB (A : Kern) (R : ℝ) : Prop := ∀ e, Summable (fun f => |A e f|) ∧ ∑' f, |A e f| ≤ R

/-- The columns of `A` are absolutely summable with sum at most `R`. -/
def ColB (A : Kern) (R : ℝ) : Prop := RowB A.transpose R

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus.RowB

open YMFlow

theorem nonneg {A : Kern} {R : ℝ} (h : RowB A R) : 0 ≤ R :=
  le_trans (tsum_nonneg fun _ => abs_nonneg _) (h (0, 0)).2

end YMFlow.Lib.Torus.RowB

namespace YMFlow.Lib.Torus.Kern

open YMFlow

theorem transpose_comp (A B : Kern) : (A.comp B).transpose = B.transpose.comp A.transpose := by
  funext e f
  simp only [Kern.transpose, Kern.comp]
  exact tsum_congr fun g => mul_comm _ _

end YMFlow.Lib.Torus.Kern

namespace YMFlow.Lib.Torus

open YMFlow

/-- The double series `Σ_{g,f} |A e g| |B g f|` of a composition is summable. -/
theorem summable_comp_abs {A B : Kern} {R S : ℝ} (hA : RowB A R) (hB : RowB B S) (e : Link ℤ) :
    Summable (fun p : Link ℤ × Link ℤ => |A e p.1| * |B p.1 p.2|) := by
  have hnn : ∀ p : Link ℤ × Link ℤ, 0 ≤ |A e p.1| * |B p.1 p.2| :=
    fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h0 : 0 ≤ fun p : Link ℤ × Link ℤ => |A e p.1| * |B p.1 p.2| := hnn
  have h1 := (summable_prod_of_nonneg h0)
  have h2 : Summable fun g : Link ℤ => ∑' f : Link ℤ, |A e g| * |B g f| := by
    refine Summable.of_nonneg_of_le (fun g => tsum_nonneg fun f => mul_nonneg (abs_nonneg _)
      (abs_nonneg _)) (fun g => ?_) ((hA e).1.mul_right S)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hB g).2 (abs_nonneg _)
  have h3 : ∀ g : Link ℤ, Summable fun f : Link ℤ => |A e g| * |B g f| :=
    fun g => (hB g).1.mul_left (|A e g|)
  exact h1.2 ⟨h3, h2⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus.RowB

open YMFlow

theorem comp {A B : Kern} {R S : ℝ} (hA : RowB A R) (hB : RowB B S) :
    RowB (A.comp B) (R * S) := by
  intro e
  have hS : 0 ≤ S := hB.nonneg
  have hF := summable_comp_abs hA hB e
  have hnn : ∀ p : Link ℤ × Link ℤ, 0 ≤ |A e p.2| * |B p.2 p.1| :=
    fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hF' : Summable (fun p : Link ℤ × Link ℤ => |A e p.2| * |B p.2 p.1|) :=
    (Equiv.prodComm (Link ℤ) (Link ℤ)).summable_iff.2 hF
  have hs : ∀ f, Summable fun g => |A e g| * |B g f| :=
    fun f => ((summable_prod_of_nonneg hnn).1 hF').1 f
  have hG : Summable fun f => ∑' g, |A e g| * |B g f| := ((summable_prod_of_nonneg hnn).1 hF').2
  have hle : ∀ f, |(A.comp B) e f| ≤ ∑' g, |A e g| * |B g f| := by
    intro f
    unfold Kern.comp
    have h1 := norm_tsum_le_tsum_norm (f := fun g => A e g * B g f)
      ((hs f).congr fun g => by simp)
    simpa [abs_mul] using h1
  have hsum : Summable fun f => |(A.comp B) e f| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hG
  refine ⟨hsum, ?_⟩
  calc ∑' f, |(A.comp B) e f| ≤ ∑' f, ∑' g, |A e g| * |B g f| :=
        hsum.tsum_le_tsum hle hG
    _ = ∑' g, ∑' f, |A e g| * |B g f| :=
        Summable.tsum_comm' (f := fun g f => |A e g| * |B g f|) hF (fun g => (hB g).1.mul_left _)
          hs
    _ ≤ ∑' g, |A e g| * S := by
        refine Summable.tsum_le_tsum (fun g => ?_) ?_ ((hA e).1.mul_right S)
        · rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hB g).2 (abs_nonneg _)
        · refine Summable.of_nonneg_of_le (fun g => tsum_nonneg fun f => mul_nonneg (abs_nonneg _)
            (abs_nonneg _)) (fun g => ?_) ((hA e).1.mul_right S)
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hB g).2 (abs_nonneg _)
    _ = (∑' g, |A e g|) * S := tsum_mul_right
    _ ≤ R * S := mul_le_mul_of_nonneg_right (hA e).2 hS

end YMFlow.Lib.Torus.RowB

namespace YMFlow.Lib.Torus.ColB

open YMFlow

theorem comp {A B : Kern} {R S : ℝ} (hA : ColB A R) (hB : ColB B S) :
    ColB (A.comp B) (S * R) := by
  unfold ColB at *
  rw [Kern.transpose_comp]
  exact hB.comp hA

end YMFlow.Lib.Torus.ColB

namespace YMFlow.Lib.Torus

open Filter Topology

theorem hasFDerivAt_tsum_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
    (T : ι → E → ℝ) (u : ι → ℝ) (hu : Summable u) (hu0 : ∀ i, 0 ≤ u i)
    (hT : ∀ i b, ‖T i b - T i 0‖ ≤ u i * ‖b‖)
    (hT0 : ∀ i, HasFDerivAt (T i) (0 : E →L[ℝ] ℝ) 0)
    (hs : ∀ b, Summable fun i => T i b) :
    HasFDerivAt (fun b => ∑' i, T i b) (0 : E →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  have hterm : ∀ i, Tendsto (fun b : E => ‖b‖⁻¹ * ‖T i b - T i 0‖) (𝓝 0) (𝓝 0) := by
    intro i
    have := (hasFDerivAt_iff_tendsto.1 (hT0 i))
    simpa using this
  have hdom : Tendsto (fun b : E => ∑' i, ‖b‖⁻¹ * ‖T i b - T i 0‖) (𝓝 0) (𝓝 (∑' _ : ι, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence (bound := u) hu hterm
      (Filter.Eventually.of_forall fun b i => by
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))]
        by_cases hb : ‖b‖ = 0
        · rw [hb]; simpa using hu0 i
        · have hb' : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
          rw [inv_mul_le_iff₀ hb']
          rw [mul_comm]
          exact hT i b)
  rw [tsum_zero] at hdom
  refine squeeze_zero (fun b => by positivity) (fun b => ?_) hdom
  have hsb : Summable fun i => ‖T i b - T i 0‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hT i b) (hu.mul_right ‖b‖)
  have h1 : ‖(∑' i, T i b) - ∑' i, T i 0‖ ≤ ∑' i, ‖T i b - T i 0‖ := by
    rw [← (hs b).tsum_sub (hs 0)]
    exact norm_tsum_le_tsum_norm hsb
  have h2 : ∑' i, ‖b‖⁻¹ * ‖T i b - T i 0‖ = ‖b‖⁻¹ * ∑' i, ‖T i b - T i 0‖ := tsum_mul_left
  rw [h2]
  simp only [sub_zero, zero_apply]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg _))

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory Complex
attribute [local instance] YMFlow.Lib.Misc.instIsProbabilityMeasureForallDirRealFourierMeasure

/-- The torus `(S¹)⁴`. -/
abbrev T4 : Type := Dir → Circle

/-- The map `k ↦ (e^{ik_i})_i`. -/
def Ecirc (k : Dir → ℝ) : T4 := fun i => Circle.exp (k i)

theorem continuous_Ecirc : Continuous Ecirc := by
  unfold Ecirc; fun_prop

/-- The continuous functions on the torus which are trigonometric polynomials. -/
def trigAlg : StarSubalgebra ℂ C(T4, ℂ) where
  carrier := {p | (fun k => p (Ecirc k)) ∈ YMFlow.Lib.SUChart.W}
  mul_mem' := fun {p q} hp hq => YMFlow.Lib.SUChart.mul_mem_W hp hq
  one_mem' := YMFlow.Lib.SUChart.one_mem_W
  add_mem' := fun {p q} hp hq => (add_mem hp hq : _ ∈ YMFlow.Lib.SUChart.W)
  zero_mem' := zero_mem YMFlow.Lib.SUChart.W
  algebraMap_mem' := fun c => by
    have : (fun k => (algebraMap ℂ C(T4, ℂ) c) (Ecirc k)) = c • (1 : (Dir → ℝ) → ℂ) := by
      funext k; simp [Algebra.algebraMap_eq_smul_one]
    show (fun k => (algebraMap ℂ C(T4, ℂ) c) (Ecirc k)) ∈ YMFlow.Lib.SUChart.W
    rw [this]; exact YMFlow.Lib.SUChart.W.smul_mem c YMFlow.Lib.SUChart.one_mem_W
  star_mem' := fun {p} hp => by
    have : (fun k => (star p) (Ecirc k)) = star (fun k => p (Ecirc k)) := by
      funext k; simp
    show (fun k => (star p) (Ecirc k)) ∈ YMFlow.Lib.SUChart.W
    rw [this]; exact YMFlow.Lib.SUChart.star_mem_W hp

/-- The coordinate `z ↦ z_i` as a continuous function on the torus. -/
def coordCM (i : Dir) : C(T4, ℂ) :=
  ⟨fun z => ((z i : Circle) : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩

theorem coordCM_mem (i : Dir) : coordCM i ∈ trigAlg := by
  show (fun k => ((Ecirc k i : Circle) : ℂ)) ∈ YMFlow.Lib.SUChart.W
  have : (fun k : Dir → ℝ => ((Ecirc k i : Circle) : ℂ)) = fun k => ewave k (Pi.single i 1) := by
    funext k
    simp only [Ecirc, Circle.coe_exp, ewave, kdot]
    congr 1
    simp [Pi.single_apply]
  rw [this]; exact YMFlow.Lib.SUChart.wave_mem_W _

theorem trigAlg_dense : trigAlg.topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro z w hzw
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hzw
  exact ⟨_, ⟨coordCM i, coordCM_mem i, rfl⟩, fun h => hi (Subtype.ext h)⟩

theorem mem_interior_kbox {k : Dir → ℝ} : k ∈ interior kbox ↔ ∀ i, -Real.pi < k i ∧ k i < Real.pi := by
  rw [YMFlow.Lib.Misc.kbox_eq, interior_pi_set Set.finite_univ]
  simp [interior_Icc]

theorem arg_Ecirc {k : Dir → ℝ} {i : Dir} (h1 : -Real.pi < k i) (h2 : k i ≤ Real.pi) :
    Complex.arg (Ecirc k i : ℂ) = k i := Circle.arg_exp h1 h2

theorem arg_Ecirc_neg_pi {k : Dir → ℝ} {i : Dir} (h : k i = -Real.pi) :
    Complex.arg (Ecirc k i : ℂ) = Real.pi := by
  have : (Ecirc k i : ℂ) = -1 := by
    simp only [Ecirc, Circle.coe_exp, h]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [this, Complex.arg_neg_one]

theorem exists_torus_fun {ψ : (Dir → ℝ) → ℝ} (hψ : Continuous ψ) (hU : tsupport ψ ⊆ interior kbox)
    (hc : HasCompactSupport ψ) : ∃ f : C(T4, ℂ), ∀ k ∈ kbox, f (Ecirc k) = (ψ k : ℂ) := by
  let A : T4 → (Dir → ℝ) := fun w i => Complex.arg (w i : ℂ)
  let F : T4 → ℂ := fun w => (ψ (A w) : ℂ)
  let V : Set T4 := Set.pi Set.univ fun _ => {z : Circle | (z : ℂ) ∈ Complex.slitPlane}
  have hV : IsOpen V := isOpen_set_pi Set.finite_univ fun i _ =>
    Complex.isOpen_slitPlane.preimage continuous_subtype_val
  have hC : IsCompact (Ecirc '' tsupport ψ) := hc.isCompact.image continuous_Ecirc
  have hAcont : ∀ w ∈ V, ContinuousAt A w := fun w hw =>
    continuousAt_pi.2 fun i => ContinuousAt.comp (g := fun z : Circle => Complex.arg (z : ℂ))
      (f := fun w : T4 => w i) ((Complex.continuousAt_arg (hw i trivial)).comp
        continuous_subtype_val.continuousAt) (continuous_apply i).continuousAt
  have hsupp : ∀ w, F w ≠ 0 → w ∈ Ecirc '' tsupport ψ := by
    intro w hw
    refine ⟨A w, subset_tsupport _ (by simpa [F] using hw), ?_⟩
    funext i
    exact Circle.exp_arg (w i)
  have hCV : Ecirc '' tsupport ψ ⊆ V := by
    rintro _ ⟨k, hk, rfl⟩ i _
    have := mem_interior_kbox.1 (hU hk) i
    rw [Set.mem_setOf_eq, Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, by simp⟩
    rw [arg_Ecirc this.1 this.2.le]
    exact this.2.ne
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w ∈ V
    · exact (Complex.continuous_ofReal.continuousAt.comp (hψ.continuousAt.comp (hAcont w hw)))
    · have hw' : w ∈ (Ecirc '' tsupport ψ)ᶜ := fun h => hw (hCV h)
      refine (continuousAt_const (y := (0 : ℂ)) (x := w)).congr ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hw'] with v hv
      by_contra hne
      exact hv (hsupp v (Ne.symm hne))
  refine ⟨⟨F, hcont⟩, fun k hk => ?_⟩
  show (ψ (A (Ecirc k)) : ℂ) = ψ k
  by_cases h : ∀ i, k i ≠ -Real.pi
  · congr 2
    funext i
    have := hk
    rw [YMFlow.Lib.Misc.kbox_eq] at this
    exact arg_Ecirc (lt_of_le_of_ne (this i trivial).1 (Ne.symm (h i))) (this i trivial).2
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h0 : ψ k = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hk' => ?_
      have := (mem_interior_kbox.1 (hU hk') i).1
      rw [hi] at this; exact lt_irrefl _ this
    have h0' : ψ (A (Ecirc k)) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hk' => ?_
      have := (mem_interior_kbox.1 (hU hk') i).2
      have e : A (Ecirc k) i = Real.pi := arg_Ecirc_neg_pi hi
      rw [e] at this; exact lt_irrefl _ this
    rw [h0, h0']

/-- The reindexing `(x, z) ↦ (z, x + z)` of `ℤ⁴ × ℤ⁴`. -/
def shiftEquiv_F2_1 : Pt ℤ × Pt ℤ ≃ Pt ℤ × Pt ℤ where
  toFun p := (p.2, p.1 + p.2)
  invFun q := (q.2 - q.1, q.1)
  left_inv p := by simp
  right_inv q := by simp

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

variable {N : ℕ}

theorem dependsOn_shift {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hf : DependsOn f (Y : Set (Link ℤ))) (x : Pt ℤ) :
    DependsOn (fun V => f (translate x V)) (shiftLinks x Y : Set (Link ℤ)) := by
  intro U U' h
  refine hf _ _ fun e he => h _ ?_
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, he, rfl⟩)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

/-- The centred integers `{-(a-1)/2, …, (a-1)/2}`. -/
def Ic (a : ℕ) : Finset ℤ := Finset.Icc (-(((a : ℤ) - 1) / 2)) (((a : ℤ) - 1) / 2)

theorem centredCube_eq (a : ℕ) : centredCube a = Fintype.piFinset fun _ : Dir => Ic a := rfl

theorem odd_half {a : ℕ} (ha : Odd a) : ∃ h : ℕ, a = 2 * h + 1 := ha.exists_bit1

theorem mem_Ic {a : ℕ} {h : ℕ} (hh : a = 2 * h + 1) {x : ℤ} : x ∈ Ic a ↔ -(h : ℤ) ≤ x ∧ x ≤ h := by
  subst hh
  unfold Ic
  have : (((2 * h + 1 : ℕ) : ℤ) - 1) / 2 = h := by push_cast; omega
  rw [this, Finset.mem_Icc]

theorem cr_mem {h : ℕ} (w : ℤ) : YMFlow.Lib.Misc.cenInt h w ∈ Ic (2 * h + 1) := by
  rw [mem_Ic rfl]
  have h0 := Int.emod_nonneg (w + h) (show (2 * (h : ℤ) + 1) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (w + h) (show 0 < 2 * (h : ℤ) + 1 by omega)
  unfold YMFlow.Lib.Misc.cenInt; constructor <;> omega

theorem cr_eq (h : ℕ) (w : ℤ) : YMFlow.Lib.Misc.cenInt h w = w - (2 * h + 1) * ((w + h) / (2 * h + 1)) := by
  have := Int.emod_add_mul_ediv (w + h) (2 * (h : ℤ) + 1)
  unfold YMFlow.Lib.Misc.cenInt
  nlinarith [this]

theorem cr_add_mul (h : ℕ) (w q : ℤ) : YMFlow.Lib.Misc.cenInt h (w + (2 * h + 1) * q) = YMFlow.Lib.Misc.cenInt h w := by
  unfold YMFlow.Lib.Misc.cenInt
  congr 1
  rw [show w + (2 * h + 1) * q + h = (w + h) + (2 * h + 1) * q by ring]
  exact Int.add_mul_emod_self_left _ _ _

theorem cr_of_mem {h : ℕ} {x : ℤ} (hx : x ∈ Ic (2 * h + 1)) : YMFlow.Lib.Misc.cenInt h x = x := by
  rw [mem_Ic rfl] at hx
  unfold YMFlow.Lib.Misc.cenInt
  have : (x + h) % (2 * (h : ℤ) + 1) = x + h := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; ring

theorem div_bounds {h g : ℕ} {s : ℤ} (hs : -((2 * h * g + h + g : ℕ) : ℤ) ≤ s ∧ s ≤ (2 * h * g + h + g : ℕ)) :
    -(g : ℤ) ≤ (s + h) / (2 * h + 1) ∧ (s + h) / (2 * h + 1) ≤ g := by
  have ha : (0 : ℤ) < 2 * h + 1 := by omega
  have h0 := Int.emod_nonneg (s + h) ha.ne'
  have h1 := Int.emod_lt_of_pos (s + h) ha
  have h2 := Int.emod_add_mul_ediv (s + h) (2 * (h : ℤ) + 1)
  set q := (s + h) / (2 * (h : ℤ) + 1)
  set r := (s + h) % (2 * (h : ℤ) + 1)
  push_cast at hs
  constructor
  · by_contra hq
    push Not at hq
    have : q ≤ -(g : ℤ) - 1 := by omega
    nlinarith
  · by_contra hq
    push Not at hq
    have : (g : ℤ) + 1 ≤ q := by omega
    nlinarith

theorem div_of_mem {h : ℕ} {n m : ℤ} (hn : -(h : ℤ) ≤ n ∧ n ≤ h) :
    (n + ((2 * h + 1 : ℕ) : ℤ) * m + h) / (2 * h + 1) = m := by
  have ha : (0 : ℤ) < 2 * h + 1 := by omega
  rw [show n + ((2 * h + 1 : ℕ) : ℤ) * m + h = (n + h) + (2 * h + 1) * m by push_cast; ring,
    Int.add_mul_ediv_left _ _ ha.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem hac_eq (h g : ℕ) : (2 * h + 1) * (2 * g + 1) = 2 * (2 * h * g + h + g) + 1 := by ring

theorem bij_fwd {h g : ℕ} {n m : ℤ} (hn : n ∈ Ic (2 * h + 1)) (hm : m ∈ Ic (2 * g + 1)) :
    n + ((2 * h + 1 : ℕ) : ℤ) * m ∈ Ic ((2 * h + 1) * (2 * g + 1)) := by
  rw [mem_Ic rfl] at hn hm
  rw [hac_eq, mem_Ic rfl]
  push_cast
  constructor <;> nlinarith

theorem bij_bwd {h g : ℕ} {s : ℤ} (hs : s ∈ Ic ((2 * h + 1) * (2 * g + 1))) :
    YMFlow.Lib.Misc.cenInt h s ∈ Ic (2 * h + 1) ∧ (s + h) / (2 * h + 1) ∈ Ic (2 * g + 1) := by
  rw [hac_eq, mem_Ic rfl] at hs
  exact ⟨cr_mem s, (mem_Ic rfl).2 (div_bounds hs)⟩

theorem bij_left {h : ℕ} {n m : ℤ} (hn : n ∈ Ic (2 * h + 1)) :
    YMFlow.Lib.Misc.cenInt h (n + ((2 * h + 1 : ℕ) : ℤ) * m) = n ∧ (n + ((2 * h + 1 : ℕ) : ℤ) * m + h) / (2 * h + 1) = m := by
  have hn' := (mem_Ic (h := h) rfl).1 hn
  have hc2 : ((2 * h + 1 : ℕ) : ℤ) = 2 * h + 1 := by push_cast; ring
  have e2 := div_of_mem (m := m) hn'
  rw [hc2] at e2 ⊢
  exact ⟨by rw [cr_add_mul, cr_of_mem hn], e2⟩

theorem bij_right (h : ℕ) (s : ℤ) :
    YMFlow.Lib.Misc.cenInt h s + ((2 * h + 1 : ℕ) : ℤ) * ((s + h) / (2 * h + 1)) = s := by
  have := cr_eq h s
  push_cast
  linarith

/-- The 1-dimensional bijection `(n, m) ↦ n + a m`. -/
theorem sum_Ic_mul {a c : ℕ} (ha : Odd a) (hc : Odd c) {M : Type*} [AddCommMonoid M] (F : ℤ → M) :
    ∑ n ∈ Ic a, ∑ m ∈ Ic c, F (n + a * m) = ∑ s ∈ Ic (a * c), F s := by
  obtain ⟨h, rfl⟩ := odd_half ha
  obtain ⟨g, rfl⟩ := odd_half hc
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => p.1 + ((2 * h + 1 : ℕ) : ℤ) * p.2)
    (fun s => (YMFlow.Lib.Misc.cenInt h s, (s + h) / (2 * h + 1))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n, m⟩ hp
    rw [Finset.mem_product] at hp
    exact bij_fwd hp.1 hp.2
  · intro s hs
    rw [Finset.mem_product]
    exact bij_bwd hs
  · rintro ⟨n, m⟩ hp
    rw [Finset.mem_product] at hp
    exact Prod.ext (bij_left (m := m) hp.1).1 (bij_left hp.1).2
  · intro s _
    exact bij_right h s

/-- The 4-dimensional bijection `(z₁, z₂) ↦ z₁ + a z₂` of `cc(a) × cc(c)` onto `cc(ac)`. -/
theorem sum_cc_mul {a c : ℕ} (ha : Odd a) (hc : Odd c) {M : Type*} [AddCommMonoid M]
    (F : Pt ℤ → M) :
    ∑ z₁ ∈ centredCube a, ∑ z₂ ∈ centredCube c, F (z₁ + (a : ℤ) • z₂) =
      ∑ z ∈ centredCube (a * c), F z := by
  obtain ⟨h, rfl⟩ := odd_half ha
  obtain ⟨g, rfl⟩ := odd_half hc
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => p.1 + ((2 * h + 1 : ℕ) : ℤ) • p.2)
    (fun s => ((fun α => YMFlow.Lib.Misc.cenInt h (s α)), (fun α => (s α + h) / (2 * h + 1)))) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨n, m⟩ hp
    simp only [Finset.mem_product, centredCube_eq, Fintype.mem_piFinset] at hp ⊢
    intro α
    exact bij_fwd (hp.1 α) (hp.2 α)
  · intro s hs
    simp only [Finset.mem_product, centredCube_eq, Fintype.mem_piFinset] at hs ⊢
    exact ⟨fun α => (bij_bwd (hs α)).1, fun α => (bij_bwd (hs α)).2⟩
  · rintro ⟨n, m⟩ hp
    simp only [Finset.mem_product, centredCube_eq, Fintype.mem_piFinset] at hp
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_)
    · exact (bij_left (m := m α) (hp.1 α)).1
    · exact (bij_left (m := m α) (hp.1 α)).2
  · intro s _
    funext α
    exact bij_right h (s α)

/-- Translation invariance of the sum over `cc(a)` of an `a`-periodic function. -/
theorem sum_cc_shift {a : ℕ} (ha : Odd a) {M : Type*} [AddCommMonoid M] (F : Pt ℤ → M)
    (hF : ∀ z q : Pt ℤ, F (z + (a : ℤ) • q) = F z) (n : Pt ℤ) :
    ∑ z ∈ centredCube a, F (z + n) = ∑ z ∈ centredCube a, F z := by
  obtain ⟨h, rfl⟩ := odd_half ha
  have hcr : ∀ w : Pt ℤ, F (fun α => YMFlow.Lib.Misc.cenInt h (w α)) = F w := fun w => by
    have := hF w (fun α => -((w α + h) / (2 * h + 1)))
    rw [← this]
    congr 1
    funext α
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [cr_eq]; push_cast; ring
  refine Finset.sum_nbij' (fun z => fun α => YMFlow.Lib.Misc.cenInt h (z α + n α)) (fun z => fun α => YMFlow.Lib.Misc.cenInt h (z α - n α))
    ?_ ?_ ?_ ?_ ?_
  · intro z _
    simp only [centredCube_eq, Fintype.mem_piFinset]
    exact fun α => cr_mem _
  · intro z _
    simp only [centredCube_eq, Fintype.mem_piFinset]
    exact fun α => cr_mem _
  · intro z hz
    simp only [centredCube_eq, Fintype.mem_piFinset] at hz
    funext α
    have : YMFlow.Lib.Misc.cenInt h (z α + n α) - n α = z α + (2 * h + 1) * (-((z α + n α + h) / (2 * h + 1))) := by
      rw [cr_eq]; ring
    simp only
    rw [this, cr_add_mul, cr_of_mem (hz α)]
  · intro z hz
    simp only [centredCube_eq, Fintype.mem_piFinset] at hz
    funext α
    have : YMFlow.Lib.Misc.cenInt h (z α - n α) + n α = z α + (2 * h + 1) * (-((z α - n α + h) / (2 * h + 1))) := by
      rw [cr_eq]; ring
    simp only
    rw [this, cr_add_mul, cr_of_mem (hz α)]
  · intro z _
    exact (hcr (z + n)).symm

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Matrix
open scoped ENNReal NNReal ComplexConjugate
open YMFlow

/-- The weighted norm at `ν = 0` bounds the row sums. -/
theorem row_bound_Legendre {K : Kern} (e : Link ℤ) :
    ∑' e', (‖K e e'‖₊ : ℝ≥0∞) ≤ K.wnorm 0 := by
  unfold Kern.wnorm
  refine le_trans ?_ (le_iSup _ e)
  refine le_trans ?_ (le_max_left _ _)
  simp

theorem row_summable {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (e : Link ℤ) :
    Summable fun e' => |K e e'| := by
  have h1 : ∑' e', (‖K e e'‖₊ : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top hK (YMFlow.Lib.Torus.row_bound_Legendre e)
  have := NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 h1)
  simpa using this

theorem row_sum_le {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (e : Link ℤ) :
    ∑' e', |K e e'| ≤ (K.wnorm 0).toReal := by
  have h1 : ∑' e', (‖K e e'‖₊ : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top hK (YMFlow.Lib.Torus.row_bound_Legendre e)
  have hs := ENNReal.tsum_coe_ne_top_iff_summable.1 h1
  have h2 : (∑' e', (‖K e e'‖₊ : ℝ≥0∞)).toReal = ∑' e', |K e e'| := by
    rw [← ENNReal.coe_tsum hs, ENNReal.coe_toReal, NNReal.coe_tsum]
    simp
  rw [← h2]
  exact ENNReal.toReal_mono hK (YMFlow.Lib.Torus.row_bound_Legendre e)

theorem kdot_neg_right (k : Dir → ℝ) (x : Pt ℤ) : kdot k (-x) = - kdot k x := by
  simp [kdot, Finset.sum_neg_distrib]

theorem kdot_neg_left (k : Dir → ℝ) (x : Pt ℤ) : kdot (-k) x = - kdot k x := by
  simp [kdot, Finset.sum_neg_distrib]

theorem conj_ewave (k : Dir → ℝ) (x : Pt ℤ) : conj (ewave k x) = ewave k (-x) := by
  unfold ewave
  rw [← Complex.exp_conj, kdot_neg_right]
  congr 1
  simp

theorem ewave_neg_left (k : Dir → ℝ) (x : Pt ℤ) : ewave (-k) x = conj (ewave k x) := by
  rw [conj_ewave]
  unfold ewave
  rw [kdot_neg_left, kdot_neg_right]

theorem symbolK_apply (K : Kern) (k : Dir → ℝ) (i i' : Dir) :
    K.symbolK k i i' = ∑' z : Pt ℤ, (K (0, i) (z, i') : ℂ) * ewave k z := by
  simp only [Kern.symbolK, Matrix.of_apply, exp_I_sum_eq_ewave]

theorem symb_summable {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (i i' : Dir) :
    Summable fun z : Pt ℤ => |K (0, i) (z, i')| :=
  (row_summable hK (0, i)).comp_injective fun _ _ h => (Prod.mk.inj h).1

theorem symb_summable_norm {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (i i' : Dir) (k : Dir → ℝ) :
    Summable fun z : Pt ℤ => ‖(K (0, i) (z, i') : ℂ) * ewave k z‖ := by
  refine (symb_summable hK i i').congr fun z => ?_
  rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem continuous_symbolK {K : Kern} (hK : K.wnorm 0 ≠ ⊤) : Continuous K.symbolK := by
  refine continuous_pi fun i => continuous_pi fun i' => ?_
  simp_rw [Kern.symbolK, Matrix.of_apply, exp_I_sum_eq_ewave]
  refine continuous_tsum (u := fun z => |K (0, i) (z, i')|) (fun z => ?_)
    (symb_summable hK i i') (fun z k => ?_)
  · exact continuous_const.mul (continuous_ewave z)
  · rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem symbolK_neg {K : Kern} (k : Dir → ℝ) :
    K.symbolK (-k) = (K.symbolK k).map (starRingEnd ℂ) := by
  ext i i'
  simp only [symbolK_apply, Matrix.map_apply, Complex.conj_tsum, map_mul, Complex.conj_ofReal,
    ewave_neg_left]

theorem kern_neg {K : Kern} (hS : K.IsSymm) (hT : K.TransInv) (i i' : Dir) (z : Pt ℤ) :
    K (0, i') (z, i) = K (0, i) (-z, i') := by
  rw [hS]
  have := hT (-z) (z, i) (0, i')
  simpa using this.symm

theorem symbolK_herm {K : Kern} (hS : K.IsSymm) (hT : K.TransInv) (k : Dir → ℝ) :
    (K.symbolK k).IsHermitian := by
  ext i i'
  simp only [Matrix.conjTranspose_apply, symbolK_apply, tsum_star, star_mul', Complex.star_def,
    Complex.conj_ofReal, conj_ewave]
  rw [← (Equiv.neg (Pt ℤ)).tsum_eq (fun z => (K (0, i) (z, i') : ℂ) * ewave k z)]
  refine tsum_congr fun z => ?_
  simp only [Equiv.neg_apply, kern_neg hS hT i i']

/-- A real function cut off to a finite set, as a finitely supported function. -/
def trunc {α : Type*} [DecidableEq α] (s : Finset α) (c : α → ℝ) : α →₀ ℝ :=
  Finsupp.onFinset s (fun x => if x ∈ s then c x else 0) (by
    intro a ha
    by_contra h
    simp [h] at ha)

@[simp] theorem trunc_apply {α : Type*} [DecidableEq α] (s : Finset α) (c : α → ℝ) (x : α) :
    trunc s c x = if x ∈ s then c x else 0 := rfl

/-- The cube `[-n,n]⁴`. -/
def cubeN (n : ℕ) : Finset (Pt ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

theorem mem_cubeN {n : ℕ} {x : Pt ℤ} : x ∈ cubeN n ↔ ∀ a, -(n : ℤ) ≤ x a ∧ x a ≤ n := by
  simp [cubeN, Fintype.mem_piFinset]

theorem eventually_mem_cubeN (x : Pt ℤ) (i : Dir) :
    ∀ᶠ n : ℕ in Filter.atTop, x ∈ cubeN n ∧ x + unit i ∈ cubeN n := by
  refine Filter.eventually_atTop.2 ⟨∑ a, (x a).natAbs + 1, fun n hn => ?_⟩
  have hb : ∀ a, (x a).natAbs + 1 ≤ n := fun a =>
    le_trans (Nat.add_le_add_right (Finset.single_le_sum (f := fun a => (x a).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) 1) hn
  have hu : ∀ a, (unit i : Pt ℤ) a = 0 ∨ (unit i : Pt ℤ) a = 1 := by
    intro a
    by_cases h : a = i <;> simp [unit, h]
  refine ⟨mem_cubeN.2 fun a => ?_, mem_cubeN.2 fun a => ?_⟩
  · have := hb a
    omega
  · have := hb a
    rcases hu a with h | h <;> simp only [Pi.add_apply, h] <;> omega

theorem ewave_unit_Legendre (k : Dir → ℝ) (i : Dir) : ewave k (unit i) = hvec k i + 1 := by
  unfold ewave kdot hvec
  have : ∑ a, k a * (((unit i : Pt ℤ) a : ℤ) : ℝ) = k i := by
    simp [unit, Pi.single_apply]
  rw [this, mul_comm]
  simp

theorem grad_wave (k : Dir → ℝ) (x : Pt ℤ) (i : Dir) :
    ewave k (x + unit i) - ewave k x = ewave k x * hvec k i := by
  rw [ewave_add, YMFlow.Lib.Torus.ewave_unit_Legendre]
  ring

/-- The cut-off plane wave `e^{ik·x} 1_{[-n,n]⁴}`. -/
def waveN (k : Dir → ℝ) (n : ℕ) (x : Pt ℤ) : ℂ := if x ∈ cubeN n then ewave k x else 0

/-- The discrete gradient of the cut-off wave. -/
def gwaveN (k : Dir → ℝ) (n : ℕ) (f : Link ℤ) : ℂ := waveN k n (f.1 + unit f.2) - waveN k n f.1

theorem gwaveN_eq (k : Dir → ℝ) (n : ℕ) (f : Link ℤ) :
    gwaveN k n f = ((gradFin (trunc (cubeN n) fun x => (ewave k x).re) f : ℝ) : ℂ) +
      Complex.I * ((gradFin (trunc (cubeN n) fun x => (ewave k x).im) f : ℝ) : ℂ) := by
  rw [gradFin_apply, gradFin_apply]
  simp only [grad, Link.tgt, trunc_apply, gwaveN, waveN]
  by_cases h1 : f.1 + unit f.2 ∈ cubeN n <;> by_cases h2 : f.1 ∈ cubeN n <;>
    simp [h1, h2, Complex.ext_iff]

theorem tsum_gwaveN {K : Kern} (hV : K.VanishesOnGrad) (k : Dir → ℝ) (n : ℕ) (e : Link ℤ) :
    ∑' f : Link ℤ, (K e f : ℂ) * gwaveN k n f = 0 := by
  have hsum : ∀ φ : Pt ℤ →₀ ℝ, Summable fun f => K e f * gradFin φ f := fun φ =>
    summable_of_hasFiniteSupport ((gradFin φ).support.finite_toSet.subset
      (fun f hf => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hf
        simpa using hf.2))
  have h1 := hV (trunc (cubeN n) fun x => (ewave k x).re) e
  have h2 := hV (trunc (cubeN n) fun x => (ewave k x).im) e
  have hc : ∀ f, (K e f : ℂ) * gwaveN k n f =
      ((K e f * gradFin (trunc (cubeN n) fun x => (ewave k x).re) f : ℝ) : ℂ) +
      Complex.I * ((K e f * gradFin (trunc (cubeN n) fun x => (ewave k x).im) f : ℝ) : ℂ) := by
    intro f
    rw [gwaveN_eq]
    push_cast
    ring
  simp_rw [hc]
  rw [Summable.tsum_add, tsum_mul_left, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, h1, h2]
  · simp
  · exact Complex.ofRealCLM.summable (hsum _)
  · exact (Complex.ofRealCLM.summable (hsum _)).mul_left _

theorem symbolK_mulVec_hvec {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (hT : K.TransInv)
    (hV : K.VanishesOnGrad) (k : Dir → ℝ) : K.symbolK k *ᵥ hvec k = 0 := by
  funext i
  have hw := Kern.hasSum_wave K hT (fun i i' => (symb_summable hK i i').of_abs) k (hvec k) 0 i
  rw [show ewave k 0 = 1 by simp [ewave, kdot], one_mul] at hw
  have hlim : Filter.Tendsto (fun n : ℕ => ∑' f : Link ℤ, (K (0, i) f : ℂ) * gwaveN k n f)
      Filter.atTop (nhds (∑' f : Link ℤ, (K (0, i) f : ℂ) * (ewave k f.1 * hvec k f.2))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun f => 2 * |K (0, i) f|)
      ((row_summable hK (0, i)).mul_left 2) (fun f => ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_cubeN f.1 f.2] with n hn
      simp only [gwaveN, waveN, hn.1, hn.2, if_true]
      rw [grad_wave]
    · refine Filter.Eventually.of_forall fun n f => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : ‖gwaveN k n f‖ ≤ 2 := by
        unfold gwaveN waveN
        refine (norm_sub_le _ _).trans ?_
        have h1 : ∀ x, ‖(if x ∈ cubeN n then ewave k x else 0)‖ ≤ 1 := by
          intro x
          split_ifs
          · simp [norm_ewave]
          · simp
        linarith [h1 (f.1 + unit f.2), h1 f.1]
      nlinarith [abs_nonneg (K (0, i) f)]
  simp_rw [tsum_gwaveN hV] at hlim
  have := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [hw.tsum_eq] at this
  simpa using this

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {L : ℕ+}

/-- The least absolute value representative of an integer in range. -/
theorem valMinAbs_intCast_of_mem {n : ℕ} [NeZero n] (y : ℤ) (h1 : -(n : ℤ) < y * 2)
    (h2 : y * 2 ≤ n) : ((y : ℤ) : ZMod n).valMinAbs = y :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, h1, h2⟩

/-- The point `y` of the torus as a point of `ℤ⁴`, relative to the base point `a`. -/
def liftBase (a y : Pt (Torus L)) : Pt ℤ := fun k => (y k - a k).valMinAbs

theorem liftNear_fst (a e : Link (Torus L)) : (liftNear a e).1 = liftBase a.1 e.1 := rfl

theorem liftNear_snd (a e : Link (Torus L)) : (liftNear a e).2 = e.2 := rfl

theorem liftNear_injective (a : Link (Torus L)) : Function.Injective (liftNear a) := by
  rintro ⟨y, i⟩ ⟨y', i'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [liftNear] at h2
  subst h2
  have : y = y' := by
    funext k
    have := congrFun h1 k
    simp only [liftNear] at this
    have := ZMod.injective_valMinAbs this
    simpa using this
  rw [this]

theorem cast_liftBase (a y : Pt (Torus L)) (k : Dir) : ((liftBase a y k : ℤ) : Torus L) = y k - a k := by
  simp [liftBase, ZMod.coe_valMinAbs]

theorem pdist_liftBase_zero (a y : Pt (Torus L)) : pdist (liftBase a y) 0 = pdist y a := by
  unfold pdist
  congr 1
  funext k
  simp [CoordAbs.cabs, liftBase]

theorem natAbs_liftBase_le (a y : Pt (Torus L)) (k : Dir) :
    (liftBase a y k).natAbs ≤ pdist y a := by
  unfold pdist
  refine le_trans ?_ (Finset.le_sup (f := fun i => CoordAbs.cabs (y i - a i)) (Finset.mem_univ k))
  simp [CoordAbs.cabs, liftBase]

/-- Distances of the lifts of two points near the anchor are the distances of the points. -/
theorem pdist_liftBase (a y y' : Pt (Torus L)) (s : ℕ) (hs : 10 * s ≤ (L : ℕ))
    (h1 : pdist y a ≤ s) (h2 : pdist y' a ≤ s) :
    pdist (liftBase a y) (liftBase a y') = pdist y y' := by
  unfold pdist
  congr 1
  funext k
  have e1 := natAbs_liftBase_le a y k
  have e2 := natAbs_liftBase_le a y' k
  have hd : ((liftBase a y k - liftBase a y' k : ℤ) : Torus L) = y k - y' k := by
    push_cast
    rw [cast_liftBase, cast_liftBase]
    ring
  have hL : 0 < (L : ℕ) := L.pos
  haveI : NeZero (L : ℕ) := ⟨hL.ne'⟩
  have hv : (((liftBase a y k - liftBase a y' k : ℤ) : Torus L)).valMinAbs =
      liftBase a y k - liftBase a y' k := by
    apply valMinAbs_intCast_of_mem
    · omega
    · omega
  simp only [CoordAbs.cabs]
  rw [← hd, hv]

/-- Moving the point by a unit vector moves its lift by the unit vector. -/
theorem liftBase_add_unit (a y : Pt (Torus L)) (i : Dir) (s : ℕ) (hs : 10 * s ≤ (L : ℕ))
    (hL : 4 ≤ (L : ℕ)) (h1 : pdist y a ≤ s) :
    liftBase a (y + unit i) = liftBase a y + unit i := by
  funext k
  have e1 := natAbs_liftBase_le a y k
  have hL0 : 0 < (L : ℕ) := L.pos
  haveI : NeZero (L : ℕ) := ⟨hL0.ne'⟩
  have hd : (((liftBase a y k + (unit i : Pt ℤ) k : ℤ)) : Torus L) = (y + unit i : Pt (Torus L)) k - a k := by
    push_cast
    rw [cast_liftBase]
    simp only [unit, Pi.single_apply, Pi.add_apply]
    split_ifs
    · simp only [Int.cast_one]; ring
    · simp
  have hu : ((unit i : Pt ℤ) k).natAbs ≤ 1 := by
    simp only [unit, Pi.single_apply]
    split_ifs <;> simp
  have hv : ((((liftBase a y k + (unit i : Pt ℤ) k : ℤ)) : Torus L)).valMinAbs =
      liftBase a y k + (unit i : Pt ℤ) k := by
    apply valMinAbs_intCast_of_mem
    · omega
    · omega
  simp only [Pi.add_apply]
  have : liftBase a (y + unit i) k = (((y + unit i : Pt (Torus L)) k - a k : Torus L)).valMinAbs := rfl
  rw [this, ← hd, hv]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

/-- The path sum `Σ_{n<ℓ} e^{inu}`. -/
noncomputable def pathSum (ℓ : ℕ) (u : ℂ) : ℂ := ∑ n ∈ Finset.range ℓ, Complex.exp (Complex.I * (n : ℂ) * u)

theorem pathSum_mul (ℓ ℓ' : ℕ) (u : ℂ) :
    pathSum (ℓ * ℓ') u = pathSum ℓ ((ℓ' : ℂ) * u) * pathSum ℓ' u := by
  induction ℓ with
  | zero => simp [pathSum]
  | succ ℓ ih =>
    have h1 : (ℓ + 1) * ℓ' = ℓ * ℓ' + ℓ' := by ring
    rw [h1]
    unfold pathSum at ih ⊢
    rw [Finset.sum_range_add, ih, Finset.sum_range_succ _ ℓ, add_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem dirichletAvg_eq_Symbols (m : ℕ) (u : ℂ) :
    dirichletAvg (2 * m + 1) u =
      ((2 * m + 1 : ℕ) : ℂ)⁻¹ * (Complex.exp (-(Complex.I * (m : ℂ) * u)) * pathSum (2 * m + 1) u) := by
  unfold dirichletAvg pathSum
  congr 1
  have hm : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by push_cast; omega
  rw [hm, Finset.mul_sum]
  have himg : Finset.Icc (-(m : ℤ)) (m : ℤ) =
      (Finset.range (2 * m + 1)).image (fun n : ℕ => (n : ℤ) - m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(x + m).toNat, by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem dirichletAvg_mul_Symbols {ℓ ℓ' : ℕ} (hℓ : Odd ℓ) (hℓ' : Odd ℓ') (u : ℂ) :
    dirichletAvg (ℓ * ℓ') u = dirichletAvg ℓ ((ℓ' : ℂ) * u) * dirichletAvg ℓ' u := by
  obtain ⟨m, rfl⟩ := hℓ
  obtain ⟨m', rfl⟩ := hℓ'
  have e : (2 * m + 1) * (2 * m' + 1) = 2 * (2 * m * m' + m + m') + 1 := by ring
  rw [e, YMFlow.Lib.Torus.dirichletAvg_eq_Symbols, YMFlow.Lib.Torus.dirichletAvg_eq_Symbols, YMFlow.Lib.Torus.dirichletAvg_eq_Symbols, ← e, pathSum_mul]
  have hm : (((2 * m + 1) * (2 * m' + 1) : ℕ) : ℂ) = ((2 * m + 1 : ℕ) : ℂ) * ((2 * m' + 1 : ℕ) : ℂ) :=
    Nat.cast_mul _ _
  rw [hm, mul_inv]
  have hx : Complex.exp (-(Complex.I * ((2 * m * m' + m + m' : ℕ) : ℂ) * u)) =
      Complex.exp (-(Complex.I * (m : ℂ) * (((2 * m' + 1 : ℕ) : ℂ) * u))) *
        Complex.exp (-(Complex.I * (m' : ℂ) * u)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hx]
  ring

end YMFlow.Lib.Torus
