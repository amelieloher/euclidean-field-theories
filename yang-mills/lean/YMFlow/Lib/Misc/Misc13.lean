module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Data.Int.Lemmas
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.SUChart.SUChart01

/-!
# YMFlow.Lib.Misc.Misc13

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Link`
- `YMFlow.M1.Proofs.Cubes.FlowS`
- `YMFlow.M1.Proofs.Fluctuation.Bounds`
- `YMFlow.M1.Proofs.Symbols.GreenBound3`
- `YMFlow.M1.Proofs.Byparts.Ident`
- `YMFlow.M1.Proofs.Cubes.Cont`
- `YMFlow.M1.Proofs.Byparts.Far`
- `YMFlow.M1.Proofs.Cubes.Indep`
- `YMFlow.M1.Proofs.Sbar.Bound2`
- `YMFlow.M1.Proofs.Symbols.GreenMain`
- `YMFlow.M1.Proofs.Maxwell.Step1`
- `YMFlow.M1.Proofs.Cubes.GlueB`
- `YMFlow.M2.Proofs.LaplaceRadius.WHess`
- `YMFlow.M1.Proofs.Fluctuation.PartIV`
- `YMFlow.M1.Proofs.Sbar.PartA`
- `YMFlow.M1.Proofs.Cubes.Glue`
- `YMFlow.M1.Proofs.Fluctuation.Gauge`
- `YMFlow.M1.Proofs.Fluctuation.Axial`
- `YMFlow.M1.Proofs.Sbar.Tail2`
- `YMFlow.M1.Proofs.Fluctuation.PullSym`
- `YMFlow.M1.Proofs.Fluctuation.Leg2`
- `YMFlow.M1.Proofs.Fluctuation.Part2b`
- `YMFlow.M1.Proofs.Fluctuation.MN`
- `YMFlow.M1.Proofs.Km.MNorm`
- `YMFlow.M1.Proofs.Lift.Mn`
- `YMFlow.M1.Proofs.Fluctuation.Cub3`
- `YMFlow.M1.Proofs.Fluctuation.Cub4`
- `YMFlow.M1.Proofs.Fluctuation.TorG`
- `YMFlow.M1.Proofs.Km.Class`
- `YMFlow.M1.Proofs.Stability.ClassBasic`
- `YMFlow.M1.Proofs.Symbols.Wave`
- `YMFlow.M1.Proofs.Symbols.Rows`
- `YMFlow.M1.Proofs.CondLaw.Cond`
- `YMFlow.M1.Proofs.F2_1`
- `YMFlow.M1.Proofs.Taylor.Schur`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- A unit vector which realizes the norm. -/
theorem exists_unit_inner (I : Lie N) : ∃ w : Lie N, ‖w‖ ≤ 1 ∧ ‖I‖ = inner ℝ I w := by
  rcases eq_or_ne I 0 with h | h
  · exact ⟨0, by simp, by simp [h]⟩
  · refine ⟨‖I‖⁻¹ • I, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.2 h]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem S_pull (F : Flow K) (m : ℕ) (hm : F.Def m) (Θ : Sym (Torus (F.side m)))
    (U : Field (Torus (F.side m)) (SU N)) : F.S m hm (Θ.pull U) = F.S m hm U := by
  have h1 := (F.adm m hm).W_inv.2 Θ U
  have h2 := (F.adm m hm).E_inv.2 Θ U
  simp only at h2
  simp only [Flow.S, Flow.Wt, Flow.Em, h1, h2]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow

theorem ldist_self' (e : Link ℤ) : ldist e e = 0 := YMFlow.Lib.LatticeSym.pdist_self' e.1

theorem wnorm_le_of {X : Kern} {ν C : ℝ}
    (hr : ∀ e, Summable (fun e' => Real.exp (ν * ldist e e') * |X e e'|) ∧
      ∑' e', Real.exp (ν * ldist e e') * |X e e'| ≤ C)
    (hc : ∀ e, Summable (fun e' => Real.exp (ν * ldist e' e) * |X e' e|) ∧
      ∑' e', Real.exp (ν * ldist e' e) * |X e' e| ≤ C) :
    X.wnorm ν ≤ ENNReal.ofReal C := by
  unfold Kern.wnorm
  refine iSup_le fun e => max_le ?_ ?_
  · rw [tsum_congr fun e' => ofReal_exp_mul_nnnorm _ _, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => by positivity) (hr e).1]
    exact ENNReal.ofReal_le_ofReal (hr e).2
  · rw [tsum_congr fun e' => ofReal_exp_mul_nnnorm _ _, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => by positivity) (hc e).1]
    exact ENNReal.ofReal_le_ofReal (hc e).2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem one_le_zsq {z : Pt ℤ} (hz : z ≠ 0) : 1 ≤ Analytic.zsq z := by
  obtain ⟨α, hα⟩ : ∃ α, z α ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have h1 : (1 : ℝ) ≤ ((z α : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ z α ^ 2 := by nlinarith [sq_pos_of_ne_zero hα]
    exact_mod_cast this
  unfold Analytic.zsq
  exact h1.trans (Finset.single_le_sum (f := fun a => ((z a : ℤ) : ℝ) ^ 2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ α))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `f_z(A) = f(zeroTree A, B)`. -/
def fz (b : ℕ) {L Lc : ℕ+} (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (B : Field (Torus Lc) (Lie N)) : Field (Torus L) (Lie N) → ℝ := fun A => f (zeroTree b A) B

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem continuous_restrictY0 {L : ℕ+} (R : ℕ) :
    Continuous (restrictY0 (N := N) (L := L) R) := by
  classical
  refine continuous_pi fun e => ?_
  unfold restrictY0
  by_cases h : InternalY0 R e
  · simp only [h, if_true]; exact continuous_apply e
  · simp only [h, if_false]; exact continuous_const

theorem continuous_hol {L : ℕ+} (p : Plaq (Torus L)) :
    Continuous fun V : Field (Torus L) (SU N) => YMFlow.hol V p := by
  unfold YMFlow.hol
  fun_prop

theorem isClosed_G0 (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) : IsClosed (F.G0 m hm R) := by
  classical
  have e : F.G0 m hm R = ⋂ p : Plaq (Torus (F.side m)),
      {V | (∀ k, InternalY0 R (p.links k)) → absSU (YMFlow.hol V p) ≤ F.tau m hm / 8} := by
    ext V; simp [Flow.G0]
  rw [e]
  refine isClosed_iInter fun p => ?_
  by_cases h : ∀ k, InternalY0 R (p.links k)
  · simp only [h, forall_const]
    exact isClosed_le (continuous_absSU.comp (continuous_hol p)) continuous_const
  · simp only [h, false_implies, Set.setOf_true]
    exact isClosed_univ

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

theorem sqrt_sum_sq_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    √(∑ i ∈ s, x i ^ 2) ≤ ∑ i ∈ s, x i :=
  calc √(∑ i ∈ s, x i ^ 2) ≤ √((∑ i ∈ s, x i) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hx i)
    _ = ∑ i ∈ s, x i := Real.sqrt_sq (Finset.sum_nonneg fun i _ => hx i)

theorem coordGrad_fz' {N : ℕ} {b : ℕ} {L Lc : ℕ+}
    (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
    (A : Field (Torus L) (Lie N)) (e' : FreeT b L) :
    coordGrad (fz b f B) A e'.1 = coordGrad (fun A' => f A' B) (zeroTree b A) e'.1 := by
  unfold coordGrad fz
  congr 2
  funext X
  congr 1
  funext e
  by_cases he : inTreeT b e
  · have hne : e ≠ e'.1 := fun h => e'.2 (h ▸ he)
    simp [zeroTree, he, atLink, hne]
  · simp [zeroTree, he]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}

/-- The σ-algebra of the links of `T`. -/
abbrev sigLinks (T : Set (Link (Torus L))) : MeasurableSpace (Field (Torus L) (SU N)) :=
  ⨆ e ∈ T, MeasurableSpace.comap (fun U : Field (Torus L) (SU N) => U e) inferInstance

theorem iIndep_links :
    iIndep (fun e : Link (Torus L) =>
      MeasurableSpace.comap (fun U : Field (Torus L) (SU N) => U e) inferInstance)
      (haarField (N := N) L) := by
  have h := iIndepFun_pi (μ := fun _ : Link (Torus L) => haarSU N) (X := fun _ v => v)
    (fun _ => measurable_id.aemeasurable)
  exact (iIndepFun_iff_iIndep _ _ _).mp h

/-- Products of functions of the links of pairwise disjoint sets. -/
theorem lintegral_prod_blocks {α : Type*} [Fintype α] (T : α → Set (Link (Torus L)))
    (hT : ∀ a b, a ≠ b → Disjoint (T a) (T b)) (f : α → Field (Torus L) (SU N) → ℝ≥0∞)
    (hf : ∀ a, Measurable[sigLinks (T a)] (f a)) :
    ∫⁻ U, ∏ a, f a U ∂haarField L = ∏ a, ∫⁻ U, f a U ∂haarField L :=
  lintegral_prod_iSup (fun e => (measurable_pi_apply e).comap_le) iIndep_links T f hf
    Finset.univ (fun a _ b _ hab => hT a b hab)

/-- `U ↦ U` on `T`, `1` elsewhere, is measurable for the σ-algebra of the links of `T`. -/
theorem measurable_restrictSet (T : Set (Link (Torus L))) [DecidablePred (· ∈ T)] :
    Measurable[sigLinks T] fun U : Field (Torus L) (SU N) => fun e => if e ∈ T then U e else 1 := by
  refine meas_pi_of _ _ fun e => ?_
  by_cases he : e ∈ T
  · simp only [he, if_true]
    exact (comap_measurable _).mono (le_iSup₂ (f := fun e (_ : e ∈ T) =>
      MeasurableSpace.comap (fun U : Field (Torus L) (SU N) => U e) inferInstance) e he) le_rfl
  · simp only [he, if_false]; exact measurable_const

theorem measurable_coord_sig {T : Set (Link (Torus L))} {e : Link (Torus L)} (he : e ∈ T) :
    Measurable[sigLinks T] fun U : Field (Torus L) (SU N) => U e :=
  (comap_measurable _).mono (le_iSup₂ (f := fun e (_ : e ∈ T) =>
    MeasurableSpace.comap (fun U : Field (Torus L) (SU N) => U e) inferInstance) e he) le_rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem tau_pos : 0 < d.τ := by
  have h1 := d.tau_bounds.1
  have h2 := d.W.c_pos
  by_contra h
  replace h := not_lt.1 h
  have h3 : 0 < α ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith [d.three_le]) _
  have h4 : d.τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h h3.le) (Real.exp_pos _).le
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem hsq_nonneg (κ : Dir → ℝ) : 0 ≤ hsq κ :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Set Metric Filter Topology MeasureTheory Matrix
open YMFlow

theorem norm_piK_le (k : Dir → ℝ) (i j : Dir) : ‖piK k i j‖ ≤ 2 := by
  rw [piK_apply]
  have h1 : ‖(1 : Matrix Dir Dir ℂ) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h2 : ‖((hsq k : ℂ))⁻¹ * (hvec k i * star (hvec k j))‖ ≤ 1 := by
    rcases eq_or_ne (hsq k) 0 with h | h
    · simp [h]
    · have hpos : 0 < hsq k := lt_of_le_of_ne (hsq_nonneg k) (Ne.symm h)
      rw [norm_mul, norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
      have a := norm_hvec_sq_le k i
      have b := norm_hvec_sq_le k j
      nlinarith [sq_nonneg (‖hvec k i‖ - ‖hvec k j‖), norm_nonneg (hvec k i),
        norm_nonneg (hvec k j)]
  calc _ ≤ ‖(1 : Matrix Dir Dir ℂ) i j‖ + ‖((hsq k : ℂ))⁻¹ * (hvec k i * star (hvec k j))‖ :=
        norm_sub_le _ _
    _ ≤ 2 := by linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem continuous_SY0 {F : Flow K} {m : ℕ} {hm : F.Def m} (hS : Continuous (F.S m hm)) (R : ℕ) :
    Continuous (F.SY0 m hm R) := by
  unfold Flow.SY0
  exact (hS.comp (continuous_restrictY0 R)).sub continuous_const

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem field_eq_sum_atLink {L : ℕ+} (A : Field (Torus L) (Lie N)) : A = ∑ e, atLink e (A e) := by
  funext e
  simp only [Finset.sum_apply, atLink, Pi.single_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne; simp [Ne.symm hne]
  · simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

/-- The function `φ̄(x) = φ(⌊x/b⌋)`. -/
def bar (b : ℕ) (φ : Pt ℤ → ℝ) (x : Pt ℤ) : ℝ := φ fun α => x α / (b : ℤ)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem side_ge_four (F : Flow K) (m : ℕ) : 4 ≤ ((F.side m : ℕ+) : ℕ) := by
  have h1 : K.L₀ ∣ (F.L' : ℕ) := F.dvd_L'
  have h2 : K.L₀ ≤ (F.L' : ℕ) := Nat.le_of_dvd F.L'.pos h1
  have h3 : 4 ≤ K.L₀ := Nat.le_of_dvd K.L₀_pos K.four_dvd_L₀
  have h4 : (F.L' : ℕ) ≤ ((F.side m : ℕ+) : ℕ) := by
    show (F.L' : ℕ) ≤ K.b ^ (F.n - m) * (F.L' : ℕ)
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos K.b_pos)
  omega

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem hol_one {L : ℕ+} (p : Plaq (Torus L)) : YMFlow.hol (1 : Field (Torus L) (SU N)) p = 1 := by
  simp [YMFlow.hol]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

/-- The properties of `K` used by the gauge arguments. -/
structure KData (K : Kern) where
  S : ℝ
  hS : 0 ≤ S
  row : RowB K S
  col : RowB (ktr K) S
  symm : K.IsSymm
  vog : K.VanishesOnGrad
  psd : ∀ A : Link ℤ →₀ ℝ, 0 ≤ K.quad A

theorem memℓ2_add {A A' : Field ℤ ℝ} (hA : Memℓ2 A) (hA' : Memℓ2 A') : Memℓ2 (A + A') := by
  have := memℓ2_coe (ofF A hA + ofF A' hA')
  rwa [lp.coeFn_add] at this

theorem memℓ2_sub {A A' : Field ℤ ℝ} (hA : Memℓ2 A) (hA' : Memℓ2 A') : Memℓ2 (A - A') := by
  have := memℓ2_coe (ofF A hA - ofF A' hA')
  rwa [lp.coeFn_sub] at this

/-- The truncation of a field to a finite set of links. -/
def truncF (s : Finset (Link ℤ)) (A : Field ℤ ℝ) : Link ℤ →₀ ℝ :=
  Finsupp.onFinset s (fun e => if e ∈ s then A e else 0) (by
    intro e he; by_contra h; exact he (if_neg h))

theorem truncF_apply (s : Finset (Link ℤ)) (A : Field ℤ ℝ) (e : Link ℤ) :
    truncF s A e = if e ∈ s then A e else 0 := Finsupp.onFinset_apply

/-- `x mod b`, coordinatewise. -/
def modP (b : ℕ) (x : Pt ℤ) : Pt ℤ := fun i => x i % (b : ℤ)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

/-- `τ⁻¹ ≤ α^{1/2} / c` (note, proof of Statement 2.17(b)). -/
theorem inv_tau_le : 1 / d.τ ≤ α ^ (1 / 2 : ℝ) / c := by
  have hτ := tau_pos d
  have hc := d.W.c_pos
  have h1 := d.tau_bounds.1
  have h2 : Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (Real.log (Real.log α))]
  have h3 : 0 < α ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith [d.three_le]) _
  have h4 : c ≤ d.τ * α ^ (1 / 2 : ℝ) := by
    calc c ≤ d.τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) := h1
      _ ≤ d.τ * α ^ (1 / 2 : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  rw [div_le_div_iff₀ hτ hc]
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

/-- The point map of a point symmetry. -/
def papp (σ : PointSym) (x : Pt ℤ) : Pt ℤ := (σ.toSym : Sym ℤ).apply x

theorem papp_apply (σ : PointSym) (x : Pt ℤ) (k : Dir) :
    papp σ x k = (if σ.2 k then -1 else 1) * x (σ.1.symm k) := by
  simp [papp, PointSym.toSym, Sym.apply, Sym.sgn]

theorem papp_add (σ : PointSym) (x y : Pt ℤ) : papp σ (x + y) = papp σ x + papp σ y := by
  funext k; simp only [papp_apply, Pi.add_apply]; ring

theorem papp_zero (σ : PointSym) : papp σ 0 = 0 := by
  funext k; simp [papp_apply]

theorem papp_inv (σ : PointSym) (x : Pt ℤ) : papp (inversePointSym σ) (papp σ x) = x :=
  inversePointSym_apply σ x

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem wnorm0_le {X : Kern} {S : ℝ} (hr : RowB X S) (hc : RowB (ktr X) S) :
    X.wnorm 0 ≤ ENNReal.ofReal S := by
  refine wnorm_le_of (fun e => ?_) (fun e => ?_)
  · simp only [zero_mul, Real.exp_zero, one_mul]; exact hr e
  · simp only [zero_mul, Real.exp_zero, one_mul]; exact hc e

theorem hsq_le (k : Dir → ℝ) : hsq k ≤ 16 := by
  unfold hsq
  have h4 : ∀ i, Complex.normSq (hvec k i) ≤ 4 := fun i => by
    rw [Complex.normSq_eq_norm_sq]
    have h1 : ‖hvec k i‖ ≤ 2 := by
      simp only [hvec]
      calc ‖Complex.exp (Complex.I * k i) - 1‖
          ≤ ‖Complex.exp (Complex.I * k i)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    nlinarith [norm_nonneg (hvec k i)]
  calc ∑ i, Complex.normSq (hvec k i) ≤ ∑ _i : Dir, (4 : ℝ) := Finset.sum_le_sum fun i _ => h4 i
    _ = 16 := by simp; norm_num

theorem mnorm_le {M : Matrix Dir Dir ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖M i j‖ ≤ c) :
    mnorm M ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).2 fun i => (pi_norm_le_iff_of_nonneg hc).2 fun j => h i j

theorem mnorm_one_le : mnorm (1 : Matrix Dir Dir ℂ) ≤ 1 :=
  YMFlow.Lib.Misc.mnorm_le zero_le_one fun i j => by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem mnorm_piK_le (k : Dir → ℝ) : mnorm (piK k) ≤ 2 := mnorm_le (by norm_num) (YMFlow.Lib.Misc.norm_piK_le k)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem kEuc_sq (k : Dir → ℝ) : kEuc k ^ 2 = ∑ i, k i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem normSq_hvec (k : Dir → ℝ) (i : Dir) :
    Complex.normSq (hvec k i) = ‖2 * Real.sin (k i / 2)‖ ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, hvec, Complex.norm_exp_I_mul_ofReal_sub_one]

theorem hsq_le_kEuc (k : Dir → ℝ) : hsq k ≤ kEuc k ^ 2 := by
  rw [kEuc_sq, hsq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq, hvec]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := k i)
  rw [Real.norm_eq_abs] at this
  calc ‖Complex.exp (Complex.I * (k i : ℂ)) - 1‖ ^ 2 ≤ |k i| ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = k i ^ 2 := sq_abs _

theorem abs_sin_ge {x : ℝ} (hx : |x| ≤ Real.pi / 2) : 2 / Real.pi * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact (Real.mul_le_sin h hx).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hx ⊢
    have := Real.mul_le_sin (neg_nonneg.2 h) hx
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

theorem hsq_ge {k : Dir → ℝ} (hk : k ∈ kbox) : 4 / Real.pi ^ 2 * kEuc k ^ 2 ≤ hsq k := by
  rw [kEuc_sq, hsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [normSq_hvec]
  have hpi := Real.pi_pos
  have hki : |k i| ≤ Real.pi := _root_.abs_le.2 ⟨hk.1 i, hk.2 i⟩
  have h1 := abs_sin_ge (x := k i / 2) (by rw [abs_div, abs_two]; linarith)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two, abs_div, abs_two] at *
  have h2 : 2 / Real.pi * |k i| ≤ 2 * |Real.sin (k i / 2)| := by
    have : 2 / Real.pi * (|k i| / 2) = 1 / Real.pi * |k i| := by ring
    nlinarith
  have h3 : 0 ≤ 2 / Real.pi * |k i| := by positivity
  calc 4 / Real.pi ^ 2 * k i ^ 2 = (2 / Real.pi * |k i|) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
    _ ≤ _ := pow_le_pow_left₀ h3 h2 2

theorem kEuc_le {k : Dir → ℝ} (hk : k ∈ kbox) : kEuc k ≤ 2 * Real.pi := by
  have hpi := Real.pi_pos
  rw [kEuc, Real.sqrt_le_left (by positivity)]
  calc ∑ i, k i ^ 2 ≤ ∑ _i : Dir, Real.pi ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (_root_.abs_le.2 ⟨hk.1 i, hk.2 i⟩) 2
    _ = (2 * Real.pi) ^ 2 := by simp; ring

theorem kEuc_pos {k : Dir → ℝ} (hk0 : k ≠ 0) : 0 < kEuc k := by
  rw [kEuc, Real.sqrt_pos]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk0
  exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
    (Finset.single_le_sum (fun j _ => sq_nonneg (k j))
    (Finset.mem_univ i))

theorem mnorm_neg (A : Matrix Dir Dir ℂ) : mnorm (-A) = mnorm A := by
  unfold mnorm; exact norm_neg _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem norm_hvec_le (k : Dir → ℝ) (i : Dir) : ‖hvec k i‖ ≤ 2 := by
  simp only [hvec]
  calc ‖Complex.exp (Complex.I * k i) - 1‖
      ≤ ‖Complex.exp (Complex.I * k i)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num

theorem mnorm_K0_le (k : Dir → ℝ) : mnorm (symbolK0 k) ≤ 20 :=
  mnorm_le (by norm_num) fun i j => by
    have h0 : 0 ≤ hsq k := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have h1 : ‖(1 : Matrix Dir Dir ℂ) i j‖ ≤ 1 := by
      rw [one_apply]; split_ifs <;> simp
    simp only [symbolK0, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul]
    calc _ ≤ ‖(hsq k : ℂ) * (1 : Matrix Dir Dir ℂ) i j‖ + ‖hvec k i * star (hvec k j)‖ :=
          norm_sub_le _ _
      _ ≤ 16 * 1 + 2 * 2 := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
            exact mul_le_mul (hsq_le k) h1 (norm_nonneg _) (by norm_num)
          · rw [norm_mul, norm_star]
            exact mul_le_mul (norm_hvec_le k i) (norm_hvec_le k j) (norm_nonneg _) (by norm_num)
      _ = 20 := by norm_num

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

/-- The quotient `⌊x/L⌋`. -/
def qof (L : ℕ+) (x : Pt ℤ) : Pt ℤ := fun α => x α / (L : ℤ)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.InClass

open YMFlow
open scoped ENNReal NNReal

theorem mono {η ν η' ν' : ℝ} (hη' : 0 < η') (hη : η' ≤ η) (hν' : ν' ≤ ν) {K : Kern}
    (h : InClass η ν K) : InClass η' ν' K := by
  obtain ⟨hs, ht, hw, hq⟩ := h
  have hη0 : 0 < η := lt_of_lt_of_le hη' hη
  refine ⟨hs, ht, (YMFlow.Lib.OneStep.wnorm_mono hν').trans (hw.trans (ENNReal.ofReal_le_ofReal ?_)), fun A => ?_⟩
  · exact inv_anti₀ hη' hη
  · have h0 : 0 ≤ curlSq A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨h1, h2⟩ := hq A
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hη h0) h1,
      le_trans h2 (mul_le_mul_of_nonneg_right (inv_anti₀ hη' hη) h0)⟩

end YMFlow.Lib.Misc.InClass

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ENNReal

theorem cls_mono {η ν η' ν' : ℝ} {K : Kern} (h : InClass η ν K) (hη' : 0 < η') (he : η' ≤ η)
    (hn : ν' ≤ ν) : InClass η' ν' K := by
  have hη : 0 < η := lt_of_lt_of_le hη' he
  refine ⟨h.isSymm, h.transInv, ?_, fun A => ?_⟩
  · refine (YMFlow.Lib.OneStep.wnorm_mono_Stability hn K).trans (h.wnorm_le.trans ?_)
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hη' he)
  · have h0 : 0 ≤ curlSq A := Finset.sum_nonneg fun p _ => sq_nonneg _
    have := h.quad_bounds A
    constructor
    · nlinarith [this.1]
    · have : η⁻¹ ≤ η'⁻¹ := inv_anti₀ hη' he
      nlinarith [h.quad_bounds A]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem Tker_apply (b r : ℕ) (f e : Link ℤ) :
    Tker b r f e = ((centredCube b).card : ℝ)⁻¹ ^ r *
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ n ∈ Finset.range b,
        (if YMFlow.Lib.OneStep.tpt b r f c n = e then (1 : ℝ) else 0) := by
  unfold Tker TmapM unitField
  simp only [smul_eq_mul, Pi.single_apply, YMFlow.Lib.OneStep.tpt]
  congr!

theorem Tker_nonneg (b r : ℕ) (f e : Link ℤ) : 0 ≤ Tker b r f e := by
  rw [Tker_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun n _ => ?_)
  split_ifs <;> norm_num

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal

/-- A symmetric kernel with `η‖curl A‖² ≤ ⟨A,KA⟩ ≤ η⁻¹‖curl A‖²` vanishes on gradients. -/
theorem vog_of_class {K : Kern} {η : ℝ} (hη : 0 < η) (hs : K.IsSymm)
    (hq : ∀ A : Link ℤ →₀ ℝ, η * curlSq A ≤ K.quad A ∧ K.quad A ≤ η⁻¹ * curlSq A) :
    K.VanishesOnGrad := by
  classical
  intro φ e
  set A := gradFin φ with hA
  have hcA : curlSq A = 0 := by
    unfold curlSq
    refine Finset.sum_eq_zero fun q _ => ?_
    have : (⇑A : Field ℤ ℝ) = grad ⇑φ := by
      funext e'; simp [A, gradFin, Finsupp.onFinset_apply]
    rw [this, YMFlow.Lib.Poly.curl_grad']; ring
  have hQ0 : K.quad A = 0 :=
    le_antisymm (by have := (hq A).2; rwa [hcA, mul_zero] at this)
      (by have := (hq A).1; rwa [hcA, mul_zero] at this)
  have hpos : ∀ B : Link ℤ →₀ ℝ, 0 ≤ K.quad B := fun B =>
    le_trans (mul_nonneg hη.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hq B).1
  set S := insert e A.support with hSdef
  set L := ∑ y ∈ S, K e y * A y with hL
  have hLt : ∑' y, K e y * A y = L := by
    refine tsum_eq_sum (s := S) fun y hy => ?_
    have : y ∉ A.support := fun h => hy (Finset.mem_insert_of_mem h)
    rw [Finsupp.notMem_support_iff.1 this, mul_zero]
  have hxx : ∑ x ∈ S, ∑ y ∈ S, A x * K x y * A y = 0 := by
    rw [← YMFlow.Lib.Misc.quad_eq_sum_superset K A S (Finset.subset_insert _ _), hQ0]
  set c := K e e with hc
  have hexp : ∀ t : ℝ, 0 ≤ 2 * t * L + t ^ 2 * c := fun t => by
    set B : Link ℤ →₀ ℝ := A + t • Finsupp.single e (1 : ℝ) with hB
    have hsupp : B.support ⊆ S := fun x hx => by
      rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
      · exact Finset.mem_insert_of_mem h
      · have : x = e := by
          have := Finsupp.support_smul h
          simpa using Finsupp.support_single_subset this
        rw [this]; exact Finset.mem_insert_self _ _
    have h := hpos B
    rw [YMFlow.Lib.Misc.quad_eq_sum_superset K B S hsupp] at h
    have hBx : ∀ x, B x = A x + t * (if x = e then 1 else 0) := fun x => by
      simp [hB, Finsupp.single_apply, eq_comm]
    simp only [hBx] at h
    have he : e ∈ S := Finset.mem_insert_self _ _
    have e1 : ∑ x ∈ S, ∑ y ∈ S, (A x + t * (if x = e then 1 else 0)) * K x y *
        (A y + t * (if y = e then 1 else 0)) =
        (∑ x ∈ S, ∑ y ∈ S, A x * K x y * A y) + t * (∑ y ∈ S, K e y * A y) +
          t * (∑ x ∈ S, A x * K x e) + t ^ 2 * K e e := by
      have s1 : ∑ x ∈ S, ∑ y ∈ S, (if x = e then t * (K x y * A y) else 0) = t * L := by
        rw [Finset.sum_eq_single e (fun x _ hx => by simp [hx]) (fun h => absurd he h)]
        simp [hL, Finset.mul_sum]
      have s3 : ∑ x ∈ S, A x * (K x e * t) = t * ∑ x ∈ S, A x * K x e := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      simp only [add_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', he,
        if_true, ← Finset.mul_sum]
      rw [s1, s3]
      ring
    have e2 : ∑ x ∈ S, A x * K x e = L := by
      rw [hL]; exact Finset.sum_congr rfl fun x _ => by rw [hs x e]; ring
    rw [e1, hxx, e2] at h
    rw [← hL] at h
    nlinarith
  have hL0 : L = 0 := by
    have h1 := hexp (-L / (|c| + 1))
    have hc1 : 0 < |c| + 1 := by positivity
    have h2 : c ≤ |c| := le_abs_self c
    rw [div_pow, neg_sq] at h1
    have h3 : 0 ≤ (-2 * L ^ 2 * (|c| + 1) + L ^ 2 * c) / (|c| + 1) ^ 2 := by
      convert h1 using 1; field_simp
    rw [le_div_iff₀ (by positivity), zero_mul] at h3
    nlinarith [sq_nonneg L]
  rw [hA] at hLt
  rw [hLt, hL0]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem measurable_integral_condLaw (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ) (hg : Measurable g) :
    Measurable fun V => ∫ q, g (q, V) ∂(F.condLaw m hm1 V) :=
  (StronglyMeasurable.integral_kernel_prod_left' (κ := condKer F m hm1)
    hg.stronglyMeasurable).measurable

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Complex
attribute [local instance] YMFlow.Lib.Misc.instIsProbabilityMeasureForallDirRealFourierMeasure

theorem integral_wave (z : Pt ℤ) :
    ∫ k, ewave k z ∂fourierMeasure = if z = 0 then 1 else 0 := by
  rw [integral_fm, YMFlow.Lib.SUChart.integral_wave_box]
  split_ifs
  · rw [Complex.real_smul]; push_cast; field_simp
  · simp

theorem orthonormal_chi : Orthonormal ℂ chi := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  rw [inner_chi]
  have : ∀ᵐ k ∂fourierMeasure, ewave k x * (chi y : (Dir → ℝ) → ℂ) k = ewave k (x - y) := by
    filter_upwards [coeFn_chi y] with k hk
    rw [hk, YMFlow.Lib.SUChart.star_ewave, sub_eq_add_neg, ewave_add]
  rw [integral_congr_ae this, integral_wave]
  simp [sub_eq_zero]

theorem hsq_wave (k : Dir → ℝ) :
    ((hsq k : ℝ) : ℂ) = 8 - ∑ i, (ewave k (YMFlow.unit i) + ewave k (-YMFlow.unit i)) := by
  have h : ∀ i, ((Complex.normSq (hvec k i) : ℝ) : ℂ) = 2 - (ewave k (YMFlow.unit i) + ewave k (-YMFlow.unit i)) := by
    intro i
    rw [Complex.normSq_eq_conj_mul_self, hvec_eq]
    have h1 : ewave k (YMFlow.unit i) * ewave k (-YMFlow.unit i) = 1 := by
      rw [← ewave_add]; simp [ewave, kdot]
    have h2 : (starRingEnd ℂ) (ewave k (YMFlow.unit i)) = ewave k (-YMFlow.unit i) := YMFlow.Lib.SUChart.star_ewave k _
    rw [map_sub, h2, map_one]
    linear_combination h1
  unfold hsq
  push_cast
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib]
  simp [Finset.sum_const]; norm_num

theorem Gw_lap (x y : Pt ℤ) :
    8 * Gw x y - ∑ i, (Gw (x + YMFlow.unit i) y + Gw (x - YMFlow.unit i) y) = if x = y then 1 else 0 := by
  set g : Pt ℤ → Pt ℤ → (Dir → ℝ) → ℂ := fun a b k => ewave k a * star (ewave k b) * ((hsq k : ℂ)⁻¹)
    with hg
  have hw : IntegrableOn (fun k => (((hsq k)⁻¹ : ℝ) : ℂ)) kbox := integrableOn_hsq_inv.ofReal
  have hint : ∀ a b, IntegrableOn (g a b) kbox := fun a b => by
    unfold IntegrableOn
    simpa [hg, Complex.ofReal_inv] using hw.bdd_mul (c := 1)
      (f := fun k => ewave k a * star (ewave k b))
      ((continuous_wave a).mul (continuous_wave b).star).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => by simp [norm_wave])
  have hnz : ∀ᵐ k ∂(volume.restrict kbox), k ≠ 0 :=
    ae_restrict_of_ae ((ae_iff).2 (by simp [measure_singleton]))
  have hI := fun i => (hint (x + YMFlow.unit i) y).add (hint (x - YMFlow.unit i) y)
  have hE : ∫ k in kbox, (8 * g x y k - ∑ i, (g (x + YMFlow.unit i) y k + g (x - YMFlow.unit i) y k)) =
      8 * (∫ k in kbox, g x y k) - ∑ i, ((∫ k in kbox, g (x + YMFlow.unit i) y k) +
        ∫ k in kbox, g (x - YMFlow.unit i) y k) := by
    have h8 : Integrable (fun k => 8 * g x y k) (volume.restrict kbox) := (hint x y).const_mul 8
    have hsum : Integrable (fun k => ∑ i, (g (x + YMFlow.unit i) y k + g (x - YMFlow.unit i) y k))
        (volume.restrict kbox) := integrable_finsetSum _ fun i _ => hI i
    rw [integral_sub h8 hsum, integral_const_mul,
      integral_finsetSum _ (f := fun i k => g (x + YMFlow.unit i) y k + g (x - YMFlow.unit i) y k) fun i _ => hI i]
    rw [Finset.sum_congr rfl fun i _ => integral_add (hint (x + YMFlow.unit i) y) (hint (x - YMFlow.unit i) y)]
  have hC : ∫ k in kbox, (8 * g x y k - ∑ i, (g (x + YMFlow.unit i) y k + g (x - YMFlow.unit i) y k)) =
      ∫ k in kbox, ewave k (x - y) := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hnz] with k hk0 hk
    have hk0 := hk0 hk
    have hne : (hsq k : ℂ) ≠ 0 := by exact_mod_cast (hsq_pos hk hk0).ne'
    have h1 : ∀ i, g (x + YMFlow.unit i) y k + g (x - YMFlow.unit i) y k =
        g x y k * (ewave k (YMFlow.unit i) + ewave k (-YMFlow.unit i)) := fun i => by
      simp only [hg, ewave_add, sub_eq_add_neg]; ring
    have hS : ∑ i, (ewave k (YMFlow.unit i) + ewave k (-YMFlow.unit i)) = 8 - hsq k := by rw [hsq_wave]; ring
    have e : ewave k (x - y) = ewave k x * star (ewave k y) := by
      rw [sub_eq_add_neg, ewave_add, YMFlow.Lib.SUChart.star_ewave]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, hS, e]
    simp only [hg]
    field_simp
    ring
  have h2 := congrArg Complex.re (hE.symm.trans hC)
  have hxy : (if x - y = 0 then (((2 * Real.pi) ^ 4 : ℝ) : ℂ) else 0).re =
      if x = y then (2 * Real.pi) ^ 4 else 0 := by
    by_cases h : x = y
    · rw [if_pos (sub_eq_zero.2 h), if_pos h, Complex.ofReal_re]
    · rw [if_neg (sub_ne_zero.2 h), if_neg h, Complex.zero_re]
  rw [YMFlow.Lib.SUChart.integral_wave_box, hxy] at h2
  simp only [Complex.sub_re, Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at h2
  show 8 * (((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, g x y k).re) - ∑ i, (((2 * Real.pi) ^ 4)⁻¹ *
    (∫ k in kbox, g (x + YMFlow.unit i) y k).re + ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, g (x - YMFlow.unit i) y k).re) = _
  rw [show ∀ a (b d : Dir → ℝ), 8 * (((2 * Real.pi) ^ 4)⁻¹ * a) - ∑ i, (((2 * Real.pi) ^ 4)⁻¹ * b i +
    ((2 * Real.pi) ^ 4)⁻¹ * d i) = ((2 * Real.pi) ^ 4)⁻¹ * (8 * a - ∑ i, (b i + d i)) from
    fun a b d => by rw [mul_sub, Finset.mul_sum]; simp only [mul_add]; ring, h2]
  split_ifs
  · exact inv_mul_cancel₀ (by positivity)
  · simp

theorem lapStmt : _root_.YMFlow.Facts.LaplacianStmt := by
  refine ⟨?_, ?_, integrableOn_hsq_inv, fun k hk h0 => ⟨hsq_pos hk h0, hsq_eq k⟩⟩
  · funext e f
    rw [comp_left]; simp only [G0_apply, Kern.idK]
    by_cases h : e.2 = f.2
    · simp [h, Gw_lap, Prod.ext_iff]
    · simp [h, Prod.ext_iff]
  · funext e f
    rw [comp_right]; simp only [G0_apply, Kern.idK]
    by_cases h : e.2 = f.2
    · simp [h, Prod.ext_iff]
      calc _ = 8 * Gw f.1 e.1 - ∑ i, (Gw (f.1 + YMFlow.unit i) e.1 + Gw (f.1 - YMFlow.unit i) e.1) := by
            rw [← Gw_symm e.1 f.1]; congr 1
            exact Finset.sum_congr rfl fun i _ => by
              rw [← Gw_symm e.1 (f.1 - YMFlow.unit i), ← Gw_symm e.1 (f.1 + YMFlow.unit i), add_comm]
        _ = _ := by rw [Gw_lap]; simp [eq_comm]
    · simp [h, Prod.ext_iff]

theorem W_integral {g : FourierL2} (hg : ∀ x, ∫ k, ewave k x * g k ∂fourierMeasure = 0) :
    ∀ F ∈ YMFlow.Lib.SUChart.W, Integrable (fun k => F k * g k) fourierMeasure ∧
      ∫ k, F k * g k ∂fourierMeasure = 0 := by
  intro F hF
  refine Submodule.span_induction (p := fun F _ => Integrable (fun k => F k * g k) fourierMeasure ∧
      ∫ k, F k * g k ∂fourierMeasure = 0) ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨x, rfl⟩
    exact ⟨integrable_mul_L2 (continuous_wave x).aestronglyMeasurable (fun k => (norm_wave k x).le) g,
      hg x⟩
  · simp
  · rintro a b _ _ ⟨ha, ha0⟩ ⟨hb, hb0⟩
    simp only [Pi.add_apply, add_mul]
    exact ⟨ha.add hb, by rw [integral_add ha hb, ha0, hb0, add_zero]⟩
  · rintro c a _ ⟨ha, ha0⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact ⟨ha.const_mul c, by rw [integral_const_mul, ha0, mul_zero]⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

def comm (A B : YMFlow.Lib.SUChart.Mat N) : YMFlow.Lib.SUChart.Mat N := A * B - B * A

def lieComm (X Y : Lie N) : Lie N :=
  ⟨comm X.mat Y.mat, by
    refine ⟨?_, ?_⟩
    · simp only [comm, star_sub, star_mul, skew, neg_mul_neg, neg_sub]
    · simp [comm, trace_sub, trace_mul_comm Y.mat X.mat]⟩

theorem tangent (X Y : Lie N) :
    HasDerivAt (fun t : ℝ => (adSU (expSU (t • X)) Y).mat) (comm X.mat Y.mat) 0 := by
  have hp : HasDerivAt (fun t : ℝ => exp (t • X.mat)) X.mat 0 := by
    simpa using! hasDerivAt_exp_smul_const X.mat (0 : ℝ)
  have hn : HasDerivAt (fun t : ℝ => exp (t • (-X.mat))) (-X.mat) 0 := by
    simpa using! hasDerivAt_exp_smul_const (-X.mat) (0 : ℝ)
  have h := (hp.mul_const Y.mat).mul hn
  simp only [zero_smul, exp_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change exp (t • X.mat) * Y.mat * star (exp (t • X.mat)) = _
  simp only [Pi.mul_apply, star_exp, star_smul, star_trivial, skew]

theorem comm_equivariant (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    (X Y : Lie N) : L (lieComm X Y) = lieComm X (L Y) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (lieSub N)
  let p : YMFlow.Lib.SUChart.Mat N →ₗ[ℝ] ↥(lieSub N) := (lieSub N).projectionOnto q hq
  let L' : ↥(lieSub N) →ₗ[ℝ] ↥(lieSub N) := L
  let F : YMFlow.Lib.SUChart.Mat N →L[ℝ] YMFlow.Lib.SUChart.Mat N := ((lieSub N).subtype.comp (L'.comp p)).toContinuousLinearMap
  have hF (Z : Lie N) : F Z.mat = (L Z).mat := by
    change (L' (p Z.mat)).val = _
    change (L' ((lieSub N).projectionOnto q hq (Z : ↥(lieSub N)).val)).val = _
    rw [Submodule.projectionOnto_apply_left hq (Z : ↥(lieSub N))]
    rfl
  have h := F.hasFDerivAt.comp_hasDerivAt 0 (tangent X Y)
  have he : HasDerivAt (fun t : ℝ => (adSU (expSU (t • X)) (L Y)).mat)
      (L (lieComm X Y)).mat 0 := by
    change HasDerivAt _ (F (lieComm X Y).mat) 0 at h
    rw [hF] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact ((hF _).trans (congrArg Lie.mat (hL _ _))).symm
  exact mat_injective (he.unique (tangent X (L Y)))

theorem fixed_comm (Y : Lie N) (hY : ∀ V : SU N, adSU V Y = Y)
    (X : Lie N) : comm X.mat Y.mat = 0 := by
  have h := tangent X Y
  have hc : HasDerivAt (fun _ : ℝ => Y.mat) 0 0 := hasDerivAt_const _ _
  exact h.unique (hc.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => congrArg Lie.mat (hY (expSU (t • X)))))

theorem comm_neg_swap (A B : YMFlow.Lib.SUChart.Mat N) : comm A B = -comm B A := by
  simp [comm, neg_sub]

theorem comm_add_left (A B C : YMFlow.Lib.SUChart.Mat N) : comm (A + B) C = comm A C + comm B C := by
  unfold comm
  rw [add_mul, mul_add]
  abel

end YMFlow.Lib.Misc
