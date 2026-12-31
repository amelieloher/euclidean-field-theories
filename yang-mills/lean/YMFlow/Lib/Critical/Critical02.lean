module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06

/-!
# YMFlow.Lib.Critical.Critical02

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritField.Gen.Hess`
- `YMFlow.M2.Proofs.CritField.Loc.Change`
- `YMFlow.M2.Proofs.CritField.Gen.Affine`
- `YMFlow.M2.Proofs.CritField.Gen.HessRep`
- `YMFlow.M2.Proofs.CritField.Gen.HessRep2`
- `YMFlow.M2.Proofs.CritField.Gen.Quad`
- `YMFlow.M2.Proofs.CritField.Gen.Fix`
- `YMFlow.M2.Proofs.CritField.Gen.FixSmooth`
- `YMFlow.M2.Proofs.CritField.Gen.Terms`
- `YMFlow.M2.Proofs.CritField.Lp.Tsum`
- `YMFlow.M2.Proofs.CritField.Loc.Log`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}

theorem abs_D2_le {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (v w : FZ 𝔏 Y V) : |T.D2 t z v w| ≤ T.b t 2 * ‖v‖ * ‖w‖ := by
  have h1 := norm_iteratedFDeriv_fderiv_apply_le Metric.isOpen_ball (hT.smooth t) hz w 1
  rw [norm_iteratedFDeriv_one] at h1
  calc |T.D2 t z v w| ≤ ‖fderiv ℝ (fun y => fderiv ℝ (T.τ t) y w) z‖ * ‖v‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ (1 + 1) (T.τ t) z‖ * ‖w‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ T.b t 2 * ‖w‖ * ‖v‖ := by gcongr; exact hT.bound t z hz 2
    _ = T.b t 2 * ‖v‖ * ‖w‖ := by ring

/-- The second derivative is Lipschitz, with the bound of the third derivative. -/
theorem abs_D2_sub_le {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (v w : FZ 𝔏 Y V) :
    |T.D2 t z v w - T.D2 t 0 v w| ≤ T.b t 3 * ‖v‖ * ‖w‖ * ‖z‖ := by
  have hρ : (0 : FZ 𝔏 Y V) ∈ Metric.ball 0 ρ :=
    Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg z) (by simpa using hz))
  set ψ := fun y => fderiv ℝ (T.τ t) y w
  have hψ := hT.dτ_smooth t w
  have hφ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ ψ y v) (Metric.ball 0 ρ) :=
    (hψ.fderiv_of_isOpen Metric.isOpen_ball top_succ_le).clm_apply contDiffOn_const
  have hb : ∀ y ∈ Metric.ball (0 : FZ 𝔏 Y V) ρ,
      ‖fderiv ℝ (fun y => fderiv ℝ ψ y v) y‖ ≤ T.b t 3 * ‖v‖ * ‖w‖ := fun y hy => by
    have h1 := norm_iteratedFDeriv_fderiv_apply_le Metric.isOpen_ball hψ hy v 1
    have h2 := norm_iteratedFDeriv_fderiv_apply_le Metric.isOpen_ball (hT.smooth t) hy w 2
    rw [norm_iteratedFDeriv_one] at h1
    calc _ ≤ ‖iteratedFDeriv ℝ (1 + 1) ψ y‖ * ‖v‖ := h1
      _ ≤ ‖iteratedFDeriv ℝ (2 + 1) (T.τ t) y‖ * ‖w‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ T.b t 3 * ‖w‖ * ‖v‖ := by gcongr; exact hT.bound t y hy 3
      _ = _ := by ring
  have := (convex_ball (0 : FZ 𝔏 Y V) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun y => fderiv ℝ ψ y v)
    (fun y hy => (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
    hb hρ hz
  rw [sub_zero, Real.norm_eq_abs] at this
  exact this

/-- `D2` vanishes if the second direction does not move `S_t`. -/
theorem D2_off_right {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (v : FZ 𝔏 Y V) {w : FZ 𝔏 Y V} (hw2 : w.2 = 0)
    (hw1 : ∀ e ∈ T.S t, w.1 e = 0) : T.D2 t z v w = 0 := by
  have h0 : (fun y => fderiv ℝ (T.τ t) y w) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact hT.fderiv_off t hw2 hw1 y
      (((hT.smooth t).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
  rw [D2, h0.fderiv_eq]
  simp

/-- `D2` vanishes if the first direction does not move `S_t`. -/
theorem D2_off_left {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) {v : FZ 𝔏 Y V} (hv2 : v.2 = 0) (hv1 : ∀ e ∈ T.S t, v.1 e = 0)
    (w : FZ 𝔏 Y V) : T.D2 t z v w = 0 := by
  refine fderiv_apply_eq_zero_of_invariant (((hT.dτ_smooth t w).contDiffAt
    (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) fun s => ?_
  show fderiv ℝ (T.τ t) (z + s • v) w = fderiv ℝ (T.τ t) z w
  rw [hT.fderiv_add_off t (v := s • v) (by rw [Prod.smul_snd, hv2, smul_zero]) (fun e he => by
    rw [Prod.smul_fst, lp.coeFn_smul, Pi.smul_apply, hv1 e he, smul_zero]) z]

/-- `D2` in a direction which does not move the parameter is the sum over the links of `S_t`. -/
theorem D2_expand {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) {v : FZ 𝔏 Y V} (hv2 : v.2 = 0) (w : FZ 𝔏 Y V) :
    T.D2 t z v w = ∑ e ∈ T.S t, T.D2 t z (ιe Y e (v.1 e)) w := by
  set u : FZ 𝔏 Y V := ∑ e ∈ T.S t, ιe Y e (v.1 e)
  have hu2 : u.2 = 0 := by simp [u, Prod.snd_sum, ιe_apply]
  have hu1 : ∀ e ∈ T.S t, u.1 e = v.1 e := fun e he => by
    have := congrArg (fun p : FZ 𝔏 Y V => p.1 e) (eq_sum_ιe (w := u) hu2 (F := T.S t) (fun e' he' => by
      simp only [u, Prod.fst_sum, ιe_apply, lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun e'' he'' =>
        lp.single_apply_ne (E := fun _ : 𝔏 => V) ∞ e'' _ fun h => he' (h ▸ he'')))
    simp only [u, Prod.fst_sum, ιe_apply, lp.coeFn_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single e (fun e'' _ hne => lp.single_apply_ne (E := fun _ : 𝔏 => V) ∞ e'' _
      (Ne.symm hne)) (fun h => absurd he h), lp.single_apply_self]
  have hsplit : v = u + (v - u) := by abel
  have hoff : T.D2 t z (v - u) w = 0 := hT.D2_off_left t hz (by rw [Prod.snd_sub, hv2, hu2, sub_zero])
    (fun e he => by rw [Prod.fst_sub, lp.coeFn_sub, Pi.sub_apply, hu1 e he, sub_self]) w
  have hlin : ∀ a b : FZ 𝔏 Y V, T.D2 t z (a + b) w = T.D2 t z a w + T.D2 t z b w := fun a b => by
    simp only [D2, map_add]
  conv_lhs => rw [hsplit]
  rw [hlin, hoff, add_zero]
  simp only [u, D2, map_sum]

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}
variable [FiniteDimensional ℝ V]

theorem inner_fderiv_gterm {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (v : FZ 𝔏 Y V) (e : 𝔏) (t : T.J) (X : V) :
    inner ℝ (fderiv ℝ (T.gterm e t) z v) X = T.D2 t z v (ιe Y e X) := by
  have hgt : HasFDerivAt (T.gterm e t) (fderiv ℝ (T.gterm e t) z) z :=
    (((hT.gterm_smooth e t).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hfun : (fun y => fderiv ℝ (T.τ t) y (ιe Y e X)) =
      fun y => (innerSL ℝ X) (T.gterm e t y) := by
    funext y
    rw [innerSL_apply_apply, real_inner_comm, inner_gterm]
  have h2 : HasFDerivAt (fun y => (innerSL ℝ X) (T.gterm e t y))
      ((innerSL ℝ X).comp (fderiv ℝ (T.gterm e t) z)) z := (innerSL ℝ X).hasFDerivAt.comp z hgt
  rw [D2, hfun, h2.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical

open scoped Topology
variable {N : ℕ}

/-- Pairs of fields on `S`. -/
abbrev PS (N : ℕ) (S : Finset (Link ℤ)) : Type := (S → Lie N) × (S → Lie N)

/-- The field `exp(A)exp(a)` for fields on `S`, `1` off `S`. -/
def UF (S : Finset (Link ℤ)) (p : PS N S) : Field ℤ (SU N) :=
  expMul (extendZero S p.1) (expField (extendZero S p.2))

theorem UF_mem {S : Finset (Link ℤ)} (p : PS N S) {e : Link ℤ} (he : e ∈ S) :
    UF S p e = expSU (p.1 ⟨e, he⟩) * expSU (p.2 ⟨e, he⟩) := by
  simp [UF, expMul, expField, extendZero, he]

/-- The local function `f(exp(A)exp(a))`. -/
def FW (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (p : PS N S) : ℝ := f (UF S p)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped Topology
variable {N : ℕ}
variable {c₁ : ℝ} (h : SUFacts N c₁) {S : Finset (Link ℤ)}

theorem norm_pair_apply_le (p : PS N S) (e : S) : ‖(p.1 e, p.2 e)‖ ≤ ‖p‖ := by
  rw [Prod.norm_mk]
  exact max_le ((norm_le_pi_norm p.1 e).trans (norm_fst_le p))
    ((norm_le_pi_norm p.2 e).trans (norm_snd_le p))

/-- The evaluation `(A, a) ↦ (A_e, a_e)`. -/
def evP (e : S) : PS N S →L[ℝ] Lie N × Lie N :=
  ((ContinuousLinearMap.proj e).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.proj e).comp (ContinuousLinearMap.snd ℝ _ _))

theorem norm_evP_le (e : S) : ‖(evP e : PS N S →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact norm_pair_apply_le p e

/-- The constant of the Faà di Bruno bound. -/
def cFB (K : ℕ → ℝ) (k : ℕ) : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), K i

theorem one_le_cFB {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) (k : ℕ) : 1 ≤ cFB K k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hK i)

theorem le_cFB_pow {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) {i k : ℕ} (h1 : 1 ≤ i) (hik : i ≤ k) :
    K i ≤ cFB K k ^ i := by
  have h2 : K i ≤ ∑ i ∈ Finset.range (k + 1), K i :=
    Finset.single_le_sum (f := K) (fun k _ => hK k) (Finset.mem_range.2 (by omega))
  have h3 : cFB K k ≤ cFB K k ^ i := by
    simpa using pow_le_pow_right₀ (one_le_cFB hK k) h1
  unfold cFB at h3 ⊢
  linarith

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : LocalFam 𝔏 Y V} {ρ : ℝ}

/-- The differences at two points of the ball which differ at finitely many links are summable. -/
theorem summable_diff (hT : T.Good ρ) {z z' : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (hz' : z' ∈ Metric.ball 0 ρ) (h2 : z'.2 = z.2) {F : Finset 𝔏} (hF : ∀ e ∉ F, z'.1 e = z.1 e) :
    Summable fun t => T.τ t z' - T.τ t z := by
  refine Summable.of_norm_bounded (g := fun t => ∑ e ∈ F, 2 * T.bAt e 0 t)
    (summable_sum fun e _ => (hT.summ 0 e).mul_left 2) fun t => ?_
  have h0 : ∀ e ∈ F, 0 ≤ 2 * T.bAt e 0 t := fun e _ => mul_nonneg zero_le_two (bAt_nonneg hT e 0 t)
  by_cases ht : ∀ e ∈ F, e ∉ T.S t
  · rw [hT.loc t z' z h2 fun e he => hF e fun heF => ht e heF he, sub_self, norm_zero]
    exact Finset.sum_nonneg h0
  · simp only [not_forall, not_not] at ht
    obtain ⟨e, heF, he⟩ := ht
    refine le_trans ?_ (Finset.single_le_sum h0 heF)
    have h1 := hT.bound t z hz 0
    have h3 := hT.bound t z' hz' 0
    rw [norm_iteratedFDeriv_zero] at h1 h3
    rw [bAt, if_pos he]
    exact (norm_sub_le _ _).trans (by linarith)

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : LocalFam 𝔏 Y V} {ρ : ℝ}

omit [DecidableEq 𝔏] in
theorem affine_sliceOK {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ) (Lm : P →L[ℝ] FZ 𝔏 Y V)
    (h2 : ∀ s, (Lm s).2 = 0) {F : Finset 𝔏} (hF : ∀ s, ∀ e ∉ F, (Lm s).1 e = 0) :
    ∃ r, SliceOK ρ (fun s => z + Lm s) F r ‖Lm‖ := by
  have hz' : ‖z‖ < ρ := by simpa using hz
  have hd : fderiv ℝ (fun s => z + Lm s) = fun _ => Lm := by
    funext s
    exact (Lm.hasFDerivAt.const_add z).fderiv
  refine ⟨(ρ - ‖z‖) / (‖Lm‖ + 1), div_pos (by linarith) (by positivity),
    fun s _ => (contDiff_const.add Lm.contDiff).contDiffAt, fun s hs => ?_, fun s _ i hi => ?_, fun s => ?_,
    fun s e he => ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hs ⊢
    calc ‖z + Lm s‖ ≤ ‖z‖ + ‖Lm‖ * ‖s‖ := (norm_add_le _ _).trans (by gcongr; exact Lm.le_opNorm s)
      _ ≤ ‖z‖ + (‖Lm‖ + 1) * ‖s‖ := by gcongr; linarith
      _ < ‖z‖ + (‖Lm‖ + 1) * ((ρ - ‖z‖) / (‖Lm‖ + 1)) := by gcongr
      _ = ρ := by field_simp; ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv, hd]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]
    · rw [iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply, norm_zero]
      positivity
  · simp [h2]
  · simp only [Prod.fst_add, lp.coeFn_add, Pi.add_apply, hF s e he, hF 0 e he]

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]

/-- Swapping a sum over terms and a sum over the links of each term (nonnegative). -/
theorem swap_nonneg {J : Type} (S : J → Finset 𝔏) (f : J → 𝔏 → ℝ) (hf0 : ∀ t e', 0 ≤ f t e')
    (hs : Summable fun t => ∑ e' ∈ S t, f t e') :
    Summable (Function.uncurry fun t e' => if e' ∈ S t then f t e' else 0) ∧
    ∑' e', ∑' t, (if e' ∈ S t then f t e' else 0) = ∑' t, ∑ e' ∈ S t, f t e' := by
  set G : J → 𝔏 → ℝ := fun t e' => if e' ∈ S t then f t e' else 0
  have hG0 : 0 ≤ Function.uncurry G := fun p => by
    simp only [Function.uncurry, G]; split_ifs
    · exact hf0 _ _
    · exact le_rfl
  have hrow : ∀ t, ∑' e', G t e' = ∑ e' ∈ S t, f t e' := fun t => by
    rw [tsum_eq_sum (s := S t) fun e' he' => if_neg he']
    exact Finset.sum_congr rfl fun e' he' => if_pos he'
  have hp : Summable (Function.uncurry G) :=
    (summable_prod_of_nonneg hG0).2 ⟨fun t => summable_of_ne_finset_zero (s := S t)
      fun e' he' => if_neg he', hs.congr fun t => (hrow t).symm⟩
  refine ⟨hp, ?_⟩
  rw [hp.tsum_comm]
  exact tsum_congr hrow

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}

/-- The weighted locality of the bounds: `Σ_{t ∋ e} b_t(k) Σ_{e' ∈ S_t} e^{ν d(e,e')} ≤ M_k`. -/
structure Decay (T : LocalFam 𝔏 Y V) (d : 𝔏 → 𝔏 → ℝ) (ν : ℝ) (M : ℕ → ℝ) : Prop where
  d_nonneg : ∀ e e', 0 ≤ d e e'
  ν_nonneg : 0 ≤ ν
  summ : ∀ k e, Summable fun t => T.bAt e k t * ∑ e' ∈ T.S t, Real.exp (ν * d e e')
  bound : ∀ k e, ∑' t, T.bAt e k t * ∑ e' ∈ T.S t, Real.exp (ν * d e e') ≤ M k

/-- `β_k(e,e') = Σ_{t ∋ e, e'} b_t(k)`. -/
def beta (T : LocalFam 𝔏 Y V) (k : ℕ) (e e' : 𝔏) : ℝ :=
  ∑' t, if e' ∈ T.S t then T.bAt e k t else 0

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam.Decay

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}

theorem swap {ρ : ℝ} (hT : T.Good ρ) {d : 𝔏 → 𝔏 → ℝ} {ν : ℝ} {M : ℕ → ℝ}
    (hD : T.Decay d ν M) (k : ℕ) (e : 𝔏) :
    Summable (Function.uncurry fun t e' =>
      if e' ∈ T.S t then T.bAt e k t * Real.exp (ν * d e e') else 0) ∧
    ∑' e', ∑' t, (if e' ∈ T.S t then T.bAt e k t * Real.exp (ν * d e e') else 0) ≤ M k := by
  have h := swap_nonneg T.S (fun t e' => T.bAt e k t * Real.exp (ν * d e e'))
    (fun t e' => mul_nonneg (bAt_nonneg hT e k t) (Real.exp_pos _).le)
    ((hD.summ k e).congr fun t => Finset.mul_sum _ _ _)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  refine le_of_eq_of_le (tsum_congr fun t => (Finset.mul_sum _ _ _).symm) (hD.bound k e)

theorem beta_le {ρ : ℝ} (hT : T.Good ρ) {d : 𝔏 → 𝔏 → ℝ} {ν : ℝ} {M : ℕ → ℝ}
    (hD : T.Decay d ν M) (k : ℕ) (e e' : 𝔏) :
    Summable (fun t => if e' ∈ T.S t then T.bAt e k t else 0) ∧
    T.beta k e e' * Real.exp (ν * d e e') ≤
      ∑' t, (if e' ∈ T.S t then T.bAt e k t * Real.exp (ν * d e e') else 0) := by
  have hs := (hD.swap hT k e).1.prod_symm.prod_factor e'
  have hs' : Summable (fun t => if e' ∈ T.S t then T.bAt e k t else 0) :=
    Summable.of_nonneg_of_le (fun t => by split_ifs; exacts [bAt_nonneg hT e k t, le_rfl])
      (fun t => by
        show _ ≤ (if e' ∈ T.S t then T.bAt e k t * Real.exp (ν * d e e') else 0)
        split_ifs
        · exact le_mul_of_one_le_right (bAt_nonneg hT e k t)
            (Real.one_le_exp (mul_nonneg hD.ν_nonneg (hD.d_nonneg e e')))
        · exact le_rfl) hs
  refine ⟨hs', ?_⟩
  rw [beta, ← tsum_mul_right]
  exact le_of_eq (tsum_congr fun t => by split_ifs <;> simp)

theorem summable_beta {ρ : ℝ} (hT : T.Good ρ) {d : 𝔏 → 𝔏 → ℝ} {ν : ℝ} {M : ℕ → ℝ}
    (hD : T.Decay d ν M) (k : ℕ) (e : 𝔏) :
    Summable (fun e' => T.beta k e e' * Real.exp (ν * d e e')) ∧
    ∑' e', T.beta k e e' * Real.exp (ν * d e e') ≤ M k := by
  have h := hD.swap hT k e
  have hb := fun e' => (hD.beta_le hT k e e').2
  have hs : Summable fun e' => ∑' t, (if e' ∈ T.S t then T.bAt e k t * Real.exp (ν * d e e')
      else 0) := h.1.prod_symm.prod
  have h0 : ∀ e', 0 ≤ T.beta k e e' * Real.exp (ν * d e e') := fun e' =>
    mul_nonneg (tsum_nonneg fun t => by split_ifs; exacts [bAt_nonneg hT e k t, le_rfl])
      (Real.exp_pos _).le
  exact ⟨Summable.of_nonneg_of_le h0 hb hs, (Summable.tsum_le_tsum hb
    (Summable.of_nonneg_of_le h0 hb hs) hs).trans h.2⟩

theorem summable_beta' {ρ : ℝ} (hT : T.Good ρ) {d : 𝔏 → 𝔏 → ℝ} {ν : ℝ} {M : ℕ → ℝ}
    (hD : T.Decay d ν M) (k : ℕ) (e : 𝔏) :
    Summable (fun e' => T.beta k e e') ∧ ∑' e', T.beta k e e' ≤ M k := by
  have h := hD.summable_beta hT k e
  have hle : ∀ e', T.beta k e e' ≤ T.beta k e e' * Real.exp (ν * d e e') := fun e' =>
    le_mul_of_one_le_right (tsum_nonneg fun t => by split_ifs; exacts [bAt_nonneg hT e k t, le_rfl])
      (Real.one_le_exp (mul_nonneg hD.ν_nonneg (hD.d_nonneg e e')))
  have h0 : ∀ e', 0 ≤ T.beta k e e' := fun e' =>
    tsum_nonneg fun t => by split_ifs; exacts [bAt_nonneg hT e k t, le_rfl]
  exact ⟨Summable.of_nonneg_of_le h0 hle h.1,
    (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le h0 hle h.1) h.1).trans h.2⟩

end YMFlow.Lib.Critical.LocalFam.Decay

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}

/-- The terms of the entries vanish unless the term sees both links. -/
theorem D2_ιe_eq {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (t : T.J) (e e' : 𝔏) (X Y' : V) :
    T.D2 t z (ιe Y e' Y') (ιe Y e X) =
      if e' ∈ T.S t then T.D2 t z (ιe Y e' Y') (ιe Y e X) else 0 := by
  split_ifs with h
  · rfl
  · exact hT.D2_off_left t hz (by rw [ιe_apply]) (off_of_not_mem h Y') _

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}

theorem norm_ιe_apply (e : 𝔏) (X : V) : ‖ιe Y e X‖ = ‖X‖ := by
  rw [ιe_apply, Prod.norm_mk, lp.norm_single (by norm_num), norm_zero]
  exact max_eq_left (norm_nonneg _)

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}

theorem abs_D2_ιe_le {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (t : T.J) (e e' : 𝔏) (X Y' : V) :
    |T.D2 t z (ιe Y e' Y') (ιe Y e X)| ≤
      (if e' ∈ T.S t then T.bAt e 2 t else 0) * (‖X‖ * ‖Y'‖) := by
  by_cases he' : e' ∈ T.S t
  · rw [if_pos he']
    by_cases he : e ∈ T.S t
    · have h1 := hT.abs_D2_le t hz (ιe Y e' Y') (ιe Y e X)
      rw [norm_ιe_apply, norm_ιe_apply] at h1
      rw [bAt, if_pos he]
      linarith
    · rw [hT.D2_off_right t hz _ (by rw [ιe_apply]) (off_of_not_mem he X), abs_zero]
      exact mul_nonneg (bAt_nonneg hT e 2 t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [if_neg he', zero_mul, hT.D2_off_left t hz (by rw [ιe_apply]) (off_of_not_mem he' Y'),
      abs_zero]

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]

/-- Swapping a sum over terms and a sum over the links of each term, dominated by a nonnegative family. -/
theorem swap_signed {J : Type} (S : J → Finset 𝔏) (f g : J → 𝔏 → ℝ) (hg0 : ∀ t e', 0 ≤ g t e')
    (hfg : ∀ t e', |f t e'| ≤ g t e') (hs : Summable fun t => ∑ e' ∈ S t, g t e') :
    ∑' t, ∑ e' ∈ S t, f t e' = ∑' e', ∑' t, (if e' ∈ S t then f t e' else 0) := by
  have hG := (swap_nonneg S g hg0 hs).1
  have hF : Summable (Function.uncurry fun t e' => if e' ∈ S t then f t e' else 0) := by
    refine Summable.of_norm_bounded hG fun p => ?_
    simp only [Function.uncurry]
    split_ifs
    · rw [Real.norm_eq_abs]; exact hfg _ _
    · simp
  rw [hF.tsum_comm]
  refine tsum_congr fun t => ?_
  rw [tsum_eq_sum (s := S t) fun e' he' => if_neg he']
  exact (Finset.sum_congr rfl fun e' he' => if_pos he').symm

/-- An operator on an inner product space whose matrix elements are bounded. -/
theorem norm_le_of_inner_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →L[ℝ] V) {c : ℝ} (hc : 0 ≤ c) (h : ∀ X Y : V, |inner ℝ (A Y) X| ≤ c * (‖X‖ * ‖Y‖)) :
    ‖A‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun Y => ?_
  rcases (norm_nonneg (A Y)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h1 := h (A Y) Y
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
    nlinarith

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V} {ρ : ℝ} {d : 𝔏 → 𝔏 → ℝ} {ν : ℝ} {M : ℕ → ℝ}

omit [FiniteDimensional ℝ V] in
theorem summable_D2_ιe (hT : T.Good ρ) (hD : T.Decay d ν M) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (e e' : 𝔏) (X Y' : V) :
    Summable fun t => T.D2 t z (ιe Y e' Y') (ιe Y e X) :=
  Summable.of_norm_bounded (((hD.beta_le hT 2 e e').1).mul_right (‖X‖ * ‖Y'‖)) fun t => by
    rw [Real.norm_eq_abs]; exact hT.abs_D2_ιe_le hz t e e' X Y'

omit [FiniteDimensional ℝ V] in
theorem beta_nonneg (hT : T.Good ρ) (k : ℕ) (e e' : 𝔏) : 0 ≤ T.beta k e e' :=
  tsum_nonneg fun t => by split_ifs; exacts [bAt_nonneg hT e k t, le_rfl]

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V} {ρ : ℝ} {d : 𝔏 → 𝔏 → ℝ} {ν : ℝ} {M : ℕ → ℝ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem beta_symm (k : ℕ) (e e' : 𝔏) : T.beta k e e' = T.beta k e' e := by
  unfold beta bAt
  refine tsum_congr fun t => ?_
  by_cases h : e ∈ T.S t <;> by_cases h' : e' ∈ T.S t <;> simp [h, h']

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.FixData

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}

theorem norm_dx_sub (h : FixData g ρ M₁ M₂ G Γ) {z : E × Y} (hz : z ∈ Metric.ball 0 ρ) :
    ‖dx g z - dx g 0‖ ≤ M₂ * ‖z‖ := by
  have h1 := YMFlow.Lib.Resolvent.fderiv_lip (f := g) (x := 0) (fun w hw => (h.contDiffAt hw).of_le YMFlow.Lib.OneStep.h2top) h.d2 (Metric.mem_ball_self h.ρ_pos) hz
  rw [sub_zero] at h1
  rw [dx, dx, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h1 (ContinuousLinearMap.norm_inl_le_one ℝ E Y) (norm_nonneg _)
    (mul_nonneg h.M₂_nonneg (norm_nonneg _))).trans (by rw [mul_one])

/-- The contraction estimate. -/
theorem lip (h : FixData g ρ M₁ M₂ G Γ) {R : ℝ} {y : Y} (hR' : R < ρ)
    (hy : ‖y‖ ≤ R) {x x' : E} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) :
    ‖(x - Γ (g (x, y))) - (x' - Γ (g (x', y)))‖ ≤ G * (M₂ * R) * ‖x - x'‖ := by
  have hin : ∀ w ∈ Metric.closedBall (0 : E) R, (w, y) ∈ Metric.ball (0 : E × Y) ρ := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk]
    exact lt_of_le_of_lt (max_le (by simpa using hw) hy) hR'
  have key : ‖(g (x, y) - dx g 0 x) - (g (x', y) - dx g 0 x')‖ ≤ M₂ * R * ‖x - x'‖ := by
    refine (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun w => g (w, y) - dx g 0 w) (fun w hw => ?_) (fun w hw => ?_)
      (by simpa using hx') (by simpa using hx)
    · exact ((h.hasFDerivAt_left (hin w hw)).sub (dx g 0).hasFDerivAt).differentiableAt
    · have hd : HasFDerivAt (fun w => g (w, y) - dx g 0 w) (dx g (w, y) - dx g 0) w :=
        (h.hasFDerivAt_left (hin w hw)).sub (dx g 0).hasFDerivAt
      rw [hd.fderiv]
      refine (h.norm_dx_sub (hin w hw)).trans (mul_le_mul_of_nonneg_left ?_ h.M₂_nonneg)
      rw [Prod.norm_mk]
      exact max_le (by simpa using hw) hy
  have heq : (x - Γ (g (x, y))) - (x' - Γ (g (x', y))) =
      -Γ ((g (x, y) - dx g 0 x) - (g (x', y) - dx g 0 x')) := by
    have hl : ∀ w, Γ (dx g 0 w) = w := fun w => by
      simpa using congrArg (fun L : E →L[ℝ] E => L w) h.left
    rw [map_sub, map_sub, map_sub, hl, hl]
    abel
  rw [heq, norm_neg]
  refine (Γ.le_opNorm _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul h.norm_Γ key (norm_nonneg _) h.G_nonneg

end YMFlow.Lib.Critical.FixData

namespace YMFlow.Lib.Critical.FixData.Radii

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}
variable {h : FixData g ρ M₁ M₂ G Γ} {r ρB : ℝ}

theorem lip (hr : Radii h r ρB) {y : Y} (hy : ‖y‖ < ρB) {x x' : E} (hx : ‖x‖ ≤ 2 * r)
    (hx' : ‖x'‖ ≤ 2 * r) :
    ‖(x - Γ (g (x, y))) - (x' - Γ (g (x', y)))‖ ≤ 1 / 2 * ‖x - x'‖ := by
  refine (h.lip hr.lt (by linarith [hr.r_pos]) (by linarith [hr.ρB_pos])
    (by linarith [hr.ρB_pos])).trans
    (mul_le_mul_of_nonneg_right hr.contr (norm_nonneg _))

/-- **Uniqueness** of the zero in the ball of radius `2r`. -/
theorem unique (hr : Radii h r ρB) {y : Y} (hy : ‖y‖ < ρB) {x x' : E} (hx : ‖x‖ ≤ 2 * r)
    (hx' : ‖x'‖ ≤ 2 * r) (h0 : g (x, y) = 0) (h0' : g (x', y) = 0) : x = x' := by
  have := hr.lip hy hx hx'
  rw [h0, h0', map_zero, sub_zero, sub_zero] at this
  have h2 : ‖x - x'‖ ≤ 0 := by linarith [norm_nonneg (x - x')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

theorem mapsTo (hr : Radii h r ρB) {y : Y} (hy : ‖y‖ < ρB) {x : E} (hx : ‖x‖ ≤ r / 2) :
    ‖x - Γ (g (x, y))‖ ≤ r / 2 := by
  have h1 := hr.lip hy (x := x) (x' := 0) (by linarith [hr.r_pos]) (by simp; linarith [hr.r_pos])
  simp only [sub_zero, zero_sub] at h1
  have h2 : ‖Γ (g (0, y))‖ ≤ r / 4 := by
    refine (Γ.le_opNorm _).trans ?_
    refine (mul_le_mul h.norm_Γ (hr.norm_g0 hy) (norm_nonneg _) h.G_nonneg).trans ?_
    refine le_trans ?_ hr.small
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy.le h.M₁_nonneg) h.G_nonneg
  calc ‖x - Γ (g (x, y))‖ = ‖(x - Γ (g (x, y)) - -Γ (g (0, y))) + -Γ (g (0, y))‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖x - Γ (g (x, y)) - -Γ (g (0, y))‖ + ‖Γ (g (0, y))‖ := by
        rw [← norm_neg (Γ (g (0, y)))]; exact norm_add_le _ _
    _ ≤ 1 / 2 * ‖x‖ + r / 4 := add_le_add h1 h2
    _ ≤ r / 2 := by linarith

end YMFlow.Lib.Critical.FixData.Radii

namespace YMFlow.Lib.Critical.FixData

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}
variable {h : FixData g ρ M₁ M₂ G Γ} {r ρB : ℝ}

/-- **Existence** of a zero with `‖x‖ ≤ r/2` (Banach's fixed point theorem). -/
theorem Radii.exists [CompleteSpace E] (hr : Radii h r ρB) {y : Y} (hy : ‖y‖ < ρB) :
    ∃ x : E, ‖x‖ ≤ r / 2 ∧ g (x, y) = 0 := by
  let S := Metric.closedBall (0 : E) (r / 2)
  haveI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  haveI : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (by linarith [hr.r_pos])⟩⟩
  have hmem : ∀ x : S, ‖(x : E)‖ ≤ r / 2 := fun x => by
    have := x.2
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  let f : S → S := fun x => ⟨x - Γ (g (x, y)), by
    show _ ∈ Metric.closedBall (0 : E) (r / 2)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hr.mapsTo hy (hmem x)⟩
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have := hr.lip hy (x := x) (x' := x') (by linarith [hmem x, hr.r_pos])
      (by linarith [hmem x', hr.r_pos])
    simpa using this
  obtain ⟨p, hp⟩ : ∃ p : S, f p = p := ⟨_, hf.fixedPoint_isFixedPt⟩
  refine ⟨p, hmem p, ?_⟩
  have h1 : (p : E) - Γ (g ((p : E), y)) = p := congrArg Subtype.val hp
  have h2 : Γ (g ((p : E), y)) = 0 := by
    rw [sub_eq_self] at h1
    exact h1
  have hr' : ∀ w, dx g 0 (Γ w) = w := fun w => by
    simpa using congrArg (fun L : E →L[ℝ] E => L w) h.right
  rw [← hr' (g _), h2, map_zero]

end YMFlow.Lib.Critical.FixData

namespace YMFlow.Lib.Critical.FixData

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}

/-- **`∂_x g(z)` is invertible**, with an inverse of norm at most `2G`. -/
theorem inv (h : FixData g ρ M₁ M₂ G Γ) {z : E × Y} (hz : z ∈ Metric.ball 0 ρ)
    (hs : G * (M₂ * ‖z‖) ≤ 1 / 2) :
    ∃ K : E →L[ℝ] E, K.comp (dx g z) = ContinuousLinearMap.id ℝ E ∧
      (dx g z).comp K = ContinuousLinearMap.id ℝ E ∧ ‖K‖ ≤ 2 * G := by
  set Δ := dx g z - dx g 0
  set t : E →L[ℝ] E := Γ * Δ
  have ht : ‖t‖ ≤ 1 / 2 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul h.norm_Γ (h.norm_dx_sub hz) (norm_nonneg _)
      h.G_nonneg).trans hs)
  have ht' : ‖-t‖ < 1 := by rw [norm_neg]; linarith
  set U := Units.oneSub (-t) ht'
  have hU : (U : E →L[ℝ] E) = 1 + t := by simp [U, Units.oneSub, sub_neg_eq_add]
  set u : E →L[ℝ] E := ((U⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
  have hu1 : u * (1 + t) = 1 := by rw [← hU]; exact U.inv_mul
  have hu2 : (1 + t) * u = 1 := by rw [← hU]; exact U.mul_inv
  have hl : Γ * dx g 0 = 1 := h.left
  have hr : dx g 0 * Γ = 1 := h.right
  have hH : dx g z = dx g 0 * (1 + t) := by
    rw [mul_add, mul_one, ← mul_assoc, hr, one_mul, add_sub_cancel]
  have hnu : ‖u‖ ≤ 2 := by
    have : u = 1 - t * u := by
      rw [eq_sub_iff_add_eq]
      rw [add_mul, one_mul] at hu2
      exact hu2
    have h1 : ‖u‖ ≤ 1 + 1 / 2 * ‖u‖ := by
      calc ‖u‖ = ‖1 - t * u‖ := by rw [← this]
        _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖t * u‖ := norm_sub_le _ _
        _ ≤ 1 + ‖t‖ * ‖u‖ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
        _ ≤ 1 + 1 / 2 * ‖u‖ := by gcongr
    linarith
  refine ⟨u * Γ, ?_, ?_, ?_⟩
  · show u * Γ * dx g z = 1
    rw [hH, ← mul_assoc, mul_assoc u, hl, mul_one, hu1]
  · show dx g z * (u * Γ) = 1
    rw [hH, mul_assoc, ← mul_assoc (1 + t), hu2, one_mul, hr]
  · calc ‖u * Γ‖ ≤ ‖u‖ * ‖Γ‖ := norm_mul_le _ _
      _ ≤ 2 * G := mul_le_mul hnu h.norm_Γ (norm_nonneg _) zero_le_two

end YMFlow.Lib.Critical.FixData

namespace YMFlow.Lib.Critical.FixData.Radii

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}
variable {h : FixData g ρ M₁ M₂ G Γ} {r ρB : ℝ}

theorem sol_spec (hr : Radii h r ρB) {y : Y} (hy : ‖y‖ < ρB) :
    ‖hr.sol y‖ ≤ r / 2 ∧ g (hr.sol y, y) = 0 := by
  have hex := hr.exists hy
  rw [Radii.sol, dif_pos hex]
  exact hex.choose_spec

theorem eq_sol (hr : Radii h r ρB) {y : Y} (hy : ‖y‖ < ρB) {x : E} (hx : ‖x‖ ≤ 2 * r)
    (h0 : g (x, y) = 0) : x = hr.sol y :=
  hr.unique hy hx (by linarith [(hr.sol_spec hy).1, hr.r_pos]) h0 (hr.sol_spec hy).2

end YMFlow.Lib.Critical.FixData.Radii

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}
variable [FiniteDimensional ℝ V]
variable (T)

/-- The gradient, a bounded field with values in `V`. -/
def grad (z : FZ 𝔏 Y V) : FE 𝔏 V := YMFlow.Lib.Resolvent.famLp (fun e z => T.gradAt e z) z

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
universe u v
variable {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The family lemma for `C^∞`. -/
theorem famLp_contDiffOn_top (f : ι → E → F) {s : Set E} (hs : IsOpen s) (Mk : ℕ → ℝ)
    (h0 : ∀ k, 0 ≤ Mk k) (hf : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) s)
    (hb : ∀ i, ∀ x ∈ s, ∀ k, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ Mk k) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.Resolvent.famLp f) s ∧
      ∀ x ∈ s, ∀ k, ‖iteratedFDeriv ℝ k (YMFlow.Lib.Resolvent.famLp f) x‖ ≤ psum Mk k := by
  have key : ∀ n : ℕ, ContDiffOn ℝ (n : WithTop ℕ∞) (YMFlow.Lib.Resolvent.famLp f) s ∧
      ∀ x ∈ s, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (YMFlow.Lib.Resolvent.famLp f) x‖ ≤ psum Mk n := fun n =>
    YMFlow.Lib.Resolvent.famLp_contDiffOn n f hs (psum_nonneg h0 n) (fun i => (hf i).of_le (by exact_mod_cast le_top))
      fun i x hx k hk => (hb i x hx k).trans (le_psum h0 hk)
  refine ⟨contDiffOn_infty.2 fun n => (key n).1, fun x hx k => (key k).2 x hx k le_rfl⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}
variable [FiniteDimensional ℝ V]

/-- The kernel of the derivative of the gradient. -/
def hk (T : LocalFam 𝔏 Y V) (z : FZ 𝔏 Y V) (e e' : 𝔏) : V →L[ℝ] V := YMFlow.Lib.Resolvent.ent (dx T.grad z) e e'

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.FixData.Radii

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}
variable {h : FixData g ρ M₁ M₂ G Γ} {r ρB : ℝ}

/-- **The zero is a `C^∞` function of the parameter** (implicit function theorem). -/
theorem smooth [CompleteSpace Y] (hr : Radii h r ρB) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) hr.sol (Metric.ball 0 ρB) := by
  intro y₀ hy₀
  have hy₀' : ‖y₀‖ < ρB := by simpa using hy₀
  obtain ⟨hx₀, h0⟩ := hr.sol_spec hy₀'
  set x₀ := hr.sol y₀
  have hz₀n : ‖(x₀, y₀)‖ ≤ 2 * r + ρB := by
    rw [Prod.norm_mk]
    exact max_le (by linarith [hr.r_pos, hr.ρB_pos]) (by linarith [hr.r_pos])
  have hz₀ : (x₀, y₀) ∈ Metric.ball (0 : E × Y) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hr.lt]
  have hs : G * (M₂ * ‖(x₀, y₀)‖) ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz₀n h.M₂_nonneg) h.G_nonneg) hr.contr
  obtain ⟨K, hK1, hK2, -⟩ := h.inv hz₀ hs
  set f : Y × E → E := fun p => g (p.2, p.1)
  have hsw : HasFDerivAt (fun p : Y × E => (p.2, p.1))
      ((ContinuousLinearMap.snd ℝ Y E).prod (ContinuousLinearMap.fst ℝ Y E)) (y₀, x₀) :=
    (hasFDerivAt_snd).prodMk hasFDerivAt_fst
  have hgd := (h.contDiffAt hz₀).differentiableAt (by simp)
  have hfd : HasFDerivAt f ((fderiv ℝ g (x₀, y₀)).comp
      ((ContinuousLinearMap.snd ℝ Y E).prod (ContinuousLinearMap.fst ℝ Y E))) (y₀, x₀) :=
    hgd.hasFDerivAt.comp (y₀, x₀) hsw
  have hcomp : (fderiv ℝ f (y₀, x₀)).comp (ContinuousLinearMap.inr ℝ Y E) = dx g (x₀, y₀) := by
    rw [hfd.fderiv, dx]
    ext v
    simp
  have cdf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (y₀, x₀) :=
    (h.contDiffAt hz₀).comp (y₀, x₀) (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have hinv : ((fderiv ℝ f (y₀, x₀)).comp (ContinuousLinearMap.inr ℝ Y E)).IsInvertible := by
    rw [hcomp]; exact ContinuousLinearMap.IsInvertible.of_inverse hK2 hK1
  set ψ := cdf.implicitFunction YMFlow.Lib.SUChart.exp_top_ne hinv
  have hψ0 : ψ y₀ = x₀ := cdf.implicitFunction_apply_self YMFlow.Lib.SUChart.exp_top_ne hinv
  have hψc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ y₀ :=
    cdf.contDiffAt_implicitFunction YMFlow.Lib.SUChart.exp_top_ne hinv
  have hψeq := cdf.eventually_apply_implicitFunction YMFlow.Lib.SUChart.exp_top_ne hinv
  have hcont : ∀ᶠ y in 𝓝 y₀, ‖ψ y - x₀‖ < r := by
    have := hψc.continuousAt.tendsto
    rw [hψ0] at this
    have h2 := this.eventually (Metric.ball_mem_nhds x₀ hr.r_pos)
    filter_upwards [h2] with y hy
    simpa [dist_eq_norm] using hy
  have hball : ∀ᶠ y in 𝓝 y₀, ‖y‖ < ρB := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy₀] with y hy
    simpa using hy
  have heq : hr.sol =ᶠ[𝓝 y₀] ψ := by
    filter_upwards [hcont, hball, hψeq] with y h1 h2 h3
    have h3' : g (ψ y, y) = 0 := by
      have : f (y, ψ y) = f (y₀, x₀) := h3
      simpa [f, h0] using this
    have hn : ‖ψ y‖ ≤ 2 * r := by
      have := norm_sub_norm_le (ψ y) x₀
      linarith [hr.r_pos]
    exact (hr.eq_sol h2 hn h3').symm
  exact (hψc.congr_of_eventuallyEq heq).contDiffWithinAt

end YMFlow.Lib.Critical.FixData.Radii

namespace YMFlow.Lib.Critical

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}

theorem contDiff_expMat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (L : E →L[ℝ] Lie N) : ContDiff ℝ n fun x => ((expSU (L x) : SU N) : YMFlow.Lib.SUChart.Mat N) :=
  YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp L.contDiff)

theorem contDiff_lamSU {n : WithTop ℕ∞} :
    ContDiff ℝ n fun q : (Lie N × Lie N) × (Lie N × Lie N) => ((lamSU q.1 q.2 : SU N) : YMFlow.Lib.SUChart.Mat N) := by
  have e1 := contDiff_expMat (N := N) (n := n)
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Lie N × Lie N) (Lie N × Lie N)))
  have e2 := contDiff_expMat (N := N) (n := n)
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Lie N × Lie N) (Lie N × Lie N)))
  have e3 := contDiff_expMat (N := N) (n := n)
    (-(ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ (Lie N × Lie N) (Lie N × Lie N)))
  have e4 := contDiff_expMat (N := N) (n := n)
    (-(ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ (Lie N × Lie N) (Lie N × Lie N)))
  exact (e1.mul e2).mul (e3.mul e4)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.SUFacts

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}
variable {c₁ : ℝ}

/-- A function on the matrices which is `log` and `C^∞` at every `V` with `|V| < c₁`. -/
theorem exists_Lg (h : SUFacts N c₁) : ∃ Lg : YMFlow.Lib.SUChart.Mat N → Lie N, ∀ V : SU N, absSU V < c₁ →
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Lg (V : YMFlow.Lib.SUChart.Mat N) ∧ Lg (V : YMFlow.Lib.SUChart.Mat N) = logSU V := by
  obtain ⟨logMat, -, -, hl⟩ := h.log.2.2.2.2
  refine ⟨fun M => YMFlow.Lib.SUChart.skewL N (logMat M), fun V hV => ⟨?_, ?_⟩⟩
  · exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp (V : YMFlow.Lib.SUChart.Mat N) (hl V hV).2.2
  · show YMFlow.Lib.SUChart.skewL N (logMat (V : YMFlow.Lib.SUChart.Mat N)) = logSU V
    rw [(hl V hV).2.1]
    exact YMFlow.Lib.SUChart.skewL_matL (logSU V)

/-- A smooth logarithm on the matrices. -/
def Lg (h : SUFacts N c₁) : YMFlow.Lib.SUChart.Mat N → Lie N := h.exists_Lg.choose

theorem Lg_smooth (h : SUFacts N c₁) {V : SU N} (hV : absSU V < c₁) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h.Lg (V : YMFlow.Lib.SUChart.Mat N) := (h.exists_Lg.choose_spec V hV).1

theorem Lg_eq (h : SUFacts N c₁) {V : SU N} (hV : absSU V < c₁) : h.Lg (V : YMFlow.Lib.SUChart.Mat N) = logSU V :=
  (h.exists_Lg.choose_spec V hV).2

/-- `λ(p₀, p) = log(exp(A)exp(a)exp(-a₀)exp(-A₀))`. -/
def lam (h : SUFacts N c₁) (p₀ p : Lie N × Lie N) : Lie N := h.Lg ((lamSU p₀ p : SU N) : YMFlow.Lib.SUChart.Mat N)

theorem lam_smooth (h : SUFacts N c₁) {q : (Lie N × Lie N) × (Lie N × Lie N)} (hq : ‖q‖ < c₁ / 4) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : (Lie N × Lie N) × (Lie N × Lie N) => h.lam q.1 q.2)
      q := by
  have h1 := h.Lg_smooth (h.absSU_lamSU_lt ((norm_fst_le q).trans_lt hq) ((norm_snd_le q).trans_lt hq))
  exact ContDiffAt.comp (g := h.Lg)
    (f := fun q : (Lie N × Lie N) × (Lie N × Lie N) => ((lamSU q.1 q.2 : SU N) : YMFlow.Lib.SUChart.Mat N)) q h1
    contDiff_lamSU.contDiffAt

end YMFlow.Lib.Critical.SUFacts

namespace YMFlow.Lib.Critical

open scoped Topology
variable {N : ℕ}

/-- The change of the base point, link by link. -/
def lamV {c₁ : ℝ} (h : SUFacts N c₁) {S : Finset (Link ℤ)} (p₀ p : PS N S) : S → Lie N :=
  fun e => h.lam (p₀.1 e, p₀.2 e) (p.1 e, p.2 e)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}

theorem lamSU_self (p : Lie N × Lie N) : lamSU p p = 1 := by
  rw [lamSU, mul_assoc, ← mul_assoc (expSU p.2), YMFlow.Lib.SUChart.expSU_mul_neg, one_mul, YMFlow.Lib.SUChart.expSU_mul_neg]

theorem lamSU_mul (p₀ p : Lie N × Lie N) :
    lamSU p₀ p * (expSU p₀.1 * expSU p₀.2) = expSU p.1 * expSU p.2 := by
  rw [lamSU, mul_assoc, mul_assoc (expSU (-p₀.2)), ← mul_assoc (expSU (-p₀.1)), YMFlow.Lib.SUChart.expSU_neg_mul, one_mul,
    YMFlow.Lib.SUChart.expSU_neg_mul, mul_one]

end YMFlow.Lib.Critical
