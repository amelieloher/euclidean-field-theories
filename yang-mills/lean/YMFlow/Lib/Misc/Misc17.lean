module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.OneStep.OneStep02

/-!
# YMFlow.Lib.Misc.Misc17

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.SpecO`
- `YMFlow.M2.Proofs.Covariant.Calc`
- `YMFlow.M2.Proofs.Covariant.P3c`
- `YMFlow.M2.Proofs.LiftAll.Bound`
- `YMFlow.M2.Proofs.Covariant.TrE`
- `YMFlow.M2.Proofs.Covariant.TrI`
- `YMFlow.M2.Proofs.Covariant.TrS`
- `YMFlow.M2.Proofs.Covariant.TrR`
- `YMFlow.M2.Proofs.Covariant.TrD`
- `YMFlow.M2.Proofs.Covariant.RAlg`
- `YMFlow.M2.Proofs.Covariant.PFam`
- `YMFlow.M2.Proofs.Covariant.PFam2`
- `YMFlow.M2.Proofs.Covariant.Jfr`
- `YMFlow.M2.Proofs.Covariant.P4a`
- `YMFlow.M2.Proofs.Covariant.P4b`
- `YMFlow.M2.Proofs.Covariant.P45`
- `YMFlow.M2.Proofs.Covariant.Blk`
- `YMFlow.M2.Proofs.Covariant.Texp`
- `YMFlow.M2.Proofs.Covariant.Mag`
- `YMFlow.M2.Proofs.Covariant.Prod`
- `YMFlow.M2.Proofs.Covariant.Real`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc.Around

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem re_pos {lo hi : ℝ} {c : ℂ} {R : ℝ} (h : Around lo hi c R) {z : ℂ} (hz : dist z c ≤ R) :
    0 < z.re := by
  have h1 : |(z - c).re| ≤ R := (abs_re_le_norm _).trans (by rw [← dist_eq]; exact hz)
  have h2 := neg_abs_le (z - c).re
  rw [sub_re] at h1 h2
  linarith [h.2.1]

theorem ball_sub {lo hi : ℝ} {c : ℂ} {R : ℝ} (h : Around lo hi c R) :
    closedBall c R ⊆ {z | 0 < z.re} := fun _ hz => h.re_pos hz

theorem sphere_sub {lo hi : ℝ} {c : ℂ} {R : ℝ} (h : Around lo hi c R) : sphere c R ⊆ goodR lo hi := by
  intro z hz
  rw [mem_sphere] at hz
  refine mem_goodR.2 ⟨h.re_pos hz.le, fun x hx e => ?_⟩
  have := h.2.2 x hx
  rw [e, hz] at this
  exact lt_irrefl _ this

theorem of_iff {lo hi : ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hB : closedBall c R ⊆ {z | 0 < z.re})
    (hin : ∀ x ∈ Icc lo hi, dist (x : ℂ) c < R) : Around lo hi c R := by
  refine ⟨hR.le, ?_, hin⟩
  have : c - R ∈ closedBall c R := by
    rw [mem_closedBall, dist_eq, sub_sub_cancel_left, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have := hB this
  simp only [mem_setOf_eq, sub_re, ofReal_re] at this
  linarith

end YMFlow.Lib.Misc.Around

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem isCov_of_isEmpty [IsEmpty ι] (adE : Matrix ι ι ℝ) (O : TKernel ι ι) : M2.IsCov adE adE O :=
  ⟨0, fun _ _ => Matrix.ext fun i => isEmptyElim i, ⟨1, 0, one_pos, fun _ _ i => isEmptyElim i⟩,
    fun _ _ _ => Matrix.ext fun i => isEmptyElim i⟩

omit [Fintype ι] [DecidableEq ι] in
theorem tkC_ext_empty [IsEmpty ι] (X Y : TKernelC ι ι) : X = Y := by
  funext n y y'; exact Matrix.ext fun i => isEmptyElim i

theorem default_around {O : TKernel ι ι} (hlo : 0 < O.specLo) (hlh : O.specLo ≤ O.specHi) :
    Around O.specLo O.specHi O.contourC O.contourR := by
  simp only [TKernel.contourC, TKernel.contourR, holoCentre, holoRadius]
  refine ⟨by linarith, by simp only [ofReal_re]; linarith, fun x hx => ?_⟩
  rw [dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
  constructor <;> linarith [hx.1, hx.2]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder

theorem rhp_eq : M2.Covariant.rhp = {z : ℂ | 0 < z.re} := rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem mnorm_smul_one_le (c : ℂ) : mnorm (c • (1 : Matrix Dir Dir ℂ)) ≤ ‖c‖ := by
  refine YMFlow.Lib.Misc.mnorm_le (norm_nonneg _) fun i j => ?_
  by_cases h : i = j
  · simp [h]
  · simp [h]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}

/-- Dominated convergence for circle integrals. -/
theorem circleIntegral_tendsto {α : Type} {l : Filter α} [l.IsCountablyGenerated] {F : α → ℂ → ℂ}
    {F0 : ℂ → ℂ} {c : ℂ} {R B : ℝ} (hR : 0 ≤ R) (hF : ∀ᶠ t in l, ContinuousOn (F t) (sphere c R))
    (hb : ∀ᶠ t in l, ∀ z ∈ sphere c R, ‖F t z‖ ≤ B)
    (hlim : ∀ z ∈ sphere c R, Tendsto (fun t => F t z) l (𝓝 (F0 z))) :
    Tendsto (fun t => ∮ z in C(c, R), F t z) l (𝓝 (∮ z in C(c, R), F0 z)) := by
  simp only [circleIntegral]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => R * B) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hF] with t ht
    refine Continuous.aestronglyMeasurable ?_
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).smul
      (ht.comp_continuous (continuous_circleMap c R) fun θ => circleMap_mem_sphere c hR θ)
  · filter_upwards [hb] with t ht
    refine Eventually.of_forall fun θ _ => ?_
    rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (ht _ (circleMap_mem_sphere c hR θ)) hR
  · exact Eventually.of_forall fun θ _ => (hlim _ (circleMap_mem_sphere c hR θ)).const_smul _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {J : Set ℝ} {θ0 : ℝ}
  {Q : ℝ → TKernelC ι ι} {Qz : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℂ} {Q' : TKernelC ι ι} {V : Set ℂ}
  {c0 C0 : ℝ} {p0 : ℕ}

/-- The difference quotient `(Q_s - Q_θ₀)/(s - θ₀)`. -/
def dq (Q : ℝ → TKernelC ι ι) (θ0 s : ℝ) : TKernelC ι ι := ((s - θ0 : ℝ) : ℂ)⁻¹ • (Q s - Q θ0)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]

theorem trace_tsum {M : Pt ℤ → Matrix ι ι ℂ} (h : Summable M) :
    (∑' u, M u).trace = ∑' u, (M u).trace := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [mat_tsum_apply h]
  exact (Summable.tsum_finsetSum fun i _ => Pi.summable.1 (Pi.summable.1 h i) i).symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]
variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem circ_finset_sum {κ : Type} (s : Finset κ) {F : κ → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (h : ∀ i ∈ s, CircleIntegrable (F i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, F i z) = ∑ i ∈ s, ∮ z in C(c, R), F i z := by
  simp only [circleIntegral, Finset.smul_sum]
  exact intervalIntegral.integral_finsetSum fun i hi => (h i hi).out

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]
variable [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

theorem ne_zero_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun e => by
  rw [e, zero_re] at h; exact lt_irrefl _ h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem frobC_contOn {P : Type} [TopologicalSpace P] {s : Set P} {F : P → Matrix ι ι ℂ}
    (hF : ∀ i j, ContinuousOn (fun q => F q i j) s) : ContinuousOn (fun q => frobC (F q)) s :=
  Real.continuous_sqrt.comp_continuousOn (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ((hF i j).norm.pow 2))

omit [Fintype ι] [DecidableEq ι] in
theorem toC_apply (O : TKernel ι ι) (n : Fin 3) (y y' : Pt ℤ) (i j : ι) :
    O.toC n y y' i j = ((O n y y' i j : ℝ) : ℂ) := rfl

theorem around_LH {L H : ℝ} (hL : 0 < L) (hLH : L ≤ H) :
    Around L H (((L / 2 + 2 * H) / 2 : ℝ) : ℂ) ((2 * H - L / 2) / 2) := by
  refine ⟨by linarith, by simp only [ofReal_re]; linarith, fun x hx => ?_⟩
  rw [dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
  constructor <;> linarith [hx.1, hx.2]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.Around

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mono {L H lo hi : ℝ} {c : ℂ} {R : ℝ} (h : Around L H c R) (h1 : L ≤ lo) (h2 : hi ≤ H) :
    Around lo hi c R :=
  ⟨h.1, h.2.1, fun x hx => h.2.2 x ⟨h1.trans hx.1, hx.2.trans h2⟩⟩

end YMFlow.Lib.Misc.Around

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem goodR_mono {L H lo hi : ℝ} (h1 : L ≤ lo) (h2 : hi ≤ H) : goodR L H ⊆ goodR lo hi := fun _ hz =>
  mem_goodR.2 ⟨(mem_goodR.1 hz).1, fun x hx => (mem_goodR.1 hz).2 x ⟨h1.trans hx.1, hx.2.trans h2⟩⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O O' : ℝ → TKernel ι ι} {Oz Oz' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  {a b θ0 c C : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem dq_tendsto (hθ : θ0 ∈ Icc a b)
    (hd : ∀ s ∈ Icc a b, ∀ n y y' i j,
      HasDerivWithinAt (fun s => O s n y y' i j) (O' s n y y' i j) (Icc a b) s) (n : Fin 3) (y y' : Pt ℤ)
    (i j : ι) : Tendsto (fun s => dq (fun s => (O s).toC) θ0 s n y y' i j) (𝓝[Icc a b \ {θ0}] θ0)
      (𝓝 ((O' θ0).toC n y y' i j)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 (hd θ0 hθ n y y' i j)
  have h2 := (continuous_ofReal.tendsto _).comp h
  refine h2.congr fun s => ?_
  simp only [Function.comp_apply, slope_def_field, dq, Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, toC_apply]
  push_cast; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder

theorem deriv_side_right {S : Set ℝ} (hS : Convex ℝ S) {θ0 ρ : ℝ} (h0 : θ0 ∈ S) (hρ : 0 < ρ)
    {g : ℝ → ℝ} {g' : ℝ}
    (hJ : ∀ b, θ0 ≤ b → Icc θ0 b ⊆ S → b < θ0 + ρ → HasDerivWithinAt g g' (Icc θ0 b) θ0) :
    HasDerivWithinAt g g' (S ∩ Ici θ0) θ0 := by
  by_cases h : ∃ t ∈ S, θ0 < t
  · obtain ⟨t, ht, hlt⟩ := h
    have hb : θ0 < min t (θ0 + ρ / 2) := lt_min hlt (by linarith)
    have hsub : Icc θ0 (min t (θ0 + ρ / 2)) ⊆ S :=
      (Icc_subset_Icc le_rfl (min_le_left _ _)).trans (hS.ordConnected.out h0 ht)
    refine (hJ _ hb.le hsub (by linarith [min_le_right t (θ0 + ρ / 2)])).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio _, isOpen_Iio, hb, fun x hx => ⟨hx.2.2, le_of_lt hx.1⟩⟩
  · push Not at h
    refine (hJ θ0 le_rfl (by rw [Icc_self]; exact singleton_subset_iff.2 h0) (by linarith)).mono
      fun x hx => ⟨hx.2, h x hx.1⟩

theorem deriv_side_left {S : Set ℝ} (hS : Convex ℝ S) {θ0 ρ : ℝ} (h0 : θ0 ∈ S) (hρ : 0 < ρ)
    {g : ℝ → ℝ} {g' : ℝ}
    (hJ : ∀ a, a ≤ θ0 → Icc a θ0 ⊆ S → θ0 - ρ < a → HasDerivWithinAt g g' (Icc a θ0) θ0) :
    HasDerivWithinAt g g' (S ∩ Iic θ0) θ0 := by
  by_cases h : ∃ t ∈ S, t < θ0
  · obtain ⟨t, ht, hlt⟩ := h
    have hb : max t (θ0 - ρ / 2) < θ0 := max_lt hlt (by linarith)
    have hsub : Icc (max t (θ0 - ρ / 2)) θ0 ⊆ S :=
      (Icc_subset_Icc (le_max_left _ _) le_rfl).trans (hS.ordConnected.out ht h0)
    refine (hJ _ hb.le hsub (by linarith [le_max_right t (θ0 - ρ / 2)])).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi _, isOpen_Ioi, hb, fun x hx => ⟨le_of_lt hx.1, hx.2.2⟩⟩
  · push Not at h
    refine (hJ θ0 le_rfl (by rw [Icc_self]; exact singleton_subset_iff.2 h0) (by linarith)).mono
      fun x hx => ⟨h x hx.1, hx.2⟩

theorem deriv_of_Icc {S : Set ℝ} (hS : Convex ℝ S) {θ0 ρ : ℝ} (h0 : θ0 ∈ S) (hρ : 0 < ρ)
    {g : ℝ → ℝ} {g' : ℝ}
    (hJ : ∀ a b, a ≤ θ0 → θ0 ≤ b → Icc a b ⊆ S → θ0 - ρ < a → b < θ0 + ρ →
      HasDerivWithinAt g g' (Icc a b) θ0) : HasDerivWithinAt g g' S θ0 :=
  ((deriv_side_left hS h0 hρ fun a ha hs hl => hJ a θ0 ha le_rfl hs hl (by linarith)).union
    (deriv_side_right hS h0 hρ fun b hb hs hl => hJ θ0 b le_rfl hb hs (by linarith) hl)).mono
    fun x hx => (le_total x θ0).elim (fun h => Or.inl ⟨hx, h⟩) fun h => Or.inr ⟨hx, h⟩

theorem loc_of_family {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O O' : ℝ → TKernel ι ι'} {S : Set ℝ} (h : M2.IsCovDiffFamily adE adE' O O' S) :
    M2.IsCovDiffFamilyLoc adE adE' O O' S := by
  obtain ⟨Oz, Oz', c, C, hc, hcov, hb, hd⟩ := h
  exact ⟨Oz, Oz', hcov, fun θ0 _ => ⟨1, c, C, one_pos, hc, fun θ hθ _ => hb θ hθ⟩, hd⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι']

omit [Fintype ι'] in
theorem KBt_smul {K : TKernelC ι ι'} (a : ℂ) (hK : KBt K) : KBt (a • K) :=
  fun n => KB_smul a (hK n)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}

theorem toC_add (X Y : TKernel ι ι') : (X + Y).toC = X.toC + Y.toC := by
  funext n y y'; ext i j; simp [TKernel.toC, KernelM.toC]

theorem toC_sub (X Y : TKernel ι ι') : (X - Y).toC = X.toC - Y.toC := by
  funext n y y'; ext i j; simp [TKernel.toC, KernelM.toC]

theorem toC_smul (r : ℝ) (X : TKernel ι ι') : (r • X).toC = (r : ℂ) • X.toC := by
  funext n y y'; ext i j; simp [TKernel.toC, KernelM.toC]

theorem cre_add_cC (M N : Matrix ι ι' ℝ) : cre (cC M + cC N) = M + N := by ext i j; simp

theorem cre_smul_cC (r : ℝ) (M : Matrix ι ι' ℝ) : cre ((r : ℂ) • cC M) = r • M := by ext i j; simp

theorem cre_sub_cC (M N : Matrix ι ι' ℝ) : cre (cC M - cC N) = M - N := by ext i j; simp

/-- The coefficients of `1`. -/
def oneZr [DecidableEq ι] : Pt ℤ → Fin 3 → Matrix ι ι ℝ := fun w n => if w = 0 ∧ n = 0 then 1 else 0

theorem cC_oneZr [DecidableEq ι] (w : Pt ℤ) (n : Fin 3) : cC (oneZr (ι := ι) w n) = oneZ w n := by
  ext i j; simp only [oneZr, oneZ]; split_ifs <;> simp [Matrix.one_apply]; split_ifs <;> simp

theorem adj_sub (X Y : TKernel ι ι') : (X - Y).adj = X.adj - Y.adj := by
  funext n y y'; simp [TKernel.adj]

theorem adj_smul (r : ℝ) (X : TKernel ι ι') : (r • X).adj = r • X.adj := by
  funext n y y'; simp [TKernel.adj]

theorem adj_one [DecidableEq ι] : (TKernel.one : TKernel ι ι).adj = TKernel.one := by
  funext n y y'
  simp only [TKernel.adj, TKernel.one, eq_comm (a := y')]
  split_ifs <;> simp

theorem Tr_add [Fintype ι] (X Y : TKernel ι ι) (n : Fin 3) : (X + Y).Tr n = X.Tr n + Y.Tr n := by
  simp [TKernel.Tr, Matrix.trace_add]

theorem Tr_smul [Fintype ι] (r : ℝ) (X : TKernel ι ι) (n : Fin 3) : (r • X).Tr n = r * X.Tr n := by
  simp [TKernel.Tr, Matrix.trace_smul]

theorem Tr_adj [Fintype ι] (X : TKernel ι ι) (n : Fin 3) : X.adj.Tr n = X.Tr n := by
  simp [TKernel.Tr, TKernel.adj, Matrix.trace_transpose]

theorem Tr_one [Fintype ι] [DecidableEq ι] (n : Fin 3) :
    (TKernel.one : TKernel ι ι).Tr n = if n = 0 then (Fintype.card ι : ℝ) else 0 := by
  simp only [TKernel.Tr, TKernel.one, and_true]
  split_ifs <;> simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type}

theorem abs_cre_le (M : Matrix ι ι' ℂ) (i : ι) (j : ι') : |cre M i j| ≤ ‖M i j‖ := by
  simpa using abs_re_le_norm (M i j)

theorem toC_apply' (O : TKernel ι ι') (n : Fin 3) (y y' : Pt ℤ) (i : ι) (j : ι') :
    O.toC n y y' i j = ((O n y y' i j : ℝ) : ℂ) := rfl

/-- The difference quotient of a real family, as a complex `t`-kernel. -/
def dqR (X : ℝ → TKernel ι ι') (θ s : ℝ) : TKernelC ι ι' := ((s - θ : ℝ) : ℂ)⁻¹ • ((X s).toC - (X θ).toC)

theorem dqR_apply (X : ℝ → TKernel ι ι') (θ s : ℝ) (n : Fin 3) (y y' : Pt ℤ) (i : ι) (j : ι') :
    dqR X θ s n y y' i j = (((s - θ)⁻¹ * (X s n y y' i j - X θ n y y' i j) : ℝ) : ℂ) := by
  simp only [dqR, Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, toC_apply']
  push_cast; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type}
variable {S : Set ℝ} {X X' : ℝ → TKernel ι ι'}

theorem dqR_kbqt (hS : Convex ℝ S) {c C : ℝ} {p : ℕ} {θ s : ℝ} (hθ : θ ∈ S) (hs : s ∈ S) (hne : s ≠ θ)
    (hd : ∀ t ∈ S, ∀ n y y' i j, HasDerivWithinAt (fun t => X t n y y' i j) (X' t n y y' i j) S t)
    (hb : ∀ t ∈ S, KBqt c C p (X' t).toC) : KBqt c C p (dqR X θ s) := by
  intro n y y' i j
  set M := C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y'))
  have hM : ∀ t ∈ S, ‖X' t n y y' i j‖ ≤ M := fun t ht => by
    have := hb t ht n y y' i j
    rwa [toC_apply', norm_real] at this
  have hmvt := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => hd t ht n y y' i j) hM hθ hs
  have hpos : 0 < ‖s - θ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [dqR_apply, norm_real, norm_mul, norm_inv]
  calc ‖s - θ‖⁻¹ * ‖X s n y y' i j - X θ n y y' i j‖ ≤ ‖s - θ‖⁻¹ * (M * ‖s - θ‖) := by gcongr
    _ = M := by field_simp

theorem dqR_tendsto {θ : ℝ}
    (hd : ∀ n y y' i j, HasDerivWithinAt (fun t => X t n y y' i j) (X' θ n y y' i j) S θ)
    (n : Fin 3) (y y' : Pt ℤ) (i : ι) (j : ι') :
    Tendsto (fun s => dqR X θ s n y y' i j) (𝓝[S \ {θ}] θ) (𝓝 ((X' θ).toC n y y' i j)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 (hd n y y' i j)
  refine ((continuous_ofReal.tendsto _).comp h).congr fun s => ?_
  rw [Function.comp_apply, slope_def_field, dqR_apply, div_eq_inv_mul]

theorem toC_tendsto {θ : ℝ}
    (hd : ∀ n y y' i j, HasDerivWithinAt (fun t => X t n y y' i j) (X' θ n y y' i j) S θ)
    (n : Fin 3) (y y' : Pt ℤ) (i : ι) (j : ι') :
    Tendsto (fun s => (X s).toC n y y' i j) (𝓝[S \ {θ}] θ) (𝓝 ((X θ).toC n y y' i j)) := by
  have h := ((hd n y y' i j).continuousWithinAt.mono fun x (hx : x ∈ S \ {θ}) => hx.1).tendsto
  exact (continuous_ofReal.tendsto _).comp h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
theorem bound_mono {x C1 c1 C c d : ℝ} (h : |x| ≤ C1 * Real.exp (-(c1 * d))) (hC1 : C1 ≤ C)
    (hc : c ≤ c1) (hd : 0 ≤ d) (hC : 0 ≤ C) : |x| ≤ C * Real.exp (-(c * d)) :=
  h.trans (mul_le_mul hC1 (exp_mono hc hd) (Real.exp_pos _).le hC)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

omit [Fintype ι] [Fintype ι''] in
theorem vecMul_inj [Fintype ι] [DecidableEq ι] {M : Matrix ι ι' ℂ} {N : Matrix ι' ι ℂ} (h : M * N = 1) :
    Function.Injective M.vecMul := fun v w e => by
  have := congrArg (fun u => Matrix.vecMul u N) e
  simpa [Matrix.vecMul_vecMul, h] using this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_order0 {K : TKernelC ι ι} (h1 : K 1 = 0) (h2 : K 2 = 0) :
    TKernelC.inv K 1 = 0 ∧ TKernelC.inv K 2 = 0 := by
  simp [TKernelC.inv, h1, h2, zero_comp, comp_zero_right]

theorem holoC_order0 (f : ℂ → ℂ) {O : TKernel ι ι} (h1 : O 1 = 0) (h2 : O 2 = 0) :
    O.holoC f 1 = 0 ∧ O.holoC f 2 = 0 := by
  have e : ∀ z : ℂ, (z • TKernelC.one - O.toC : TKernelC ι ι) 1 = 0 ∧
      (z • TKernelC.one - O.toC : TKernelC ι ι) 2 = 0 := fun z => by
    have t1 : O.toC 1 = 0 := by funext y y'; ext i j; simp [TKernel.toC, KernelM.toC, h1]
    have t2 : O.toC 2 = 0 := by funext y y'; ext i j; simp [TKernel.toC, KernelM.toC, h2]
    simp only [Pi.sub_apply, Pi.smul_apply, one_1, one_2, t1, t2, smul_zero, sub_zero, and_self]
  have r : ∀ z, O.resolvent z 1 = 0 ∧ O.resolvent z 2 = 0 := fun z => inv_order0 (e z).1 (e z).2
  constructor <;> funext y y' i j <;> simp [TKernel.holoC, (r _).1, (r _).2, circleIntegral]

theorem trLog_order0 {O : TKernel ι ι} (h1 : O 1 = 0) (h2 : O 2 = 0) :
    O.trLog 1 = 0 ∧ O.trLog 2 = 0 := by
  obtain ⟨e1, e2⟩ := holoC_order0 log h1 h2
  constructor <;> simp [TKernel.trLog, TKernel.logT, TKernel.Tr, TKernelC.re, e1, e2]

theorem isUnit_smul_one {a : ℂ} (ha : a ≠ 0) : IsUnit (a • (1 : Matrix ι ι ℂ)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.2 ha).map _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder

/-- A function with zero derivative on `[a,b]` is constant. -/
theorem eq_of_hasDeriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) : f b = f a := by
  rcases eq_or_lt_of_le hab with e | hlt
  · rw [e]
  exact constant_of_derivWithin_zero (fun x hx => (h x hx).differentiableWithinAt)
    (fun x hx => (h x (Ico_subset_Icc_self hx)).derivWithin
      (uniqueDiffOn_Icc hlt x (Ico_subset_Icc_self hx))) b ⟨hab, le_rfl⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem nf_sq {p : ι → Prop} {nf : TKernel ι ι} (hp : ∀ n y y' i j, nf n y y' i j ≠ 0 → p i ∧ ¬ p j) :
    nf.mul nf = 0 := by
  have hc : ∀ a b y y' y'', nf a y y' * nf b y' y'' = 0 := fun a b y y' y'' => by
    ext i k
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra h
    exact (hp a y y' i j (left_ne_zero_of_mul h)).2 (hp b y' y'' j k (right_ne_zero_of_mul h)).1
  funext n y y''
  simp [TKernel.mul, KernelM.comp, hc]

omit [DecidableEq ι] in
theorem nf_tr {p : ι → Prop} {nf : TKernel ι ι} (hp : ∀ n y y' i j, nf n y y' i j ≠ 0 → p i ∧ ¬ p j)
    (n : Fin 3) : nf.Tr n = 0 := by
  simp only [TKernel.Tr, Matrix.trace, Matrix.diag]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra h
  exact (hp n 0 0 i i h).2 (hp n 0 0 i i h).1

theorem part4d : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (adE : Matrix ι ι ℝ)
    (adE' : Matrix ι' ι' ℝ), adE.transpose = -adE → adE'.transpose = -adE' →
    ∀ (A : TKernel ι ι') (Az : Pt ℤ → Fin 3 → Matrix ι ι' ℝ), A.IsCovariantWith adE adE' Az →
      M2.HasCovInv adE adE' A → (∀ z n, (z ≠ 0 ∨ n ≠ 0) → Az z n = 0) → jfrak A 1 = 0 ∧ jfrak A 2 = 0 := by
  intro ι ι' _ _ _ _ adE adE' _ _ A Az hA _ hz
  have hit : ∀ a : ℕ, (fun M : Matrix ι ι' ℝ => adE * M)^[a] 0 = 0 := fun a =>
    Function.iterate_fixed (by simp) a
  have hA0 : ∀ n : Fin 3, n ≠ 0 → A n = 0 := by
    intro n hn
    funext y y'
    have e := hA.2.2 y (y' - y) n
    rw [add_sub_cancel] at e
    rw [e]
    by_cases h0 : y' - y = 0
    · rw [h0]
      have h1 : Az 0 1 = 0 := hz 0 1 (Or.inr (by decide))
      have h2 : Az 0 2 = 0 := hz 0 2 (Or.inr (by decide))
      fin_cases n
      · exact absurd rfl hn
      · simp [covCoeff, Fin.sum_univ_three, h1]
      · simp [covCoeff, Fin.sum_univ_three, h1, h2]
    · have h3 : ∀ b, Az (y' - y) b = 0 := fun b => hz _ b (Or.inl h0)
      simp [covCoeff, h3, hit]
  have h1 := hA0 1 (by decide)
  have h2 := hA0 2 (by decide)
  have hQ : ∀ n : Fin 3, n ≠ 0 → (A.mul A.adj) n = 0 := by
    intro n hn
    funext y y''
    fin_cases n
    · exact absurd rfl hn
    · simp [TKernel.mul, Fin.sum_univ_three, TKernel.adj, h1, KernelM.comp]
    · simp [TKernel.mul, Fin.sum_univ_three, TKernel.adj, h1, h2, KernelM.comp]
  obtain ⟨e1, e2⟩ := trLog_order0 (hQ 1 (by decide)) (hQ 2 (by decide))
  simp only [jfrak, e1, e2, mul_zero, and_self]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {adE : Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem tSymbol_smul (r : ℝ) (Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ) (n : Fin 3) (k : Dir → ℝ) :
    tSymbol (fun z n => r • Oz z n) n k = (r : ℂ) • tSymbol Oz n k := by
  ext i j
  simp only [tSymbol, Matrix.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  push_cast; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}

theorem adS_anti {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ} (hA : adE.transpose = -adE)
    (hF : adF.transpose = -adF) : (M2.adSum adE adF).transpose = -M2.adSum adE adF := by
  simp [M2.adSum, fromBlocks_transpose, hA, hF, fromBlocks_neg]

/-- Block coefficients. -/
def blkZ (Xz : Pt ℤ → Fin 3 → Matrix ι ι ℝ) (Yz : Pt ℤ → Fin 3 → Matrix κ κ ℝ) :
    Pt ℤ → Fin 3 → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fun z n => fromBlocks (Xz z n) 0 0 (Yz z n)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}
variable [Fintype ι] [Fintype κ]

theorem iter_blk (adE : Matrix ι ι ℝ) (adF : Matrix κ κ ℝ) (a : ℕ) (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) :
    (fun P => M2.adSum adE adF * P)^[a] (fromBlocks M 0 0 N) =
      fromBlocks ((fun P => adE * P)^[a] M) 0 0 ((fun P => adF * P)^[a] N) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp [M2.adSum, fromBlocks_multiply]

omit [Fintype ι] [Fintype κ] in
theorem blk_ite (p : Prop) [Decidable p] (r : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    (if p then r • fromBlocks A 0 0 B else 0) =
      fromBlocks (if p then r • A else 0) 0 0 (if p then r • B else 0) := by
  split_ifs <;> simp [fromBlocks_smul]

omit [Fintype ι] [Fintype κ] in
theorem sum_blk {ι' κ' α : Type} (s : Finset α) (f : α → Matrix ι ι' ℝ) (g : α → Matrix κ κ' ℝ) :
    ∑ a ∈ s, fromBlocks (f a) 0 0 (g a) = fromBlocks (∑ a ∈ s, f a) 0 0 (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, fromBlocks_add]

theorem cov_blk {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ} {X : TKernel ι ι} {Y : TKernel κ κ}
    {Xz : Pt ℤ → Fin 3 → Matrix ι ι ℝ} {Yz : Pt ℤ → Fin 3 → Matrix κ κ ℝ}
    (hX : X.IsCovariantWith adE adE Xz) (hY : Y.IsCovariantWith adF adF Yz) :
    (M2.tkSum X Y).IsCovariantWith (M2.adSum adE adF) (M2.adSum adE adF) (blkZ Xz Yz) := by
  obtain ⟨i1, ⟨c1, C1, hc1, b1⟩, f1⟩ := hX
  obtain ⟨i2, ⟨c2, C2, hc2, b2⟩, f2⟩ := hY
  refine ⟨fun z n => ?_, ⟨min c1 c2, max (max C1 C2) 0, lt_min hc1 hc2, fun z n i j => ?_⟩,
    fun y z n => ?_⟩
  · have e1 := i1 z n
    have e2 := i2 z n
    simp only [adOp, sub_eq_zero] at e1 e2 ⊢
    simp only [M2.adSum, blkZ, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, e1, e2]
  · have w : ∀ {x C' c' : ℝ}, |x| ≤ C' * Real.exp (-(c' * pdist z 0)) → C' ≤ max (max C1 C2) 0 →
        min c1 c2 ≤ c' → |x| ≤ max (max C1 C2) 0 * Real.exp (-(min c1 c2 * pdist z 0)) :=
      fun h h1 h2 => bound_mono h h1 h2 (by positivity) (le_max_right _ _)
    rcases i with i | i <;> rcases j with j | j <;> simp only [blkZ, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero]
    · exact w (b1 z n i j) ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _)
    · exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · exact w (b2 z n i j) ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _)
  · simp only [M2.tkSum, f1, f2, covCoeff, blkZ, iter_blk, blk_ite, sum_blk]

omit [Fintype ι] [Fintype κ] in
theorem tSymbol_blk (Xz : Pt ℤ → Fin 3 → Matrix ι ι ℝ) (Yz : Pt ℤ → Fin 3 → Matrix κ κ ℝ) (n : Fin 3)
    (k : Dir → ℝ) : tSymbol (blkZ Xz Yz) n k = fromBlocks (tSymbol Xz n k) 0 0 (tSymbol Yz n k) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [tSymbol, blkZ]

theorem posDef_blk {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA hD ⊢
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun x hx => ?_⟩
  rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have e : star (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
    funext i; rcases i with i | i <;> rfl
  rw [e, sumElim_dotProduct_sumElim]
  have nn : ∀ {m : Type} [Fintype m] {M : Matrix m m ℂ}, (M.IsHermitian ∧ ∀ v : m → ℂ, v ≠ 0 →
      0 < star v ⬝ᵥ (M *ᵥ v)) → ∀ v : m → ℂ, 0 ≤ star v ⬝ᵥ (M *ᵥ v) := fun h v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (h.2 v hv).le
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 => hx (by rw [← Sum.elim_comp_inl_inr x, h1, h2]; ext i; rcases i <;> rfl)
    exact add_pos_of_nonneg_of_pos (nn hA _) (hD.2 h2)
  · exact add_pos_of_pos_of_nonneg (hA.2 h1) (nn hD _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}
variable [Fintype ι] [Fintype κ]
variable {ι' κ' ι'' κ'' : Type}

omit [Fintype ι] [Fintype κ] in
theorem blk_ite0 (p : Prop) [Decidable p] (A : Matrix ι ι' ℝ) (B : Matrix κ κ' ℝ) :
    (if p then fromBlocks A 0 0 B else 0) = fromBlocks (if p then A else 0) 0 0 (if p then B else 0) := by
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem tsum_blk {α : Type} {f : α → Matrix ι ι'' ℝ} {g : α → Matrix κ κ'' ℝ} (hf : Summable f)
    (hg : Summable g) : ∑' a, fromBlocks (f a) 0 0 (g a) = fromBlocks (∑' a, f a) 0 0 (∑' a, g a) := by
  have hf' : HasSum (fun a => (f a : ι → ι'' → ℝ)) (∑' a, f a) := hf.hasSum
  have hg' : HasSum (fun a => (g a : κ → κ'' → ℝ)) (∑' a, g a) := hg.hasSum
  refine HasSum.tsum_eq ?_
  have : HasSum (fun a => (fromBlocks (f a) 0 0 (g a) : ι ⊕ κ → ι'' ⊕ κ'' → ℝ))
      (fromBlocks (∑' a, f a) 0 0 (∑' a, g a)) := by
    refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
    rcases i with i | i <;> rcases j with j | j
    · exact Pi.hasSum.1 (Pi.hasSum.1 hf' i) j
    · simp
    · simp
    · exact Pi.hasSum.1 (Pi.hasSum.1 hg' i) j
  exact this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}
variable [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
theorem blk_one : M2.tkSum (TKernel.one : TKernel ι ι) (TKernel.one : TKernel κ κ) = TKernel.one := by
  funext n y y'
  simp only [M2.tkSum, TKernel.one]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem blk_add (X X' : TKernel ι ι) (Y Y' : TKernel κ κ) :
    M2.tkSum (X + X') (Y + Y') = M2.tkSum X Y + M2.tkSum X' Y' := by
  funext n y y'; simp [M2.tkSum, fromBlocks_add]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem blk_sub (X X' : TKernel ι ι) (Y Y' : TKernel κ κ) :
    M2.tkSum (X - X') (Y - Y') = M2.tkSum X Y - M2.tkSum X' Y' := by
  funext n y y'
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [M2.tkSum]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem blk_smul (r : ℝ) (X : TKernel ι ι) (Y : TKernel κ κ) :
    M2.tkSum (r • X) (r • Y) = r • M2.tkSum X Y := by
  funext n y y'; simp [M2.tkSum, fromBlocks_smul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem Tr_blk (X : TKernel ι ι) (Y : TKernel κ κ) (n : Fin 3) :
    (M2.tkSum X Y).Tr n = X.Tr n + Y.Tr n := by
  simp [TKernel.Tr, M2.tkSum, Matrix.trace, Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem adj_blk (X : TKernel ι ι) (Y : TKernel κ κ) : (M2.tkSum X Y).adj = M2.tkSum X.adj Y.adj := by
  funext n y y'; simp [TKernel.adj, M2.tkSum, fromBlocks_transpose]

omit [Fintype ι] [Fintype κ] in
theorem blk_path (X : TKernel ι ι) (Y : TKernel κ κ) (θ : ℝ) :
    M2.tkSum (TKernel.one + θ • (X - TKernel.one)) (TKernel.one + θ • (Y - TKernel.one)) =
      TKernel.one + θ • (M2.tkSum X Y - TKernel.one) := by
  rw [← blk_one, ← blk_sub, ← blk_smul, ← blk_add]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}
variable [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ] {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem isCov_blk {X : TKernel ι ι} {Y : TKernel κ κ} (hX : M2.IsCov adE adE X)
    (hY : M2.IsCov adF adF Y) : M2.IsCov (M2.adSum adE adF) (M2.adSum adE adF) (M2.tkSum X Y) :=
  ⟨_, cov_blk hX.choose_spec hY.choose_spec⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem posCov_blk {O : TKernel ι ι} {O' : TKernel κ κ} (hO : M2.IsPosCov adE O)
    (hO' : M2.IsPosCov adF O') : M2.IsPosCov (M2.adSum adE adF) (M2.tkSum O O') := by
  obtain ⟨Oz, hc, ha, hp⟩ := hO
  obtain ⟨Oz', hc', ha', hp'⟩ := hO'
  exact ⟨_, cov_blk hc hc', by rw [adj_blk, ha, ha'], fun k => by
    rw [tSymbol_blk]; exact posDef_blk (hp k) (hp' k)⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- `covCoeff` is the real form of `texp`. -/
theorem covCoeff_eq [Fintype ι] (A : Matrix ι ι ℝ) (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (y z : Pt ℤ) :
    (fun n => cC (covCoeff A Oz y z n)) = texp (YMFlow.Lib.OneStep.wr y z : ℂ) (cC A) (fun n => cC (Oz z n)) := by
  refine fin3_ext ?_ ?_ ?_
  · simp [covCoeff, texp_0, Fin.sum_univ_three]
  · simp only [covCoeff, texp_1, Fin.sum_univ_three]
    ext i j; simp [Matrix.mul_apply, YMFlow.Lib.OneStep.wr]
  · simp only [covCoeff, texp_2, Fin.sum_univ_three]
    ext i j; simp [Matrix.mul_apply, YMFlow.Lib.OneStep.wr, Finset.mul_sum]

/-- Covariance of a complex `t`-kernel with the coefficients `Kz`. -/
def IsCovC [Fintype ι] [Fintype ι'] (A : Matrix ι ι ℂ) (A' : Matrix ι' ι' ℂ) (K : TKernelC ι ι')
    (Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ) : Prop :=
  (∀ z n, A * Kz z n = Kz z n * A') ∧
  (∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ z n i j, ‖Kz z n i j‖ ≤ C * Real.exp (-(c * pdist z 0))) ∧
  ∀ y z, (fun n => K n y (y + z)) = texp (YMFlow.Lib.OneStep.wr y z : ℂ) A (Kz z)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

theorem kernel_eq {K : TKernelC ι ι'} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    (h : IsCovC A A' K Kz) (n : Fin 3) (y y' : Pt ℤ) :
    K n y y' = texp (YMFlow.Lib.OneStep.wr y (y' - y) : ℂ) A (Kz (y' - y)) n := by
  have := congrFun (h.2.2 y (y' - y)) n
  simpa using this

theorem intw {K : TKernelC ι ι'} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    (h : IsCovC A A' K Kz) : Intw A A' K := by
  intro n y y'
  rw [h.kernel_eq]
  exact texp_intw _ A A' _ (h.1 _) n

theorem magInv {K : TKernelC ι ι'} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    (h : IsCovC A A' K Kz) : MagInv A K := by
  intro a y y'
  have h1 := h.2.2 (y + a) (y' - y)
  have h2 := h.2.2 y (y' - y)
  rw [show y + a + (y' - y) = y' + a by abel] at h1
  rw [show y + (y' - y) = y' by abel] at h2
  rw [h1, h2, texp_texp]
  congr 2
  simp only [mr, YMFlow.Lib.OneStep.wr, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
  push_cast
  ring

theorem kz_eq {K : TKernelC ι ι'} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    (h : IsCovC A A' K Kz) (z : Pt ℤ) : Kz z = kz0 A K z := by
  unfold kz0
  have := h.2.2 0 z
  simp only [zero_add] at this
  rw [this, texp_texp]
  have e : (-(hz2 z : ℂ)) + (YMFlow.Lib.OneStep.wr 0 z : ℂ) = 0 := by
    simp only [YMFlow.Lib.OneStep.wr, hz2, Pi.zero_apply, Int.cast_zero]; push_cast; ring
  rw [e, texp_zero]

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
  {A'' : Matrix ι'' ι'' ℂ}

theorem term_cov {K : TKernelC ι ι'} {L : TKernelC ι' ι''} {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ} (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz)
    (y u y'' : Pt ℤ) :
    tprod (fun m => K m y u) (fun m => L m u y'') =
      texp ((YMFlow.Lib.OneStep.wr y (u - y) + YMFlow.Lib.OneStep.wr u (y'' - u) : ℝ) : ℂ) A (tprod (Kz (u - y)) (Lz (y'' - u))) := by
  have h1 := hK.2.2 y (u - y)
  have h2 := hL.2.2 u (y'' - u)
  rw [show y + (u - y) = u by abel] at h1
  rw [show u + (y'' - u) = y'' by abel] at h2
  rw [h1, h2, tprod_texp_left, tprod_texp_right _ A A' _ (fun m => (hK.1 _ m).symm), texp_texp]
  push_cast; ring_nf

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι'']

theorem cov_toC {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {O : TKernel ι ι'}
    {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz) :
    IsCovC (cC adE) (cC adE') O.toC (fun z n => cC (Oz z n)) := by
  obtain ⟨h1, ⟨c, C, hc, hb⟩, h3⟩ := h
  refine ⟨fun z n => ?_, ⟨c, max C 0, hc, le_max_right _ _, fun z n i j => ?_⟩, fun y z => ?_⟩
  · have := h1 z n
    unfold adOp at this
    rw [← cC_mul, ← cC_mul, sub_eq_zero.1 this]
  · simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
    exact (hb z n i j).trans (by gcongr; exact le_max_left _ _)
  · rw [← covCoeff_eq]
    funext n
    simp [TKernel.toC, KernelM.toC, h3]

theorem cov_re {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {K : TKernelC ι ι'}
    {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} (h : IsCovC (cC adE) (cC adE') K Kz) :
    K.re.IsCovariantWith adE adE' (fun z n => cre (Kz z n)) := by
  obtain ⟨h1, ⟨c, C, hc, hC, hb⟩, h3⟩ := h
  refine ⟨fun z n => ?_, ⟨c, C, hc, fun z n i j => ?_⟩, fun y z n => ?_⟩
  · unfold adOp
    rw [← cre_cC_mul, ← cC_mul_right, h1 z n, sub_self]
  · exact (Complex.abs_re_le_norm _).trans (hb z n i j)
  · apply cC_injective
    have e1 := congrFun (covCoeff_eq adE (fun z n => cre (Kz z n)) y z) n
    have e2 := congrFun (cre_texp adE (YMFlow.Lib.OneStep.wr y z) (Kz z)) n
    rw [e1, ← e2, ← congrFun (h3 y z) n]
    rfl

theorem cov_im {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {K : TKernelC ι ι'}
    {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} (h : IsCovC (cC adE) (cC adE') K Kz) :
    (M2.tkIm K).IsCovariantWith adE adE' (fun z n => cim (Kz z n)) := by
  obtain ⟨h1, ⟨c, C, hc, hC, hb⟩, h3⟩ := h
  refine ⟨fun z n => ?_, ⟨c, C, hc, fun z n i j => ?_⟩, fun y z n => ?_⟩
  · unfold adOp
    rw [← cim_cC_mul, ← cim_mul_right, h1 z n, sub_self]
  · exact (Complex.abs_im_le_norm _).trans (hb z n i j)
  · apply cC_injective
    have e1 := congrFun (covCoeff_eq adE (fun z n => cim (Kz z n)) y z) n
    have e2 := congrFun (cim_texp adE (YMFlow.Lib.OneStep.wr y z) (Kz z)) n
    rw [e1, ← e2, ← congrFun (h3 y z) n]
    rfl

end YMFlow.Lib.Misc
