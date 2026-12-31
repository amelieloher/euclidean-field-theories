module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Set.Finite.List
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Step
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Haar.Haar05
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24

/-!
# YMFlow.Lib.Taylor.Taylor26

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Lim`
- `YMFlow.M2.Proofs.CovOps.HessC`
- `YMFlow.M2.Proofs.CriticalField.Exact`
- `YMFlow.M2.Proofs.CriticalField.Hess`
- `YMFlow.M2.Proofs.CriticalField.Lin`
- `YMFlow.M2.Proofs.HSForm.Lin`
- `YMFlow.M2.Proofs.PertStep.Change`
- `YMFlow.M2.Proofs.BypartsP.TaylorY`
- `YMFlow.M2.Proofs.CriticalField.Brk`
- `YMFlow.M2.Proofs.LaplaceAsymp.Hess0`
- `YMFlow.M2.Proofs.TorusMoment.Hess`
- `YMFlow.M2.Proofs.BypartsP.TaylorY2`
- `YMFlow.M2.Proofs.CriticalField.Uniq`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem jetI_zero {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} (h1 : Ustar 1 = 1) (B : Field ℤ (Lie N)) :
    jetI Ustar B 0 = 0 := by
  funext l
  have h : ∀ α, M2.taylorInsert (Gα Ustar l α) B 0 = 0 := fun α => by
    rw [taylorInsert_zero]
    simp only [Gα, M2.coarseChart]
    have : expMul (0 : Field ℤ (Lie N)) 1 = (1 : Field ℤ (SU N)) := by
      funext f; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
    rw [this, h1, Pi.one_apply, YMFlow.Lib.SUChart.logSU_one, inner_zero_right]
  simp [jetI, h]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem abs_thB_le (b : ℕ) (hb : 0 < b) (l : Link ℤ) : |thB b l| ≤ 3 * |(l.1 0 : ℝ)| + 1 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hph : ∀ x : Pt ℤ, |phB b x| ≤ |(x 0 : ℝ)| * b := by
    intro x
    unfold phB
    rw [abs_mul]
    have hbz : (0 : ℤ) < b := by exact_mod_cast hb
    have h1 := Int.emod_nonneg (x 1) hbz.ne'
    have h2 := Int.emod_lt_of_pos (x 1) hbz
    have h3 : |(((x 1 % (b : ℤ)) : ℤ) : ℝ)| ≤ b := by
      rw [abs_of_nonneg (by exact_mod_cast h1)]
      exact_mod_cast h2.le
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have ht : |((l.tgt 0 : ℤ) : ℝ)| ≤ |(l.1 0 : ℝ)| + 1 := by
    have : l.tgt 0 = l.1 0 + (unit l.2 : Pt ℤ) 0 := rfl
    rw [this]
    push_cast
    refine (abs_add_le _ _).trans ?_
    have hu : |(((unit l.2 : Pt ℤ) 0 : ℤ) : ℝ)| ≤ 1 := by
      by_cases h : (0 : Dir) = l.2
      · rw [h, YMFlow.Lib.Misc.unit_apply_self]; simp
      · rw [YMFlow.Lib.Misc.unit_apply_ne h]; simp
    linarith
  have hth : |YMFlow.Lib.Laplace.th1 l| ≤ |(l.1 0 : ℝ)| := by
    unfold YMFlow.Lib.Laplace.th1; split_ifs <;> simp
  have h1 := hph l.1
  have h2 := hph l.tgt
  have hx := abs_nonneg (l.1 0 : ℝ)
  have hnum : |phB b l.1 + YMFlow.Lib.Laplace.th1 l - phB b l.tgt| ≤ (3 * |(l.1 0 : ℝ)| + 1) * b := by
    have e : |phB b l.1 + YMFlow.Lib.Laplace.th1 l - phB b l.tgt| ≤ |phB b l.1| + |YMFlow.Lib.Laplace.th1 l| + |phB b l.tgt| := by
      have := abs_sub (phB b l.1 + YMFlow.Lib.Laplace.th1 l) (phB b l.tgt)
      have := abs_add_le (phB b l.1) (YMFlow.Lib.Laplace.th1 l)
      linarith
    have h2' : |phB b l.tgt| ≤ (|(l.1 0 : ℝ)| + 1) * b :=
      h2.trans (mul_le_mul_of_nonneg_right ht hb0.le)
    nlinarith
  unfold thB
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ 2), div_le_iff₀ (by positivity)]
  have hk : 0 ≤ 3 * |(l.1 0 : ℝ)| + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb1 (mul_nonneg hk hb0.le)]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_aT_le (b : ℕ) (hb : 0 < b) (X : Lie N) (hX : ‖X‖ = 1) (l : Link ℤ) :
    ‖aT b X l‖ ≤ 3 * (pdist l.1 0 : ℝ) + 1 := by
  rw [aT, norm_smul, hX, mul_one, Real.norm_eq_abs]
  refine (abs_thB_le b hb l).trans ?_
  have : |(l.1 0 : ℝ)| ≤ (pdist l.1 0 : ℝ) := by
    have := YMFlow.Lib.LatticeSym.natAbs_le_pdist_Fluctuation l.1 0
    rw [Nat.cast_natAbs] at this
    exact_mod_cast this
  linarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_lin2_le {S : Type} [Fintype S] (v w : S → Lie N) : ‖lin2 v w‖ ≤ ‖v‖ + ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun τ => ?_
  rw [lin2_apply]
  have h0 : ‖τ 0‖ ≤ ‖τ‖ := norm_le_pi_norm τ 0
  have h1 : ‖τ 1‖ ≤ ‖τ‖ := norm_le_pi_norm τ 1
  calc ‖τ 0 • v + τ 1 • w‖ ≤ ‖τ 0‖ * ‖v‖ + ‖τ 1‖ * ‖w‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]
    _ ≤ ‖τ‖ * ‖v‖ + ‖τ‖ * ‖w‖ := by gcongr
    _ = (‖v‖ + ‖w‖) * ‖τ‖ := by ring

theorem phiT_nil (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (U₀ : Field ℤ (SU N))
    (β : Fin 0 → (S → Lie N) × (S → Lie N)) : phiT f S U₀ β = chart f S U₀ := by
  funext v
  have h0 : extendZero S (0 : S → Lie N) = 0 := by funext l; simp [extendZero]
  have h1 : ∀ U : Field ℤ (SU N), expMul (0 : Field ℤ (Lie N)) U = U := fun U => by
    funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  simp only [phiT, iteratedFDeriv_zero_apply, Gc, chart, h0, h1]

/-- The two coordinate vectors of `Fin 2 → ℝ`. -/
theorem dirDeriv_two (F : Field ℤ (Lie N) → ℝ) (e e' : Link ℤ) (Y Y' : Lie N) :
    dirDeriv F 0 ![e, e'] ![Y, Y'] = iteratedFDeriv ℝ 2
      (fun τ : Fin 2 → ℝ => F ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i))) 0
      (fun i => Pi.single i 1) := rfl

theorem term_two_zero (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (p : Pt ℤ) (U : Field ℤ (SU N)) :
    chart f S (translate p U) 0 = f (translate p U) := by
  have h0 : extendZero S (0 : S → Lie N) = 0 := by funext l; simp [extendZero]
  simp only [chart, h0]
  congr 1
  funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']

/-- One term as a function of the two parameters, minus its value at `0`. -/
def g2 (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (U₀ : Field ℤ (SU N)) (v w : S → Lie N)
    (τ : Fin 2 → ℝ) : ℝ :=
  chart f S U₀ (lin2 v w τ) - chart f S U₀ 0

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_sub_const_succ (f : E → F) (c : F) (n : ℕ) :
    iteratedFDeriv ℝ (n + 1) (fun y => f y - c) = iteratedFDeriv ℝ (n + 1) f := by
  funext x
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, fderiv_sub_const]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem g2_contDiffAt {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} {U₀ : Field ℤ (SU N)} (v w : S → Lie N)
    (τ : Fin 2 → ℝ) {k : ℕ} (h : ContDiffAt ℝ k (chart f S U₀) (lin2 v w τ)) :
    ContDiffAt ℝ k (g2 f S U₀ v w) τ :=
  (h.comp τ (lin2 v w).contDiff.contDiffAt).sub contDiffAt_const

theorem g2_zero {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} {U₀ : Field ℤ (SU N)} {v w : S → Lie N}
    (hv : v = 0) (hw : w = 0) : g2 f S U₀ v w = 0 := by
  subst hv hw
  funext τ
  simp [g2, lin2_apply]

theorem g2_bound {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} {U₀ : Field ℤ (SU N)} {v w : S → Lie N}
    {δ B L : ℝ} (hL : ‖lin2 v w‖ ≤ L) (hL1 : 1 ≤ L) (hδ : 0 < δ)
    (hch : ∀ u : S → Lie N, ‖u‖ < δ → ∀ j : ℕ, j ≤ 2 →
      ContDiffAt ℝ j (chart f S U₀) u ∧ ‖iteratedFDeriv ℝ j (chart f S U₀) u‖ ≤ B)
    (τ : Fin 2 → ℝ) (hτ : ‖lin2 v w τ‖ < δ) (i : ℕ) (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (g2 f S U₀ v w) τ‖ ≤ 2 * B * L ^ 2 := by
  have h0δ : ‖(0 : S → Lie N)‖ < δ := by rwa [norm_zero]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hch 0 h0δ 0 (Nat.zero_le _)).2
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero]
    have h1 := (hch _ hτ 0 (Nat.zero_le _)).2
    have h2 := (hch 0 h0δ 0 (Nat.zero_le _)).2
    rw [norm_iteratedFDeriv_zero] at h1 h2
    calc ‖g2 f S U₀ v w τ‖ ≤ ‖chart f S U₀ (lin2 v w τ)‖ + ‖chart f S U₀ 0‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add h1 h2
      _ ≤ 2 * B * L ^ 2 := by nlinarith
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have e1 : g2 f S U₀ v w = fun y => chart f S U₀ (lin2 v w y) - chart f S U₀ 0 := rfl
    rw [e1, iteratedFDeriv_sub_const_succ]
    have hc := (hch _ hτ (n + 1) hi).1
    have h := iteratedFDeriv_comp_right_at (lin2 v w) (f := chart f S U₀) (x := τ) hc le_rfl
    have e2 : (fun y => chart f S U₀ (lin2 v w y)) = chart f S U₀ ∘ lin2 v w := rfl
    rw [e2, h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖iteratedFDeriv ℝ (n + 1) (chart f S U₀) (lin2 v w τ)‖ * ‖lin2 v w‖ ^ (n + 1) ≤ B * L ^ 2 := by
          refine mul_le_mul (hch _ hτ (n + 1) hi).2 ?_ (by positivity) hB
          exact (pow_le_pow_left₀ (norm_nonneg (lin2 v w)) hL _).trans (pow_le_pow_right₀ hL1 hi)
      _ ≤ 2 * B * L ^ 2 := by nlinarith

theorem q_eq_off (K : Construction N ε) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N)) {e e' : Link ℤ}
    (hA : ∀ l, l ≠ e → l ≠ e' → A l = 0) (f : Link ℤ)
    (hf : f ∉ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b)) :
    K.q f.2 (translate (coarseZ K.b f.1) (expMul A U)) = K.q f.2 (translate (coarseZ K.b f.1) U) := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  rw [Finset.mem_union, not_or] at hf
  refine K.q_local f.2 _ _ fun l hl => ?_
  have hl' : pdist l.1 0 ≤ K.R₀ * K.b := hl
  have hne : ∀ e₀, f ∉ Fbox e₀ (K.R₀ * K.b) → ((l.1 + coarseZ K.b f.1, l.2) : Link ℤ) ≠ e₀ := by
    intro e₀ hf₀ h
    apply hf₀
    have := mem_Fbox K.b hb (K.R₀ * K.b) e₀ f.1 f.2 l.1 hl' (congrArg Prod.fst h)
    simpa using this
  simp only [translate, expMul, hA _ (hne e hf.1) (hne e' hf.2), YMFlow.Lib.SUChart.expSU_zero', one_mul]

theorem two_off (e e' : Link ℤ) (Y Y' : Lie N) (τ : Fin 2 → ℝ) (l : Link ℤ) (h : l ≠ e) (h' : l ≠ e') :
    ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![Y, Y'] i)) l = 0 := by
  simp [Fin.sum_univ_two, atLink, h, h']

/-- The jets of `Ũ^{(t)}`. -/
def bJ (b : ℕ) (X : Lie N) (k : ℕ) : Field ℤ (Lie N) := if k = 1 then aT b X else 0

theorem bJ_zero (b : ℕ) (X : Lie N) : bJ b X 0 = 0 := by simp [bJ]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jpoly_single (n : ℕ) (hn : 1 ≤ n) (w : E) (s : ℝ) :
    jpoly n (fun k => if k = 1 then w else 0) s = s • w := by
  unfold jpoly
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem polyJ_line {Ψ : E → ℝ} {n : ℕ} (hn : 1 ≤ n) (w : E) :
    taylorCoeff n (fun t => Ψ (t • w)) = polyJ Ψ (fun k => if k = 1 then w else 0) n := by
  unfold polyJ
  simp only [jpoly_single n hn]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A function `T(U, x)`, linearly bounded in `x` and jointly continuous, of an integrable field. -/
theorem integrable_T {μ : Measure (ι → SU N)} {E : Type} [NormedAddCommGroup E]
    (T : (ι → SU N) → E → ℝ) (C : ℝ) (hbd : ∀ U x, |T U x| ≤ C * ‖x‖)
    (hTc : Continuous (fun p : (ι → SU N) × E => T p.1 p.2)) {f : (ι → SU N) → E}
    (hf : Integrable f μ) : Integrable (fun U => T U (f U)) μ :=
  Integrable.mono' (hf.norm.const_mul C)
    (hTc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hf.1))
    (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hbd U (f U))

theorem gradPair_add (F : (ι → SU N) → ℝ) (U : ι → SU N) (x y : ι → Lie N) :
    HS.gradPair F U (x + y) = HS.gradPair F U x + HS.gradPair F U y := by
  simp only [HS.gradPair, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]

theorem gradPair_smul (F : (ι → SU N) → ℝ) (U : ι → SU N) (c : ℝ) (x : ι → Lie N) :
    HS.gradPair F U (c • x) = c * HS.gradPair F U x := by
  simp only [HS.gradPair, Pi.smul_apply, inner_smul_right, Finset.mul_sum]

theorem gradPair_zero (F : (ι → SU N) → ℝ) (U : ι → SU N) : HS.gradPair F U 0 = 0 := by
  simp only [HS.gradPair, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero]

theorem integrable_gradPair {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {F : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) {X : (ι → SU N) → (ι → Lie N)} (hX : MemLp X 2 μ) :
    Integrable (fun U => HS.gradPair F U (X U)) μ := by
  have hgp : (fun U => HS.gradPair F U (X U)) = fun U => ∑ c, YMFlow.Lib.Haar.vD F c U * YMFlow.Lib.Haar.xc X c U :=
    funext fun U => YMFlow.Lib.Haar.gradPair_eq hF U _
  rw [hgp]
  exact integrable_finsetSum _ fun c _ =>
    YMFlow.Lib.Haar.integrable_mul_L2 (YMFlow.Lib.Haar.memLp_of_continuous (YMFlow.Lib.Haar.continuous_vD hF c) μ 2) (YMFlow.Lib.Haar.memLp_xc hX c)

omit [DecidableEq ι] in
theorem integrable_smooth_mul {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {F : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) {g : (ι → SU N) → ℝ} (hg : MemLp g 2 μ) :
    Integrable (fun U => F U * g U) μ :=
  YMFlow.Lib.Haar.integrable_mul_L2 (YMFlow.Lib.Haar.memLp_of_continuous (YMFlow.Lib.Haar.IsSmooth.continuous hF) μ 2) hg

theorem isDiv_add {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {X X' : (ι → SU N) → (ι → Lie N)}
    {g g' : (ι → SU N) → ℝ} (h : HS.IsDivergence μ X g) (h' : HS.IsDivergence μ X' g') :
    HS.IsDivergence μ (X + X') (g + g') := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun F hF => ?_⟩
  simp only [Pi.add_apply, gradPair_add, mul_add]
  rw [integral_add (integrable_gradPair hF h.1) (integrable_gradPair hF h'.1),
    integral_add (integrable_smooth_mul hF h.2.1) (integrable_smooth_mul hF h'.2.1),
    h.2.2 F hF, h'.2.2 F hF]

theorem isDiv_smul {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)}
    {g : (ι → SU N) → ℝ} (c : ℝ) (h : HS.IsDivergence μ X g) :
    HS.IsDivergence μ (c • X) (c • g) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, fun F hF => ?_⟩
  simp only [Pi.smul_apply, gradPair_smul, smul_eq_mul, mul_left_comm (F _) c]
  rw [integral_const_mul, integral_const_mul, h.2.2 F hF]

theorem isDiv_zero (μ : Measure (ι → SU N)) :
    HS.IsDivergence μ (0 : (ι → SU N) → (ι → Lie N)) 0 :=
  ⟨MemLp.zero, MemLp.zero, fun F _ => by simp only [Pi.zero_apply, gradPair_zero, mul_zero]⟩

theorem isDiv_sub {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {X X' : (ι → SU N) → (ι → Lie N)}
    {g g' : (ι → SU N) → ℝ} (h : HS.IsDivergence μ X g) (h' : HS.IsDivergence μ X' g') :
    HS.IsDivergence μ (X - X') (g - g') := by
  have := isDiv_add h (isDiv_smul (-1) h')
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

omit [Fintype ι] in
theorem extT_add (φ : (ι → SU N) → ℝ) (a b : HS.VecIdx ι N) (U : ι → SU N) (x y : ι → Lie N) :
    extT φ a b U (x + y) = extT φ a b U x + extT φ a b U y := by
  simp only [extT, Pi.add_apply, inner_add_left, YMFlow.Lib.Haar.lieBracketPair_eq]
  split_ifs <;> ring

omit [Fintype ι] in
theorem extT_smul (φ : (ι → SU N) → ℝ) (a b : HS.VecIdx ι N) (U : ι → SU N) (c : ℝ)
    (x : ι → Lie N) : extT φ a b U (c • x) = c * extT φ a b U x := by
  simp only [extT, Pi.smul_apply, inner_smul_left, YMFlow.Lib.Haar.lieBracketPair_eq, conj_trivial]
  split_ifs <;> ring

omit [Fintype ι] in
theorem extT_zero (φ : (ι → SU N) → ℝ) (a b : HS.VecIdx ι N) (U : ι → SU N) :
    extT φ a b U 0 = 0 := by
  simp only [extT, Pi.zero_apply, inner_zero_left, YMFlow.Lib.Haar.lieBracketPair_eq]
  split_ifs <;> ring

theorem extT_bound {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ) (a b : HS.VecIdx ι N) :
    ∃ C, 0 ≤ C ∧ ∀ U x, |extT φ a b U x| ≤ C * ‖x‖ := by
  obtain ⟨Ca, hCa0, hCa⟩ := exists_norm_bound (YMFlow.Lib.Haar.IsSmooth.continuous_vDeriv hφ (HS.basisAt a))
  obtain ⟨Cb, hCb0, hCb⟩ := exists_norm_bound (YMFlow.Lib.Haar.IsSmooth.continuous_vDeriv hφ (HS.basisAt b))
  obtain ⟨C0, hC00, hC0⟩ := exists_norm_bound (YMFlow.Lib.Haar.IsSmooth.continuous hφ)
  set K := ‖YMFlow.Lib.SUChart.br_HSForm (lieBasis N a.2) (lieBasis N b.2)‖
  have hB : ∀ (x : ι → Lie N) (e : ι) (B : LieIdx N), |inner ℝ (x e) (lieBasis N B)| ≤ ‖x‖ :=
    fun x e B => YMFlow.Lib.Haar.abs_cmp_le x (e, B)
  refine ⟨Cb + Ca + K * C0, by positivity, fun U x => ?_⟩
  simp only [extT, YMFlow.Lib.Haar.lieBracketPair_eq]
  have h1 : |-(inner ℝ (x b.1) (lieBasis N b.2)) * HS.vDeriv φ U (HS.basisAt a)| ≤ Ca * ‖x‖ := by
    rw [abs_mul, abs_neg, mul_comm]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCa U) (hB x _ _) (abs_nonneg _) hCa0
  have h2 : |inner ℝ (x a.1) (lieBasis N a.2) * HS.vDeriv φ U (HS.basisAt b)| ≤ Cb * ‖x‖ := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCb U) (hB x _ _) (abs_nonneg _) hCb0
  have h3 : |(if a.1 = b.1 then inner ℝ (x a.1) (YMFlow.Lib.SUChart.br_HSForm (lieBasis N a.2) (lieBasis N b.2)) else 0) *
      φ U| ≤ K * C0 * ‖x‖ := by
    rw [abs_mul]
    have hi : |(if a.1 = b.1 then inner ℝ (x a.1) (YMFlow.Lib.SUChart.br_HSForm (lieBasis N a.2) (lieBasis N b.2))
        else 0)| ≤ K * ‖x‖ := by
      split_ifs
      · refine (abs_real_inner_le_norm _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) (norm_nonneg _)
      · simp only [abs_zero]; positivity
    calc _ ≤ K * ‖x‖ * C0 :=
          mul_le_mul hi (by simpa [Real.norm_eq_abs] using hC0 U) (abs_nonneg _) (by positivity)
      _ = K * C0 * ‖x‖ := by ring
  calc _ ≤ |-(inner ℝ (x b.1) (lieBasis N b.2)) * HS.vDeriv φ U (HS.basisAt a)| +
        |inner ℝ (x a.1) (lieBasis N a.2) * HS.vDeriv φ U (HS.basisAt b)| +
        |(if a.1 = b.1 then inner ℝ (x a.1) (YMFlow.Lib.SUChart.br_HSForm (lieBasis N a.2) (lieBasis N b.2)) else 0) *
          φ U| := abs_add_three _ _ _
    _ ≤ Ca * ‖x‖ + Cb * ‖x‖ + K * C0 * ‖x‖ := by gcongr
    _ = (Cb + Ca + K * C0) * ‖x‖ := by ring

theorem continuous_extT {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ) (a b : HS.VecIdx ι N) :
    Continuous (fun p : (ι → SU N) × (ι → Lie N) => extT φ a b p.1 p.2) := by
  have hi : ∀ (e : ι) (B : Lie N), Continuous
      (fun p : (ι → SU N) × (ι → Lie N) => inner ℝ (p.2 e) B) := fun e B =>
    ((continuous_apply e).comp continuous_snd).inner continuous_const
  simp only [extT, YMFlow.Lib.Haar.lieBracketPair_eq]
  refine (((hi _ _).neg.mul ((YMFlow.Lib.Haar.IsSmooth.continuous_vDeriv hφ _).comp continuous_fst)).add
    ((hi _ _).mul ((YMFlow.Lib.Haar.IsSmooth.continuous_vDeriv hφ _).comp continuous_fst))).add ?_
  refine Continuous.mul ?_ ((YMFlow.Lib.Haar.IsSmooth.continuous hφ).comp continuous_fst)
  split_ifs
  · exact hi _ _
  · exact continuous_const

theorem integrable_extT {ν : Measure (ι → SU N)} {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ)
    (a b : HS.VecIdx ι N) {X : (ι → SU N) → (ι → Lie N)} (hX : Integrable X ν) :
    Integrable (fun U => extT φ a b U (X U)) ν := by
  obtain ⟨C, -, hC⟩ := extT_bound hφ a b
  exact integrable_T (extT φ a b) C hC (continuous_extT hφ a b) hX

omit [DecidableEq ι] in
theorem integrable_comp_mul {ν : Measure (ι → SU N)} {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ)
    {f : (ι → SU N) → ℝ} (hf : Integrable f ν) : Integrable (fun U => f U * φ U) ν := by
  obtain ⟨C, -, hC⟩ := exists_norm_bound (YMFlow.Lib.Haar.IsSmooth.continuous hφ)
  exact hf.mul_bdd (YMFlow.Lib.Haar.IsSmooth.continuous hφ).aestronglyMeasurable (Eventually.of_forall hC)

theorem isExt_add {X X' : (ι → SU N) → (ι → Lie N)} {G G' : (ι → SU N) → HS.TwoForm ι N}
    (h : HS.IsExtDeriv X G) (h' : HS.IsExtDeriv X' G') : HS.IsExtDeriv (X + X') (G + G') := by
  refine ⟨h.1.add h'.1, fun a b => (h.2.1 a b).add (h'.2.1 a b), fun φ hφ a b => ?_⟩
  have e1 : ∫ U, G U a b * φ U ∂HS.haar ι N = ∫ U, extT φ a b U (X U) ∂HS.haar ι N :=
    h.2.2 φ hφ a b
  have e2 : ∫ U, G' U a b * φ U ∂HS.haar ι N = ∫ U, extT φ a b U (X' U) ∂HS.haar ι N :=
    h'.2.2 φ hφ a b
  change ∫ U, (G + G') U a b * φ U ∂HS.haar ι N = ∫ U, extT φ a b U ((X + X') U) ∂HS.haar ι N
  simp only [Pi.add_apply, add_mul, extT_add]
  rw [integral_add (integrable_comp_mul hφ (h.2.1 a b)) (integrable_comp_mul hφ (h'.2.1 a b)),
    integral_add (integrable_extT hφ a b h.1) (integrable_extT hφ a b h'.1), e1, e2]

theorem isExt_smul {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N} (c : ℝ)
    (h : HS.IsExtDeriv X G) : HS.IsExtDeriv (c • X) (c • G) := by
  refine ⟨h.1.smul c, fun a b => (h.2.1 a b).const_mul c, fun φ hφ a b => ?_⟩
  have e1 : ∫ U, G U a b * φ U ∂HS.haar ι N = ∫ U, extT φ a b U (X U) ∂HS.haar ι N :=
    h.2.2 φ hφ a b
  change ∫ U, (c • G) U a b * φ U ∂HS.haar ι N = ∫ U, extT φ a b U ((c • X) U) ∂HS.haar ι N
  simp only [Pi.smul_apply, smul_eq_mul, extT_smul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, e1]

theorem isExt_zero : HS.IsExtDeriv (0 : (ι → SU N) → (ι → Lie N)) (0 : (ι → SU N) → HS.TwoForm ι N) := by
  refine ⟨integrable_zero _ _ _, fun a b => integrable_zero _ _ _, fun φ _ a b => ?_⟩
  change ∫ U, (0 : (ι → SU N) → HS.TwoForm ι N) U a b * φ U ∂HS.haar ι N =
    ∫ U, extT φ a b U ((0 : (ι → SU N) → (ι → Lie N)) U) ∂HS.haar ι N
  simp only [Pi.zero_apply, zero_mul, extT_zero]

theorem isExt_sub {X X' : (ι → SU N) → (ι → Lie N)} {G G' : (ι → SU N) → HS.TwoForm ι N}
    (h : HS.IsExtDeriv X G) (h' : HS.IsExtDeriv X' G') : HS.IsExtDeriv (X - X') (G - G') := by
  have := isExt_add h (isExt_smul (-1) h')
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem isCk_one {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) :
    IsCk 1 (W.a X) X := fun U =>
  (W.smooth X U).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped Nat
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `F_J(Q) = Σ_{e ∉ 𝒯} log υ(Q_e)`. -/
def FJ (b : ℕ) (H : HaarChart N) {Lf Lc : ℕ+} (Q : EF N Lf Lc) : ℝ :=
  ∑ e : FreeT b Lf, YMFlow.Lib.Haar.hf H (Q.1 e.1)

/-- `Φ(exp Q₁, exp Q₂)`. -/
def FPhi (K : Construction N ε) (W0 : LocalAction N c Cj) {Lf Lc : ℕ+} (Q : EF N Lf Lc) : ℝ :=
  torusPhi K W0 (expField Q.1) (expField Q.2)

/-- `W(exp Q₁)`. -/
def FW (W : LocalAction N c Cj) {Lf Lc : ℕ+} (Q : EF N Lf Lc) : ℝ :=
  W.onTorus (expField Q.1)

theorem contDiffAt_logJ (H : HaarChart N) {n : ℕ} : ContDiffAt ℝ n (YMFlow.Lib.Haar.hf H) 0 := by
  have h0 : (0 : Lie N) ∈ ball (0 : Lie N) H.r := mem_ball_self H.r_pos
  have hJ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H.J 0 :=
    H.J_smooth.contDiffAt (isOpen_ball.mem_nhds h0)
  have hJ0 := H.J_pos 0 h0
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X => H.J X / H.J 0) 0 := hJ.div_const _
  have h2 := h1.log (by rw [div_self hJ0.ne']; norm_num)
  exact h2.of_le (YMFlow.Lib.Taylor.le_smooth n)

/-- **The `log J` terms are good.** -/
theorem good_J (b : ℕ) (H : HaarChart N) (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ (Lf Lc : ℕ+) (e' : Link (Torus Lf)), Good (FJ b H (Lf := Lf) (Lc := Lc)) r n (iotaE Lc e') Λ := by
  obtain ⟨r, hr, M, hM, hloc⟩ := local_bound n (contDiffAt_logJ H (n := n))
  refine ⟨r, hr, M, hM, fun Lf Lc e' => ?_⟩
  classical
  set pr : FreeT b Lf → (EF N Lf Lc →L[ℝ] Lie N) := fun e =>
    (ContinuousLinearMap.proj e.1 : (Link (Torus Lf) → Lie N) →L[ℝ] Lie N).comp
      (ContinuousLinearMap.fst ℝ _ _) with hpr
  have hπ1 : ∀ e, ‖pr e‖ ≤ 1 := fun e => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Q => ?_
    rw [one_mul]
    exact (norm_le_pi_norm Q.1 e.1).trans (norm_fst_le Q)
  have hg : LocBound (fun _ : FreeT b Lf => YMFlow.Lib.Haar.hf H) r n (fun _ => M) := fun _ v hv => hloc v hv
  have hlam : ∀ e Z, ‖pr e (iotaE Lc e' Z)‖ ≤ (if e.1 = e' then 1 else 0) * ‖Z‖ := by
    intro e Z
    simp only [hpr, ContinuousLinearMap.coe_comp, Function.comp_apply, iotaE_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply]
    by_cases h : e.1 = e'
    · subst h; simp
    · simp [h]
  have hG := good_comp (π := pr) hπ1 hg Summable.of_finite (iotaE Lc e') hlam Summable.of_finite
  have e1 : (fun y : EF N Lf Lc => ∑' e, YMFlow.Lib.Haar.hf H (pr e y)) = FJ b H := by
    funext y; rw [tsum_fintype]; rfl
  rw [e1] at hG
  refine hG.mono ?_
  rw [tsum_fintype]
  calc ∑ e : FreeT b Lf, M * (if e.1 = e' then (1 : ℝ) else 0)
      = M * ∑ e : FreeT b Lf, (if e.1 = e' then (1 : ℝ) else 0) := by rw [Finset.mul_sum]
    _ ≤ M * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [Finset.sum_boole]
        have : (Finset.univ.filter fun e : FreeT b Lf => e.1 = e').card ≤ 1 := by
          refine Finset.card_le_one.2 fun a ha a' ha' => ?_
          simp only [Finset.mem_filter] at ha ha'
          exact Subtype.ext (ha.2.trans ha'.2.symm)
        exact_mod_cast this
    _ = M := mul_one M

theorem FPhi_eq (K : Construction N ε) (W0 : LocalAction N c Cj) {Lf Lc : ℕ+} :
    FPhi K W0 (Lf := Lf) (Lc := Lc) = fun Q => FW W0 Q + rhoSum K Q := rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `x ↦ DG(jx)[u]` at `0` in the direction `w` is `D²G(0)[u, jw]`. -/
theorem fderiv_fderiv_apply {G : F → ℝ} (hG : ContDiffAt ℝ 2 G 0) (j : E →L[ℝ] F) (u : F) (w : E) :
    fderiv ℝ (fun x => fderiv ℝ G (j x) u) 0 w = iteratedFDeriv ℝ 2 G 0 ![u, j w] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (j 0) := by
    rw [map_zero]; exact (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun x => fderiv ℝ G (j x)) ((fderiv ℝ (fderiv ℝ G) (j 0)).comp j) 0 :=
    hd.hasFDerivAt.comp 0 j.hasFDerivAt
  have h2 := h1.clm_apply (hasFDerivAt_const u (0 : E))
  rw [h2.fderiv]
  simp only [map_zero, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, zero_add]
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hG.isSymmSndFDerivAt (by simp) (j w) u

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem chart_eq_Gc (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (U₀ : Field ℤ (SU N)) :
    chart f S U₀ = fun v => Gc f S U₀ (0, v) := by
  funext v
  have h0 : extendZero S (0 : S → Lie N) = 0 := by funext l; simp [extendZero]
  have h1 : ∀ U : Field ℤ (SU N), expMul (0 : Field ℤ (Lie N)) U = U := fun U => by
    funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  simp only [Gc, chart, h0, h1]

/-- The derivative of a W-term of the gradient. -/
theorem fderiv_phiT (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (U₀ : Field ℤ (SU N))
    (hG : ContDiffAt ℝ 2 (Gc f S U₀) 0) (β w : S → Lie N) :
    fderiv ℝ (phiT f S U₀ ![(β, 0)]) 0 w = iteratedFDeriv ℝ 2 (Gc f S U₀) 0 ![(β, 0), (0, w)] := by
  have e1 : phiT f S U₀ ![(β, 0)] =
      fun v => fderiv ℝ (Gc f S U₀) (ContinuousLinearMap.inr ℝ (S → Lie N) (S → Lie N) v) (β, 0) := by
    funext v
    simp only [phiT, iteratedFDeriv_one_apply, Matrix.cons_val_zero]
    rfl
  rw [e1, fderiv_fderiv_apply hG]
  rfl

/-- `x ↦ (x₁, (0, x₂))`. -/
def jρ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ × E →L[ℝ] ℝ × (E × E) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod ((ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ E))

/-- The derivative of a ρ-term of the gradient. -/
theorem fderiv_Ψρ (K : Construction N ε) (i : Dir) (A : Lie N) (β w : YMFlow.Lib.Taylor.XB K → Lie N) :
    fderiv ℝ (Ψρ K i A β) 0 ((0 : ℝ), w) =
      iteratedFDeriv ℝ 2 (Gc (gρ K 1 i) (YMFlow.Lib.Taylor.XB K) 1) 0 ![(β, 0), (0, w)] := by
  have e1 : Ψρ K i A β = fun x => fderiv ℝ (Rρ K i A) (jρ (YMFlow.Lib.Taylor.XB K → Lie N) x) (0, (β, 0)) := rfl
  rw [e1, fderiv_fderiv_apply (by exact_mod_cast contDiffAt_Rρ K i A 2)]
  have e2 : Gc (gρ K 1 i) (YMFlow.Lib.Taylor.XB K) 1 =
      Rρ K i A ∘ ContinuousLinearMap.inr ℝ ℝ ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) := by
    funext p
    simp [Rρ, YMFlow.Lib.SUChart.expSU_zero']
  have hR : ContDiffAt ℝ 2 (Rρ K i A) (ContinuousLinearMap.inr ℝ ℝ ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) 0) := by
    rw [map_zero]; exact_mod_cast contDiffAt_Rρ K i A 2
  rw [e2, iteratedFDeriv_comp_right_at _ hR le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem contDiffAt_chart_gρ (K : Construction N ε) (i : Dir) (k : ℕ) :
    ContDiffAt ℝ k (chart (gρ K 1 i) (YMFlow.Lib.Taylor.XB K) 1) 0 := by
  have e1 : chart (gρ K 1 i) (YMFlow.Lib.Taylor.XB K) 1 = fun v => Rρ K i 0 ((0 : ℝ), ((0 : YMFlow.Lib.Taylor.XB K → Lie N), v)) := by
    rw [chart_eq_Gc]
    funext v
    simp [Rρ, YMFlow.Lib.SUChart.expSU_zero']
  rw [e1]
  have h := contDiffAt_Rρ K i 0 k
  have hl : ContDiffAt ℝ k (fun v : YMFlow.Lib.Taylor.XB K → Lie N => ((0 : ℝ), ((0 : YMFlow.Lib.Taylor.XB K → Lie N), v))) 0 :=
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt
  exact ContDiffAt.comp (g := Rρ K i 0) (f := fun v : YMFlow.Lib.Taylor.XB K → Lie N => ((0 : ℝ), ((0 : YMFlow.Lib.Taylor.XB K → Lie N), v)))
    (0 : YMFlow.Lib.Taylor.XB K → Lie N) h hl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} (K : Construction N ε)

theorem qhat_contDiffAt_n (i : Dir) (n : ℕ) : ContDiffAt ℝ n (qhat K i) 0 := by
  obtain ⟨δ₁, hδ, hqs⟩ := K.q_smooth
  have hp : ∀ p ∈ plaqNear ((0 : Pt ℤ), i) (K.R₀ * K.b), absSU (hol (1 : Field ℤ (SU N)) p) < δ₁ := by
    intro p _
    have : hol (1 : Field ℤ (SU N)) p = 1 := by simp [hol]
    rw [this, YMFlow.Lib.SUChart.absSU_one (by have := K.two_le_N; omega)]
    linarith [K.δ₀_pos]
  exact (hqs i 1 hp).of_le (WithTop.coe_le_coe.2 (by exact le_top))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} (K : Construction N ε)
variable {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (Lc : ℕ+)

theorem onTorus_one (L : ℕ+) : W0.onTorus (1 : Field (Torus L) (SU N)) = 0 := by
  unfold LocalTerms.onTorus
  refine Finset.sum_eq_zero fun x _ => ?_
  have : ∀ X : Finset (Link ℤ), W0.a X (translate (liftPt x) (periodic L 1)) = 0 := by
    intro X
    have h1 : translate (liftPt x) (periodic L (1 : Field (Torus L) (SU N))) = 1 := by
      funext e; rfl
    rw [h1]
    exact W0.flat X
  simp [this]

theorem expField_zero (L : ℕ+) : expField (0 : Field (Torus L) (Lie N)) = 1 := by
  funext e
  simp [expField, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {L : ℕ+}

/-- The coordinates on the links of `X` of a torus field. -/
def restrX (X : Finset (Link (Torus L))) : Field (Torus L) (Lie N) →L[ℝ] (X → Lie N) :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e.1

theorem comp_expField_eq {f : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}
    (hf : DependsOn f (X : Set (Link (Torus L)))) (A : Field (Torus L) (Lie N)) :
    f (expField A) = chart f X 1 (restrX X A) := by
  unfold chart
  refine hf _ _ fun e he => ?_
  have he' : e ∈ X := Finset.mem_coe.1 he
  simp [expMul, expField, extendZero, he', restrX]

theorem contDiffAt_comp_expField {k : ℕ} {f : Field (Torus L) (SU N) → ℝ}
    {X : Finset (Link (Torus L))} (hf : DependsOn f (X : Set (Link (Torus L)))) (hk : IsCk k f X) :
    ContDiffAt ℝ k (fun A : Field (Torus L) (Lie N) => f (expField A)) 0 := by
  have e1 : (fun A : Field (Torus L) (Lie N) => f (expField A)) = chart f X 1 ∘ restrX X := by
    funext A; exact comp_expField_eq hf A
  rw [e1]
  have h0 : ContDiffAt ℝ k (chart f X 1) (restrX X (0 : Field (Torus L) (Lie N))) := by
    rw [map_zero]; exact hk 1
  exact h0.comp 0 (restrX X).contDiff.contDiffAt

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

/-- `Ψ(A) = S(exp A)`, `S = αW + Σ_X E_X`. -/
def psiS (d : AdmissibleData N c C Cj L α H) (A : Field (Torus L) (Lie N)) : ℝ :=
  α * d.W.onTorus (expField A) + ∑ X, d.E X (expField A)

/-- The part `Σ_X E_X(exp A)`. -/
def psiE (d : AdmissibleData N c C Cj L α H) (A : Field (Torus L) (Lie N)) : ℝ :=
  ∑ X, d.E X (expField A)

theorem contDiffAt_E (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) :
    ContDiffAt ℝ 2 (fun A : Field (Torus L) (Lie N) => d.E X (expField A)) 0 :=
  (contDiffAt_comp_expField (k := 6) (d.E_dep X) (d.E_smooth X)).of_le (by norm_num)

theorem contDiffAt_psiE (d : AdmissibleData N c C Cj L α H) : ContDiffAt ℝ 2 (psiE d) 0 := by
  have : psiE d = fun A => ∑ X, d.E X (expField A) := rfl
  rw [this]
  exact ContDiffAt.sum fun X _ => contDiffAt_E d X

theorem iteratedDeriv_line_TorusMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    (hG : ContDiffAt ℝ 2 G 0) (B : E) :
    iteratedDeriv 2 (fun t : ℝ => G (t • B)) 0 = iteratedFDeriv ℝ 2 G 0 ![B, B] := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  let g : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ B
  have e1 : (fun t : ℝ => G (t • B)) = G ∘ g := by
    funext t; simp [g, ContinuousLinearMap.toSpanSingleton_apply]
  have hG' : ContDiffAt ℝ (2 : ℕ) G (g 0) := by rw [map_zero]; exact hG
  rw [e1, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at g hG' le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> simp [g]

theorem expMul_smul_one (B : Field (Torus L) (Lie N)) (t : ℝ) :
    HS.expMul (t • B) (1 : Field (Torus L) (SU N)) = expField (t • B) := by
  funext e; simp [HS.expMul, expField]

theorem vHess_one_eq (F : Field (Torus L) (SU N) → ℝ) (B : Field (Torus L) (Lie N)) :
    vHess F 1 B = iteratedDeriv 2 (fun t : ℝ => F (expField (t • B))) 0 := by
  unfold vHess HS.vHess
  simp only [expMul_smul_one]

theorem continuous_rho : Continuous (YMFlow.rho : SU N → ℝ) := by
  unfold YMFlow.rho
  refine continuous_const.sub (Continuous.div_const ?_ _)
  exact Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)

theorem continuous_absSU_hol (p : Plaq (Torus L)) :
    Continuous fun A : Field (Torus L) (Lie N) => absSU (hol (expField A) p) := by
  unfold absSU
  refine Real.continuous_sqrt.comp (continuous_const.mul (continuous_rho.comp ?_))
  unfold hol expField
  have h : ∀ e : Link (Torus L), Continuous fun A : Field (Torus L) (Lie N) => expSU (A e) :=
    fun e => YMFlow.Lib.SUChart.continuous_expSU.comp (continuous_apply e)
  exact (((h _).mul (h _)).mul (h _).inv).mul (h _).inv

theorem rho_one (hN : 2 ≤ N) : YMFlow.rho (1 : SU N) = 0 := by
  unfold YMFlow.rho
  have : ((1 : SU N) : Matrix (Fin N) (Fin N) ℂ).trace = (N : ℂ) := by
    simp [Matrix.trace_one]
  rw [this]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [hN0]

theorem absSU_hol_zero (hN : 2 ≤ N) (p : Plaq (Torus L)) :
    absSU (hol (expField (0 : Field (Torus L) (Lie N))) p) = 0 := by
  have h1 : expField (0 : Field (Torus L) (Lie N)) = 1 := by
    funext e
    apply Subtype.ext
    show NormedSpace.exp ((0 : Lie N).mat) = 1
    exact NormedSpace.exp_zero
  rw [h1]
  simp [hol, absSU, rho_one hN]

theorem tau_pos (d : AdmissibleData N c C Cj L α H) (hc : 0 < c) : 0 < d.τ := by
  have h := d.tau_bounds.1
  have hα : 0 < α := by linarith [d.three_le]
  by_contra hτ
  push Not at hτ
  have : d.τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hτ (Real.rpow_nonneg hα.le _))
      (Real.exp_pos _).le
  linarith

/-- Near `A = 0`, `H(exp A) = Ψ(A) + k`. -/
theorem eventually_H_eq (hN : 2 ≤ N) (hc : 0 < c) (d : AdmissibleData N c C Cj L α H) :
    ∃ k : ℝ, ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)), H (expField A) = psiS d A + k := by
  obtain ⟨k, hk⟩ := d.HS_const
  refine ⟨k, ?_⟩
  have hτ := tau_pos d hc
  have hev : ∀ p : Plaq (Torus L), ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)),
      absSU (hol (expField A) p) < d.τ := by
    intro p
    have hc' := (continuous_absSU_hol (N := N) p).continuousAt (x := 0)
    have h0 : absSU (hol (expField (0 : Field (Torus L) (Lie N))) p) < d.τ := by
      rw [absSU_hol_zero hN]; exact hτ
    exact hc'.eventually (gt_mem_nhds h0)
  filter_upwards [Filter.eventually_all.2 hev] with A hA
  have := hk (expField A) fun p => (hA p).le
  unfold psiS
  linarith

/-- The polarisation of `B ↦ D²G(0)[B,B]` is `D²G(0)[B,C]`. -/
theorem bilinOf_hess {G : Field (Torus L) (Lie N) → ℝ} (hG : ContDiffAt ℝ 2 G 0)
    (B C : Field (Torus L) (Lie N)) :
    bilinOf (fun B => iteratedFDeriv ℝ 2 G 0 ![B, B]) B C = iteratedFDeriv ℝ 2 G 0 ![B, C] := by
  unfold bilinOf
  dsimp only
  have hs : IsSymmSndFDerivAt ℝ G 0 := hG.isSymmSndFDerivAt (by simp)
  set T := iteratedFDeriv ℝ 2 G 0
  have h1 : T ![B + C, B + C] = T ![B, B] + T ![B, C] + T ![C, B] + T ![C, C] := by
    have := YMFlow.Lib.OneStep.map_sum_two T (ι := Fin 2) ![B, C] ![B, C]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this]; ring
  have h2 : T ![C, B] = T ![B, C] := hs.iteratedFDeriv_cons
  rw [h1, h2]; ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped Nat
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem ys_eq (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    {Lc Lf : ℕ+} (s : ℝ) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    torusYs K W H s A B = s⁻¹ ^ 2 * FPhi K (W 0) (s • ((A, B) : EF N Lf Lc)) +
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        s ^ (2 * (h : ℕ) - 2) * FW (W h) (s • ((A, B) : EF N Lf Lc)) -
      FJ K.b H (s • ((A, B) : EF N Lf Lc)) := rfl

theorem contDiffAt_FJ_ray (b : ℕ) (H : HaarChart N) {Lf Lc : ℕ+} (P : EF N Lf Lc) (e : FreeT b Lf)
    (j : ℕ) : ContDiffAt ℝ j (fun σ : ℝ => YMFlow.Lib.Haar.hf H ((σ • P).1 e.1)) 0 := by
  have h : (fun σ : ℝ => YMFlow.Lib.Haar.hf H ((σ • P).1 e.1)) = YMFlow.Lib.Haar.hf H ∘ fun σ : ℝ => σ • P.1 e.1 := rfl
  rw [h]
  have h0 : ContDiffAt ℝ j (YMFlow.Lib.Haar.hf H) ((0 : ℝ) • P.1 e.1) := by
    rw [zero_smul]; exact contDiffAt_logJ H
  exact h0.comp 0 ((contDiff_id.smul contDiff_const).contDiffAt)

theorem sum_W_reindex (Lt : Fin (q + 1) → ℕ → ℝ) (s : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), s ^ j *
        ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
          Lt h (j + 2 - 2 * h) =
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        ∑ j ∈ Finset.range (n + 1), s ^ j *
          (if 2 * (h : ℕ) - 2 ≤ j then Lt h (j - (2 * (h : ℕ) - 2)) else 0) := by
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases h1 : 1 ≤ (h : ℕ)
  · rw [if_pos h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h2 : 2 * (h : ℕ) ≤ j + 2
    · rw [if_pos ⟨h1, h2⟩, if_pos (by omega), show j + 2 - 2 * (h : ℕ) = j - (2 * (h : ℕ) - 2) by omega]
    · rw [if_neg (fun h' => h2 h'.2), if_neg (by omega)]
  · rw [if_neg h1]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h' => h1 h'.1)]; simp

theorem pow_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) {k m : ℕ} (hk : k ≤ m) : x ^ k ≤ (1 + x) ^ m :=
  (pow_le_pow_left₀ hx (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk)

theorem contDiff_tc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {m : ℕ}
    (hF : ContDiffAt ℝ m F 0) : ContDiff ℝ ⊤ (fun P => taylorCoeff m (fun σ => F (σ • P))) := by
  have e : (fun P => taylorCoeff m (fun σ => F (σ • P))) =
      fun P => iteratedFDeriv ℝ m F 0 (fun _ => P) / m ! := funext fun P => YMFlow.Lib.Taylor.taylorCoeff_ray hF
  rw [e]
  exact ((iteratedFDeriv ℝ m F 0).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)).div_const _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ}

theorem natAbs_sub_le_cell (b : ℕ) (hb : 0 < b) (x x' : ℤ) :
    ((x - x').natAbs : ℝ) ≤ b * ((x / (b : ℤ) - x' / (b : ℤ)).natAbs : ℝ) + b := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.mul_ediv_add_emod x (b : ℤ)
  have h2 := Int.mul_ediv_add_emod x' (b : ℤ)
  have h3 := Int.emod_nonneg x hb'.ne'
  have h4 := Int.emod_nonneg x' hb'.ne'
  have h5 := Int.emod_lt_of_pos x hb'
  have h6 := Int.emod_lt_of_pos x' hb'
  have e1 : x - x' = (b : ℤ) * (x / b - x' / b) + (x % b - x' % b) := by linarith
  have hr : |x % (b : ℤ) - x' % b| ≤ b := by rw [abs_le]; constructor <;> linarith
  have key : |x - x'| ≤ (b : ℤ) * |x / (b : ℤ) - x' / b| + b := by
    rw [e1]
    calc |(b : ℤ) * (x / b - x' / b) + (x % b - x' % b)| ≤ |(b : ℤ) * (x / b - x' / b)| + |x % (b : ℤ) - x' % b| :=
          abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_pos hb']; linarith
  have : ((x - x').natAbs : ℤ) ≤ (b : ℤ) * ((x / (b : ℤ) - x' / b).natAbs : ℤ) + b := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs]; exact key
  exact_mod_cast this

theorem pdist_le_cell (b : ℕ) (hb : 0 < b) (x x' : Pt ℤ) :
    (pdist x x' : ℝ) ≤ b * pdist (M2.cellZ b x) (M2.cellZ b x') + b := by
  have h : pdist x x' ≤ b * pdist (M2.cellZ b x) (M2.cellZ b x') + b := by
    unfold pdist
    refine Finset.sup_le fun i _ => ?_
    have hi := Finset.le_sup (f := fun i => CoordAbs.cabs (M2.cellZ b x i - M2.cellZ b x' i)) (Finset.mem_univ i)
    have h1 := natAbs_sub_le_cell b hb (x i) (x' i)
    simp only [CoordAbs.cabs, M2.cellZ] at hi ⊢
    have h2 : ((x i - x' i).natAbs : ℝ) ≤ b * ((Finset.univ.sup fun i =>
        (x i / (b : ℤ) - x' i / (b : ℤ)).natAbs : ℕ) : ℝ) + b := by
      refine h1.trans ?_
      gcongr
    exact_mod_cast h2
  exact_mod_cast h

end YMFlow.Lib.Taylor
