module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.SUChart.SUChart07

/-!
# YMFlow.Lib.Critical.Critical03

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.LaplaceAsymp.CV.Fix`
- `YMFlow.M2.Proofs.CritField.Loc.QTerm`
- `YMFlow.M2.Proofs.LaplaceAsymp.Gauge.Inv`
- `YMFlow.M2.Proofs.CritField.Lat.Fam`
- `YMFlow.M2.Proofs.CritField.Lat.Good`
- `YMFlow.M2.Proofs.CritField.Lat.Main`
- `YMFlow.M2.Proofs.CritField.Lat.Coarse`
- `YMFlow.M2.Proofs.CritField.Lat.Uniq`
- `YMFlow.M2.Proofs.CritField.Lat.Flat`
- `YMFlow.M2.Proofs.CritField.Inst.T`
- `YMFlow.M2.Proofs.CritField.Inst.TMain`
- `YMFlow.M2.Proofs.CritCoeff.Lat.Coeff`
- `YMFlow.M2.Proofs.CritField.Lat.Crit`
- `YMFlow.M2.Proofs.CritField.Lat.Fix`
- `YMFlow.M2.Proofs.CritField.Inst.Geo`
- `YMFlow.M2.Proofs.CritField.Lat.Hess`
- `YMFlow.M2.Proofs.CritField.Lat.Asm`
- `YMFlow.M2.Proofs.CritField.Inst.Z`
- `YMFlow.M2.Proofs.CritField.Inst.ZMain`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

open MeasureTheory Set
variable {N : ℕ} {ε : ℝ}

theorem absSU_one (hN : 1 ≤ N) : absSU (1 : SU N) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [absSU, rho, OneMemClass.coe_one, Matrix.trace_one, Fintype.card_fin]
  simp [hN']

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped Topology Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}

theorem absSU_hol_le (h : SUFacts N c₁) {U : Field ℤ (SU N)} {r : ℝ} (hU : ∀ e, absSU (U e) ≤ r)
    (p : Plaq ℤ) : absSU (hol U p) ≤ 4 * r := by
  unfold hol
  refine (h.mul _ _).trans ?_
  have h1 := h.mul (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2)) (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
  have h2 := h.mul (U (p.1, p.2.1.1)) (U (p.1 + unit p.2.1.1, p.2.1.2))
  rw [h.inv] at h1 ⊢
  linarith [hU (p.1, p.2.1.1), hU (p.1 + unit p.2.1.1, p.2.1.2), hU (p.1 + unit p.2.1.2, p.2.1.1),
    hU (p.1, p.2.1.2)]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The integrand of `I_ε(V)`. -/
def integrandI (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (β : ℝ)
    {Lc : ℕ+} (V : Field (Torus Lc) (SU N)) (U : Field (Torus (K.fineSide Lc)) (SU N)) : ℝ :=
  Real.exp (-(β * torusPhi K (W 0) U V) -
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), β ^ ((1 : ℝ) - h) * (W h).onTorus U)

theorem Ieps_eq_integrandI (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (β ε' : ℝ) {Lc : ℕ+} (V : Field (Torus Lc) (SU N)) :
    Ieps K W β ε' V = ∫ U in regionV K Lc ε', integrandI K W β V U ∂(haarField (K.fineSide Lc)) :=
  rfl

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}
variable {R Rc : Type} [CommRing R] [CommRing Rc]
variable {c : ℝ} {Cj : ℕ → ℝ}

/-- The constants of the terms of the action. -/
def bW (W : LocalTerms N c Cj) (KJ : ℕ → ℝ) (S : Finset (Link ℤ)) (k : ℕ) : ℝ :=
  k.factorial * (cNorm (W.a S) S k).toReal * cFB KJ k ^ k

theorem bW_nonneg (W : LocalTerms N c Cj) {KJ : ℕ → ℝ} (hK : ∀ k, 0 ≤ KJ k) (S : Finset (Link ℤ)) (k : ℕ) :
    0 ≤ bW W KJ S k :=
  mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (pow_nonneg (zero_le_one.trans (one_le_cFB hK k)) k)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {KJ CQ : ℕ → ℝ}

theorem ldist_le_dOrigin {S : Finset (Link ℤ)} {e e' : Link ℤ} (he : e ∈ S) (he' : e' ∈ S) :
    ldist e e' ≤ dOrigin S :=
  (Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2)
    (Finset.mem_product.2 ⟨he, he'⟩ : (e, e') ∈ S ×ˢ S)).trans (le_max_left _ _)

/-- The weights of the terms of the action. -/
def wW (W : LocalTerms N c Cj) (KJ : ℕ → ℝ) (k : ℕ) (S : Finset (Link ℤ)) : ℝ :=
  S.card * (bW W KJ S k * (S.card * Real.exp (c / 2 * dOrigin S)))

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

theorem norm_coord_le {ι : Type} (a : lp (fun _ : ι => Lie N) ∞) (e : ι) : ‖a e‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero a e

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {N : ℕ} {c₁ : ℝ}

/-- Along a finite slice the field `exp(B)V₀` stays in the open ball. -/
theorem slice_ball {Rc : Type} [DecidableEq Rc] (h : SUFacts N c₁) {V₀ : Field Rc (SU N)} {r : ℝ} (hV : ∀ f, absSU (V₀ f) < r)
    {k : ℕ} (es : Fin k → Link Rc) (Xs : Fin k → Lie N) :
    ∀ᶠ t : Fin k → ℝ in 𝓝 0, ∀ f, absSU (expMul (∑ i, t i • atLink (es i) (Xs i)) V₀ f) ≤ r := by
  have h0 : ∀ i, ∀ᶠ t : Fin k → ℝ in 𝓝 0, ‖(∑ j, t j • atLink (es j) (Xs j)) (es i)‖ < r - absSU (V₀ (es i)) := by
    intro i
    have hc : Continuous fun t : Fin k → ℝ => ‖(∑ j, t j • atLink (es j) (Xs j)) (es i)‖ := by
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact (continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const).norm
    refine (hc.tendsto 0).eventually_lt_const ?_
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, norm_zero]
    exact sub_pos.2 (hV _)
  filter_upwards [eventually_all.2 h0] with t ht f
  show absSU (expSU _ * V₀ f) ≤ r
  refine (h.mul _ _).trans ((add_le_add_left (h.exp _) _).trans ?_)
  by_cases hf : ∃ i, es i = f
  · obtain ⟨i, rfl⟩ := hf
    linarith [ht i]
  · have h1 : (∑ j, t j • atLink (es j) (Xs j)) f = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.smul_apply]
      have : atLink (es j) (Xs j) f = 0 := Pi.single_eq_of_ne (fun h' => hf ⟨j, h'.symm⟩) _
      rw [this, smul_zero]
    rw [h1, norm_zero]
    linarith [hV f]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter

/-- Fubini for `Σ_i a_i Σ_j H(i,j) C_j`. -/
theorem tsum_assoc {ι : Type} {a C : ι → ℝ} {H w : ι → ι → ℝ} {S G : ℝ} (ha : Summable fun i => |a i|)
    (hH : ∀ i j, |H i j| ≤ w i j) (hw : ∀ i, Summable (w i) ∧ ∑' j, w i j ≤ S) (hC : ∀ j, |C j| ≤ G) :
    ∑' i, a i * ∑' j, H i j * C j = ∑' j, (∑' i, a i * H i j) * C j := by
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => (abs_nonneg _).trans (hH i j)
  have h1 : ∀ i j, |a i * (H i j * C j)| ≤ |a i| * (w i j * G) := fun i j => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hH i j) (hC j) (abs_nonneg _) (hw0 i j)) (abs_nonneg _)
  have h2 : Summable fun q : ι × ι => |a q.1| * (w q.1 q.2 * G) := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
    · exact summable_empty
    have hG : 0 ≤ G := (abs_nonneg _).trans (hC j₀)
    have q0 : ∀ i j, 0 ≤ |a i| * (w i j * G) := fun i j => mul_nonneg (abs_nonneg _) (mul_nonneg (hw0 i j) hG)
    have q1 : ∀ i, Summable fun j => |a i| * (w i j * G) := fun i => ((hw i).1.mul_right G).mul_left _
    have q2 : ∀ i, ∑' j, |a i| * (w i j * G) ≤ |a i| * (S * G) := fun i => by
      rw [tsum_mul_left, tsum_mul_right]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw i).2 hG) (abs_nonneg _)
    have q3 : Summable fun i => ∑' j, |a i| * (w i j * G) :=
      Summable.of_nonneg_of_le (fun i => tsum_nonneg (q0 i)) q2 (ha.mul_right (S * G))
    exact (summable_prod_of_nonneg (f := fun q : ι × ι => |a q.1| * (w q.1 q.2 * G)) fun q => q0 q.1 q.2).2 ⟨q1, q3⟩
  have h3 : Summable fun q : ι × ι => a q.1 * (H q.1 q.2 * C q.2) :=
    Summable.of_norm_bounded h2 fun q => h1 q.1 q.2
  have h4 := Summable.tsum_comm (f := fun i j => a i * (H i j * C j)) h3
  calc ∑' i, a i * ∑' j, H i j * C j = ∑' i, ∑' j, a i * (H i j * C j) :=
        tsum_congr fun i => tsum_mul_left.symm
    _ = ∑' j, ∑' i, a i * (H i j * C j) := h4.symm
    _ = _ := tsum_congr fun j => by
        rw [← tsum_mul_right]
        exact tsum_congr fun i => (mul_assoc _ _ _).symm

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

theorem W_three (S : Finset (Link ℤ)) : ContDiffAt ℝ 3 (chart (W.a S) S 1) 0 :=
  (W.smooth S 1).of_le (WithTop.coe_le_coe.2 le_top)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁} {Lc Lf : ℕ+}

/-- `Φ(U,V) - Φ(U₀,V)` on a torus. -/
def PsiT (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc Lf : ℕ+) (V : Field (Torus Lc) (SU N))
    (U₀ U : Field (Torus Lf) (SU N)) : ℝ := torusPhi K W0 U V - torusPhi K W0 U₀ V

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁} {W0 : LocalAction N c Cj} {Lc Lf : ℕ+}
  {η CG cM r ρB : ℝ}

theorem iter2_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (a : ℝ) (x : E)
    (m : Fin 2 → E) : iteratedFDeriv ℝ 2 (fun t => f t - a) x m = iteratedFDeriv ℝ 2 f x m := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have : fderiv ℝ (fun t => f t - a) = fderiv ℝ f := funext fun y => fderiv_sub_const a
  rw [this]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter

/-- Switching off the coordinate `i`. -/
def offL {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {KJ CQ : ℕ → ℝ}

theorem wW_summable (W : LocalTerms N c Cj) {KJ : ℕ → ℝ} (hK : ∀ k, 0 ≤ KJ k) (k : ℕ) :
    Summable (wW W KJ k) := by
  have hc := W.c_pos
  obtain ⟨A, hA, hAb⟩ := YMFlow.Lib.Graphs.pow_le_mul_exp (half_pos hc) 2
  have hF : 0 ≤ cFB KJ k ^ k := pow_nonneg (zero_le_one.trans (one_le_cFB hK k)) k
  refine Summable.of_nonneg_of_le (fun S => ?_) (fun S => ?_)
    ((YMFlow.Lib.OneStep.summable_cNorm_weight W k).mul_left (k.factorial * cFB KJ k ^ k * A))
  · exact mul_nonneg (by positivity) (mul_nonneg (bW_nonneg W hK S k) (by positivity))
  · have h1 : (S.card : ℝ) ^ 2 ≤ A * Real.exp (c / 2 * dOrigin S) :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast YMFlow.Lib.Graphs.card_le_dOrigin S) 2) (hAb (dOrigin S))
    have h2 : Real.exp (c * dOrigin S) = Real.exp (c / 2 * dOrigin S) * Real.exp (c / 2 * dOrigin S) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : 0 ≤ bW W KJ S k * Real.exp (c / 2 * dOrigin S) :=
      mul_nonneg (bW_nonneg W hK S k) (Real.exp_pos _).le
    calc wW W KJ k S = (S.card : ℝ) ^ 2 * (bW W KJ S k * Real.exp (c / 2 * dOrigin S)) := by unfold wW; ring
      _ ≤ A * Real.exp (c / 2 * dOrigin S) * (bW W KJ S k * Real.exp (c / 2 * dOrigin S)) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ = _ := by rw [h2]; unfold bW; ring

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory Set
variable {N : ℕ} {ε : ℝ}

theorem measurableEmbedding_extT (b : ℕ) (L : ℕ+) :
    MeasurableEmbedding (YMFlow.Lib.Resolvent.treeExt (N := N) b L) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun U f => U f.1)
    YMFlow.Lib.Graphs.measurable_treeExt ?_ (measurable_pi_lambda _ fun f => measurable_pi_apply f.1) ?_
  · have : range (YMFlow.Lib.Resolvent.treeExt (N := N) b L) = ⋂ e, {U | inTreeT b e → U e = 1} := by
      ext U
      simp only [mem_range, mem_iInter, mem_setOf_eq]
      constructor
      · rintro ⟨x, rfl⟩ e he
        simp [YMFlow.Lib.Resolvent.treeExt, he]
      · intro hU
        refine ⟨fun f => U f.1, funext fun e => ?_⟩
        by_cases he : inTreeT b e
        · simp [YMFlow.Lib.Resolvent.treeExt, he, hU e he]
        · simp [YMFlow.Lib.Resolvent.treeExt, he]
    rw [this]
    refine MeasurableSet.iInter fun e => ?_
    by_cases he : inTreeT b e
    · simp only [he, true_implies]
      exact measurable_pi_apply e (measurableSet_singleton 1)
    · simp [he]
  · intro x
    funext f
    simp [YMFlow.Lib.Resolvent.treeExt, f.2]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

/-- The logarithm of a coarse field. -/
def logC (V : Field Rc (SU N)) : lp (fun _ : Link Rc => Lie N) ∞ := YMFlow.Lib.Resolvent.lpOf fun f => logSU (V f)

omit [DecidableEq R] [CommRing Rc] [CommRing R] in
theorem log_family {ι : Type} (h : SUFacts N c₁) {V : ι → SU N} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < c₁)
    (hV : ∀ i, absSU (V i) ≤ r) :
    ‖(YMFlow.Lib.Resolvent.lpOf fun i => logSU (V i) : lp (fun _ : ι => Lie N) ∞)‖ ≤ 2 * r ∧
      ∀ i, (YMFlow.Lib.Resolvent.lpOf fun i => logSU (V i) : lp (fun _ : ι => Lie N) ∞) i = logSU (V i) ∧ expSU (logSU (V i)) = V i := by
  have hb : ∀ i, ‖logSU (V i)‖ ≤ 2 * r := fun i =>
    (h.norm_log_le ((hV i).trans_lt hr1)).trans (by linarith [hV i])
  exact ⟨YMFlow.Lib.Resolvent.norm_lpOf_le (by linarith) hb, fun i =>
    ⟨YMFlow.Lib.Resolvent.lpOf_apply (YMFlow.Lib.Resolvent.memℓp_of_bound (M := 2 * r) hb) i, h.exp_log ((hV i).trans_lt hr1)⟩⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {N : ℕ} {c₁ : ℝ}

theorem logC_spec {Rc : Type} (h : SUFacts N c₁) {V : Field Rc (SU N)} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < c₁)
    (hV : ∀ i, absSU (V i) ≤ r) :
    ‖logC V‖ ≤ 2 * r ∧ (fun f => expSU (logC V f)) = V ∧ ∀ f, logC V f = logSU (V f) := by
  obtain ⟨h1, h2⟩ := log_family h hr hr1 hV
  exact ⟨h1, funext fun f => (congrArg expSU (h2 f).1).trans (h2 f).2, fun f => (h2 f).1⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}

/-- A pair of lattices. -/
structure Lat (R Rc : Type) [CommRing R] [CommRing Rc] where
  /-- The tree `𝒯`. -/
  tree : Link R → Prop
  /-- The fine link read by the term at `x` at the link `e` of `ℤ⁴`. -/
  rdW : Pt R → Link ℤ → Link R
  /-- The fine link read by `q` at the coarse link `f` at the link `e` of `ℤ⁴`. -/
  rdQ : Link Rc → Link ℤ → Link R
  /-- The distance of fine links. -/
  d : Link R → Link R → ℝ
  pd : YMFlow.Lib.Resolvent.PDist d
  injW : ∀ e x x', rdW x e = rdW x' e → x = x'
  injQ : ∀ e (f f' : Link Rc), f.2 = f'.2 → rdQ f e = rdQ f' e → f = f'
  lipW : ∀ x e e', d (rdW x e) (rdW x e') ≤ ldist e e'
  lipQ : ∀ f e e', d (rdQ f e) (rdQ f e') ≤ ldist e e'

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.Lat

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}
variable {R Rc : Type} [CommRing R] [CommRing Rc]
variable (L : Lat R Rc)

/-- The free links. -/
abbrev Fr : Type := {g : Link R // ¬ L.tree g}

/-- The distance of free links. -/
def dF (e e' : L.Fr) : ℝ := L.d e.1 e'.1

theorem pdF : YMFlow.Lib.Resolvent.PDist L.dF :=
  ⟨fun _ _ => L.pd.nonneg _ _, fun _ => L.pd.self _, fun _ _ => L.pd.symm _ _, fun _ _ _ => L.pd.tri _ _ _⟩

open Classical in
/-- Extension by zero to the tree. -/
def extF {M : Type} [Zero M] (A : L.Fr → M) : Link R → M := fun g => if h : L.tree g then 0 else A ⟨g, h⟩

theorem extF_free {M : Type} [Zero M] (A : L.Fr → M) (e : L.Fr) : L.extF A e.1 = A e := dif_neg e.2

theorem extF_tree {M : Type} [Zero M] (A : L.Fr → M) {g : Link R} (h : L.tree g) : L.extF A g = 0 :=
  dif_pos h

theorem norm_extF_le (A : FE L.Fr (Lie N)) (g : Link R) : ‖L.extF (⇑A) g‖ ≤ ‖A‖ := by
  by_cases h : L.tree g
  · rw [L.extF_tree _ h, norm_zero]; exact norm_nonneg _
  · rw [L.extF_free (⇑A) ⟨g, h⟩]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero A _

variable (N) in
/-- The fine fields `A`, `a` and the coarse field: the parameter space. -/
abbrev YP : Type := FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞

variable (N) in
/-- The triples `(A, (a, B))`. -/
abbrev ZP : Type := FZ L.Fr (L.YP N) (Lie N)

/-- Reading a field on the free links, extended by zero, at finitely many links. -/
def rdF {S : Finset (Link ℤ)} (rd : Link ℤ → Link R) : FE L.Fr (Lie N) →L[ℝ] (S → Lie N) :=
  LinearMap.mkContinuous
    { toFun := fun A e => L.extF (⇑A) (rd e.1)
      map_add' := fun A A' => by
        funext e
        by_cases h : L.tree (rd e.1)
        · simp [L.extF_tree _ h]
        · simp only [Pi.add_apply]
          rw [L.extF_free _ ⟨_, h⟩, L.extF_free _ ⟨_, h⟩, L.extF_free _ ⟨_, h⟩]
          rfl
      map_smul' := fun c A => by
        funext e
        by_cases h : L.tree (rd e.1)
        · simp [L.extF_tree _ h]
        · simp only [Pi.smul_apply, RingHom.id_apply]
          rw [L.extF_free _ ⟨_, h⟩, L.extF_free _ ⟨_, h⟩]
          rfl } 1 fun A => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun e => L.norm_extF_le A _

theorem rdF_apply {S : Finset (Link ℤ)} (rd : Link ℤ → Link R) (A : FE L.Fr (Lie N)) (e : S) :
    L.rdF rd A e = L.extF (⇑A) (rd e.1) := rfl

theorem norm_rdF_apply_le {S : Finset (Link ℤ)} (rd : Link ℤ → Link R) (A : FE L.Fr (Lie N)) :
    ‖(L.rdF rd A : S → Lie N)‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun _ => L.norm_extF_le A _

/-- Reading the pair `(A, a)`. -/
def prS (S : Finset (Link ℤ)) (rd : Link ℤ → Link R) : L.ZP N →L[ℝ] PS N S :=
  ((L.rdF rd).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((L.rdF rd).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem prS_apply (S : Finset (Link ℤ)) (rd : Link ℤ → Link R) (z : L.ZP N) :
    L.prS S rd z = (L.rdF rd z.1, L.rdF rd z.2.1) := rfl

theorem norm_prS_apply_le (S : Finset (Link ℤ)) (rd : Link ℤ → Link R) (z : L.ZP N) :
    ‖L.prS S rd z‖ ≤ ‖z‖ := by
  rw [prS_apply, Prod.norm_mk]
  exact max_le ((L.norm_rdF_apply_le rd _).trans (norm_fst_le z))
    ((L.norm_rdF_apply_le rd _).trans ((norm_fst_le z.2).trans (norm_snd_le z)))

theorem norm_prS_le (S : Finset (Link ℤ)) (rd : Link ℤ → Link R) :
    ‖(L.prS S rd : L.ZP N →L[ℝ] PS N S)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact L.norm_prS_apply_le S rd z

/-- Reading the triple `((A, a), B_f)`. -/
def prQ (S : Finset (Link ℤ)) (f : Link Rc) : L.ZP N →L[ℝ] PS N S × Lie N :=
  (L.prS S (L.rdQ f)).prod ((lp.evalCLM ℝ (fun _ : Link Rc => Lie N) ∞ f).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem prQ_apply (S : Finset (Link ℤ)) (f : Link Rc) (z : L.ZP N) :
    L.prQ S f z = (L.prS S (L.rdQ f) z, z.2.2 f) := rfl

theorem norm_prQ_apply_le (S : Finset (Link ℤ)) (f : Link Rc) (z : L.ZP N) : ‖L.prQ S f z‖ ≤ ‖z‖ := by
  rw [prQ_apply, Prod.norm_mk]
  exact max_le (L.norm_prS_apply_le _ _ z) ((lp.norm_apply_le_norm ENNReal.top_ne_zero _ f).trans
    ((norm_snd_le z.2).trans (norm_snd_le z)))

theorem norm_prQ_le (S : Finset (Link ℤ)) (f : Link Rc) :
    ‖(L.prQ S f : L.ZP N →L[ℝ] PS N S × Lie N)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact L.norm_prQ_apply_le S f z

/-- The field `exp(A)exp(a)`, one on the tree. -/
def UZ (z : L.ZP N) : Field R (SU N) := fun g => expSU (L.extF (⇑z.1) g) * expSU (L.extF (⇑z.2.1) g)

theorem UF_prS {S : Finset (Link ℤ)} (rd : Link ℤ → Link R) (z : L.ZP N) {e : Link ℤ} (he : e ∈ S) :
    UF S (L.prS S rd z) e = L.UZ z (rd e) := UF_mem _ he

open Classical in
/-- The free links among the images of `S`. -/
def frS (S : Finset (Link ℤ)) (rd : Link ℤ → Link R) : Finset L.Fr :=
  (S.image rd).subtype fun g => ¬ L.tree g

theorem mem_frS {S : Finset (Link ℤ)} {rd : Link ℤ → Link R} {e : L.Fr} :
    e ∈ L.frS S rd ↔ ∃ e₁ ∈ S, rd e₁ = e.1 := by
  simp [frS]

theorem card_frS_le (S : Finset (Link ℤ)) (rd : Link ℤ → Link R) : (L.frS S rd).card ≤ S.card := by
  classical
  unfold frS
  rw [Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans Finset.card_image_le

end YMFlow.Lib.Critical.Lat

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {KJ CQ : ℕ → ℝ} {L : Lat R Rc}

/-- The weighted bound of one term. -/
theorem weight_le {ν G : ℝ} (hν : 0 ≤ ν) (hG : 0 ≤ G) (S : Finset (Link ℤ)) (rd : Link ℤ → Link R)
    (hl : ∀ e e', L.d (rd e) (rd e') ≤ ldist e e') (e : L.Fr) [DecidableEq L.Fr]
    [DecidableEq (Link R)] :
    (if e ∈ L.frS S rd then G else 0) * ∑ e' ∈ L.frS S rd, Real.exp (ν * L.dF e e') ≤
      ∑ e₁ ∈ S, if rd e₁ = e.1 then G * (S.card * Real.exp (ν * dOrigin S)) else 0 := by
  have hp : ∀ e₁ ∈ S, 0 ≤ if rd e₁ = e.1 then G * (S.card * Real.exp (ν * dOrigin S)) else 0 := fun e₁ _ => by
    split_ifs
    · positivity
    · exact le_rfl
  by_cases he : e ∈ L.frS S rd
  · obtain ⟨e₁, h1, h2⟩ := L.mem_frS.1 he
    rw [if_pos he]
    refine le_trans ?_ (Finset.single_le_sum hp h1)
    rw [if_pos h2]
    refine mul_le_mul_of_nonneg_left ?_ hG
    calc ∑ e' ∈ L.frS S rd, Real.exp (ν * L.dF e e')
        ≤ ∑ _e' ∈ L.frS S rd, Real.exp (ν * dOrigin S) := by
          refine Finset.sum_le_sum fun e' he' => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hν)
          obtain ⟨e₂, h3, h4⟩ := L.mem_frS.1 he'
          show L.d e.1 e'.1 ≤ _
          rw [← h2, ← h4]
          exact (hl e₁ e₂).trans (by exact_mod_cast ldist_le_dOrigin h1 h3)
      _ = (L.frS S rd).card * Real.exp (ν * dOrigin S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S.card * Real.exp (ν * dOrigin S) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast L.card_frS_le S rd) (Real.exp_pos _).le
  · rw [if_neg he, zero_mul]
    exact Finset.sum_nonneg hp

theorem exp_sum_ge_one (T : LocalFam L.Fr (L.YP N) (Lie N)) [DecidableEq L.Fr] (e : L.Fr) (t : T.J) (ν : ℝ)
    (he : e ∈ T.S t) : 1 ≤ ∑ e' ∈ T.S t, Real.exp (ν * L.dF e e') := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e' => Real.exp (ν * L.dF e e'))
    (fun _ _ => (Real.exp_pos _).le) he)
  show 1 = Real.exp (ν * L.dF e e)
  rw [L.pdF.self, mul_zero, Real.exp_zero]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.Lat

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj}
variable (L : Lat R Rc)

instance instDecFr : DecidableEq L.Fr := Subtype.instDecidableEq

/-- The free coordinates. -/
abbrev FL (N : ℕ) : Type := {p : Link R × LieIdx N // ¬ L.tree p.1}

/-- The link and the index of a free coordinate. -/
def fl (p : L.FL N) : L.Fr × BIdx (Lie N) := (⟨p.1.1, p.2⟩, p.1.2)

/-- The affine slice in the directions `X_i` at `e_i`. -/
def slc {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) : (Fin k → ℝ) →L[ℝ] L.ZP N :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (ιe (L.YP N) (es i) (Xs i))

theorem slc_apply {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) (t : Fin k → ℝ) :
    L.slc es Xs t = ∑ i, t i • ιe (L.YP N) (es i) (Xs i) := by simp [slc]

theorem slc_single {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) (i : Fin k) :
    L.slc es Xs (Pi.single i 1) = ιe (L.YP N) (es i) (Xs i) := by
  rw [slc_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem slc_snd {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) (t : Fin k → ℝ) : (L.slc es Xs t).2 = 0 := by
  rw [slc_apply, Prod.snd_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [ιe_apply]

theorem slc_fst_apply {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) (t : Fin k → ℝ) (e : L.Fr) :
    (L.slc es Xs t).1 e = (∑ i, t i • atLink (es i).1 (Xs i) : Field R (Lie N)) e.1 := by
  rw [slc_apply, Prod.fst_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show t i • (lp.single ∞ (es i) (Xs i) : FE L.Fr (Lie N)) e = t i • (atLink (es i).1 (Xs i) : Field R (Lie N)) e.1
  congr 1
  by_cases h : e = es i
  · subst h; rw [lp.single_apply_self, atLink, Pi.single_eq_same]
  · rw [lp.single_apply_ne (E := fun _ : L.Fr => Lie N) ∞ _ _ h, atLink,
      Pi.single_eq_of_ne fun h' => h (Subtype.ext h')]

theorem slc_off {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) (t : Fin k → ℝ) {e : L.Fr}
    (he : e ∉ Finset.univ.image es) : (L.slc es Xs t).1 e = 0 := by
  rw [slc_fst_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  show t i • (atLink (es i).1 (Xs i) : Field R (Lie N)) e.1 = 0
  rw [atLink, Pi.single_eq_of_ne fun h => he (Finset.mem_image.2 ⟨i, Finset.mem_univ i, (Subtype.ext h).symm⟩),
    smul_zero]

theorem sum_atLink_tree {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) (t : Fin k → ℝ) {g : Link R}
    (hg : L.tree g) : (∑ i, t i • atLink (es i).1 (Xs i) : Field R (Lie N)) g = 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  show t i • (atLink (es i).1 (Xs i) : Field R (Lie N)) g = 0
  have hne : g ≠ (es i).1 := fun h => (es i).2 (by rw [← h]; exact hg)
  rw [atLink, Pi.single_eq_of_ne hne, smul_zero]

omit [DecidableEq R] in
theorem UZ_free (z : L.ZP N) (e : L.Fr) : L.UZ z e.1 = expSU (z.1 e) * expSU (z.2.1 e) := by
  unfold UZ
  rw [L.extF_free, L.extF_free]

end YMFlow.Lib.Critical.Lat

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

/-- The row sums of `exp(-l d)` on the free links are bounded by `Sd l`. -/
def ExpRows (L : Lat R Rc) (Sd : ℝ → ℝ) : Prop :=
  ∀ l, 0 < l → 0 ≤ Sd l ∧ ∀ e : L.Fr, Summable (fun e' => Real.exp (-(l * L.dF e e'))) ∧
    ∑' e', Real.exp (-(l * L.dF e e')) ≤ Sd l

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.Lat

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}
variable {L : Lat R Rc} {η CG cM : ℝ} {M Γ : L.Fr → L.Fr → ℝ}

variable (N) in
/-- `(A,B) ↦ (A,(0,B))`. -/
def emb (L : Lat R Rc) :
    FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞ →L[ℝ] L.ZP N :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

variable (N) in
/-- `(a,B) ↦ (0,(a,B))`. -/
def embU (L : Lat R Rc) :
    FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞ →L[ℝ] L.ZP N := ContinuousLinearMap.inr ℝ _ _

end YMFlow.Lib.Critical.Lat

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}
variable {L : Lat R Rc} {η CG cM : ℝ} {M Γ : L.Fr → L.Fr → ℝ}

omit [DecidableEq R] in
theorem emb_apply (z : FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞) : L.emb N z = (z.1, (0, z.2)) := rfl

omit [DecidableEq R] in
theorem norm_emb (z : FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞) : ‖L.emb N z‖ = ‖z‖ := by
  rw [emb_apply, Prod.norm_mk, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg z.2)]
  rfl

omit [DecidableEq R] in
theorem norm_embU (z : FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞) : ‖L.embU N z‖ = ‖z‖ := by
  show ‖((0 : FE L.Fr (Lie N)), z)‖ = _
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg z)]

omit [DecidableEq R] in
theorem emb_mem {z : FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞} {ρ : ℝ} (hz : z ∈ Metric.ball 0 ρ) :
    L.emb N z ∈ Metric.ball 0 ρ := by
  rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_emb]

omit [DecidableEq R] in
theorem embU_mem {z : FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞} {ρ : ℝ} (hz : z ∈ Metric.ball 0 ρ) :
    L.embU N z ∈ Metric.ball 0 ρ := by
  rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_embU]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

variable {s : ℕ+}

/-- The link distance on `ℤ⁴` is a distance. -/
theorem pd_int : YMFlow.Lib.Resolvent.PDist fun e e' : Link ℤ => (ldist e e' : ℝ) :=
  ⟨fun _ _ => Nat.cast_nonneg _, fun e => by exact_mod_cast YMFlow.Lib.LatticeSym.pdist_self' e.1,
    fun e e' => by exact_mod_cast ldist_comm e e', fun e e' e'' => by exact_mod_cast pdist_triangle e.1 e'.1 e''.1⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

/-- The lattice `ℤ⁴`. -/
def latZ (b : ℕ) (hb : 0 < b) : Lat ℤ ℤ where
  tree := inTree b
  rdW x e := (e.1 + x, e.2)
  rdQ f e := (e.1 + coarseZ b f.1, e.2)
  d e e' := ldist e e'
  pd := pd_int
  injW e x x' h := add_left_cancel (congrArg Prod.fst h)
  injQ e f f' h2 h := by
    have h1 := add_left_cancel (congrArg Prod.fst h)
    refine Prod.ext (funext fun i => ?_) h2
    have h3 := congrFun h1 i
    simp only [coarseZ] at h3
    exact mul_left_cancel₀ (by exact_mod_cast hb.ne') h3
  lipW x e e' := le_of_eq (by simp [ldist, pdist])
  lipQ f e e' := le_of_eq (by simp [ldist, pdist])

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

/-- The critical points in the region of radius `r`. -/
def LCrit (L : Lat R Rc) (Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ) (r : ℝ)
    (V : Field Rc (SU N)) (U : Field R (SU N)) : Prop :=
  ((∀ e, L.tree e → U e = 1) ∧ ∀ e, ¬ L.tree e → absSU (U e) ≤ r) ∧
    ∀ e, ¬ L.tree e → ∀ X : Lie N, HasDerivAt (fun s : ℝ => Ψ V U (expMul (s • atLink e X) U)) 0 0

/-- The logarithm of a fine field, on the free links. -/
def logF (L : Lat R Rc) (U : Field R (SU N)) : FE L.Fr (Lie N) := YMFlow.Lib.Resolvent.lpOf fun e => logSU (U e.1)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.Lat

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

/-- The free coordinates as pairs. -/
def flE (L : Lat R Rc) (N : ℕ) : L.FL N ≃ L.Fr × BIdx (Lie N) where
  toFun := L.fl
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end YMFlow.Lib.Critical.Lat

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

omit [DecidableEq R] in
/-- Row sums over the free coordinates. -/
theorem FL_rows (L : Lat R Rc) {Sd : ℝ → ℝ} (hS : ExpRows L Sd) {l : ℝ} (hl : 0 < l) (p : L.FL N) :
    Summable (fun p' : L.FL N => Real.exp (-(l * L.d p.1.1 p'.1.1))) ∧
      ∑' p' : L.FL N, Real.exp (-(l * L.d p.1.1 p'.1.1)) ≤ Fintype.card (BIdx (Lie N)) * Sd l := by
  obtain ⟨-, h1⟩ := hS l hl
  obtain ⟨s1, s2⟩ := h1 (L.fl p).1
  set g : L.Fr × BIdx (Lie N) → ℝ := fun q => Real.exp (-(l * L.dF (L.fl p).1 q.1))
  have g1 : Summable g := (summable_prod_of_nonneg fun q => (Real.exp_pos _).le).2
    ⟨fun e => (hasSum_fintype _).summable, by
      simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
      exact s1.mul_left _⟩
  refine ⟨((L.flE N).summable_iff (f := g)).2 g1, ?_⟩
  refine (le_of_eq ((L.flE N).tsum_eq g)).trans ?_
  rw [g1.tsum_prod]
  simp only [g, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left s2 (Nat.cast_nonneg _)

/-- The second derivative in the coordinates `exp(A)U`. -/
def lcH (L : Lat R Rc) (Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ) (V : Field Rc (SU N))
    (U : Field R (SU N)) (p p' : L.FL N) : ℝ :=
  dirDeriv (fun A => Ψ V U (expMul A U)) 0 ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2]

/-- The second derivative in the coordinates `exp(A)`. -/
def leH (L : Lat R Rc) (Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ) (V : Field Rc (SU N))
    (A₀ : Field R (Lie N)) (p p' : L.FL N) : ℝ :=
  dirDeriv (fun A => Ψ V (expField A₀) (expField A)) A₀ ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2]

/-- Extension by zero as a continuous linear map of bounded fields. -/
def extL (L : Lat R Rc) : FE L.Fr (Lie N) →L[ℝ] lp (fun _ : Link R => Lie N) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun A => ⟨L.extF (⇑A), YMFlow.Lib.Resolvent.memℓp_of_bound (L.norm_extF_le A)⟩
      map_add' := fun A A' => by
        ext1; funext g
        show L.extF (⇑(A + A')) g = L.extF (⇑A) g + L.extF (⇑A') g
        by_cases hg : L.tree g
        · simp [L.extF_tree _ hg]
        · rw [L.extF_free _ ⟨g, hg⟩, L.extF_free _ ⟨g, hg⟩, L.extF_free _ ⟨g, hg⟩]; rfl
      map_smul' := fun a A => by
        ext1; funext g
        show L.extF (⇑(a • A)) g = a • L.extF (⇑A) g
        by_cases hg : L.tree g
        · simp [L.extF_tree _ hg]
        · rw [L.extF_free _ ⟨g, hg⟩, L.extF_free _ ⟨g, hg⟩]; rfl } 1 fun A => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg A) (L.norm_extF_le A)

omit [DecidableEq R] in
theorem extL_apply (L : Lat R Rc) (A : FE L.Fr (Lie N)) (g : Link R) : extL L A g = L.extF (⇑A) g := rfl

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {L : Lat R Rc}

variable (N) in
/-- `A ↦ (A,0)`. -/
def jA (L : Lat R Rc) : FE L.Fr (Lie N) →L[ℝ] L.ZP N := ContinuousLinearMap.inl ℝ _ _

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁}

/-- The lattice `ℤ⁴` of the construction. -/
abbrev LZ (K : Construction N ε) : Lat ℤ ℤ := latZ K.b (YMFlow.Lib.Misc.K_b_pos K)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁} {W0 : LocalAction N c Cj}
  {η CG cM r ρB : ℝ} {M Γ : (LZ K).Fr → (LZ K).Fr → ℝ}

theorem isCriticalZ_iff (V U : Field ℤ (SU N)) :
    IsCriticalZ K W0 r V U ↔ LCrit (LZ K) (PhiDiffZ K W0) r V U :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj}
variable {h : SUFacts N c₁} {L : Lat R Rc}

/-- A smooth curve `log(exp A(s) exp a(s) exp(-a₀) exp(-A₀))`. -/
theorem lam_curve (h : SUFacts N c₁) {p₀ : Lie N × Lie N} (h0 : ‖p₀‖ < c₁ / 4) {p : ℝ → Lie N × Lie N}
    (hp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p 0) (hp0 : ‖p 0‖ < c₁ / 4) :
    DifferentiableAt ℝ (fun s => h.lam p₀ (p s)) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), expSU (h.lam p₀ (p s)) * (expSU p₀.1 * expSU p₀.2) = expSU (p s).1 * expSU (p s).2 := by
  constructor
  · have h1 := h.lam_smooth (q := (p₀, p 0)) (by rw [Prod.norm_mk]; exact max_lt h0 hp0)
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => (p₀, p s)) 0 := contDiffAt_const.prodMk hp
    exact (h1.comp (0 : ℝ) h2).differentiableAt (by simp)
  · filter_upwards [hp.continuousAt.norm.eventually_lt_const hp0] with s hs
    exact h.exp_lam h0 hs

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped Topology Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}

theorem absSU_UF_le (h : SUFacts N c₁) {S : Finset (Link ℤ)} (p : PS N S) (e : Link ℤ) :
    absSU (UF S p e) ≤ 2 * ‖p‖ := by
  by_cases he : e ∈ S
  · rw [UF_mem p he]
    have h1 := norm_pair_apply_le p ⟨e, he⟩
    rw [Prod.norm_mk] at h1
    have h2 := (h.exp (p.1 ⟨e, he⟩)).trans ((le_max_left _ _).trans h1)
    have h3 := (h.exp (p.2 ⟨e, he⟩)).trans ((le_max_right _ _).trans h1)
    linarith [h.mul (expSU (p.1 ⟨e, he⟩)) (expSU (p.2 ⟨e, he⟩))]
  · rw [UF_not_mem p he, ← YMFlow.Lib.SUChart.expSU_zero']
    have := h.exp 0
    rw [norm_zero] at this
    linarith [norm_nonneg p]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.Lat

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj}
variable (L : Lat R Rc)

omit [DecidableEq R] in
theorem UZ_tree (z : L.ZP N) {g : Link R} (hg : L.tree g) : L.UZ z g = 1 := by
  unfold UZ
  rw [L.extF_tree _ hg, L.extF_tree _ hg, YMFlow.Lib.SUChart.expSU_zero', one_mul]

/-- The slice in the chart `exp(A)U`. -/
theorem UZ_slcU {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) (t : Fin k → ℝ) (a : FE L.Fr (Lie N))
    (B : lp (fun _ : Link Rc => Lie N) ∞) :
    L.UZ ((0, (a, B)) + L.slc es Xs t) = expMul (∑ i, t i • atLink (es i).1 (Xs i)) (L.UZ (0, (a, B))) := by
  funext g
  have h2 : ((0, (a, B)) + L.slc es Xs t : L.ZP N).2 = (a, B) := by rw [Prod.snd_add, slc_snd, add_zero]
  have h1 : ((0, (a, B)) + L.slc es Xs t : L.ZP N).1 = (L.slc es Xs t).1 := by rw [Prod.fst_add, zero_add]
  unfold expMul
  by_cases hg : L.tree g
  · rw [L.UZ_tree _ hg, L.UZ_tree _ hg, L.sum_atLink_tree es Xs t hg, YMFlow.Lib.SUChart.expSU_zero', one_mul]
  · have e1 := L.UZ_free ((0, (a, B)) + L.slc es Xs t) ⟨g, hg⟩
    have e2 := L.UZ_free ((0, (a, B)) : L.ZP N) ⟨g, hg⟩
    have e3 : ((0, (a, B)) : L.ZP N).1 ⟨g, hg⟩ = 0 := rfl
    rw [h1, h2, slc_fst_apply] at e1
    rw [e3, YMFlow.Lib.SUChart.expSU_zero', one_mul] at e2
    rw [e1, e2]

/-- The slice in the chart `exp(A)`. -/
theorem UZ_slcE {k : ℕ} (es : Fin k → L.Fr) (Xs : Fin k → Lie N) (t : Fin k → ℝ) (a : FE L.Fr (Lie N))
    (B : lp (fun _ : Link Rc => Lie N) ∞) :
    L.UZ ((a, (0, B)) + L.slc es Xs t) = expField (L.extF (⇑a) + ∑ i, t i • atLink (es i).1 (Xs i)) := by
  funext g
  have h2 : ((a, (0, B)) + L.slc es Xs t : L.ZP N).2 = (0, B) := by rw [Prod.snd_add, slc_snd, add_zero]
  unfold expField
  by_cases hg : L.tree g
  · rw [L.UZ_tree _ hg, Pi.add_apply, L.sum_atLink_tree es Xs t hg, L.extF_tree _ hg, add_zero, YMFlow.Lib.SUChart.expSU_zero']
  · have e1 := L.UZ_free ((a, (0, B)) + L.slc es Xs t) ⟨g, hg⟩
    have e3 : ((0 : FE L.Fr (Lie N)), B).1 ⟨g, hg⟩ = 0 := rfl
    rw [h2, e3, YMFlow.Lib.SUChart.expSU_zero', mul_one, Prod.fst_add, lp.coeFn_add, Pi.add_apply, slc_fst_apply] at e1
    rw [e1, Pi.add_apply, L.extF_free _ ⟨g, hg⟩]

end YMFlow.Lib.Critical.Lat
