module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Real.Pi.Bounds
public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Torus.Torus02

/-!
# YMFlow.Lib.Torus.Torus03

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.LiftAll.Bound`
- `YMFlow.M2.Proofs.Vertices.Poly`
- `YMFlow.M3.Proofs.Spin.Four`
- `YMFlow.M2.Proofs.HeatOps.Lifts`
- `YMFlow.M2.Proofs.Image.Torus`
- `YMFlow.M2.Proofs.LaplaceAsymp.CumSum`
- `YMFlow.M2.Proofs.MaxwellSymbol.Per`
- `YMFlow.M2.Proofs.Vertices.TorusEval`
- `YMFlow.M2.Proofs.Vertices.TorusSum`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow Matrix

theorem mnorm_symbolK0_le (q : Dir → ℝ) : mnorm (symbolK0 q) ≤ 3 * hsq q := by
  have h0 : 0 ≤ hsq q := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  refine YMFlow.Lib.Misc.mnorm_le (by positivity) fun i j => ?_
  simp only [symbolK0, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  refine (norm_sub_le _ _).trans ?_
  have e1 : ‖((hsq q : ℂ) • (1 : Matrix Dir Dir ℂ)) i j‖ ≤ hsq q := by
    by_cases h : i = j
    · simp [h, abs_of_nonneg h0]
    · simp [h, h0]
  have e2 : ‖hvec q i * star (hvec q j)‖ ≤ hsq q := by
    rw [norm_mul, norm_star]; exact YMFlow.Lib.Misc.norm_hvec_mul_le q i j
  simp only [Matrix.smul_apply] at e1
  linarith

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem iteratedFDeriv_comp_clm_of_contDiffAt (g : E → F) (L : G →L[ℝ] E) {x : G} {d : ℕ}
    (hg : ContDiffAt ℝ d g (L x)) :
    iteratedFDeriv ℝ d (g ∘ L) x =
      (iteratedFDeriv ℝ d g (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (fun h => by simp at h)
  obtain ⟨v, hvu, hvo, hxv⟩ := mem_nhds_iff.mp hu
  have hgv := hgu.mono hvu
  have hpo : IsOpen (L ⁻¹' v) := hvo.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right hgv hvo.uniqueDiffOn hpo.uniqueDiffOn hxv le_rfl
  rwa [iteratedFDerivWithin_of_isOpen d hpo (show x ∈ L ⁻¹' v from hxv),
    iteratedFDerivWithin_of_isOpen d hvo hxv] at h1

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- The expansion of a multilinear map at the diagonal in the basis `δ_k u_α`. -/
theorem multilinear_diag_expand {d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d => X → Lie N) ℝ) (V : X → Lie N) :
    M (fun _ => V) = ∑ s : Fin d → X × LieIdx N,
      M (fun i => Pi.single (s i).1 (lieBasis N (s i).2)) *
        ∏ i, inner ℝ (lieBasis N (s i).2) (V (s i).1) := by
  have hV : V = ∑ p : X × LieIdx N,
      inner ℝ (lieBasis N p.2) (V p.1) • Pi.single p.1 (lieBasis N p.2) := by
    funext k
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact ((lieBasis N).sum_repr' (V k)).symm
  conv_lhs => rw [hV]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X]
variable {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co]

/-- The Taylor kernel is the coefficient of the derivative of order `d` at `0`. -/
theorem taylorKernel_eq_deriv (g : (Fi ⊕ Co → Lie N) → ℝ) {d : ℕ} (hg : ContDiffAt ℝ d g 0)
    (s : Fin d → MSlot Fi Co N) :
    taylorKernel g d s = (d.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ d g 0 (fun i => Pi.single (s i).1 (lieBasis N (s i).2)) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fi ⊕ Co → Lie N) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (Pi.single (s i).1 (lieBasis N (s i).2))
  have hL : (fun t : Fin d → ℝ => g (∑ i, t i • Pi.single (s i).1 (lieBasis N (s i).2))) = g ∘ L := by
    funext t; simp [L]
  have hL0 : L 0 = 0 := map_zero L
  unfold taylorKernel
  rw [hL, iteratedFDeriv_comp_clm_of_contDiffAt g L (by rw [hL0]; exact hg), hL0,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  simp [L, Pi.single_apply]

omit [DecidableEq Fi] [DecidableEq Co] in
/-- The Taylor coefficient along a ray is the derivative at the diagonal. -/
theorem taylorCoeff_ray (g : (Fi ⊕ Co → Lie N) → ℝ) {d : ℕ} (hg : ContDiffAt ℝ d g 0)
    (V : Fi ⊕ Co → Lie N) :
    taylorCoeff d (fun s => g (s • V)) = (d.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ d g 0 (fun _ => V) := by
  let L : ℝ →L[ℝ] (Fi ⊕ Co → Lie N) := (ContinuousLinearMap.id ℝ ℝ).smulRight V
  have hL : (fun s : ℝ => g (s • V)) = g ∘ L := by funext t; simp [L]
  have hL0 : L 0 = 0 := map_zero L
  unfold taylorCoeff
  rw [iteratedDeriv_eq_iteratedFDeriv, hL,
    iteratedFDeriv_comp_clm_of_contDiffAt g L (by rw [hL0]; exact hg), hL0, div_eq_mul_inv, mul_comm,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  simp [L]

/-- **The Taylor polynomial lemma**: the coefficient of `s^d` of `g(sV)` is the value at `V` of the
Taylor kernel of degree `d`. -/
theorem taylorCoeff_eq_kernEvalT (g : (Fi ⊕ Co → Lie N) → ℝ) {d : ℕ} (hg : ContDiffAt ℝ d g 0)
    (V : Fi ⊕ Co → Lie N) :
    taylorCoeff d (fun s => g (s • V)) = YMFlow.M2.kernEvalT (taylorKernel g d) V := by
  rw [taylorCoeff_ray g hg, multilinear_diag_expand, Finset.mul_sum]
  unfold YMFlow.M2.kernEvalT
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [taylorKernel_eq_deriv g hg, mul_assoc]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

/-- `R_q(x) = e^{ix} - Σ_{n<q} (ix)^n/n!`. -/
def Rq (q : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * x) - ∑ n ∈ Finset.range q, (Complex.I * x) ^ n / (n.factorial : ℂ)

theorem hasDerivAt_partialExp (q : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ n ∈ Finset.range (q + 1), (Complex.I * y) ^ n / (n.factorial : ℂ))
      (Complex.I * ∑ n ∈ Finset.range q, (Complex.I * x) ^ n / (n.factorial : ℂ)) x := by
  induction q with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const _ _
  | succ q ih =>
    have h1 : HasDerivAt (fun y : ℝ => (Complex.I * y) ^ (q + 1) / ((q + 1).factorial : ℂ))
        (Complex.I * ((Complex.I * x) ^ q / (q.factorial : ℂ))) x := by
      have := ((((hasDerivAt_id x).ofReal_comp).const_mul Complex.I).pow (q + 1)).div_const
        ((q + 1).factorial : ℂ)
      refine this.congr_deriv ?_
      have hf : ((q + 1).factorial : ℂ) = ((q : ℂ) + 1) * q.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have hq : ((q : ℂ) + 1) ≠ 0 := by norm_cast
      have hq' : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
      simp only [id, Nat.add_sub_cancel, Complex.ofReal_one, mul_one, hf]
      push_cast
      field_simp
    have e1 : (fun y : ℝ => ∑ n ∈ Finset.range (q + 1 + 1), (Complex.I * y) ^ n / (n.factorial : ℂ)) =
        fun y : ℝ => (∑ n ∈ Finset.range (q + 1), (Complex.I * y) ^ n / (n.factorial : ℂ)) +
          (Complex.I * y) ^ (q + 1) / ((q + 1).factorial : ℂ) :=
      funext fun y => Finset.sum_range_succ _ _
    rw [e1]
    refine (ih.add h1).congr_deriv ?_
    rw [Finset.sum_range_succ, mul_add]

theorem hasDerivAt_Rq (q : ℕ) (x : ℝ) : HasDerivAt (Rq (q + 1)) (Complex.I * Rq q x) x := by
  have h1 : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * y))
      (Complex.exp (Complex.I * x) * (Complex.I * 1)) x :=
    (((hasDerivAt_id x).ofReal_comp).const_mul Complex.I).cexp
  refine (h1.sub (hasDerivAt_partialExp q x)).congr_deriv ?_
  simp only [Rq]
  ring

theorem abs_le_of_mem_uIcc {x y : ℝ} (hy : y ∈ Set.uIcc 0 x) : |y| ≤ |x| := by
  rcases Set.mem_uIcc.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_le.2 ⟨by linarith [neg_abs_le x, le_abs_self x, abs_nonneg x],
      by linarith [neg_abs_le x, le_abs_self x, abs_nonneg x]⟩

theorem norm_Rq_le (q : ℕ) (x : ℝ) : ‖Rq q x‖ ≤ |x| ^ q := by
  induction q generalizing x with
  | zero => simp [Rq, Complex.norm_exp_I_mul_ofReal]
  | succ q ih =>
    have h0 : Rq (q + 1) 0 = 0 := by
      simp [Rq, Finset.sum_range_succ']
    have hb : ∀ y ∈ Set.uIcc 0 x, ‖Complex.I * Rq q y‖ ≤ |x| ^ q := by
      intro y hy
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (ih y).trans (pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_mem_uIcc hy) q)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Rq (q + 1))
      (fun y _ => (hasDerivAt_Rq q y).hasDerivWithinAt) hb (convex_uIcc 0 x) Set.left_mem_uIcc
      Set.right_mem_uIcc
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    rw [pow_succ]
    exact this

/-- `k ↦ k·d`. -/
def Ld (d : Dir → ℝ) : (Dir → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun k => ∑ a, k a * d a
      map_add' := fun k k' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r k => by simp [Finset.mul_sum, mul_assoc] }

theorem Ld_apply (d k : Dir → ℝ) : Ld d k = ∑ a, k a * d a := rfl

theorem norm_Ld_le (d : Dir → ℝ) : ‖Ld d‖ ≤ 4 * ‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
  rw [Ld_apply]
  calc ‖∑ a, k a * d a‖ ≤ ∑ a, ‖k a * d a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Dir, ‖d‖ * ‖k‖ := Finset.sum_le_sum fun a _ => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul (norm_le_pi_norm d a) (norm_le_pi_norm k a) (norm_nonneg _) (norm_nonneg _)
    _ = 4 * ‖d‖ * ‖k‖ := by simp; ring

/-- `x ↦ e^{-ix}z`. -/
def ph (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-(Complex.I * x)) * z

theorem norm_ph (z : ℂ) (x : ℝ) : ‖ph z x‖ = ‖z‖ := by
  rw [ph, norm_mul, show -(Complex.I * x) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, one_mul]

theorem hasDerivAt_ph (z : ℂ) (x : ℝ) : HasDerivAt (ph z) (-Complex.I * ph z x) x := by
  have := ((((hasDerivAt_id x).ofReal_comp).const_mul Complex.I).neg.cexp).mul_const z
  refine this.congr_deriv ?_
  simp only [ph, id, Pi.neg_apply, Complex.ofReal_one]
  ring

theorem contDiff_ph (z : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ph z) := by
  unfold ph
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).neg.cexp).mul contDiff_const

theorem iteratedDeriv_ph (z : ℂ) (m : ℕ) :
    iteratedDeriv m (ph z) = fun x => (-Complex.I) ^ m * ph z x := by
  induction m with
  | zero => funext x; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [((hasDerivAt_ph z x).const_mul ((-Complex.I) ^ m)).deriv]
    ring

theorem iteratedFDeriv_term (z : ℂ) (d : Dir → ℝ) (m : ℕ) (k : Dir → ℝ) (v : Fin m → Dir → ℝ) :
    iteratedFDeriv ℝ m (fun k => ph z (Ld d k)) k v =
      (∏ j, (Ld d (v j) : ℂ)) * ((-Complex.I) ^ m * ph z (Ld d k)) := by
  have h := (Ld d).iteratedFDeriv_comp_right (contDiff_ph z) k (YMFlow.Lib.Taylor.le_smooth m)
  rw [show (fun k => ph z (Ld d k)) = ph z ∘ Ld d from rfl, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedDeriv_ph, Complex.real_smul]
  push_cast
  ring

theorem norm_iteratedFDeriv_term_le (z : ℂ) (d : Dir → ℝ) (m : ℕ) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (fun k => ph z (Ld d k)) k‖ ≤ ‖z‖ * (4 * ‖d‖) ^ m := by
  have h := (Ld d).iteratedFDeriv_comp_right (contDiff_ph z) k (YMFlow.Lib.Taylor.le_smooth m)
  rw [show (fun k => ph z (Ld d k)) = ph z ∘ Ld d from rfl, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_ph, norm_mul, norm_pow, norm_neg,
    Complex.norm_I, one_pow, one_mul, norm_ph, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_Ld_le d) m) (norm_nonneg _)

/-- `g(k) = Σ_i e^{-ik·d_i} c_i`. -/
def gS {ι : Type*} (c : ι → ℂ) (d : ι → Dir → ℝ) (k : Dir → ℝ) : ℂ := ∑' i, ph (c i) (Ld (d i) k)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {ι : Type*}

theorem summable_w (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (M : ℕ) : Summable fun i => ‖c i‖ * (4 * ‖d i‖) ^ M :=
  ((hc M).mul_left (4 ^ M)).congr fun i => by ring

theorem summable_iteratedFDeriv_term (c : ι → ℂ) (d : ι → Dir → ℝ)
    (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M) (m : ℕ) (k : Dir → ℝ) :
    Summable fun i => iteratedFDeriv ℝ m (fun k => ph (c i) (Ld (d i) k)) k :=
  Summable.of_norm_bounded (summable_w c d hc m) fun _ => norm_iteratedFDeriv_term_le _ _ _ _

theorem iteratedFDeriv_gS (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (m : ℕ) (k : Dir → ℝ) :
    iteratedFDeriv ℝ m (gS c d) k = ∑' i, iteratedFDeriv ℝ m (fun k => ph (c i) (Ld (d i) k)) k := by
  have h := iteratedFDeriv_tsum_apply (N := ⊤) (f := fun i k => ph (c i) (Ld (d i) k))
    (fun i => (contDiff_ph (c i)).comp (Ld (d i)).contDiff) (fun j _ => summable_w c d hc j)
    (fun j i x _ => norm_iteratedFDeriv_term_le (c i) (d i) j x) (le_top : (m : ℕ∞) ≤ ⊤) k
  exact h

theorem iteratedFDeriv_gS_apply (c : ι → ℂ) (d : ι → Dir → ℝ)
    (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M) (m : ℕ) (k : Dir → ℝ) (v : Fin m → Dir → ℝ) :
    iteratedFDeriv ℝ m (gS c d) k v =
      ∑' i, (∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * ph (c i) (Ld (d i) k)) := by
  rw [iteratedFDeriv_gS c d hc, ContinuousMultilinearMap.tsum_eval (summable_iteratedFDeriv_term c d hc m k)]
  simp only [iteratedFDeriv_term]

theorem contDiff_gS (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gS c d) :=
  contDiff_tsum (fun i => (contDiff_ph (c i)).comp (Ld (d i)).contDiff) (fun j _ => summable_w c d hc j)
    (fun j i x _ => norm_iteratedFDeriv_term_le (c i) (d i) j x)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The lift of a torus link translated by `L v`. -/
def lk {L : ℕ+} (f : Link (Torus L)) (v : Pt ℤ) : Link ℤ := (liftPt f.1 + (L : ℤ) • v, f.2)

theorem exists_lk {L : ℕ+} (e : Link ℤ) : ∃ v, e = lk (projLink L e) v := by
  refine ⟨fun k => (e.1 k - liftPt (projLink L e).1 k) / (L : ℤ), ?_⟩
  obtain ⟨y, i⟩ := e
  have hy : ∀ k, (L : ℤ) ∣ y k - liftPt (proj L y) k := by
    intro k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [liftPt, proj]
  refine Prod.ext ?_ rfl
  funext k
  simp only [lk, projLink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (hy k)]
  ring

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow MeasureTheory
variable {N : ℕ} {ε : ℝ}

/-- The representative of least absolute value of a point of a torus. -/
def lft {L : ℕ+} (x : Pt (Torus L)) : Pt ℤ := fun k => (x k).valMinAbs

theorem proj_lft {L : ℕ+} (x : Pt (Torus L)) : proj L (lft x) = x := by
  funext k
  simp [proj, lft, ZMod.coe_valMinAbs]

theorem lft_proj {L : ℕ+} (z : Pt ℤ) (hz : ∀ k, 2 * (z k).natAbs < (L : ℕ)) :
    lft (proj L z) = z := by
  funext k
  refine (ZMod.valMinAbs_spec ((z k : ZMod L)) (z k)).2 ⟨rfl, ?_⟩
  have := hz k
  constructor <;> omega

theorem proj_neg {L : ℕ+} (z : Pt ℤ) : proj L (-z) = -proj L z := by
  funext k; simp [proj]

theorem natAbs_unit_le (j k : Dir) : ((unit j : Pt ℤ) k).natAbs ≤ 1 := by
  by_cases h : k = j
  · subst h; simp [unit]
  · simp [unit, h]

theorem natAbs_add_unit_le (z : Pt ℤ) (j k : Dir) : ((z + unit j : Pt ℤ) k).natAbs ≤ (z k).natAbs + 1 :=
  (Int.natAbs_add_le _ _).trans (by have := natAbs_unit_le j k; omega)

/-- `T` agrees with `V` at the links with base point in `[-ρ, ρ]⁴`. -/
def Rep {L : ℕ+} (T : Field (Torus L) (SU N)) (V : Field ℤ (SU N)) (ρ : ℕ) : Prop :=
  ∀ z : Pt ℤ, (∀ k, (z k).natAbs ≤ ρ) → ∀ j, T (proj L z, j) = V (z, j)

/-- The copy of a field of `ℤ⁴` on the torus. -/
def embed (L : ℕ+) (V : Field ℤ (SU N)) : Field (Torus L) (SU N) := fun e => V (lft e.1, e.2)

theorem rep_embed {L : ℕ+} (V : Field ℤ (SU N)) (ρ : ℕ) (hL : 2 * ρ < (L : ℕ)) :
    Rep (embed L V) V ρ := by
  intro z hz j
  simp only [embed]
  rw [lft_proj z fun k => by have := hz k; omega]

theorem rep_gauge {L : ℕ+} {T : Field (Torus L) (SU N)} {V : Field ℤ (SU N)} {ρ : ℕ}
    (hT : Rep T V (ρ + 1)) (hL : 2 * (ρ + 1) < (L : ℕ)) (g : Gauge ℤ N) :
    Rep (gaugeAct (fun x => g (lft x)) T) (gaugeAct g V) ρ := by
  intro z hz j
  simp only [gaugeAct, Link.tgt]
  have h1 : ∀ k, ((z + unit j : Pt ℤ) k).natAbs ≤ ρ + 1 := fun k =>
    (natAbs_add_unit_le z j k).trans (by have := hz k; omega)
  rw [← YMFlow.Lib.Misc.proj_unit (L := L) j, ← YMFlow.Lib.Misc.proj_add, lft_proj z (fun k => by have := hz k; omega),
    lft_proj (z + unit j) (fun k => by have := h1 k; omega), hT z (fun k => by have := hz k; omega) j]

/-- The symmetry `x ↦ -x + c` of a lattice. -/
def invSym {R : Type} (c : Pt R) : Sym R := ⟨1, fun _ => true, c⟩

theorem invSym_pull {R : Type} [CommRing R] {G : Type} [Group G] (c : Pt R) (U : Link R → G)
    (e : Link R) : (invSym c).pull U e = (U (-e.1 + c - unit e.2, e.2))⁻¹ := by
  simp only [Sym.pull, Sym.applyLink, invSym, if_true, Bool.false_eq_true, if_false,
    Equiv.Perm.one_apply]
  congr 3
  funext k
  simp [Sym.apply, Sym.sgn]
  rfl

/-- `ι_i V(z,j) = V(-z + b e_i - e_j, j)⁻¹`, the pull-back by `x ↦ -x + b e_i`. -/
def invB (b : ℕ) (i : Dir) (V : Field ℤ (SU N)) : Field ℤ (SU N) :=
  (invSym (coarseZ b (unit i))).pull V

theorem natAbs_coarseZ_unit_le (b : ℕ) (i k : Dir) : ((coarseZ b (unit i) : Pt ℤ) k).natAbs ≤ b := by
  by_cases h : k = i
  · subst h; simp [coarseZ, unit]
  · simp [coarseZ, unit, h]

theorem rep_inv {L : ℕ+} {T : Field (Torus L) (SU N)} {V : Field ℤ (SU N)} {ρ b : ℕ} (i : Dir)
    (hT : Rep T V (ρ + b + 1)) :
    Rep ((invSym (proj L (coarseZ b (unit i)))).pull T) (invB b i V) ρ := by
  intro z hz j
  rw [invB, invSym_pull, invSym_pull]
  simp only
  have h1 : ∀ k, ((-z + coarseZ b (unit i) - unit j : Pt ℤ) k).natAbs ≤ ρ + b + 1 := by
    intro k
    have h2 := natAbs_coarseZ_unit_le b i k
    have h3 := natAbs_unit_le j k
    have h4 := hz k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at h2 h3 ⊢
    omega
  rw [← YMFlow.Lib.Misc.proj_unit (L := L) j, ← proj_neg, ← YMFlow.Lib.Misc.proj_add, ← YMFlow.Lib.Misc.proj_sub, hT _ h1 j]

theorem coarsePt_unit {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (hLc : 1 < (Lc : ℕ)) (i : Dir) :
    coarsePt h (unit i : Pt (Torus Lc)) = proj Lf (coarseZ b (unit i)) := by
  funext k
  by_cases hk : k = i
  · subst hk
    have : ((1 : ZMod (Lc : ℕ))).val = 1 := by
      rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt hLc
    simp [coarsePt, proj, coarseZ, unit, this]
  · simp [coarsePt, proj, coarseZ, unit, hk]

theorem lft_zero {L : ℕ+} : lft (0 : Pt (Torus L)) = 0 := by
  funext k; simp [lft]

theorem rep_mono {L : ℕ+} {T : Field (Torus L) (SU N)} {V : Field ℤ (SU N)} {ρ ρ' : ℕ}
    (hT : Rep T V ρ') (h : ρ ≤ ρ') : Rep T V ρ := fun z hz j =>
  hT z (fun k => (hz k).trans h) j

theorem natAbs_le_of_pdist {z : Pt ℤ} {ρ : ℕ} (h : pdist z 0 ≤ ρ) (k : Dir) : (z k).natAbs ≤ ρ := by
  have h1 : CoordAbs.cabs (z k - (0 : Pt ℤ) k) ≤ pdist z 0 :=
    Finset.le_sup (f := fun k => CoordAbs.cabs (z k - (0 : Pt ℤ) k)) (Finset.mem_univ k)
  have h2 : CoordAbs.cabs (z k - (0 : Pt ℤ) k) = (z k).natAbs := by simp [CoordAbs.cabs]
  omega

theorem natAbs_lft_le {L : ℕ+} {x : Pt (Torus L)} {ρ : ℕ} (h : pdist x 0 ≤ ρ) (k : Dir) :
    (lft x k).natAbs ≤ ρ := by
  have h1 : CoordAbs.cabs (x k - (0 : Pt (Torus L)) k) ≤ pdist x 0 :=
    Finset.le_sup (f := fun k => CoordAbs.cabs (x k - (0 : Pt (Torus L)) k)) (Finset.mem_univ k)
  have h2 : CoordAbs.cabs (x k - (0 : Pt (Torus L)) k) = (lft x k).natAbs := by
    simp [CoordAbs.cabs, lft]
  omega

theorem hol_rep {L : ℕ+} {T : Field (Torus L) (SU N)} {V : Field ℤ (SU N)} {ρ : ℕ}
    (hT : Rep T V (ρ + 1)) (z : Pt ℤ) (hz : ∀ k, (z k).natAbs ≤ ρ)
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) : hol T (proj L z, ij) = hol V (z, ij) := by
  simp only [hol]
  have h1 : ∀ j k, ((z + unit j : Pt ℤ) k).natAbs ≤ ρ + 1 := fun j k =>
    (natAbs_add_unit_le z j k).trans (by have := hz k; omega)
  rw [← YMFlow.Lib.Misc.proj_unit (L := L) ij.1.1, ← YMFlow.Lib.Misc.proj_unit (L := L) ij.1.2, ← YMFlow.Lib.Misc.proj_add, ← YMFlow.Lib.Misc.proj_add,
    hT z (fun k => (hz k).trans (Nat.le_succ _)), hT _ (h1 _), hT _ (h1 _),
    hT z (fun k => (hz k).trans (Nat.le_succ _))]

/-- If `T` agrees with `V` near the origin and the plaquettes of `V` are small, `Q_{(0,i)}(T) = q_i(V)`. -/
theorem Q_eval (K : Construction N ε) {Lc Lf : ℕ+} (h : (Lf : ℕ) = K.b * Lc)
    {T : Field (Torus Lf) (SU N)} {V : Field ℤ (SU N)} (hT : Rep T V (K.R₀ * K.b + 1))
    (hV : ∀ p, absSU (hol V p) ≤ K.δ₀) (ω : Ω Lc) (i : Dir) :
    K.Q h T ω ((0 : Pt (Torus Lc)), i) = K.q i V := by
  rw [K.Q_flat h T ω (0, i) ?_]
  · apply K.q_local i
    intro f hf
    have hf' : pdist f.1 0 ≤ K.R₀ * K.b := hf
    have h0 : coarseZ K.b (liftPt (0 : Pt (Torus Lc))) = 0 := by
      funext k; simp [coarseZ, liftPt]
    simp only [translate, periodic, projLink, h0, add_zero]
    exact hT f.1 (fun k => (natAbs_le_of_pdist hf' k).trans (Nat.le_succ _)) f.2
  · intro p hp
    have h0 := hp 0
    simp only [Plaq.links, ldist, coarsePos, YMFlow.Lib.Graphs.coarsePt_zero, Matrix.cons_val_zero] at h0
    have hp1 : p.1 = proj Lf (lft p.1) := (proj_lft p.1).symm
    obtain ⟨x, ij⟩ := p
    simp only at hp1 h0
    rw [hp1, hol_rep hT (lft x) (natAbs_lft_le h0) ij]
    exact hV _

/-- Two random fields with the same law whose `e`-coordinates are constant have the same constant
(adapted from M1 `CubeGauge/Dirac`). -/
theorem dirac {Lc : ℕ+} (F G : Ω Lc → Field (Torus Lc) (SU N)) (hFm : Measurable F)
    (hlaw : (omegaLaw Lc).map F = (omegaLaw Lc).map G) (e : Link (Torus Lc)) (c d : SU N)
    (hc : ∀ ω, F ω e = c) (hd : ∀ ω, G ω e = d) : c = d := by
  set S : Set (Field (Torus Lc) (SU N)) := {φ | φ e = c} with hS
  have hSm : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  have hFS : (omegaLaw Lc).map F S = 1 := by
    rw [Measure.map_apply hFm hSm]
    have : F ⁻¹' S = Set.univ := by
      ext ω'; simp [hS, hc ω']
    rw [this]; exact measure_univ
  have hne : NeZero ((omegaLaw Lc).map G) := by
    refine ⟨fun h0 => ?_⟩
    rw [hlaw, h0] at hFS
    simp at hFS
  have hGm : AEMeasurable G (omegaLaw Lc) := aemeasurable_of_map_neZero hne
  have hGS : (omegaLaw Lc).map G S = 1 := by rw [← hlaw]; exact hFS
  rw [Measure.map_apply_of_aemeasurable hGm hSm] at hGS
  have hpos : (omegaLaw Lc) (G ⁻¹' S) ≠ 0 := by rw [hGS]; exact one_ne_zero
  obtain ⟨ω1, hω1⟩ := nonempty_of_measure_ne_zero hpos
  have hω1' : G ω1 e = c := hω1
  rw [← hω1', hd ω1]

theorem side_lt (R b : ℕ) (hb : 3 ≤ b) : 2 * (R * b + b + 2) < b * (2 * R + 4) := by
  nlinarith

/-- The coarse side `2R₀ + 4`. -/
def sideC (K : Construction N ε) : ℕ+ := ⟨2 * K.R₀ + 4, by omega⟩

/-- The fine side `b (2R₀ + 4)`. -/
def sideF (K : Construction N ε) : ℕ+ :=
  ⟨K.b * (2 * K.R₀ + 4), Nat.mul_pos (by have := K.three_le_b; omega) (by omega)⟩

theorem sideF_eq (K : Construction N ε) : ((sideF K : ℕ+) : ℕ) = K.b * (sideC K : ℕ) := rfl

theorem sideF_gt (K : Construction N ε) : 2 * (K.R₀ * K.b + K.b + 2) < ((sideF K : ℕ+) : ℕ) :=
  side_lt K.R₀ K.b K.three_le_b

theorem one_lt_sideC (K : Construction N ε) : 1 < ((sideC K : ℕ+) : ℕ) := by
  show 1 < 2 * K.R₀ + 4; omega

/-- **Gauge covariance of `q_i`** on `ℤ⁴`, for fields with small plaquettes. -/
theorem q_gauge (K : Construction N ε) (U : Field ℤ (SU N)) (g : Gauge ℤ N) (i : Dir)
    (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) (hgU : ∀ p, absSU (hol (gaugeAct g U) p) ≤ K.δ₀) :
    K.q i (gaugeAct g U) = g 0 * K.q i U * (g (coarseZ K.b (unit i)))⁻¹ := by
  have h := sideF_eq K
  have hL := sideF_gt K
  have hT : Rep (embed (sideF K) U) U (K.R₀ * K.b + 1 + 1) := rep_embed U _ (by omega)
  have hgT := rep_gauge hT (by omega) g
  refine dirac (fun ω => K.Q h (gaugeAct (fun x => g (lft x)) (embed (sideF K) U)) ω)
    (fun ω => gaugeAct (fun y => (fun x => g (lft x)) (coarsePt h y)) (K.Q h (embed (sideF K) U) ω))
    ((K.Q_meas h).comp (measurable_const.prodMk measurable_id)) (K.Q_gauge h _ _)
    ((0 : Pt (Torus (sideC K))), i) _ _ (fun ω => Q_eval K h hgT hgU ω i) (fun ω => ?_)
  simp only [gaugeAct, Link.tgt, zero_add]
  rw [Q_eval K h (rep_mono hT (Nat.le_succ _)) hU ω i, YMFlow.Lib.Graphs.coarsePt_zero, lft_zero,
    coarsePt_unit h (one_lt_sideC K) i, lft_proj _ fun k => ?_]
  have := natAbs_coarseZ_unit_le K.b i k
  omega

/-- **Covariance of `q_i` under the inversion `x ↦ -x + b e_i`** on `ℤ⁴`, for fields with small plaquettes. -/
theorem q_inv (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir)
    (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) (hιU : ∀ p, absSU (hol (invB K.b i U) p) ≤ K.δ₀) :
    K.q i (invB K.b i U) = (K.q i U)⁻¹ := by
  have h := sideF_eq K
  have hL := sideF_gt K
  set Θ : Sym (Torus (sideC K)) := invSym (unit i) with hΘ
  have hlift : Θ.lift h = invSym (proj (sideF K) (coarseZ K.b (unit i))) := by
    rw [← coarsePt_unit h (one_lt_sideC K) i]; rfl
  have hT : Rep (embed (sideF K) U) U (K.R₀ * K.b + 1 + K.b + 1) := rep_embed U _ (by omega)
  have hιT := rep_inv (b := K.b) i hT
  rw [← hlift] at hιT
  refine dirac (fun ω => K.Q h ((Θ.lift h).pull (embed (sideF K) U)) ω)
    (fun ω => Θ.pull (K.Q h (embed (sideF K) U) ω))
    ((K.Q_meas h).comp (measurable_const.prodMk measurable_id)) (K.Q_sym h Θ _)
    ((0 : Pt (Torus (sideC K))), i) _ _ (fun ω => Q_eval K h hιT hιU ω i) (fun ω => ?_)
  rw [hΘ, invSym_pull]
  simp only [neg_zero, zero_add, sub_self]
  rw [Q_eval K h (rep_mono hT (by omega)) hU ω i]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Finset
open scoped Nat

/-- The functions `β → ℕ` with values at most `K`. -/
def PF (β : Type) [Fintype β] [DecidableEq β] (K : ℕ) : Finset (β → ℕ) :=
  Fintype.piFinset fun _ => range (K + 1)

theorem mem_PF {β : Type} [Fintype β] [DecidableEq β] {K : ℕ} {js : β → ℕ} :
    js ∈ PF β K ↔ ∀ b, js b ≤ K := by
  simp [PF, Fintype.mem_piFinset]

theorem sum_fin_val {β : Type} [Fintype β] [DecidableEq β] (K : ℕ) (F : (β → ℕ) → ℝ) :
    ∑ js : β → Fin (K + 1), F (fun b => (js b : ℕ)) = ∑ js ∈ PF β K, F js := by
  refine sum_bij' (fun js _ b => (js b : ℕ)) (fun js h b => ⟨js b, Nat.lt_succ_iff.2 (mem_PF.1 h b)⟩)
    (fun js _ => mem_PF.2 fun b => Nat.lt_succ_iff.1 (js b).2) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The sum over the compositions with parts in `[1, K]`. -/
def compSum (β : Type) [Fintype β] [DecidableEq β] (K k : ℕ) (g : (β → ℕ) → ℝ) : ℝ :=
  ∑ js ∈ PF β K, if (∀ b, 1 ≤ js b) ∧ ∑ b, js b = k then g js else 0

/-- The sum over the tuples with sum `k`. -/
def totSum (β : Type) [Fintype β] [DecidableEq β] (K k : ℕ) (g : (β → ℕ) → ℝ) : ℝ :=
  ∑ js ∈ PF β K, if ∑ b, js b = k then g js else 0

theorem sumCompositions_eq (v j : ℕ) (g : (Fin v → ℕ) → ℝ) :
    sumCompositions v j g = compSum (Fin v) j j g := by
  unfold sumCompositions compSum
  rw [← sum_fin_val]
  exact sum_congr rfl fun js _ => by congr

theorem le_of_sum_eq {β : Type} [Fintype β] {js : β → ℕ} {k : ℕ} (h : ∑ b, js b = k) (b : β) :
    js b ≤ k :=
  h ▸ single_le_sum (f := js) (fun _ _ => Nat.zero_le _) (mem_univ b)

theorem compSum_mono {β : Type} [Fintype β] [DecidableEq β] {k K K' : ℕ} (h1 : k ≤ K) (h2 : K ≤ K')
    (g : (β → ℕ) → ℝ) : compSum β K k g = compSum β K' k g := by
  unfold compSum
  refine sum_subset (fun js h => mem_PF.2 fun b => (mem_PF.1 h b).trans h2) fun js _ hjs => ?_
  rw [if_neg]
  rintro ⟨-, hs⟩
  exact hjs (mem_PF.2 fun b => (le_of_sum_eq hs b).trans h1)

theorem compSum_equiv {β β' : Type} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (e : β ≃ β') (K k : ℕ) (g : (β' → ℕ) → ℝ) :
    compSum β K k (fun js => g (js ∘ e.symm)) = compSum β' K k g := by
  unfold compSum
  refine sum_nbij' (fun js => js ∘ e.symm) (fun js => js ∘ e) (fun js h => ?_) (fun js h => ?_)
    (fun js _ => by funext b; simp) (fun js _ => by funext b; simp) (fun js _ => ?_)
  · exact mem_PF.2 fun b => mem_PF.1 h _
  · exact mem_PF.2 fun b => mem_PF.1 h _
  · have h1 : (∀ b, 1 ≤ js b) ↔ ∀ b', 1 ≤ (js ∘ e.symm) b' :=
      ⟨fun h b' => h _, fun h b => by simpa using h (e b)⟩
    have h2 : ∑ b, js b = ∑ b', (js ∘ e.symm) b' := (e.symm.sum_comp js).symm
    simp only [h1, h2]

theorem compSum_zero_of_isEmpty {β : Type} [Fintype β] [DecidableEq β] [IsEmpty β] {K k : ℕ}
    (hk : 1 ≤ k) (g : (β → ℕ) → ℝ) : compSum β K k g = 0 := by
  refine sum_eq_zero fun js _ => if_neg ?_
  rintro ⟨-, h⟩
  rw [Fintype.sum_empty] at h
  omega

theorem compSum_zero_of_nonempty {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {K : ℕ}
    (g : (β → ℕ) → ℝ) : compSum β K 0 g = 0 := by
  refine sum_eq_zero fun js _ => if_neg ?_
  rintro ⟨h1, h2⟩
  obtain ⟨b⟩ := ‹Nonempty β›
  have := le_of_sum_eq h2 b
  have := h1 b
  omega

/-- The moments are invariant under relabelling. -/
theorem compSum_card {Ω : Type} (Ex : (Ω → ℝ) → ℝ) (Y : ℕ → Ω → ℝ) {β : Type} [Fintype β]
    [DecidableEq β] (K k : ℕ) :
    compSum β K k (fun js => Ex fun ω => ∏ b, Y (js b) ω) =
      compSum (Fin (Fintype.card β)) K k (fun js => Ex fun ω => ∏ i, Y (js i) ω) := by
  rw [← compSum_equiv (Fintype.equivFin β)]
  congr 1
  funext js
  congr 1
  funext ω
  exact ((Fintype.equivFin β).symm.prod_comp fun b => Y (js b) ω).symm

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Finset
open scoped Nat
variable {v r : ℕ} (f : Fin v → Fin r)

/-- The restrictions to the fibres. -/
def restr (js : Fin v → ℕ) : ∀ i : Fin r, ↥(fibSet f i) → ℕ := fun _ b => js b.1

/-- Gluing functions on the fibres. -/
def glue (x : ∀ i : Fin r, ↥(fibSet f i) → ℕ) : Fin v → ℕ := fun l => x (f l) ⟨l, mem_fibSet.2 rfl⟩

theorem restr_glue (x : ∀ i : Fin r, ↥(fibSet f i) → ℕ) : restr f (glue f x) = x := by
  funext i b
  obtain ⟨b, hb⟩ := b
  have h := mem_fibSet.1 hb
  subst h
  rfl

theorem sum_fibers (js : Fin v → ℕ) : ∑ i, ∑ b : ↥(fibSet f i), restr f js i b = ∑ l, js l := by
  simp only [restr]
  rw [← sum_fiberwise univ f js]
  refine sum_congr rfl fun i _ => ?_
  exact sum_coe_sort (fibSet f i) js

/-- The fibre sums. -/
def tau (x : ∀ i : Fin r, ↥(fibSet f i) → ℕ) : Fin r → ℕ := fun i => ∑ b, x i b

theorem pos_restr_iff (js : Fin v → ℕ) : (∀ l, 1 ≤ js l) ↔ ∀ i b, 1 ≤ restr f js i b :=
  ⟨fun h _ b => h b.1, fun h l => h (f l) ⟨l, mem_fibSet.2 rfl⟩⟩

theorem restr_mem (K : ℕ) {js : Fin v → ℕ} (h : js ∈ PF (Fin v) K) :
    restr f js ∈ Fintype.piFinset fun i => PF ↥(fibSet f i) K :=
  Fintype.mem_piFinset.2 fun _ => mem_PF.2 fun b => mem_PF.1 h b.1

theorem glue_mem (K : ℕ) {x : ∀ i : Fin r, ↥(fibSet f i) → ℕ}
    (h : x ∈ Fintype.piFinset fun i => PF ↥(fibSet f i) K) : glue f x ∈ PF (Fin v) K :=
  mem_PF.2 fun l => mem_PF.1 (Fintype.mem_piFinset.1 h (f l)) _

/-- **Factorization.** -/
theorem compSum_factor (K k : ℕ) (hk : k ≤ K) (E : ∀ i : Fin r, (↥(fibSet f i) → ℕ) → ℝ) :
    compSum (Fin v) K k (fun js => ∏ i, E i (restr f js i)) =
      totSum (Fin r) K k (fun ks => ∏ i, compSum ↥(fibSet f i) K (ks i) (E i)) := by
  set XP := Fintype.piFinset fun i => PF ↥(fibSet f i) K
  unfold totSum compSum
  -- the right side as a double sum
  have hR : ∀ ks : Fin r → ℕ, (if ∑ i, ks i = k then ∏ i, ∑ x ∈ PF ↥(fibSet f i) K,
      (if (∀ b, 1 ≤ x b) ∧ ∑ b, x b = ks i then E i x else 0) else 0) =
      ∑ x ∈ XP, if ∑ i, ks i = k ∧ ∀ i, (∀ b, 1 ≤ x i b) ∧ ∑ b, x i b = ks i then
        ∏ i, E i (x i) else 0 := by
    intro ks
    rw [prod_univ_sum]
    simp only [Fintype.prod_ite_zero]
    split_ifs with h
    · refine sum_congr rfl fun x _ => ?_
      by_cases h' : ∀ i, (∀ b, 1 ≤ x i b) ∧ ∑ b, x i b = ks i
      · rw [if_pos h', if_pos ⟨h, h'⟩]
      · rw [if_neg h', if_neg fun h'' => h' h''.2]
    · exact (sum_eq_zero fun x _ => if_neg fun h'' => h h''.1).symm
  simp only [hR]
  rw [sum_comm]
  -- the sum over `ks` collapses to `ks = τ x`
  have hC : ∀ x ∈ XP, (∑ ks ∈ PF (Fin r) K, if ∑ i, ks i = k ∧
      ∀ i, (∀ b, 1 ≤ x i b) ∧ ∑ b, x i b = ks i then ∏ i, E i (x i) else 0) =
      if (∀ i b, 1 ≤ x i b) ∧ ∑ i, tau f x i = k then ∏ i, E i (x i) else 0 := by
    intro x _
    have e : ∀ ks : Fin r → ℕ, (∑ i, ks i = k ∧ ∀ i, (∀ b, 1 ≤ x i b) ∧ ∑ b, x i b = ks i) ↔
        (tau f x = ks ∧ ((∀ i b, 1 ≤ x i b) ∧ ∑ i, tau f x i = k)) := by
      intro ks
      constructor
      · rintro ⟨h1, h2⟩
        have ht : tau f x = ks := funext fun i => (h2 i).2
        exact ⟨ht, fun i => (h2 i).1, ht ▸ h1⟩
      · rintro ⟨rfl, h1, h2⟩
        exact ⟨h2, fun i => ⟨h1 i, rfl⟩⟩
    simp only [e]
    by_cases hc : (∀ i b, 1 ≤ x i b) ∧ ∑ i, tau f x i = k
    · rw [sum_congr rfl fun ks _ => if_congr (and_iff_left hc) rfl rfl, sum_ite_eq, if_pos (mem_PF.2 fun i => (le_of_sum_eq hc.2 i).trans hk), if_pos hc]
    · simp only [hc, and_false, if_false, sum_const_zero]
  rw [sum_congr rfl hC]
  -- the bijection `js ↦ restr js`
  refine sum_nbij' (restr f) (glue f) (fun js h => restr_mem f K h) (fun x h => glue_mem f K h)
    (fun js _ => by funext l; rfl) (fun x _ => restr_glue f x) (fun js _ => ?_)
  have e1 := pos_restr_iff f js
  have e2 : ∑ i, tau f (restr f js) i = ∑ l, js l := sum_fibers f js
  simp only [e1, e2]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Metric Set Filter Topology
open YMFlow YMFlow.M2.MaxwellSymbol

theorem kbox_abs {k0 : Dir → ℝ} (hk : k0 ∈ kbox) (i : Dir) : |k0 i| ≤ Real.pi := by
  rw [abs_le]
  exact ⟨hk.1 i, hk.2 i⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co]

omit [DecidableEq Fi] [DecidableEq Co] in
theorem kernEvalT_sum {ι : Type} [Fintype ι] {d : ℕ} (F : ι → MKern Fi Co N d) (V : Fi ⊕ Co → Lie N) :
    YMFlow.M2.kernEvalT (fun s => ∑ i, F i s) V = ∑ i, YMFlow.M2.kernEvalT (F i) V := by
  unfold YMFlow.M2.kernEvalT
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The value of a seed, part by part. -/
theorem kernEvalT_heatSeed (q : ℕ) (g : Co → (Fi ⊕ Co → Lie N) → ℝ) (lu : Lie N → ℝ)
    (G : ℕ → (l : ℕ) → (Fin l → Fi × LieIdx N) → ℝ) (j d : ℕ) (V : Fi ⊕ Co → Lie N) :
    YMFlow.M2.kernEvalT (heatSeed q g lu G j d) V =
      (if d = j + 2 then ∑ f, YMFlow.M2.kernEvalT (taylorKernel (g f) d) V else 0) +
      (if d = j then ∑ x, YMFlow.M2.kernEvalT (taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl x))) d) V
        else 0) +
      (if 2 ≤ d ∧ d ≤ j + 2 ∧ (j + 2 - d) % 2 = 0 ∧ (j + 2 - d) / 2 ≤ q then
        (d.factorial : ℝ)⁻¹ * YMFlow.M2.kernEvalT (fineSlots (Co := Co) (G ((j + 2 - d) / 2) d)) V else 0) := by
  have e1 : ∀ (P : Prop) [Decidable P] (F : MKern Fi Co N d),
      YMFlow.M2.kernEvalT (fun s => if P then F s else 0) V = if P then YMFlow.M2.kernEvalT F V else 0 := by
    intro P _ F
    split_ifs <;> simp [YMFlow.M2.kernEvalT]
  have e2 : ∀ (F G' : MKern Fi Co N d),
      YMFlow.M2.kernEvalT (fun s => F s + G' s) V = YMFlow.M2.kernEvalT F V + YMFlow.M2.kernEvalT G' V := by
    intro F G'
    unfold YMFlow.M2.kernEvalT
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => add_mul _ _ _
  have e3 : ∀ (c : ℝ) (F : MKern Fi Co N d),
      YMFlow.M2.kernEvalT (fun s => c * F s) V = c * YMFlow.M2.kernEvalT F V := by
    intro c F
    unfold YMFlow.M2.kernEvalT
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
  unfold heatSeed
  rw [e2, e2, e1, e1, e1, e3]
  simp only [tsum_fintype]
  rw [kernEvalT_sum, kernEvalT_sum]

/-- The basis expansion of a multilinear map at a tuple of vectors. -/
theorem sum_basis_eval {d : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin d => Lie N) ℝ)
    (v : Fin d → Lie N) :
    ∑ α : Fin d → LieIdx N, M (fun i => lieBasis N (α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (v i) =
      M v := by
  have hv : v = fun i => ∑ a, inner ℝ (lieBasis N a) (v i) • lieBasis N a :=
    funext fun i => ((lieBasis N).sum_repr' (v i)).symm
  conv_rhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

/-- The value of a kernel on fine slots. -/
theorem kernEvalT_fineSlots {d : ℕ} (F : (Fin d → Fi × LieIdx N) → ℝ) (V : Fi ⊕ Co → Lie N) :
    YMFlow.M2.kernEvalT (fineSlots (Co := Co) F) V =
      ∑ s : Fin d → Fi × LieIdx N, F s * ∏ i, inner ℝ (lieBasis N (s i).2) (V (Sum.inl (s i).1)) := by
  classical
  let emb : (Fin d → Fi × LieIdx N) → (Fin d → MSlot Fi Co N) := fun s i => (Sum.inl (s i).1, (s i).2)
  have hemb : Function.Injective emb := by
    intro s s' h
    funext i
    have := congrFun h i
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at this
    exact Prod.ext this.1 this.2
  unfold YMFlow.M2.kernEvalT
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)), Finset.sum_image
    (fun s _ s' _ h => hemb h)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    unfold fineSlots
    rw [dif_pos (show ∀ i, (emb s i).1.isLeft = true from fun i => rfl)]
    rfl
  · intro t _ ht
    unfold fineSlots
    rw [dif_neg, zero_mul]
    intro h
    apply ht
    refine Finset.mem_image.2 ⟨fun i => ((t i).1.getLeft (h i), (t i).2), Finset.mem_univ _, ?_⟩
    funext i
    simp only [emb]
    refine Prod.ext ?_ rfl
    simp

/-- The value of a kernel on fine slots given by multilinear maps in the basis `u_α`. -/
theorem kernEvalT_fineSlots_cmm {d : ℕ}
    (Φ : (Fin d → Fi) → ContinuousMultilinearMap ℝ (fun _ : Fin d => Lie N) ℝ) (V : Fi ⊕ Co → Lie N) :
    YMFlow.M2.kernEvalT (fineSlots (Co := Co) (fun s => Φ (fun i => (s i).1) (fun i => lieBasis N (s i).2))) V =
      ∑ xs : Fin d → Fi, Φ xs (fun i => V (Sum.inl (xs i))) := by
  rw [kernEvalT_fineSlots]
  have h := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Fi) (fun _ => LieIdx N))
    (fun s : Fin d → Fi × LieIdx N => Φ (fun i => (s i).1) (fun i => lieBasis N (s i).2) *
      ∏ i, inner ℝ (lieBasis N (s i).2) (V (Sum.inl (s i).1)))
    (fun p : (Fin d → Fi) × (Fin d → LieIdx N) => Φ p.1 (fun i => lieBasis N (p.2 i)) *
      ∏ i, inner ℝ (lieBasis N (p.2 i)) (V (Sum.inl (p.1 i))))
    (fun s => rfl)
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xs _ => ?_
  dsimp only
  exact sum_basis_eval (Φ xs) (fun i => V (Sum.inl (xs i)))

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}

/-- The restriction of `θ_x per A` to the links of `X`. -/
def AX (x : Pt (Torus L)) (X : Finset (Link ℤ)) (A : Field (Torus L) (Lie N)) : X → Lie N :=
  fun e => A (YMFlow.Lib.SUChart.tau L x e)

/-- The term `(x, X)` of the torus sum along the ray `s A`. -/
def summ (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (x : Pt (Torus L)) (X : Finset (Link ℤ))
    (A : Field (Torus L) (Lie N)) (s : ℝ) : ℝ :=
  a X (YMFlow.Lib.SUChart.W_DerivNorm L x (expField (s • A)))

/-- The ray in the coordinates of `X`. -/
def rayL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight v

theorem norm_AX_le (x : Pt (Torus L)) (X : Finset (Link ℤ)) (A : Field (Torus L) (Lie N)) :
    ‖AX x X A‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm A _

theorem norm_rayL_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖rayL v‖ ≤ ‖v‖ := by
  unfold rayL
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}
variable {c : ℝ} {Cj : ℕ → ℝ}

theorem cNorm_tsum_ne_top (W : LocalTerms N c Cj) (k : ℕ) : ∑' X, cNorm (W.a X) X k ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum fun X => ?_).trans
    (W.summable k))
  exact le_mul_of_one_le_left (by simp)
    (ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg W.c_pos.le (Nat.cast_nonneg _))))

theorem cNorm_ne_top (W : LocalTerms N c Cj) (k : ℕ) (X : Finset (Link ℤ)) :
    cNorm (W.a X) X k ≠ ⊤ :=
  ENNReal.ne_top_of_tsum_ne_top (cNorm_tsum_ne_top W k) X

theorem summable_cNorm_mul (W : LocalTerms N c Cj) (A : Field (Torus L) (Lie N)) (k : ℕ) :
    Summable fun X => (cNorm (W.a X) X k).toReal * ‖A‖ ^ k :=
  (ENNReal.summable_toReal (cNorm_tsum_ne_top W k)).mul_right _

theorem onTorus_expField (W : LocalTerms N c Cj) (A : Field (Torus L) (Lie N)) (s : ℝ) :
    W.onTorus (expField (s • A)) = ∑ x, ∑' X, summ W.a x X A s := rfl

end YMFlow.Lib.Torus
