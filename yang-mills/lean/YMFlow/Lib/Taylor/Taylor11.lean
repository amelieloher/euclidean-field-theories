module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart11
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05

/-!
# YMFlow.Lib.Taylor.Taylor11

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.BypartsP.Taylor1`
- `YMFlow.M2.Proofs.LaplaceAsymp.Taylor`
- `YMFlow.M2.Proofs.Orbit.Term`
- `YMFlow.M2.Proofs.Output.Scal`
- `YMFlow.M2.Proofs.QuadEven.Grad`
- `YMFlow.M2.Proofs.TreePolyN.Taylor`
- `YMFlow.M2.Proofs.Vertices.Conv`
- `YMFlow.M2.Proofs.BypartsP.Tsum`
- `YMFlow.M2.Proofs.CovOps.Taylor`
- `YMFlow.M2.Proofs.CriticalField.Jet`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Taylor's formula for the gradient along a ray.** -/
theorem taylor_grad {T : E → ℝ} {r : ℝ} (K : ℕ)
    (hT : ∀ y : E, ‖y‖ < r → ContDiffAt ℝ (K + 1) T y) (P δ : E) {s : ℝ} (hs : 0 ≤ s)
    (hsP : s * ‖P‖ < r) {Θ : ℝ}
    (hΘ : ∀ σ ∈ Icc (0 : ℝ) s, |iteratedFDeriv ℝ (K + 1) T (σ • P) (Fin.snoc (fun _ => P) δ)| ≤ Θ) :
    |fderiv ℝ T (s • P) δ - ∑ k ∈ Finset.range K,
        s ^ k / k ! * iteratedFDeriv ℝ (k + 1) T 0 (Fin.snoc (fun _ => P) δ)| ≤ s ^ K / K ! * Θ := by
  have hin : ∀ σ ∈ Icc (0 : ℝ) s, ‖σ • P‖ < r := fun σ hσ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)) hsP
  have h1 : ∀ (y : E), iteratedFDeriv ℝ 1 T y (Fin.snoc (fun _ : Fin 0 => P) δ) = fderiv ℝ T y δ := by
    intro y
    rw [iteratedFDeriv_one_apply]
    rfl
  rcases K with _ | n
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul]
    have := hΘ s ⟨hs, le_rfl⟩
    rwa [h1] at this
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ 0 ⟨le_rfl, le_rfl⟩)
    rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [zero_pow hk]) (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_smul,
      h1, sub_self, abs_zero]
    exact mul_nonneg (div_nonneg (pow_nonneg le_rfl _) (by positivity)) hΘ0
  set ph : ℝ → ℝ := fun t => fderiv ℝ T (t • P) δ with hph
  have huI : uIcc (0 : ℝ) s = Icc 0 s := uIcc_of_le hs
  have hat : ∀ t ∈ uIcc (0 : ℝ) s, ContDiffAt ℝ (n + 1) ph t := fun t ht =>
    contDiffAt_grad_ray (hT _ (hin t (huI ▸ ht)))
  have hon : ContDiffOn ℝ (n + 1) ph (uIcc 0 s) := fun t ht => (hat t ht).contDiffWithinAt
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hpos.ne hon
  have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) s) := uniqueDiffOn_Icc (by rw [min_eq_left hs, max_eq_right hs]; exact hpos)
  have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) s := left_mem_uIcc
  have htay : taylorWithinEval ph n (uIcc 0 s) 0 s = ∑ k ∈ Finset.range (n + 1),
      s ^ k / k ! * iteratedFDeriv ℝ (k + 1) T 0 (Fin.snoc (fun _ => P) δ) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := by have := Finset.mem_range.1 hk; omega
    have hTk : ContDiffAt ℝ (k + 1) T ((0 : ℝ) • P) := by
      rw [zero_smul]
      exact (hT 0 (by simpa using hin 0 ⟨le_rfl, hs⟩)).of_le (by norm_cast; omega)
    have hphk : ContDiffAt ℝ k ph 0 := contDiffAt_grad_ray (by simpa using hTk)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hphk h0, iteratedDeriv_grad_ray hTk, zero_smul,
      sub_zero, smul_eq_mul]
    ring
  have hx'I : x' ∈ Icc (0 : ℝ) s := huI ▸ uIoo_subset_uIcc_self hx'
  rw [← htay, hrem, iteratedDeriv_grad_ray (hT _ (hin x' hx'I)), sub_zero]
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hs _), abs_of_pos (by positivity : (0 : ℝ) < ((n + 1)! : ℝ))]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hb := hΘ x' hx'I
  calc _ = s ^ (n + 1) * ((n + 1)! : ℝ)⁻¹ *
        |iteratedFDeriv ℝ (n + 1 + 1) T (x' • P) (Fin.snoc (fun _ => P) δ)| := by ring
    _ ≤ s ^ (n + 1) * ((n + 1)! : ℝ)⁻¹ * Θ := by gcongr

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The iterated derivative of `s ↦ F(s v)` at `t`. -/
theorem iteratedDeriv_ray {f : E → G} {v : E} {t : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f (t • v)) :
    iteratedDeriv k (fun s => f (s • v)) t = iteratedFDeriv ℝ k f (t • v) (fun _ => v) := by
  have e : (fun s : ℝ => f (s • v)) = f ∘ rayL v := by funext s; simp [rayL_apply]
  have hf' : ContDiffAt ℝ k f (rayL v t) := by rwa [rayL_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv, e, iteratedFDeriv_comp_clm_at (rayL v) hf' le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, rayL_apply]
  congr 1
  funext _
  simp [rayL_apply]

/-- The Taylor coefficients along a ray. -/
theorem taylorCoeff_ray {f : E → ℝ} {v : E} {k : ℕ} (hf : ContDiffAt ℝ k f 0) :
    taylorCoeff k (fun s => f (s • v)) = iteratedFDeriv ℝ k f 0 (fun _ => v) / k ! := by
  unfold taylorCoeff
  rw [iteratedDeriv_ray (by rwa [zero_smul]), zero_smul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The derivative of a Taylor coefficient along a ray.** -/
theorem hasFDerivAt_taylorCoeff {T : E → ℝ} {k : ℕ} (hT : ContDiffAt ℝ (k + 1) T 0) (P : E)
    (ι : G →L[ℝ] E) :
    HasFDerivAt (fun X => taylorCoeff (k + 1) (fun σ => T (σ • (P + ι X))))
      ((k ! : ℝ)⁻¹ • slotL T k P ι) 0 := by
  classical
  set M := iteratedFDeriv ℝ (k + 1) T 0 with hM
  have e : (fun X => taylorCoeff (k + 1) (fun σ => T (σ • (P + ι X)))) =
      fun X => ((k + 1)! : ℝ)⁻¹ * M (fun _ => P + ι X) := by
    funext X
    rw [YMFlow.Lib.Taylor.taylorCoeff_ray hT, div_eq_inv_mul]
  rw [e]
  have hdiag : HasFDerivAt (fun X : G => (fun _ : Fin (k + 1) => P + ι X))
      (ContinuousLinearMap.pi fun _ => ι) 0 := by
    refine hasFDerivAt_pi.2 fun i => ?_
    simpa using (ι.hasFDerivAt (x := (0 : G))).const_add P
  have hcomp := (M.hasFDerivAt (fun _ => P + ι 0)).comp (0 : G) hdiag
  have hval := hcomp.const_mul (((k + 1)! : ℝ)⁻¹)
  refine hval.congr_fderiv ?_
  ext X
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply, ContinuousLinearMap.coe_pi', map_zero, add_zero,
    smul_eq_mul]
  have hs : ∀ i : Fin (k + 1), M (Function.update (fun _ => P) i (ι X)) = slotL T k P ι X := by
    intro i
    rw [slotL_apply, hM]
    exact iteratedFDeriv_update_const k T 0 hT P (ι X) i
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The bound `|D^kf(0)[v,…,v]| ≤ ‖D^kf(0)‖ ‖v‖^k`. -/
theorem abs_iteratedFDeriv_diag_le (f : E → ℝ) (k : ℕ) (x v : E) :
    |iteratedFDeriv ℝ k f x (fun _ => v)| ≤ ‖iteratedFDeriv ℝ k f x‖ * ‖v‖ ^ k := by
  have := (iteratedFDeriv ℝ k f x).le_opNorm (fun _ => v)
  simpa [Finset.prod_const, Real.norm_eq_abs] using this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {β : ℝ}

/-- The term `q` as a function of the field `W` in `SU(N)`: `a_X(θ_x W)`. -/
noncomputable def termSU (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ))
    (W : Field ℤ (SU N)) : ℝ :=
  R.a q.2 (translate q.1 W)

theorem term_eq_Orbit (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) :
    R.term q A = termSU R q (expField (β ^ (-(1 : ℝ) / 2) • A)) := rfl

theorem termSU_gauge (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (g : Gauge ℤ N)
    (W : Field ℤ (SU N)) : termSU R q (gaugeAct g W) = termSU R q W := by
  have h : translate q.1 (gaugeAct g W) = gaugeAct (fun y => g (y + q.1)) (translate q.1 W) := by
    funext e
    simp only [translate, gaugeAct, Link.tgt]
    rw [add_right_comm e.1 q.1]
  unfold termSU
  rw [h]
  exact R.gauge q.2 _ _

theorem extendZero_add (T : Finset (Link ℤ)) (a b : T → Lie N) :
    extendZero T (a + b) = extendZero T a + extendZero T b := by
  funext f
  unfold extendZero
  by_cases hf : f ∈ T
  · simp [hf]
  · simp [hf]

theorem extendZero_of_mem {T : Finset (Link ℤ)} (a : T → Lie N) {f : Link ℤ} (hf : f ∈ T) :
    extendZero T a f = a ⟨f, hf⟩ := by
  unfold extendZero
  rw [dif_pos hf]

/-- The chart `G_T^A(h) = 𝔯_q(A + h)` of a term. -/
noncomputable def Gt (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (T : Finset (Link ℤ))
    (A : Field ℤ (Lie N)) (h : T → Lie N) : ℝ :=
  R.term q (A + extendZero T h)

/-- The logarithm `k ↦ log(exp(c(B + k)) exp(cB)⁻¹)`. -/
noncomputable def ell (c : ℝ) (B k : Lie N) : Lie N :=
  logSU (expSU (c • (B + k)) * (expSU (c • B))⁻¹)

theorem ell_zero (c : ℝ) (B : Lie N) : ell c B 0 = 0 := by
  unfold ell
  rw [add_zero, mul_inv_cancel, YMFlow.Lib.SUChart.logSU_one]

set_option backward.isDefEq.respectTransparency false in
theorem ell_facts {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (c : ℝ) (B : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ell c B) 0 ∧
      ∀ᶠ k in 𝓝 (0 : Lie N), expSU (ell c B k) * expSU (c • B) = expSU (c • (B + k)) := by
  have hP : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun k : Lie N => (((expSU (c • (B + k)) * (expSU (c • B))⁻¹ : SU N)) :
        Matrix (Fin N) (Fin N) ℂ)) 0 := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun k : Lie N => ((expSU (c • (B + k)) : SU N) : Matrix (Fin N) (Fin N) ℂ)) :=
      YMFlow.Lib.SUChart.contDiff_expSU_mat ((contDiff_const.add contDiff_id).const_smul c)
    exact (h1.mul contDiff_const).contDiffAt
  have h1 : expSU (c • (B + 0)) * (expSU (c • B))⁻¹ = 1 := by rw [add_zero, mul_inv_cancel]
  obtain ⟨hs, he⟩ := YMFlow.Lib.SUChart.log_smooth hc hN hP h1
  refine ⟨hs, ?_⟩
  filter_upwards [he] with k hk
  unfold ell
  rw [hk, inv_mul_cancel_right]

/-- The linear map `t ↦ Σ_i t_i v_i`. -/
noncomputable def lineL_Orbit {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin j → E) : (Fin j → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ) i).smulRight (v i)

theorem lineL_apply {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin j → E) (t : Fin j → ℝ) : YMFlow.Lib.Taylor.lineL_Orbit v t = ∑ i, t i • v i := by
  simp [YMFlow.Lib.Taylor.lineL_Orbit]

theorem lineL_single {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin j → E) (i : Fin j) : YMFlow.Lib.Taylor.lineL_Orbit v (Pi.single i 1) = v i := by
  rw [lineL_apply]
  simp [Pi.single_apply]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Finset Filter Topology Set

theorem taylorCoeff_sum_Output {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (k : ℕ)
    (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) 0) :
    taylorCoeff k (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, taylorCoeff k (f i) := by
  simp only [taylorCoeff, iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_fun_sum_apply hf]
  simp [Finset.sum_div]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.M2.QuadEven
variable {N : ℕ}

/-- `|z_j| ≤ |z|`, the maximum norm. -/
theorem abs_coord_le_QuadEven (z : Pt ℤ) (j : Dir) : |(z j : ℝ)| ≤ (pdist (0 : Pt ℤ) z : ℝ) := by
  have h : (0 - z j).natAbs ≤ pdist (0 : Pt ℤ) z :=
    Finset.le_sup (f := fun k => CoordAbs.cabs ((0 : Pt ℤ) k - z k)) (Finset.mem_univ j)
  rw [zero_sub, Int.natAbs_neg] at h
  have h' : ((z j).natAbs : ℝ) ≤ (pdist (0 : Pt ℤ) z : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_natAbs, Int.cast_abs] at h'

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Finset
variable {N : ℕ}

/-- `G` is given by the coefficients `c` on the fields with coordinates in finite sets. -/
def PolyRep (G : Field ℤ (Lie N) → ℝ) (M : ℕ) (c : (m : ℕ) → (Fin m → Slot N) → ℝ) : Prop :=
  ∀ (Z : Finset (Slot N)) (A : Field ℤ (Lie N)), (∀ x ∉ Z, coord A x = 0) →
    G A = ∑ m ∈ range (M + 1), ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Z), c m w * ∏ j, coord A (w j)

theorem coord_zero (x : Slot N) : coord (0 : Field ℤ (Lie N)) x = 0 := by
  simp [coord]

theorem coord_sum {l : ℕ} (t : Fin l → ℝ) (B : Fin l → Field ℤ (Lie N)) (x : Slot N) :
    coord (∑ j, t j • B j) x = ∑ j, t j * coord (B j) x := by
  simp [coord, Finset.sum_apply, inner_sum, inner_smul_right]

theorem coord_single (e : Link ℤ) (β : LieIdx N) (x : Slot N) :
    coord (Pi.single e (lieBasis N β) : Field ℤ (Lie N)) x = if x = (e, β) then 1 else 0 := by
  classical
  unfold coord
  by_cases h1 : x.1 = e
  · rw [h1, Pi.single_eq_same, OrthonormalBasis.inner_eq_ite]
    by_cases h2 : x.2 = β
    · simp [h2, Prod.ext_iff, h1]
    · simp [h2, Prod.ext_iff]
  · rw [Pi.single_eq_of_ne h1, inner_zero_right]
    simp [Prod.ext_iff, h1]

/-- The mixed derivative of `t ↦ G(Σ_j t_j B_j)` at `0`. -/
theorem tk_deriv {G : Field ℤ (Lie N) → ℝ} {M : ℕ} {c : (m : ℕ) → (Fin m → Slot N) → ℝ}
    (hG : PolyRep G M c) {l : ℕ} (B : Fin l → Field ℤ (Lie N)) (Z : Finset (Slot N))
    (hB : ∀ j, ∀ x ∉ Z, coord (B j) x = 0) :
    iteratedFDeriv ℝ l (fun t : Fin l → ℝ => G (∑ j, t j • B j)) 0 (fun j => Pi.single j 1) =
      if l ≤ M then ∑ σ : Equiv.Perm (Fin l), ∑ w ∈ Fintype.piFinset (fun _ : Fin l => Z),
        c l w * ∏ j, coord (B (σ j)) (w j) else 0 := by
  classical
  set Lw : Slot N → ((Fin l → ℝ) →L[ℝ] ℝ) := fun x =>
    ∑ j, coord (B j) x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l => ℝ) j with hLwd
  have hLw : ∀ x (t : Fin l → ℝ), Lw x t = coord (∑ j, t j • B j) x := by
    intro x t
    rw [coord_sum, hLwd]
    simp [mul_comm]
  have hLw1 : ∀ x (k : Fin l), Lw x (Pi.single k 1) = coord (B k) x := by
    intro x k
    rw [hLwd]
    simp [Pi.single_apply]
  set q : (m : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin l → ℝ) ℝ := fun m =>
    ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Z),
      c m w • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap
        (fun j => Lw (w j)) with hqd
  have hq : ∀ m (v : Fin m → Fin l → ℝ),
      q m v = ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Z), c m w * ∏ j, Lw (w j) (v j) := by
    intro m v
    rw [hqd]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply]
  set p : FormalMultilinearSeries ℝ (Fin l → ℝ) ℝ := fun m => if m ≤ M then q m else 0 with hpd
  have hf : HasFPowerSeriesOnBall (fun t : Fin l → ℝ => G (∑ j, t j • B j)) p 0 ⊤ := by
    refine ⟨?_, by simp, ?_⟩
    · rw [p.radius_eq_top_of_forall_image_add_eq_zero (M + 1) fun m => by
        rw [hpd]; simp only; rw [if_neg (by omega)]]
    · intro y _
      have hA : ∀ x ∉ Z, coord (∑ j, y j • B j) x = 0 := by
        intro x hx
        rw [coord_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [hB j x hx, mul_zero]
      rw [zero_add, hG Z _ hA]
      have h : HasSum (fun n => p n fun _ => y) (∑ m ∈ range (M + 1), p m fun _ => y) :=
        hasSum_sum_of_ne_finset_zero fun m hm => by
          rw [mem_range, not_lt] at hm
          rw [hpd]; simp only; rw [if_neg (by omega)]; rfl
      have e : (∑ m ∈ range (M + 1), ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Z),
          c m w * ∏ j, coord (∑ j, y j • B j) (w j)) = ∑ m ∈ range (M + 1), p m fun _ => y := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [hpd]; simp only; rw [if_pos (by omega), hq]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [hLw]
      rw [e]
      exact h
  rw [hf.iteratedFDeriv_eq_sum_of_completeSpace]
  rw [hpd]
  simp only
  split_ifs with hl
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hq]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hLw1]
  · simp

/-- The Taylor kernels are the symmetrised coefficients. -/
theorem tk_kernel {G : Field ℤ (Lie N) → ℝ} {M : ℕ} {c : (m : ℕ) → (Fin m → Slot N) → ℝ}
    (hG : PolyRep G M c) (d : ℕ) (z : Fin d → Slot N) :
    taylorKernelZ G d z =
      if d ≤ M then (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), c d (z ∘ σ) else 0 := by
  classical
  set B : Fin d → Field ℤ (Lie N) := fun j => Pi.single (z j).1 (lieBasis N (z j).2) with hBd
  have hB1 : ∀ j x, coord (B j) x = if x = z j then 1 else 0 := by
    intro j x
    rw [hBd]
    simp only
    rw [coord_single]
  have hB : ∀ j, ∀ x ∉ univ.image z, coord (B j) x = 0 := by
    intro j x hx
    rw [hB1, if_neg]
    rintro rfl
    exact hx (mem_image_of_mem z (mem_univ j))
  have h := tk_deriv hG B (univ.image z) hB
  unfold taylorKernelZ
  rw [hBd] at h
  rw [h]
  split_ifs with hd
  · congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e : ∀ w : Fin d → Slot N, (c d w * ∏ j, coord (B (σ j)) (w j)) =
        if w = z ∘ σ then c d w else 0 := by
      intro w
      simp only [hB1]
      by_cases hw : w = z ∘ σ
      · rw [if_pos hw, hw]
        simp
      · rw [if_neg hw]
        obtain ⟨j, hj⟩ : ∃ j, w j ≠ z (σ j) := by
          by_contra hc
          push Not at hc
          exact hw (funext hc)
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
    rw [hBd] at e
    simp only [e]
    rw [Finset.sum_ite_eq']
    rw [if_pos]
    rw [Fintype.mem_piFinset]
    intro j
    exact mem_image_of_mem z (mem_univ _)
  · simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {ε : ℝ} {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]

/-- The function `X ↦ lu (X (inl x))` depends only on the component `inl x`. -/
theorem taylorKernel_lu_ne (lu : Lie N → ℝ) (x : Fi) {d : ℕ} (s : Fin d → MSlot Fi Co N)
    (hs : taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl x))) d s ≠ 0) (i : Fin d) :
    (s i).1 = Sum.inl x := by
  have := mem_of_taylorKernel_ne_zero (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl x)))
    {Sum.inl x} (fun X Y h => by rw [h _ rfl]) s hs i
  simpa using this

/-- The sum over the fine links of the `lu` kernels has at most one nonzero term. -/
theorem summable_lu (lu : Lie N → ℝ) {d : ℕ} (hd : 1 ≤ d) (s : Fin d → MSlot Fi Co N) :
    Summable fun x : Fi => |taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl x))) d s| := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  refine summable_of_ne_finset_zero (s := ((s i0).1.getLeft?).toFinset) fun x hx => ?_
  by_contra h
  have h' : taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl x))) d s ≠ 0 := by
    intro h0; exact h (by rw [h0, abs_zero])
  apply hx
  rw [taylorKernel_lu_ne lu x s h' i0]
  simp

/-- The components of the mixed field read by `gZ K f`: the coarse link `f` and the free fine
links within distance `R₀ b` of `b f`. -/
def depZ (K : Construction N ε) (f : Link ℤ) : Set (FineZ K.b ⊕ Link ℤ) :=
  {k | k = Sum.inr f ∨ ∃ x : FineZ K.b, k = Sum.inl x ∧
    pdist (x.1.1 - coarseZ K.b f.1) 0 ≤ K.R₀ * K.b}

theorem gZ_dep (K : Construction N ε) (f : Link ℤ) (X Y : FineZ K.b ⊕ Link ℤ → Lie N)
    (h : ∀ k ∈ depZ K f, X k = Y k) : gZ K f X = gZ K f Y := by
  unfold gZ
  rw [h (Sum.inr f) (Or.inl rfl)]
  congr 3
  apply K.q_local
  intro e he
  simp only [translate, expField, fineFieldZ]
  split_ifs with ht
  · rfl
  · rw [h]
    refine Or.inr ⟨⟨_, ht⟩, rfl, ?_⟩
    simpa [ldist] using he

theorem abs_le_of_pdist_zero {p : Pt ℤ} {R : ℕ} (h : pdist p 0 ≤ R) (k : Dir) : |p k| ≤ R := by
  have : CoordAbs.cabs (p k - (0 : Pt ℤ) k) ≤ R :=
    le_trans (Finset.le_sup (f := fun i => CoordAbs.cabs (p i - (0 : Pt ℤ) i)) (Finset.mem_univ k)) h
  change Int.natAbs (p k - 0) ≤ R at this
  rw [sub_zero] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

/-- The coarse links `f` whose `gZ K f` reads a given component form a finite set. -/
def nearCoarse (K : Construction N ε) : FineZ K.b ⊕ Link ℤ → Finset (Link ℤ)
  | Sum.inr c => {c}
  | Sum.inl x => Fintype.piFinset (fun k => Finset.Icc (-(|x.1.1 k| + (K.R₀ * K.b : ℕ)))
      (|x.1.1 k| + (K.R₀ * K.b : ℕ))) ×ˢ Finset.univ

theorem mem_nearCoarse (K : Construction N ε) (f : Link ℤ) (k : FineZ K.b ⊕ Link ℤ)
    (hk : k ∈ depZ K f) : f ∈ nearCoarse K k := by
  rcases hk with rfl | ⟨x, rfl, hx⟩
  · simp [nearCoarse]
  · simp only [nearCoarse, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
      Finset.mem_univ, and_true]
    intro k
    have h1 := abs_le_of_pdist_zero hx k
    have hb : (1 : ℤ) ≤ K.b := by have := K.three_le_b; omega
    have h2 : |f.1 k| ≤ |(K.b : ℤ) * f.1 k| := by
      rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_pos (by omega)]; exact hb)
    have h3 : |(K.b : ℤ) * f.1 k| ≤ |x.1.1 k| + (K.R₀ * K.b : ℕ) := by
      have : (K.b : ℤ) * f.1 k = x.1.1 k - (x.1.1 - coarseZ K.b f.1) k := by
        simp [coarseZ]
      rw [this]
      exact (abs_sub _ _).trans (by simpa using h1)
    constructor <;> [skip; skip] <;>
      [exact neg_le_of_abs_le (h2.trans h3); exact le_of_abs_le (h2.trans h3)]

/-- The sum over the coarse links of the `gZ` kernels has finitely many nonzero terms. -/
theorem summable_gZ (K : Construction N ε) {d : ℕ} (hd : 1 ≤ d)
    (s : Fin d → MSlot (FineZ K.b) (Link ℤ) N) :
    Summable fun f : Link ℤ => |taylorKernel (gZ K f) d s| := by
  refine summable_of_ne_finset_zero (s := nearCoarse K (s ⟨0, hd⟩).1) fun f hf => ?_
  by_contra h
  have h' : taylorKernel (gZ K f) d s ≠ 0 := by intro h0; exact h (by rw [h0, abs_zero])
  exact hf (mem_nearCoarse K f _ (mem_of_taylorKernel_ne_zero _ _ (gZ_dep K f) s h' _))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set Metric
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α : Type*}

/-- The hypotheses on a family of terms. -/
structure Fam (T : α → E → ℝ) (r : ℝ) (n : ℕ) (M : α → ℝ) : Prop where
  smooth : ∀ i y, ‖y‖ < r → ContDiffAt ℝ n (T i) y
  bound : ∀ i y, ‖y‖ < r → ∀ k ≤ n, ‖iteratedFDeriv ℝ k (T i) y‖ ≤ M i
  summ : Summable M

/-- The slot bound in the direction `ι`. -/
def SlotBound (T : α → E → ℝ) (r : ℝ) (n : ℕ) (M lam : α → ℝ) (ι : G →L[ℝ] E) : Prop :=
  ∀ i y, ‖y‖ < r → ∀ k, k + 1 ≤ n → ∀ (u : Fin k → E) (Z : G),
    |iteratedFDeriv ℝ (k + 1) (T i) y (Fin.snoc u (ι Z))| ≤ M i * lam i * (∏ j, ‖u j‖) * ‖Z‖

/-- A function which is `C^n` on the ball with a slot bound in the direction `ι`. -/
structure Good (F : E → ℝ) (r : ℝ) (n : ℕ) (ι : G →L[ℝ] E) (Λ : ℝ) : Prop where
  smooth : ∀ y, ‖y‖ < r → ContDiffAt ℝ n F y
  slot : ∀ y, ‖y‖ < r → ∀ k, k + 1 ≤ n → ∀ (u : Fin k → E) (Z : G),
    |iteratedFDeriv ℝ (k + 1) F y (Fin.snoc u (ι Z))| ≤ Λ * (∏ j, ‖u j‖) * ‖Z‖

/-- The termwise Taylor series. -/
def pS (T : α → E → ℝ) : E → FormalMultilinearSeries ℝ E ℝ := fun y k => ∑' i, iteratedFDeriv ℝ k (T i) y

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.Fam

open scoped Nat
open Set Metric
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α : Type*}
variable {T : α → E → ℝ} {r : ℝ} {n : ℕ} {M : α → ℝ}

theorem contDiffOn_ball (h : Fam T r n M) (i : α) : ContDiffOn ℝ n (T i) (ball 0 r) :=
  fun y hy => (h.smooth i y (mem_ball_zero_iff.1 hy)).contDiffWithinAt

theorem continuousOn_iter (h : Fam T r n M) (i : α) {m : ℕ} (hm : m ≤ n) :
    ContinuousOn (iteratedFDeriv ℝ m (T i)) (ball 0 r) :=
  ((h.contDiffOn_ball i).continuousOn_iteratedFDerivWithin (by exact_mod_cast hm)
    isOpen_ball.uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen m isOpen_ball).symm

theorem hasFDerivAt_iter (h : Fam T r n M) (i : α) {m : ℕ} (hm : m < n) {z : E}
    (hz : z ∈ ball (0 : E) r) :
    HasFDerivAt (iteratedFDeriv ℝ m (T i)) (fderiv ℝ (iteratedFDeriv ℝ m (T i)) z) z := by
  have hd := ((h.contDiffOn_ball i).differentiableOn_iteratedFDerivWithin (by exact_mod_cast hm)
    isOpen_ball.uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen m isOpen_ball).symm
  exact ((hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt

theorem summable_iter (h : Fam T r n M) {m : ℕ} (hm : m ≤ n) {y : E} (hy : ‖y‖ < r) :
    Summable fun i => iteratedFDeriv ℝ m (T i) y :=
  Summable.of_norm_bounded h.summ fun i => h.bound i y hy m hm

theorem hasFTaylor (h : Fam T r n M) :
    HasFTaylorSeriesUpToOn n (fun y => ∑' i, T i y) (pS T) (ball 0 r) where
  zero_eq x hx := by
    have hx' := mem_ball_zero_iff.1 hx
    change (∑' i, iteratedFDeriv ℝ 0 (T i) x) 0 = _
    rw [ContinuousMultilinearMap.tsum_eval (h.summable_iter (Nat.zero_le _) hx')]
    simp
  fderivWithin m hm x hx := by
    have hm' : m < n := by exact_mod_cast hm
    have hx' := mem_ball_zero_iff.1 hx
    have hr : 0 < r := (norm_nonneg x).trans_lt hx'
    have hD : HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ m (T i) y)
        (∑' i, fderiv ℝ (iteratedFDeriv ℝ m (T i)) x) x :=
      hasFDerivAt_tsum_of_isPreconnected h.summ isOpen_ball
        (convex_ball (0 : E) r).isPreconnected (fun i y hy => h.hasFDerivAt_iter i hm' hy)
        (fun i y hy => by
          rw [norm_fderiv_iteratedFDeriv]
          exact h.bound i y (mem_ball_zero_iff.1 hy) (m + 1) hm')
        (mem_ball_self hr) (h.summable_iter hm'.le (by simpa using hr)) hx
    have e1 : (pS T x m.succ).curryLeft = ∑' i, fderiv ℝ (iteratedFDeriv ℝ m (T i)) x := by
      have := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E)
        ℝ).toContinuousLinearEquiv.toContinuousLinearMap.map_tsum (h.summable_iter hm' hx')
      exact this
    rw [e1]
    exact hD.hasFDerivWithinAt
  cont m hm := by
    have hm' : m ≤ n := by exact_mod_cast hm
    exact continuousOn_tsum (fun i => h.continuousOn_iter i hm') h.summ
      fun i y hy => h.bound i y (mem_ball_zero_iff.1 hy) m hm'

theorem contDiffAt (h : Fam T r n M) {y : E} (hy : ‖y‖ < r) :
    ContDiffAt ℝ n (fun y => ∑' i, T i y) y := by
  have := (h.hasFTaylor (n := n)).contDiffOn (n := (n : ℕ∞))
  exact (this.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)) :)

theorem iteratedFDeriv_eq (h : Fam T r n M) {m : ℕ} (hm : m ≤ n) {y : E} (hy : ‖y‖ < r) :
    iteratedFDeriv ℝ m (fun y => ∑' i, T i y) y = ∑' i, iteratedFDeriv ℝ m (T i) y := by
  have hy' : y ∈ ball (0 : E) r := mem_ball_zero_iff.2 hy
  rw [← iteratedFDerivWithin_of_isOpen m isOpen_ball hy',
    ← h.hasFTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hm)
      isOpen_ball.uniqueDiffOn hy']
  rfl

/-- **The sum of a family with slot bounds is good.** -/
theorem good (h : Fam T r n M) {lam : α → ℝ} {ι : G →L[ℝ] E} (hs : SlotBound T r n M lam ι)
    (hML : Summable fun i => M i * lam i) :
    Good (fun y => ∑' i, T i y) r n ι (∑' i, M i * lam i) where
  smooth y hy := h.contDiffAt hy
  slot y hy k hk u Z := by
    rw [h.iteratedFDeriv_eq hk hy, ContinuousMultilinearMap.tsum_eval (h.summable_iter hk hy)]
    have hsum : HasSum (fun i => M i * lam i * (∏ j, ‖u j‖) * ‖Z‖)
        ((∑' i, M i * lam i) * (∏ j, ‖u j‖) * ‖Z‖) := by
      have := ((hML.mul_right (∏ j, ‖u j‖)).mul_right ‖Z‖).hasSum
      rwa [tsum_mul_right, tsum_mul_right] at this
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hsum fun i => by
      rw [Real.norm_eq_abs]; exact hs i y hy k hk u Z

end YMFlow.Lib.Taylor.Fam

namespace YMFlow.Lib.Taylor.Good

open scoped Nat
open Set Metric
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α : Type*}
variable {F F' : E → ℝ} {r : ℝ} {n : ℕ} {ι : G →L[ℝ] E} {Λ Λ' : ℝ}

theorem mono (h : Good F r n ι Λ) (hΛ : Λ ≤ Λ') : Good F r n ι Λ' where
  smooth := h.smooth
  slot y hy k hk u Z := (h.slot y hy k hk u Z).trans (by
    gcongr)

theorem add (h : Good F r n ι Λ) (h' : Good F' r n ι Λ') :
    Good (fun y => F y + F' y) r n ι (Λ + Λ') where
  smooth y hy := (h.smooth y hy).add (h'.smooth y hy)
  slot y hy k hk u Z := by
    have e : (fun y => F y + F' y) = F + F' := rfl
    rw [e, iteratedFDeriv_add_apply ((h.smooth y hy).of_le (by exact_mod_cast hk))
      ((h'.smooth y hy).of_le (by exact_mod_cast hk)), _root_.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add (h.slot y hy k hk u Z) (h'.slot y hy k hk u Z)
    linarith

theorem sum {β : Type*} (s : Finset β) {Fs : β → E → ℝ} {Λs : β → ℝ}
    (h : ∀ b ∈ s, Good (Fs b) r n ι (Λs b)) :
    Good (fun y => ∑ b ∈ s, Fs b y) r n ι (∑ b ∈ s, Λs b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun y _ => by simpa using contDiffAt_const, fun y _ k _ u Z => ?_⟩
    have e : (fun y : E => ∑ b ∈ (∅ : Finset β), Fs b y) = fun _ => (0 : ℝ) := by simp
    rw [e, iteratedFDeriv_const_of_ne (by omega)]
    simp
  | insert b s hb ih =>
    have e : (fun y => ∑ b' ∈ insert b s, Fs b' y) = fun y => Fs b y + ∑ b' ∈ s, Fs b' y := by
      funext y; rw [Finset.sum_insert hb]
    rw [e, Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s)).add
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

/-- **Taylor's formula for the gradient along a ray**, for a good function. -/
theorem taylor (h : Good F r n ι Λ) (K : ℕ) (hK : K + 1 ≤ n) (P : E) (Z : G) {s : ℝ} (hs : 0 ≤ s)
    (hsP : s * ‖P‖ < r) :
    |fderiv ℝ F (s • P) (ι Z) - ∑ k ∈ Finset.range K,
        s ^ k / k ! * iteratedFDeriv ℝ (k + 1) F 0 (Fin.snoc (fun _ => P) (ι Z))| ≤
      s ^ K / K ! * (Λ * ‖P‖ ^ K * ‖Z‖) := by
  refine taylor_grad (r := r) K (fun y hy => (h.smooth y hy).of_le (by exact_mod_cast hK)) P (ι Z)
    hs hsP fun σ hσ => ?_
  have hσP : ‖σ • P‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)) hsP
  simpa [Finset.prod_const] using h.slot (σ • P) hσP K hK (fun _ => P) Z

end YMFlow.Lib.Taylor.Good

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow
variable {N : ℕ}

/-- Taylor data of order two at `0`. -/
def TD (f : ℝ → ℝ) (d : Fin 3 → ℝ) : Prop :=
  f 0 = d 0 ∧ ∃ f1 : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (f1 t) t) ∧ f1 0 = d 1 ∧ HasDerivAt f1 (2 * d 2) 0

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.TD

open Filter Topology
open YMFlow
variable {N : ℕ}

theorem taylor {f : ℝ → ℝ} {d : Fin 3 → ℝ} (h : TD f d) (n : Fin 3) : taylorCoeff n f = d n := by
  obtain ⟨h0, f1, hf, h1, h2⟩ := h
  have hd : deriv f =ᶠ[𝓝 0] f1 := hf.mono fun t ht => ht.deriv
  fin_cases n
  · simp [taylorCoeff, h0]
  · simp only [taylorCoeff, Fin.mk_one, Fin.isValue, iteratedDeriv_one, Nat.factorial_one,
      Nat.cast_one, div_one]
    rw [hd.eq_of_nhds, h1]
  · simp only [taylorCoeff, Fin.reduceFinMk, Fin.isValue]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv_eq, h2.deriv]
    norm_num

theorem congr {f g : ℝ → ℝ} {d : Fin 3 → ℝ} (h : TD f d) (hfg : f =ᶠ[𝓝 0] g) : TD g d := by
  obtain ⟨h0, f1, hf, h1, h2⟩ := h
  refine ⟨hfg.eq_of_nhds ▸ h0, f1, ?_, h1, h2⟩
  have := hfg.eventually_nhds
  filter_upwards [hf, this] with t ht ht'
  exact ht.congr_of_eventuallyEq (Filter.Eventually.mono ht' fun x hx => hx.symm)

theorem const (c : ℝ) : TD (fun _ => c) ![c, 0, 0] :=
  ⟨rfl, fun _ => 0, Eventually.of_forall fun t => hasDerivAt_const t c, rfl, by
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩

theorem add {f g : ℝ → ℝ} {d e : Fin 3 → ℝ} (hf : TD f d) (hg : TD g e) :
    TD (fun t => f t + g t) (d + e) := by
  obtain ⟨h0, f1, hf, h1, h2⟩ := hf
  obtain ⟨k0, g1, hg, k1, k2⟩ := hg
  refine ⟨by simp [h0, k0], fun t => f1 t + g1 t, ?_, by simp [h1, k1], ?_⟩
  · filter_upwards [hf, hg] with t ht ht'
    exact ht.add ht'
  · have h := h2.add k2
    rw [show 2 * (d + e) 2 = 2 * d 2 + 2 * e 2 by simp only [Pi.add_apply]; ring]
    exact h

theorem smul {f : ℝ → ℝ} {d : Fin 3 → ℝ} (c : ℝ) (hf : TD f d) : TD (fun t => c * f t) (c • d) := by
  obtain ⟨h0, f1, hf, h1, h2⟩ := hf
  refine ⟨by simp [h0], fun t => c * f1 t, ?_, by simp [h1], ?_⟩
  · filter_upwards [hf] with t ht
    exact ht.const_mul c
  · have h := h2.const_mul c
    rw [show 2 * (c • d) 2 = c * (2 * d 2) by simp only [Pi.smul_apply, smul_eq_mul]; ring]
    exact h

theorem neg {f : ℝ → ℝ} {d : Fin 3 → ℝ} (hf : TD f d) : TD (fun t => -f t) (-d) := by
  have := hf.smul (-1)
  simpa using this

theorem sub {f g : ℝ → ℝ} {d e : Fin 3 → ℝ} (hf : TD f d) (hg : TD g e) :
    TD (fun t => f t - g t) (d - e) := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

end YMFlow.Lib.Taylor.TD

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow
variable {N : ℕ}

/-- The product of Taylor data (the Leibniz rule). -/
def tdMul (d e : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![d 0 * e 0, d 0 * e 1 + d 1 * e 0, d 0 * e 2 + d 1 * e 1 + d 2 * e 0]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.TD

open Filter Topology
open YMFlow
variable {N : ℕ}

theorem mul {f g : ℝ → ℝ} {d e : Fin 3 → ℝ} (hf : TD f d) (hg : TD g e) :
    TD (fun t => f t * g t) (tdMul d e) := by
  obtain ⟨h0, f1, hf, h1, h2⟩ := hf
  obtain ⟨k0, g1, hg, k1, k2⟩ := hg
  have hf0 : HasDerivAt f (f1 0) 0 := hf.self_of_nhds
  have hg0 : HasDerivAt g (g1 0) 0 := hg.self_of_nhds
  refine ⟨by simp [tdMul, h0, k0], fun t => f1 t * g t + f t * g1 t, ?_, ?_, ?_⟩
  · filter_upwards [hf, hg] with t ht ht'
    exact ht.mul ht'
  · simp [tdMul, h0, k0, h1, k1]; ring
  · rw [show 2 * tdMul d e 2 = (2 * d 2 * g 0 + f1 0 * g1 0) + (f1 0 * g1 0 + f 0 * (2 * e 2)) by
      simp [tdMul, h0, k0, h1, k1]; ring]
    exact (h2.mul hg0).add (hf0.mul k2)

theorem sum {α : Type} (s : Finset α) {f : α → ℝ → ℝ} {d : α → Fin 3 → ℝ}
    (h : ∀ a ∈ s, TD (f a) (d a)) : TD (fun t => ∑ a ∈ s, f a t) (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (∑ a ∈ (∅ : Finset α), d a) = ![0, 0, 0] := by
      funext n; fin_cases n <;> simp
    simp only [Finset.sum_empty]
    rw [show (0 : Fin 3 → ℝ) = ![0, 0, 0] by simpa using h0]
    exact TD.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end YMFlow.Lib.Taylor.TD

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow
variable {N : ℕ}

/-- Taylor data of an entry of `E(tw)`. -/
theorem TD_Ead (X : Lie N) (w : ℝ) (α β : LieIdx N) :
    TD (fun t => Ead X (t * w) α β) ![(1 : LieEnd N) α β, w * adMat X α β, w ^ 2 / 2 * (adMat X * adMat X) α β] := by
  have hd : ∀ γ t, HasDerivAt (fun t => Ead X (t * w) α γ) (w * (Ead X (t * w) * adMat X) α γ) t := by
    intro γ t
    have h1 := hasDerivAt_Ead X (t * w) α γ
    have h2 : HasDerivAt (fun t : ℝ => t * w) w t := by simpa using (hasDerivAt_id t).mul_const w
    have h3 := h1.comp t h2
    rw [show w * (Ead X (t * w) * adMat X) α γ = (Ead X (t * w) * adMat X) α γ * w by ring]
    exact h3
  refine ⟨by simp [Ead_zero], fun t => w * (Ead X (t * w) * adMat X) α β,
    Eventually.of_forall (hd β), by simp [Ead_zero], ?_⟩
  have h2 : HasDerivAt (fun t => w * ∑ γ, Ead X (t * w) α γ * adMat X γ β)
      (w * ∑ γ, (w * (Ead X (0 * w) * adMat X) α γ) * adMat X γ β) 0 :=
    (HasDerivAt.fun_sum fun γ _ => (hd γ 0).mul_const (adMat X γ β)).const_mul w
  have e1 : (fun t => w * (Ead X (t * w) * adMat X) α β) = fun t => w * ∑ γ, Ead X (t * w) α γ * adMat X γ β := by
    funext t; rw [Matrix.mul_apply]
  have e2 : 2 * (![(1 : LieEnd N) α β, w * adMat X α β, w ^ 2 / 2 * (adMat X * adMat X) α β] : Fin 3 → ℝ) 2 =
      w * ∑ γ, (w * (Ead X (0 * w) * adMat X) α γ) * adMat X γ β := by
    simp only [zero_mul, Ead_zero, Matrix.one_mul]
    simp only [Matrix.cons_val, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    ring
  rw [e1, e2]
  exact h2

/-- `Ad(exp sX)` on a coordinate space with a position `rest` and a Lie index `lie`. -/
def Eidx {ι κ : Type} [DecidableEq κ] (X : Lie N) (rest : ι → κ) (lie : ι → LieIdx N) (s : ℝ) :
    Matrix ι ι ℝ := fun i j => if rest i = rest j then Ead X s (lie i) (lie j) else 0

/-- The fibres of `rest` are copies of the Lie index set. -/
def Fib {ι κ : Type} (rest : ι → κ) (lie : ι → LieIdx N) : Prop :=
  ∀ (i : ι) (l : LieIdx N), ∃! k, rest k = rest i ∧ lie k = l

theorem fib_sum {ι κ : Type} [Fintype ι] [DecidableEq κ] {rest : ι → κ} {lie : ι → LieIdx N}
    (hF : Fib rest lie) (i : ι) (g : LieIdx N → ℝ) :
    ∑ k, (if rest i = rest k then g (lie k) else 0) = ∑ l, g l := by
  classical
  -- the fibre of `rest i` is in bijection with `LieIdx N`
  let e : {k // rest k = rest i} ≃ LieIdx N :=
    { toFun := fun k => lie k.1
      invFun := fun l => ⟨(hF i l).choose, (hF i l).choose_spec.1.1⟩
      left_inv := fun k => Subtype.ext ((hF i (lie k.1)).unique (hF i (lie k.1)).choose_spec.1 ⟨k.2, rfl⟩)
      right_inv := fun l => (hF i l).choose_spec.1.2 }
  rw [← Finset.sum_filter]
  have : ∑ k ∈ Finset.univ.filter (fun k => rest i = rest k), g (lie k) =
      ∑ k : {k // rest k = rest i}, g (lie k.1) := by
    rw [Finset.sum_subtype]
    intro k; simp [eq_comm]
  rw [this]
  exact Fintype.sum_equiv e _ _ fun k => rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter Set
open YMFlow
variable {N : ℕ}

theorem exists_lgk (k : ℕ) : ∃ L : YMFlow.Lib.SUChart.Mat N → Lie N, ContDiff ℝ k L ∧ ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M := by
  have h4 : ContDiffAt ℝ k (YMFlow.Lib.SUChart.lg N) 1 := YMFlow.Lib.SUChart.contDiffAt_lg.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h4.eventually (by simp))
  let φ : ContDiffBump (1 : YMFlow.Lib.SUChart.Mat N) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun M => φ M • YMFlow.Lib.SUChart.lg N M, contDiff_iff_contDiffAt.2 fun M => ?_, ?_⟩
  · by_cases hM : M ∈ Metric.ball (1 : YMFlow.Lib.SUChart.Mat N) r
    · exact (φ.contDiff.contDiffAt).smul (hball M hM)
    · have hc : M ∈ (Metric.closedBall (1 : YMFlow.Lib.SUChart.Mat N) (r / 2))ᶜ := by
        intro h
        apply hM
        exact Metric.closedBall_subset_ball (by linarith) h
      have hev : (fun M => φ M • YMFlow.Lib.SUChart.lg N M) =ᶠ[𝓝 M] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hc] with M' hM'
        have : φ M' = 0 := by
          apply Function.notMem_support.1
          rw [φ.support_eq]
          intro h
          exact hM' (Metric.ball_subset_closedBall h)
        rw [this, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [Metric.closedBall_mem_nhds (1 : YMFlow.Lib.SUChart.Mat N) (show (0 : ℝ) < r / 4 by positivity)]
      with M hM
    rw [φ.one_of_mem_closedBall hM, one_smul]

end YMFlow.Lib.Taylor
