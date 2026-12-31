module

public import YMFlow.M3.Proofs.Graphs.CondOn
public import YMFlow.Lib.Critical.RY4

/-!
# x.graphs, stage 3i: convergence of the kernels on the tori to those on `ℤ⁴`

The partial sums of the resolvent series converge, since a path of `n` steps of `ℤ⁴` projects to one of the torus, and the
remainders are small uniformly in the torus.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow Filter Topology
open scoped Classical ContDiff ENNReal

variable {N : ℕ}

/-! ## Calculus -/

theorem JC.of_eventually {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℕ → V → W} {g : V → W} (hf : ∀ m, ContDiff ℝ ω (f m)) (hg : ContDiff ℝ ω g) (h : ∀ᶠ m in atTop, f m = g) :
    JC f g := by
  refine ⟨hf, hg, fun k => ?_⟩
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (h.mono fun m hm => ?_)
  have e : (fun x => f m x - g x) = fun _ : V => (0 : W) := by funext x; rw [hm, sub_self]
  beta_reduce
  rw [e, iteratedFDeriv_fun_zero]
  simp

theorem tendsto_of_split {a : ℕ → ℝ} {a0 : ℝ} {b : ℕ → ℕ → ℝ} {b0 ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (h1 : ∀ n m, |a m - b n m| ≤ ρ n) (h2 : ∀ n, |a0 - b0 n| ≤ ρ n) (hb : ∀ n, Tendsto (b n) atTop (𝓝 (b0 n))) :
    Tendsto a atTop (𝓝 a0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (hρ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hb n) (ε / 3) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  have h3 := hM m hm
  rw [Real.dist_eq] at h3 ⊢
  have e : a m - a0 = (a m - b n m) + (b n m - b0 n) - (a0 - b0 n) := by ring
  rw [e]
  have := (abs_sub _ _).trans (add_le_add_left (abs_add_le (a m - b n m) (b n m - b0 n)) |a0 - b0 n|)
  linarith [h1 n m, h2 n]

/-! ## Projections of finitely many labels -/

/-! ## The fields along finitely many links -/

/-- The field `Σ_i t_i v_i` at the links `es i`. -/
noncomputable def fldT {R : Type} [DecidableEq R] {l : ℕ} (es : Fin l → Link R) (v : Fin l → Lie N) (t : Fin l → ℝ) : Field R (Lie N) :=
  0 + ∑ i, t i • atLink (es i) (v i)

/-- The value at a link as a linear map. -/
noncomputable def fldL {R : Type} {l : ℕ} (es : Fin l → Link R) (v : Fin l → Lie N) (e : Link R) :
    (Fin l → ℝ) →L[ℝ] Lie N :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l => ℝ) i).smulRight (if e = es i then v i else 0)

theorem fldT_apply {R : Type} [DecidableEq R] {l : ℕ} (es : Fin l → Link R) (v : Fin l → Lie N) (t : Fin l → ℝ) (e : Link R) :
    fldT es v t e = fldL es v e t := by
  unfold fldT fldL
  rw [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, atLink, Pi.single_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  congr

/-- The data of `GaugeCond.Converges`. -/
structure ConvD (N : ℕ) where
  U : Field ℤ (SU N)
  Ls : ℕ → ℕ+
  Us : (m : ℕ) → Field (Torus (Ls m)) (SU N)
  hL : Tendsto (fun m => (Ls m : ℕ)) atTop atTop
  hU : ∀ e, Tendsto (fun m => Us m (projLink (Ls m) e)) atTop (𝓝 (U e))

variable (Q : ConvD N) {l : ℕ} (es : Fin l → Link ℤ) (v : Fin l → Lie N)

theorem ConvD.fld_eventually (e : Link ℤ) :
    ∀ᶠ m in atTop, fldL (fun i => projLink (Q.Ls m) (es i)) v (projLink (Q.Ls m) e) = fldL es v e := by
  have h := eventually_all.2 fun i => YMFlow.Lib.Critical.projLink_eq_ev Q.hL e (es i)
  filter_upwards [h] with m hm
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  by_cases h : e = es i
  · rw [if_pos h, if_pos ((hm i).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((hm i).1 h')]

section Walks

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem ConvD.jc_Ad (ρ : Rep N V) (e : Link ℤ) :
    JC (fun m t => ρ.Ad (expMul (fldT (fun i => projLink (Q.Ls m) (es i)) v t) (Q.Us m) (projLink (Q.Ls m) e)))
      (fun t => ρ.Ad (expMul (fldT es v t) Q.U e)) := by
  have e1 : ∀ {R : Type} [DecidableEq R] (es : Fin l → Link R) (U : Field R (SU N)) (f : Link R) (t : Fin l → ℝ),
      ρ.Ad (expMul (fldT es v t) U f) = ContinuousLinearMap.mul ℝ (V →L[ℝ] V)
        (NormedSpace.exp ((ρ.ad.comp (fldL es v f)) t)) (ρ.Ad (U f)) := by
    intro R _ es U f t
    show ρ.Ad (expSU (fldT es v t f) * U f) = _
    rw [ρ.mul, fldT_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.comp_apply, ρ.exp_ad]
  simp only [e1]
  refine JC.bilin _ (JC.of_eventually (fun m => contDiff_expA.comp (ContinuousLinearMap.contDiff _))
    (contDiff_expA.comp (ContinuousLinearMap.contDiff _)) ?_) (JC.const ((ρ.cont.tendsto _).comp (Q.hU e)))
  filter_upwards [Q.fld_eventually es v e] with m hm
  rw [hm]

theorem ConvD.jc_Ad_inv (ρ : Rep N V) (e : Link ℤ) :
    JC (fun m t => ρ.Ad (expMul (fldT (fun i => projLink (Q.Ls m) (es i)) v t) (Q.Us m) (projLink (Q.Ls m) e))⁻¹)
      (fun t => ρ.Ad (expMul (fldT es v t) Q.U e)⁻¹) := by
  have e1 : ∀ {R : Type} [DecidableEq R] (es : Fin l → Link R) (U : Field R (SU N)) (f : Link R) (t : Fin l → ℝ),
      ρ.Ad (expMul (fldT es v t) U f)⁻¹ = ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (ρ.Ad (U f)⁻¹)
        (NormedSpace.exp ((ρ.ad.comp (-fldL es v f)) t)) := by
    intro R _ es U f t
    show ρ.Ad (expSU (fldT es v t f) * U f)⁻¹ = _
    rw [mul_inv_rev, ρ.mul, fldT_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ρ.exp_ad, YMFlow.Lib.SUChart.expSU_neg]
  simp only [e1]
  refine JC.bilin _ (JC.const ((ρ.cont.tendsto _).comp (Q.hU e).inv))
    (JC.of_eventually (fun m => contDiff_expA.comp (ContinuousLinearMap.contDiff _))
      (contDiff_expA.comp (ContinuousLinearMap.contDiff _)) ?_)
  filter_upwards [Q.fld_eventually es v e] with m hm
  rw [hm]

/-- The walks on the tori are the projections of the walk on `ℤ⁴`. -/
structure Compat (Q : ConvD N) (W : WalkW ℤ) (Ws : (m : ℕ) → WalkW (Torus (Q.Ls m))) : Prop where
  hp : ∀ m μ x, (Ws m).wp μ (proj (Q.Ls m) x) = W.wp μ x
  hm : ∀ m μ x, (Ws m).wm μ (proj (Q.Ls m) x) = W.wm μ x
  hq : ∀ m, (Ws m).q = W.q

variable {W : WalkW ℤ} {Ws : (m : ℕ) → WalkW (Torus (Q.Ls m))}

theorem ConvD.jc_step (hW : Compat Q W Ws) (ρ : Rep N V) {φs : (m : ℕ) → (Fin l → ℝ) → Pt (Torus (Q.Ls m)) → V}
    {φ : (Fin l → ℝ) → Pt ℤ → V} (h : ∀ x, JC (fun m t => φs m t (proj (Q.Ls m) x)) fun t => φ t x) (x : Pt ℤ) :
    JC (fun m t => stepF (Ws m) ρ (expMul (fldT (fun i => projLink (Q.Ls m) (es i)) v t) (Q.Us m)) (φs m t)
      (proj (Q.Ls m) x)) fun t => stepF W ρ (expMul (fldT es v t) Q.U) (φ t) x := by
  have e1 : ∀ m μ, proj (Q.Ls m) x + unit μ = proj (Q.Ls m) (x + unit μ) := fun m μ => by rw [Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_unit]
  have e2 : ∀ m μ, proj (Q.Ls m) x - unit μ = proj (Q.Ls m) (x - unit μ) := fun m μ => by rw [Lib.Misc.proj_sub, YMFlow.Lib.Misc.proj_unit]
  unfold stepF
  simp only [hW.hp, hW.hm, e1, e2]
  refine JC.sum _ fun μ => JC.add ?_ ?_
  · exact (JC.bilin (ContinuousLinearMap.apply ℝ V).flip (Q.jc_Ad es v ρ (x, μ)) (h (x + unit μ))).clm
      (W.wp μ x • ContinuousLinearMap.id ℝ V)
  · exact (JC.bilin (ContinuousLinearMap.apply ℝ V).flip (Q.jc_Ad_inv es v ρ (x - unit μ, μ)) (h (x - unit μ))).clm
      (W.wm μ x • ContinuousLinearMap.id ℝ V)

theorem ConvD.jc_iter (hW : Compat Q W Ws) (ρ : Rep N V) (n : ℕ) :
    ∀ {φs : (m : ℕ) → (Fin l → ℝ) → Pt (Torus (Q.Ls m)) → V} {φ : (Fin l → ℝ) → Pt ℤ → V},
      (∀ x, JC (fun m t => φs m t (proj (Q.Ls m) x)) fun t => φ t x) → ∀ x,
      JC (fun m t => (stepF (Ws m) ρ (expMul (fldT (fun i => projLink (Q.Ls m) (es i)) v t) (Q.Us m)))^[n] (φs m t)
        (proj (Q.Ls m) x)) fun t => (stepF W ρ (expMul (fldT es v t) Q.U))^[n] (φ t) x := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro φs φ h x
    simp only [Function.iterate_succ_apply]
    exact ih (Q.jc_step es v hW ρ h) x

end Walks

end YMFlow.M3.Proofs.Graphs
