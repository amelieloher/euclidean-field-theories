module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor10

/-!
# YMFlow.Lib.Critical.Critical05

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritField.Loc.Log`
- `YMFlow.M2.Proofs.CritField.Loc.Change`
- `YMFlow.M2.Proofs.CritField.Lp.Tsum`
- `YMFlow.M2.Proofs.CritField.Gen.Terms`
- `YMFlow.M2.Proofs.CritField.Gen.Slice`
- `YMFlow.M2.Proofs.CritField.Gen.Uniform`
- `YMFlow.M2.Proofs.CritField.Gen.Hess`
- `YMFlow.M2.Proofs.CritField.Gen.HessRep`
- `YMFlow.M2.Proofs.CritField.Gen.HessRep2`
- `YMFlow.M2.Proofs.CritField.Gen.Quad`
- `YMFlow.M2.Proofs.CritField.Gen.Affine`
- `YMFlow.M1.Proofs.CondLaw.TreeMeas`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical.SUFacts

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}
variable {c₁ : ℝ}

theorem exp_lam (h : SUFacts N c₁) {p₀ p : Lie N × Lie N} (h0 : ‖p₀‖ < c₁ / 4) (hp : ‖p‖ < c₁ / 4) :
    expSU (h.lam p₀ p) * (expSU p₀.1 * expSU p₀.2) = expSU p.1 * expSU p.2 := by
  have hV := h.absSU_lamSU_lt h0 hp
  rw [lam, h.Lg_eq hV, h.exp_log hV, lamSU_mul]

theorem lam_self (h : SUFacts N c₁) (p : Lie N × Lie N) : h.lam p p = 0 := by
  have h0 : logSU (1 : SU N) = 0 := by
    rw [← YMFlow.Lib.SUChart.expSU_zero']; exact h.log_exp (by rw [norm_zero]; exact h.c₁_pos)
  have h1 : absSU (1 : SU N) < c₁ := by
    have := h.exp 0
    rw [YMFlow.Lib.SUChart.expSU_zero', norm_zero] at this
    exact this.trans_lt h.c₁_pos
  rw [lam, lamSU_self, h.Lg_eq h1, h0]

end YMFlow.Lib.Critical.SUFacts

namespace YMFlow.Lib.Critical

open scoped Topology
variable {N : ℕ}

theorem UF_not_mem {S : Finset (Link ℤ)} (p : PS N S) {e : Link ℤ} (he : e ∉ S) : UF S p e = 1 := by
  simp [UF, expMul, expField, extendZero, he, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped Topology
variable {N : ℕ}
variable {c₁ : ℝ} (h : SUFacts N c₁) {S : Finset (Link ℤ)}

theorem UF_change {p₀ p : PS N S} (h0 : ‖p₀‖ < c₁ / 4) (hp : ‖p‖ < c₁ / 4) :
    expMul (extendZero S (lamV h p₀ p)) (UF S p₀) = UF S p := by
  funext e
  by_cases he : e ∈ S
  · rw [expMul, UF_mem p₀ he, UF_mem p he]
    simp only [extendZero, dif_pos he, lamV]
    exact h.exp_lam ((norm_pair_apply_le p₀ ⟨e, he⟩).trans_lt h0)
      ((norm_pair_apply_le p ⟨e, he⟩).trans_lt hp)
  · rw [expMul, UF_not_mem p₀ he, UF_not_mem p he]
    simp [extendZero, he, YMFlow.Lib.SUChart.expSU_zero']

theorem lamV_self (p : PS N S) : lamV h p p = 0 := funext fun _ => h.lam_self _

/-- Near `p₀` every function of the field `exp(A)exp(a)` is its chart at `p₀` composed with `λ`. -/
theorem comp_UF_eventually {G : Type*} (f : Field ℤ (SU N) → G) {p₀ : PS N S} (hp : ‖p₀‖ ≤ c₁ / 8) :
    (fun p => f (UF S p)) =ᶠ[𝓝 p₀]
      (fun a : S → Lie N => f (expMul (extendZero S a) (UF S p₀))) ∘ lamV h p₀ := by
  have hc := h.c₁_pos
  have hmem : Metric.ball (0 : PS N S) (c₁ / 4) ∈ 𝓝 p₀ :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  filter_upwards [hmem] with p hp'
  rw [Metric.mem_ball, dist_zero_right] at hp'
  rw [Function.comp_apply, UF_change h (by linarith) hp']

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
universe u v
variable {J : Type v} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The weighted sum `y ↦ Σ_t w_t y_t` on `ℓ∞`, of norm at most `Σ_t w_t`. -/
def wsum (w : J → ℝ) (hw : Summable w) (hw0 : ∀ t, 0 ≤ w t) : lp (fun _ : J => F) ∞ →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' t, w t • y t
      map_add' := fun y y' => by
        rw [← (YMFlow.Lib.Series.summable_wsum hw hw0 y).tsum_add (YMFlow.Lib.Series.summable_wsum hw hw0 y')]
        refine tsum_congr fun t => ?_
        rw [lp.coeFn_add, Pi.add_apply, smul_add]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← (YMFlow.Lib.Series.summable_wsum hw hw0 y).tsum_const_smul c]
        refine tsum_congr fun t => ?_
        rw [lp.coeFn_smul, Pi.smul_apply, smul_comm] }
    (∑' t, w t) fun y => by
      change ‖∑' t, w t • y t‖ ≤ (∑' t, w t) * ‖y‖
      refine (norm_tsum_le_tsum_norm (YMFlow.Lib.Series.summable_norm_wsum hw hw0 y)).trans ?_
      rw [← tsum_mul_right]
      refine (YMFlow.Lib.Series.summable_norm_wsum hw hw0 y).tsum_le_tsum (fun t => ?_) (hw.mul_right _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 t)]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y t) (hw0 t)

theorem wsum_apply {w : J → ℝ} (hw : Summable w) (hw0 : ∀ t, 0 ≤ w t) (y : lp (fun _ : J => F) ∞) :
    wsum w hw hw0 y = ∑' t, w t • y t := rfl

theorem norm_wsum_le {w : J → ℝ} (hw : Summable w) (hw0 : ∀ t, 0 ≤ w t) :
    ‖(wsum w hw hw0 : lp (fun _ : J => F) ∞ →L[ℝ] F)‖ ≤ ∑' t, w t :=
  LinearMap.mkContinuous_norm_le _ (tsum_nonneg hw0) _

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
universe u v
variable {J : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem tsum_contDiffOn_aux (φ : J → E → F) {s : Set E} (hs : IsOpen s) (u : J → ℕ → ℝ)
    (hu0 : ∀ t k, 0 ≤ u t k) (hu : ∀ k, Summable fun t => u t k)
    (hφ : ∀ t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ t) s)
    (hb : ∀ t, ∀ x ∈ s, ∀ k, ‖iteratedFDeriv ℝ k (φ t) x‖ ≤ u t k) (n : ℕ) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => ∑' t, φ t x) s ∧
      ∀ x ∈ s, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun x => ∑' t, φ t x) x‖ ≤
        ∑' t, ∑ j ∈ Finset.range (n + 2), u t j := by
  set w : J → ℝ := fun t => ∑ j ∈ Finset.range (n + 2), u t j with hwdef
  have hw0 : ∀ t, 0 ≤ w t := fun t => Finset.sum_nonneg fun j _ => hu0 t j
  have hw : Summable w := summable_sum fun j _ => hu j
  have hle : ∀ t j, j ≤ n + 1 → u t j ≤ w t := fun t j hj =>
    Finset.single_le_sum (f := u t) (fun i _ => hu0 t i) (Finset.mem_range.2 (by omega))
  set ψ : J → E → F := fun t => (w t)⁻¹ • φ t with hψ
  have hψc : ∀ t, ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (ψ t) s := fun t =>
    ((hφ t).of_le (by exact_mod_cast le_top)).const_smul _
  have hψb : ∀ t, ∀ x ∈ s, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k (ψ t) x‖ ≤ 1 := by
    intro t x hx k hk
    have hca : ContDiffAt ℝ k (φ t) x :=
      ((hφ t).contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    show ‖iteratedFDeriv ℝ k ((w t)⁻¹ • φ t) x‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply hca, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (hw0 t))]
    rcases (hw0 t).lt_or_eq with hpos | hzero
    · rw [inv_mul_le_iff₀ hpos, mul_one]
      exact (hb t x hx k).trans (hle t k hk)
    · rw [← hzero, inv_zero, zero_mul]
      exact zero_le_one
  obtain ⟨hcA, hbA⟩ := YMFlow.Lib.Resolvent.famLp_contDiffOn n ψ hs zero_le_one hψc hψb
  set S : lp (fun _ : J => F) ∞ →L[ℝ] F := wsum w hw hw0 with hS
  have heq : ∀ x ∈ s, (∑' t, φ t x) = S (YMFlow.Lib.Resolvent.famLp ψ x) := by
    intro x hx
    have hm : Memℓp (fun t => ψ t x) ∞ := YMFlow.Lib.Resolvent.memℓp_of_bound fun t => by
      simpa [norm_iteratedFDeriv_zero] using hψb t x hx 0 (by omega)
    rw [hS, wsum_apply, YMFlow.Lib.Resolvent.famLp]
    refine tsum_congr fun t => ?_
    rw [YMFlow.Lib.Resolvent.lpOf_apply hm]
    rcases (hw0 t).lt_or_eq with hpos | hzero
    · rw [hψ]
      change φ t x = w t • ((w t)⁻¹ • φ t x)
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · have h0 : ‖φ t x‖ ≤ 0 := by
        have := (hb t x hx 0).trans (hle t 0 (by omega))
        rwa [norm_iteratedFDeriv_zero, ← hzero] at this
      rw [norm_le_zero_iff.1 h0, ← hzero, zero_smul]
  refine ⟨(S.contDiff.comp_contDiffOn hcA).congr heq, fun x hx k hk => ?_⟩
  have hev : (fun x => ∑' t, φ t x) =ᶠ[𝓝 x] (S ∘ YMFlow.Lib.Resolvent.famLp ψ) := by
    filter_upwards [hs.mem_nhds hx] with z hz
    exact heq z hz
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
  have hca : ContDiffAt ℝ (n : WithTop ℕ∞) (YMFlow.Lib.Resolvent.famLp ψ) x := hcA.contDiffAt (hs.mem_nhds hx)
  calc ‖iteratedFDeriv ℝ k (S ∘ YMFlow.Lib.Resolvent.famLp ψ) x‖ ≤ ‖S‖ * ‖iteratedFDeriv ℝ k (YMFlow.Lib.Resolvent.famLp ψ) x‖ :=
        S.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hk)
    _ ≤ (∑' t, w t) * 1 :=
        mul_le_mul (norm_wsum_le hw hw0) (hbA x hx k hk) (norm_nonneg _) (tsum_nonneg hw0)
    _ = ∑' t, w t := mul_one _

/-- **Smooth series**: a series of `C^∞` functions whose derivatives of each order have summable bounds on
an open set is `C^∞` there, with bounds. -/
theorem tsum_contDiffOn_top (φ : J → E → F) {s : Set E} (hs : IsOpen s) (u : J → ℕ → ℝ)
    (hu0 : ∀ t k, 0 ≤ u t k) (hu : ∀ k, Summable fun t => u t k)
    (hφ : ∀ t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ t) s)
    (hb : ∀ t, ∀ x ∈ s, ∀ k, ‖iteratedFDeriv ℝ k (φ t) x‖ ≤ u t k) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∑' t, φ t x) s ∧
      ∀ x ∈ s, ∀ k, ‖iteratedFDeriv ℝ k (fun x => ∑' t, φ t x) x‖ ≤
        ∑' t, ∑ j ∈ Finset.range (k + 2), u t j :=
  ⟨contDiffOn_infty.2 fun n => (tsum_contDiffOn_aux φ hs u hu0 hu hφ hb n).1,
    fun x hx k => (tsum_contDiffOn_aux φ hs u hu0 hu hφ hb k).2 x hx k le_rfl⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}
variable [FiniteDimensional ℝ V]
variable (T)
variable {T}

theorem gterm_bound {ρ : ℝ} (hT : T.Good ρ) (e : 𝔏) (t : T.J) :
    ∀ z ∈ Metric.ball (0 : FZ 𝔏 Y V) ρ, ∀ k,
      ‖iteratedFDeriv ℝ k (T.gterm e t) z‖ ≤ Module.finrank ℝ V * T.bAt e (k + 1) t := by
  intro z hz k
  have hzo := Metric.isOpen_ball.mem_nhds hz
  by_cases he : e ∈ T.S t
  · rw [bAt, if_pos he]
    have hP : ∀ α, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => fderiv ℝ (T.τ t) y (ιe Y e (bas V α))) z := fun α =>
      (((hT.smooth t).fderiv_of_isOpen Metric.isOpen_ball top_succ_le).clm_apply
        contDiffOn_const).contDiffAt hzo
    have hPi : ‖iteratedFDeriv ℝ k (fun y => fun α => fderiv ℝ (T.τ t) y (ιe Y e (bas V α))) z‖
        ≤ T.b t (k + 1) :=
      YMFlow.Lib.Taylor.norm_iteratedFDeriv_pi_le_Mixed (by exact_mod_cast le_top) hP ((norm_nonneg _).trans
        (hT.bound t z hz (k + 1))) fun α =>
        (norm_iteratedFDeriv_fderiv_apply_le Metric.isOpen_ball (hT.smooth t) hz _ k).trans
          (by
            rw [show ‖ιe Y e (bas V α)‖ = 1 by
              rw [ιe_apply, Prod.norm_def, lp.norm_single (by norm_num), norm_zero,
                (bas V).orthonormal.1 α]
              exact max_eq_left zero_le_one, mul_one]
            exact hT.bound t z hz (k + 1))
    calc ‖iteratedFDeriv ℝ k (T.gterm e t) z‖
        ≤ ‖(fromCoord : (BIdx V → ℝ) →L[ℝ] V)‖ *
            ‖iteratedFDeriv ℝ k (fun y => fun α => fderiv ℝ (T.τ t) y (ιe Y e (bas V α))) z‖ :=
          fromCoord.norm_iteratedFDeriv_comp_left (contDiffAt_pi.2 hP) (by exact_mod_cast le_top)
      _ ≤ Module.finrank ℝ V * T.b t (k + 1) :=
          mul_le_mul norm_fromCoord_le hPi (norm_nonneg _) (by positivity)
  · rw [bAt, if_neg he, mul_zero]
    have hzero : T.gterm e t =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hzo] with w hw
      have hd : DifferentiableAt ℝ (T.τ t) w :=
        ((hT.smooth t).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
      rw [gterm]
      have : (fun α => fderiv ℝ (T.τ t) w (ιe Y e (bas V α))) = 0 := by
        funext α
        exact hT.fderiv_off t (by rw [ιe_apply]) (off_of_not_mem he _) w hd
      rw [this, map_zero]
    rw [(hzero.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
      norm_zero]

/-- The gradient at one link is `C^∞` on the ball, with derivatives bounded uniformly in the link. -/
theorem gradAt_smooth {ρ : ℝ} (hT : T.Good ρ) (e : 𝔏) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (T.gradAt e) (Metric.ball 0 ρ) ∧
      ∀ z ∈ Metric.ball (0 : FZ 𝔏 Y V) ρ, ∀ k,
        ‖iteratedFDeriv ℝ k (T.gradAt e) z‖ ≤ gradBound hT k := by
  obtain ⟨h1, h2⟩ := tsum_contDiffOn_top (fun t => T.gterm e t) Metric.isOpen_ball
    (fun t k => Module.finrank ℝ V * T.bAt e (k + 1) t)
    (fun t k => mul_nonneg (by positivity) (bAt_nonneg hT e (k + 1) t))
    (fun k => (hT.summ (k + 1) e).mul_left _) (fun t => hT.gterm_smooth e t)
    (fun t => hT.gterm_bound e t)
  refine ⟨h1, fun z hz k => (h2 z hz k).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun j _ => (hT.summ (j + 1) e).mul_left _)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((hT.sbound (j + 1)).choose_spec.2 e) (by positivity)

/-- **The gradient is `C^∞`** on the ball, with bounded derivatives. -/
theorem grad_smooth {ρ : ℝ} (hT : T.Good ρ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T.grad (Metric.ball 0 ρ) ∧
      ∀ z ∈ Metric.ball (0 : FZ 𝔏 Y V) ρ, ∀ k,
        ‖iteratedFDeriv ℝ k T.grad z‖ ≤ psum (gradBound hT) k :=
  famLp_contDiffOn_top (fun e z => T.gradAt e z) Metric.isOpen_ball (gradBound hT)
    (gradBound_nonneg hT) (fun e => (hT.gradAt_smooth e).1) fun e => (hT.gradAt_smooth e).2

theorem grad_apply {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (e : 𝔏) : T.grad z e = T.gradAt e z := by
  refine YMFlow.Lib.Resolvent.lpOf_apply (YMFlow.Lib.Resolvent.memℓp_of_bound (M := gradBound hT 0) fun e' => ?_) e
  simpa [norm_iteratedFDeriv_zero] using (hT.gradAt_smooth e').2 z hz 0

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {T : LocalFam 𝔏 Y V}
variable [FiniteDimensional ℝ V]

theorem summable_inner_gterm {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (e : 𝔏) : Summable fun t => T.gterm e t z := by
  refine Summable.of_norm_bounded (g := fun t => (Module.finrank ℝ V : ℝ) * T.bAt e 1 t)
    ((hT.summ 1 e).mul_left _) fun t => ?_
  simpa [norm_iteratedFDeriv_zero] using hT.gterm_bound e t z hz 0

/-- **The derivative of a slice is the pairing with the gradient.** -/
theorem tsum_fderiv_eq {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    {w : FZ 𝔏 Y V} (hw2 : w.2 = 0) {F : Finset 𝔏} (hwF : ∀ e ∉ F, w.1 e = 0) :
    ∑' t, fderiv ℝ (T.τ t) z w = ∑ e ∈ F, inner ℝ (T.gradAt e z) (w.1 e) := by
  have h1 : ∀ t, fderiv ℝ (T.τ t) z w = ∑ e ∈ F, inner ℝ (T.gterm e t z) (w.1 e) := fun t => by
    conv_lhs => rw [eq_sum_ιe hw2 hwF]
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ => (inner_gterm e t z _).symm
  simp_rw [h1]
  rw [Summable.tsum_finsetSum fun e _ => ?_]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [gradAt]
    have := (innerSL ℝ (w.1 e)).map_tsum (hT.summable_inner_gterm hz e)
    simp only [innerSL_apply_apply] at this
    rw [real_inner_comm, this]
    exact tsum_congr fun t => real_inner_comm _ _
  · have := (innerSL ℝ (w.1 e)).summable (hT.summable_inner_gterm hz e)
    simp only [innerSL_apply_apply] at this
    exact this.congr fun t => real_inner_comm _ _

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ V]
  {T : LocalFam 𝔏 Y V}

theorem grad_bound {ρ : ℝ} (hT : T.Good ρ) {Mb : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Mb k)
    (hM : ∀ k e, ∑' t, T.bAt e k t ≤ Mb k) :
    ∀ z ∈ Metric.ball (0 : FZ 𝔏 Y V) ρ, ∀ k,
      ‖iteratedFDeriv ℝ k T.grad z‖ ≤ psum (gbd (Module.finrank ℝ V) Mb) k := by
  refine (famLp_contDiffOn_top (fun e z => T.gradAt e z) Metric.isOpen_ball (gbd (Module.finrank ℝ V) Mb)
    (gbd_nonneg h0) (fun e => (hT.gradAt_smooth e).1) fun e z hz k => ?_).2
  obtain ⟨-, h2⟩ := tsum_contDiffOn_top (fun t => T.gterm e t) Metric.isOpen_ball
    (fun t k => Module.finrank ℝ V * T.bAt e (k + 1) t)
    (fun t k => mul_nonneg (by positivity) (bAt_nonneg hT e (k + 1) t))
    (fun k => (hT.summ (k + 1) e).mul_left _) (fun t => hT.gterm_smooth e t)
    (fun t => hT.gterm_bound e t)
  refine (h2 z hz k).trans ?_
  rw [Summable.tsum_finsetSum (fun j _ => (hT.summ (j + 1) e).mul_left _)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hM (j + 1) e) (by positivity)

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}
variable [FiniteDimensional ℝ V]

theorem fderiv_gradAt {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (e : 𝔏) : fderiv ℝ (T.gradAt e) z = (YMFlow.Lib.Resolvent.ev e).comp (fderiv ℝ T.grad z) := by
  have hzo := Metric.isOpen_ball.mem_nhds hz
  have hgd : DifferentiableAt ℝ T.grad z :=
    ((hT.grad_smooth).1.contDiffAt hzo).differentiableAt (by simp)
  have hev : (fun z' => YMFlow.Lib.Resolvent.ev e (T.grad z')) =ᶠ[𝓝 z] T.gradAt e := by
    filter_upwards [hzo] with z' hz'
    rw [YMFlow.Lib.Resolvent.ev_apply, hT.grad_apply hz' e]
  rw [← hev.fderiv_eq]
  exact ((YMFlow.Lib.Resolvent.ev e).hasFDerivAt.comp z hgd.hasFDerivAt).fderiv

theorem norm_fderiv_gterm_le {ρ : ℝ} (hT : T.Good ρ) (e : 𝔏) (t : T.J) {y : FZ 𝔏 Y V}
    (hy : y ∈ Metric.ball 0 ρ) :
    ‖fderiv ℝ (T.gterm e t) y‖ ≤ Module.finrank ℝ V * T.bAt e 2 t := by
  rw [← norm_iteratedFDeriv_one]; exact hT.gterm_bound e t y hy 1

theorem summable_fderiv_gterm {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (e : 𝔏) (v : FZ 𝔏 Y V) :
    Summable fun t => fderiv ℝ (T.gterm e t) z v := by
  refine Summable.of_norm_bounded (g := fun t => (Module.finrank ℝ V * T.bAt e 2 t) * ‖v‖)
    (((hT.summ 2 e).mul_left _).mul_right _) fun t => ?_
  exact ((fderiv ℝ (T.gterm e t) z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hT.norm_fderiv_gterm_le e t hz) (norm_nonneg _))

theorem fderiv_grad_apply {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (v : FZ 𝔏 Y V) (e : 𝔏) :
    (fderiv ℝ T.grad z v) e = ∑' t, fderiv ℝ (T.gterm e t) z v := by
  have h1 : (fderiv ℝ T.grad z v) e = fderiv ℝ (T.gradAt e) z v := by
    rw [hT.fderiv_gradAt hz e]; rfl
  rw [h1]
  have hz' : ‖z‖ < ρ := by simpa using hz
  set δ := (ρ - ‖z‖) / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hline : ∀ s ∈ Metric.ball (0 : ℝ) δ, z + s • v ∈ Metric.ball (0 : FZ 𝔏 Y V) ρ := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs ⊢
    have h2 : |s| * ‖v‖ < ρ - ‖z‖ := by
      calc |s| * ‖v‖ ≤ |s| * (‖v‖ + 1) := by gcongr; linarith
        _ < δ * (‖v‖ + 1) := by rw [Real.norm_eq_abs] at hs; gcongr
        _ = ρ - ‖z‖ := by
            simp only [δ]
            field_simp
    calc ‖z + s • v‖ ≤ ‖z‖ + ‖s • v‖ := norm_add_le _ _
      _ = ‖z‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < ρ := by linarith
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have hgt : ∀ t, ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s => T.gterm e t (z + s • v))
      (fderiv ℝ (T.gterm e t) (z + s • v) v) s := fun t s hs => by
    have hd : HasFDerivAt (T.gterm e t) (fderiv ℝ (T.gterm e t) (z + s • v)) (z + s • v) :=
      (((hT.gterm_smooth e t).contDiffAt (Metric.isOpen_ball.mem_nhds (hline s hs))).differentiableAt
        (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt s (hl s)
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := fun t => Module.finrank ℝ V * T.bAt e 2 t * ‖v‖)
    (((hT.summ 2 e).mul_left _).mul_right _) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    hgt (fun t s hs => ((fderiv ℝ (T.gterm e t) (z + s • v)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hT.norm_fderiv_gterm_le e t (hline s hs)) (norm_nonneg _)))
    h0 (by simpa using hT.summable_inner_gterm hz e) h0
  have hga : HasDerivAt (fun s : ℝ => T.gradAt e (z + s • v)) (fderiv ℝ (T.gradAt e) z v) 0 := by
    have hd : DifferentiableAt ℝ (T.gradAt e) z :=
      (((hT.gradAt_smooth e).1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
        (by simp))
    have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hl 0) (by simp)
    exact this
  simp only [zero_smul, add_zero] at hsum
  exact hga.unique hsum

/-- **The derivative of the gradient** is given by the second derivatives of the terms. -/
theorem inner_fderiv_grad {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (v : FZ 𝔏 Y V) (e : 𝔏) (X : V) :
    inner ℝ ((fderiv ℝ T.grad z v) e) X = ∑' t, T.D2 t z v (ιe Y e X) := by
  rw [hT.fderiv_grad_apply hz v e]
  have h5 := (innerSL ℝ X).map_tsum (hT.summable_fderiv_gterm hz e v)
  simp only [innerSL_apply_apply] at h5
  rw [real_inner_comm, h5]
  exact tsum_congr fun t => by rw [real_inner_comm, hT.inner_fderiv_gterm hz v e t X]

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}
variable [FiniteDimensional ℝ V]

theorem inner_hk {ρ : ℝ} (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    (e e' : 𝔏) (X Y' : V) :
    inner ℝ (T.hk z e e' Y') X = ∑' t, T.D2 t z (ιe Y e' Y') (ιe Y e X) := by
  rw [← hT.inner_fderiv_grad hz]
  rfl

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V} {ρ : ℝ} {d : 𝔏 → 𝔏 → ℝ} {ν : ℝ} {M : ℕ → ℝ}

/-- `‖hk z e e'‖ ≤ β₂(e,e')`. -/
theorem norm_hk_le (hT : T.Good ρ) (hD : T.Decay d ν M) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (e e' : 𝔏) : ‖T.hk z e e'‖ ≤ T.beta 2 e e' := by
  refine norm_le_of_inner_le _ (hT.beta_nonneg 2 e e') fun X Y' => ?_
  rw [hT.inner_hk hz]
  have hb := fun t => hT.abs_D2_ιe_le hz t e e' X Y'
  have hsb := ((hD.beta_le hT 2 e e').1).mul_right (‖X‖ * ‖Y'‖)
  have hsa : Summable fun t => |T.D2 t z (ιe Y e' Y') (ιe Y e X)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hsb
  calc |∑' t, T.D2 t z (ιe Y e' Y') (ιe Y e X)| ≤ ∑' t, |T.D2 t z (ιe Y e' Y') (ιe Y e X)| := by
        exact YMFlow.Lib.Series.abs_tsum_le hsa
    _ ≤ ∑' t, (if e' ∈ T.S t then T.bAt e 2 t else 0) * (‖X‖ * ‖Y'‖) := hsa.tsum_le_tsum hb hsb
    _ = T.beta 2 e e' * (‖X‖ * ‖Y'‖) := by rw [tsum_mul_right]; rfl

/-- `‖hk z e e' - hk 0 e e'‖ ≤ β₃(e,e')‖z‖`. -/
theorem norm_hk_sub_le (hT : T.Good ρ) (hD : T.Decay d ν M) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (e e' : 𝔏) :
    ‖T.hk z e e' - T.hk 0 e e'‖ ≤ T.beta 3 e e' * ‖z‖ := by
  have hρ : (0 : FZ 𝔏 Y V) ∈ Metric.ball 0 ρ :=
    Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg z) (by simpa using hz))
  refine norm_le_of_inner_le _ (mul_nonneg (hT.beta_nonneg 3 e e') (norm_nonneg _)) fun X Y' => ?_
  have hb : ∀ t, |T.D2 t z (ιe Y e' Y') (ιe Y e X) - T.D2 t 0 (ιe Y e' Y') (ιe Y e X)| ≤
      (if e' ∈ T.S t then T.bAt e 3 t else 0) * ‖z‖ * (‖X‖ * ‖Y'‖) := fun t => by
    by_cases he' : e' ∈ T.S t
    · rw [if_pos he']
      by_cases he : e ∈ T.S t
      · have h1 := hT.abs_D2_sub_le t hz (ιe Y e' Y') (ιe Y e X)
        rw [norm_ιe_apply, norm_ιe_apply] at h1
        rw [bAt, if_pos he]
        linarith
      · rw [hT.D2_off_right t hz _ (by rw [ιe_apply]) (off_of_not_mem he X),
          hT.D2_off_right t hρ _ (by rw [ιe_apply]) (off_of_not_mem he X), sub_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (bAt_nonneg hT e 3 t) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [if_neg he', zero_mul, zero_mul,
        hT.D2_off_left t hz (by rw [ιe_apply]) (off_of_not_mem he' Y'),
        hT.D2_off_left t hρ (by rw [ιe_apply]) (off_of_not_mem he' Y'), sub_zero, abs_zero]
  have hsb : Summable fun t => (if e' ∈ T.S t then T.bAt e 3 t else 0) * ‖z‖ * (‖X‖ * ‖Y'‖) :=
    (((hD.beta_le hT 3 e e').1).mul_right _).mul_right _
  rw [show (T.hk z e e' - T.hk 0 e e') Y' = T.hk z e e' Y' - T.hk 0 e e' Y' from rfl,
    inner_sub_left, hT.inner_hk hz, hT.inner_hk hρ,
    ← (hT.summable_D2_ιe hD hz e e' X Y').tsum_sub (hT.summable_D2_ιe hD hρ e e' X Y')]
  have hsa : Summable fun t =>
      |T.D2 t z (ιe Y e' Y') (ιe Y e X) - T.D2 t 0 (ιe Y e' Y') (ιe Y e X)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hsb
  calc |∑' t, (T.D2 t z (ιe Y e' Y') (ιe Y e X) - T.D2 t 0 (ιe Y e' Y') (ιe Y e X))|
      ≤ ∑' t, |T.D2 t z (ιe Y e' Y') (ιe Y e X) - T.D2 t 0 (ιe Y e' Y') (ιe Y e X)| := by
        exact YMFlow.Lib.Series.abs_tsum_le hsa
    _ ≤ ∑' t, (if e' ∈ T.S t then T.bAt e 3 t else 0) * ‖z‖ * (‖X‖ * ‖Y'‖) :=
        hsa.tsum_le_tsum hb hsb
    _ = T.beta 3 e e' * ‖z‖ * (‖X‖ * ‖Y'‖) := by rw [tsum_mul_right, tsum_mul_right]; rfl

/-- **`∂_x g(z)` is represented by `hk z`.** -/
theorem rep_hk (hT : T.Good ρ) (hD : T.Decay d ν M) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) : YMFlow.Lib.Resolvent.Rep (dx T.grad z) (T.hk z) (M 2) := by
  have hsumm : ∀ e, Summable fun e' => ‖T.hk z e e'‖ := fun e =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e' => hT.norm_hk_le hD hz e e')
      (hD.summable_beta' hT 2 e).1
  refine ⟨hsumm, fun e => (Summable.tsum_le_tsum (fun e' => hT.norm_hk_le hD hz e e') (hsumm e)
    (hD.summable_beta' hT 2 e).1).trans (hD.summable_beta' hT 2 e).2, fun y e => ?_⟩
  have hs : Summable fun e' => T.hk z e e' (y e') :=
    Summable.of_norm_bounded ((hsumm e).mul_right ‖y‖) fun e' => ((T.hk z e e').le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y e') (norm_nonneg _))
  refine ext_inner_right ℝ fun X => ?_
  have h1 : inner ℝ ((dx T.grad z y) e) X =
      ∑' t, T.D2 t z ((y, 0) : FZ 𝔏 Y V) (ιe Y e X) := hT.inner_fderiv_grad hz _ e X
  have h2 := (innerSL ℝ X).map_tsum hs
  simp only [innerSL_apply_apply] at h2
  rw [h1, real_inner_comm, h2]
  have h3 : ∀ t, T.D2 t z ((y, 0) : FZ 𝔏 Y V) (ιe Y e X) =
      ∑ e' ∈ T.S t, T.D2 t z (ιe Y e' (y e')) (ιe Y e X) := fun t =>
    hT.D2_expand t hz rfl _
  simp_rw [h3]
  have hdom : ∀ t e', |T.D2 t z (ιe Y e' (y e')) (ιe Y e X)| ≤ T.bAt e 2 t * (‖X‖ * ‖y‖) :=
    fun t e' => by
      refine (hT.abs_D2_ιe_le hz t e e' X (y e')).trans ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm ENNReal.top_ne_zero y e') (norm_nonneg _)) (bAt_nonneg hT e 2 t)
      · rw [zero_mul]; exact mul_nonneg (bAt_nonneg hT e 2 t)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum : Summable fun t => ∑ e' ∈ T.S t, T.bAt e 2 t * (‖X‖ * ‖y‖) := by
    refine Summable.of_nonneg_of_le (fun t => Finset.sum_nonneg fun e' _ => mul_nonneg
      (bAt_nonneg hT e 2 t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (fun t => ?_)
      (((hD.summ 2 e).mul_right (‖X‖ * ‖y‖)))
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((T.S t).card : ℝ) ≤ ∑ e' ∈ T.S t, Real.exp (ν * d e e') := by
      calc ((T.S t).card : ℝ) = ∑ e' ∈ T.S t, (1 : ℝ) := by simp
        _ ≤ ∑ e' ∈ T.S t, Real.exp (ν * d e e') := Finset.sum_le_sum fun e' _ =>
            Real.one_le_exp (mul_nonneg hD.ν_nonneg (hD.d_nonneg e e'))
    have h0 : 0 ≤ T.bAt e 2 t * (‖X‖ * ‖y‖) :=
      mul_nonneg (bAt_nonneg hT e 2 t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ((T.S t).card : ℝ) * (T.bAt e 2 t * (‖X‖ * ‖y‖))
        ≤ (∑ e' ∈ T.S t, Real.exp (ν * d e e')) * (T.bAt e 2 t * (‖X‖ * ‖y‖)) :=
          mul_le_mul_of_nonneg_right hc h0
      _ = T.bAt e 2 t * (∑ e' ∈ T.S t, Real.exp (ν * d e e')) * (‖X‖ * ‖y‖) := by ring
  rw [swap_signed T.S (fun t e' => T.D2 t z (ιe Y e' (y e')) (ιe Y e X))
    (fun t e' => T.bAt e 2 t * (‖X‖ * ‖y‖)) (fun t e' => mul_nonneg (bAt_nonneg hT e 2 t)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hdom hsum]
  refine tsum_congr fun e' => ?_
  rw [real_inner_comm, hT.inner_hk hz]
  exact tsum_congr fun t => (hT.D2_ιe_eq hz t e e' X (y e')).symm

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {𝔏 : Type} [DecidableEq 𝔏]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V} {ρ : ℝ} {d : 𝔏 → 𝔏 → ℝ} {ν : ℝ} {M : ℕ → ℝ}

/-- **The quadratic form at `z` is at least the one at `0` minus `M₃‖z‖`.** -/
theorem quad_lower (hT : T.Good ρ) (hD : T.Decay d ν M) {z : FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) (s : Finset 𝔏) (A : 𝔏 → V) {c : ℝ}
    (h0 : c * ∑ e ∈ s, ‖A e‖ ^ 2 ≤ ∑ e ∈ s, ∑ e' ∈ s, inner ℝ (T.hk 0 e' e (A e)) (A e')) :
    (c - M 3 * ‖z‖) * ∑ e ∈ s, ‖A e‖ ^ 2 ≤
      ∑ e ∈ s, ∑ e' ∈ s, inner ℝ (T.hk z e' e (A e)) (A e') := by
  have hsplit : ∀ e e', inner ℝ (T.hk z e' e (A e)) (A e') =
      inner ℝ (T.hk 0 e' e (A e)) (A e') + inner ℝ ((T.hk z e' e - T.hk 0 e' e) (A e)) (A e') :=
    fun e e' => by rw [sub_apply, inner_sub_left]; ring
  have hb : ∀ e e', |inner ℝ ((T.hk z e' e - T.hk 0 e' e) (A e)) (A e')| ≤
      T.beta 3 e e' * ‖z‖ * (‖A e‖ * ‖A e'‖) := fun e e' => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(T.hk z e' e - T.hk 0 e' e) (A e)‖ * ‖A e'‖
        ≤ ‖T.hk z e' e - T.hk 0 e' e‖ * ‖A e‖ * ‖A e'‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ T.beta 3 e' e * ‖z‖ * ‖A e‖ * ‖A e'‖ := by
          gcongr; exact hT.norm_hk_sub_le hD hz e' e
      _ = T.beta 3 e e' * ‖z‖ * (‖A e‖ * ‖A e'‖) := by rw [beta_symm]; ring
  have hab : ∀ e e', ‖A e‖ * ‖A e'‖ ≤ (‖A e‖ ^ 2 + ‖A e'‖ ^ 2) / 2 := fun e e' => by
    nlinarith [sq_nonneg (‖A e‖ - ‖A e'‖)]
  have hrow : ∀ e, ∑ e' ∈ s, T.beta 3 e e' ≤ M 3 := fun e =>
    ((hD.summable_beta' hT 3 e).1.sum_le_tsum s fun e' _ => hT.beta_nonneg 3 e e').trans
      (hD.summable_beta' hT 3 e).2
  have herr : |∑ e ∈ s, ∑ e' ∈ s, inner ℝ ((T.hk z e' e - T.hk 0 e' e) (A e)) (A e')| ≤
      M 3 * ‖z‖ * ∑ e ∈ s, ‖A e‖ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => hb e e').trans ?_
    have h1 : ∑ e ∈ s, ∑ e' ∈ s, T.beta 3 e e' * ‖z‖ * (‖A e‖ * ‖A e'‖) ≤
        ∑ e ∈ s, ∑ e' ∈ s, T.beta 3 e e' * ‖z‖ * ((‖A e‖ ^ 2 + ‖A e'‖ ^ 2) / 2) :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hab e e')
        (mul_nonneg (hT.beta_nonneg 3 e e') (norm_nonneg _))
    have h2 : ∑ e ∈ s, ∑ e' ∈ s, T.beta 3 e e' * ‖z‖ * ((‖A e‖ ^ 2 + ‖A e'‖ ^ 2) / 2) =
        ∑ e ∈ s, ∑ e' ∈ s, T.beta 3 e e' * ‖z‖ * ‖A e‖ ^ 2 := by
      have : ∀ e e', T.beta 3 e e' * ‖z‖ * ((‖A e‖ ^ 2 + ‖A e'‖ ^ 2) / 2) =
          T.beta 3 e e' * ‖z‖ * ‖A e‖ ^ 2 / 2 + T.beta 3 e' e * ‖z‖ * ‖A e'‖ ^ 2 / 2 :=
        fun e e' => by rw [beta_symm 3 e' e]; ring
      simp_rw [this, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun e e' => T.beta 3 e' e * ‖z‖ * ‖A e'‖ ^ 2 / 2)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e' _ => by ring
    refine h1.trans (h2.le.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have := hrow e
    have h3 : 0 ≤ ‖A e‖ ^ 2 := sq_nonneg _
    calc (∑ e' ∈ s, T.beta 3 e e') * ‖z‖ * ‖A e‖ ^ 2 ≤ M 3 * ‖z‖ * ‖A e‖ ^ 2 := by gcongr
      _ = _ := by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have := neg_abs_le (∑ e ∈ s, ∑ e' ∈ s, inner ℝ ((T.hk z e' e - T.hk 0 e' e) (A e)) (A e'))
  nlinarith

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}

/-- The jets of a partial function are at most those of the function. -/
theorem jet_partial {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : E × F → G} {b : E} {w : F} {k : ℕ}
    (h : ContDiffAt ℝ k ψ (b, w)) :
    ContDiffAt ℝ k (fun w => ψ (b, w)) w ∧
      ‖iteratedFDeriv ℝ k (fun w => ψ (b, w)) w‖ ≤ ‖iteratedFDeriv ℝ k ψ (b, w)‖ := by
  refine ⟨h.comp w (contDiff_const.prodMk contDiff_id).contDiffAt, ?_⟩
  set g : E × F → G := fun z => ψ (z + (b, 0)) with hg
  have hgc : ContDiffAt ℝ k g (ContinuousLinearMap.inr ℝ E F w) := by
    have h1 : ContDiffAt ℝ k ψ ((fun z : E × F => z + (b, 0)) (ContinuousLinearMap.inr ℝ E F w)) := by
      simpa using h
    exact ContDiffAt.comp (g := ψ) (f := fun z : E × F => z + (b, 0))
      (ContinuousLinearMap.inr ℝ E F w) h1 (contDiff_id.add contDiff_const).contDiffAt
  have e : (fun w => ψ (b, w)) = g ∘ (ContinuousLinearMap.inr ℝ E F) := by
    funext w; simp [hg]
  rw [e, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (ContinuousLinearMap.inr ℝ E F) hgc le_rfl]
  have e2 : iteratedFDeriv ℝ k g (ContinuousLinearMap.inr ℝ E F w) = iteratedFDeriv ℝ k ψ (b, w) := by
    simp only [hg]
    rw [iteratedFDeriv_comp_add_right]; simp
  rw [e2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ _ _))

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.SUFacts

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}
variable {c₁ : ℝ}

/-- **Uniform jets** of `p ↦ λ(p₀, p)` at `p₀`. -/
theorem exists_lam_jets (h : SUFacts N c₁) : ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧
    ∀ p₀ : Lie N × Lie N, ‖p₀‖ ≤ c₁ / 8 → ∀ k : ℕ, ContDiffAt ℝ k (h.lam p₀) p₀ ∧
      ‖iteratedFDeriv ℝ k (h.lam p₀) p₀‖ ≤ K k := by
  have hc := h.c₁_pos
  have hin : ∀ q ∈ Metric.closedBall (0 : (Lie N × Lie N) × (Lie N × Lie N)) (c₁ / 8), ‖q‖ < c₁ / 4 :=
    fun q hq => by
      rw [Metric.mem_closedBall, dist_zero_right] at hq; linarith
  obtain ⟨K, hK0, hK⟩ := jet_compact (isCompact_closedBall _ _) fun q hq => h.lam_smooth (hin q hq)
  refine ⟨K, hK0, fun p₀ hp k => ?_⟩
  have hmem : (p₀, p₀) ∈ Metric.closedBall (0 : (Lie N × Lie N) × (Lie N × Lie N)) (c₁ / 8) := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]; exact max_le hp hp
  have h1 : ContDiffAt ℝ k (fun q : (Lie N × Lie N) × (Lie N × Lie N) => h.lam q.1 q.2) (p₀, p₀) :=
    (h.lam_smooth (hin _ hmem)).of_le (by exact_mod_cast le_top)
  have h2 := jet_partial h1
  exact ⟨h2.1, h2.2.trans (hK k _ hmem)⟩

end YMFlow.Lib.Critical.SUFacts

namespace YMFlow.Lib.Critical

open scoped Topology
variable {N : ℕ}
variable {c₁ : ℝ} (h : SUFacts N c₁) {S : Finset (Link ℤ)}

/-- Composition with a linear map of norm at most one does not increase the jets. -/
theorem norm_iter_comp_clm_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G}
    {L : E →L[ℝ] F} (hL : ‖L‖ ≤ 1) {x : E} {k : ℕ} (hf : ContDiffAt ℝ k f (L x)) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at L hf le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => hL))

theorem lamV_jets {K : ℕ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : ∀ p₀ : Lie N × Lie N, ‖p₀‖ ≤ c₁ / 8 → ∀ k : ℕ, ContDiffAt ℝ k (h.lam p₀) p₀ ∧
      ‖iteratedFDeriv ℝ k (h.lam p₀) p₀‖ ≤ K k) {p₀ : PS N S} (hp : ‖p₀‖ ≤ c₁ / 8) (k : ℕ) :
    ContDiffAt ℝ k (lamV h p₀) p₀ ∧
      ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i (lamV h p₀) p₀‖ ≤ cFB K k ^ i := by
  have hj := fun (e : S) (i : ℕ) => hK (p₀.1 e, p₀.2 e) ((norm_pair_apply_le p₀ e).trans hp) i
  have hc : ∀ (e : S) (i : ℕ), ContDiffAt ℝ i (fun p => lamV h p₀ p e) p₀ := fun e i =>
    ContDiffAt.comp (g := h.lam (p₀.1 e, p₀.2 e)) (f := evP e) p₀ (hj e i).1
      (evP e).contDiff.contDiffAt
  refine ⟨contDiffAt_pi.2 fun e => hc e k, fun i h1 hik => ?_⟩
  refine YMFlow.Lib.Taylor.norm_iteratedFDeriv_pi_le_Mixed (n := (i : WithTop ℕ∞)) le_rfl (fun e => hc e i)
    (pow_nonneg (zero_le_one.trans (one_le_cFB hK0 k)) i) fun e => ?_
  refine (norm_iter_comp_clm_le (f := h.lam (p₀.1 e, p₀.2 e)) (norm_evP_le e) (hj e i).1).trans ?_
  exact (hj e i).2.trans (le_cFB_pow hK0 h1 hik)

/-- **The uniform jets of `FW`.** -/
theorem FW_jets {K : ℕ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : ∀ p₀ : Lie N × Lie N, ‖p₀‖ ≤ c₁ / 8 → ∀ k : ℕ, ContDiffAt ℝ k (h.lam p₀) p₀ ∧
      ‖iteratedFDeriv ℝ k (h.lam p₀) p₀‖ ≤ K k) {f : Field ℤ (SU N) → ℝ}
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S) {p₀ : PS N S} (hp : ‖p₀‖ ≤ c₁ / 8) (k : ℕ) :
    ContDiffAt ℝ k (FW f S) p₀ ∧ ∀ M, (∀ m ≤ k, ‖derivX f S (UF S p₀) m‖ ≤ M) →
      ‖iteratedFDeriv ℝ k (FW f S) p₀‖ ≤ k.factorial * M * cFB K k ^ k := by
  have hev : FW f S =ᶠ[𝓝 p₀] chart f S (UF S p₀) ∘ lamV h p₀ := comp_UF_eventually h f hp
  obtain ⟨h1, h2⟩ := lamV_jets h hK0 hK hp k
  have hg : ContDiffAt ℝ k (chart f S (UF S p₀)) (lamV h p₀ p₀) := by
    rw [lamV_self]; exact (hf _).of_le (by exact_mod_cast le_top)
  refine ⟨(hg.comp p₀ h1).congr_of_eventuallyEq hev, fun M hM => ?_⟩
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  refine YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed hg h1 (fun i hi => ?_) h2
  rw [lamV_self]; exact hM i hi

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam.SliceOK

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {T : LocalFam 𝔏 Y V}

theorem bound {ρ : ℝ} (hT : T.Good ρ) {c : P → FZ 𝔏 Y V} {F : Finset 𝔏} {r D : ℝ}
    (hc : SliceOK ρ c F r D) (hD : 0 ≤ D) (k : ℕ) (t : T.J) (s : P) (hs : s ∈ Metric.ball 0 r) :
    ‖iteratedFDeriv ℝ k (fun s => T.τ t (c s) - T.τ t (c 0)) s‖ ≤
      ∑ e ∈ F, T.sliceU D e k t := by
  by_cases ht : ∀ e ∈ F, e ∉ T.S t
  · have h0 : (fun s => T.τ t (c s) - T.τ t (c 0)) = fun _ => 0 := by
      funext s; rw [hc.term_const hT ht s, sub_self]
    rw [h0, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact Finset.sum_nonneg fun e _ => sliceU_nonneg hT hD e k t
  simp only [not_forall, not_not] at ht
  obtain ⟨e₀, he₀F, he₀⟩ := ht
  refine le_trans ?_ (Finset.single_le_sum (fun e _ => sliceU_nonneg hT hD e k t) he₀F)
  have hz := hc.maps s hs
  have hτ : ContDiffAt ℝ k (T.τ t) (c s) :=
    ((hT.smooth t).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  have hcs : ContDiffAt ℝ k c s := (hc.smooth s hs).of_le (by exact_mod_cast le_top)
  have hb : ∀ i, T.b t i = T.bAt e₀ i t := fun i => by rw [bAt, if_pos he₀]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero, sliceU]
    have h1 := hT.bound t (c s) hz 0
    have h2 := hT.bound t (c 0) (hc.maps 0 (Metric.mem_ball_self hc.r_pos)) 0
    rw [norm_iteratedFDeriv_zero, hb 0] at h1 h2
    have : 0 ≤ (Nat.factorial 0 : ℝ) * (∑ i ∈ Finset.range 1, T.bAt e₀ i t) * D ^ 0 := by
      simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul]
      exact bAt_nonneg hT e₀ 0 t
    calc ‖T.τ t (c s) - T.τ t (c 0)‖ ≤ ‖T.τ t (c s)‖ + ‖T.τ t (c 0)‖ := norm_sub_le _ _
      _ ≤ 2 * T.bAt e₀ 0 t := by linarith
      _ ≤ _ := le_add_of_nonneg_left this
  · have heq : iteratedFDeriv ℝ k (fun s => T.τ t (c s) - T.τ t (c 0)) s =
        iteratedFDeriv ℝ k (T.τ t ∘ c) s := by
      simp_rw [sub_eq_add_neg]
      exact YMFlow.Lib.Taylor.iteratedFDeriv_add_const_at hk.ne' (hτ.comp s hcs) _
    rw [heq]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg zero_le_two (bAt_nonneg hT e₀ 0 t)))
    refine YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed hτ hcs (fun i hi => ?_) (fun i hi1 hi2 =>
      hc.deriv s hs i hi1)
    refine (hT.bound t (c s) hz i).trans ?_
    rw [hb i]
    exact Finset.single_le_sum (fun j _ => bAt_nonneg hT e₀ j t)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- **Slices**: the sum of the differences is `C^n` at `0` and is differentiated termwise. -/
theorem tsum {ρ : ℝ} (hT : T.Good ρ) {c : P → FZ 𝔏 Y V} {F : Finset 𝔏} {r D : ℝ}
    (hc : SliceOK ρ c F r D) (hD : 0 ≤ D) (n : ℕ) :
    (∀ k ≤ n, ∀ s ∈ Metric.ball (0 : P) r, iteratedFDeriv ℝ k (T.sliceDiff c) s =
      ∑' t, iteratedFDeriv ℝ k (fun s => T.τ t (c s) - T.τ t (c 0)) s) ∧
    ContDiffAt ℝ n (T.sliceDiff c) 0 := by
  refine YMFlow.Lib.Series.iteratedFDeriv_tsum_ball hc.r_pos n (fun t s hs => ?_)
    (v := fun k t => ∑ e ∈ F, T.sliceU D e k t)
    (fun k _ => summable_sum fun e _ => summable_sliceU hT D e k)
    (fun k _ t s hs => hc.bound hT hD k t s hs)
  have hτ : ContDiffAt ℝ n (T.τ t) (c s) :=
    ((hT.smooth t).contDiffAt (Metric.isOpen_ball.mem_nhds (hc.maps s hs))).of_le
      (by exact_mod_cast le_top)
  exact (hτ.comp s ((hc.smooth s hs).of_le (by exact_mod_cast le_top))).sub contDiffAt_const

end YMFlow.Lib.Critical.LocalFam.SliceOK

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : LocalFam 𝔏 Y V} {ρ : ℝ}

/-- The derivatives of an affine slice at `0`, applied. -/
theorem iter_affine (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ) (Lm : P →L[ℝ] FZ 𝔏 Y V)
    (h2 : ∀ s, (Lm s).2 = 0) {F : Finset 𝔏} (hF : ∀ s, ∀ e ∉ F, (Lm s).1 e = 0) (n : ℕ) :
    ContDiffAt ℝ n (T.sliceDiff fun s => z + Lm s) 0 ∧ ∀ k ≤ n, 1 ≤ k → ∀ m : Fin k → P,
      iteratedFDeriv ℝ k (T.sliceDiff fun s => z + Lm s) 0 m =
        ∑' t, iteratedFDeriv ℝ k (T.τ t) z fun i => Lm (m i) := by
  obtain ⟨r, hc⟩ := affine_sliceOK hz Lm h2 hF
  obtain ⟨h1, h3⟩ := hc.tsum hT (ContinuousLinearMap.opNorm_nonneg _) n
  refine ⟨h3, fun k hk hk1 m => ?_⟩
  have h0 : (0 : P) ∈ Metric.ball (0 : P) r := Metric.mem_ball_self hc.r_pos
  have hs : Summable fun t => iteratedFDeriv ℝ k (fun s => T.τ t (z + Lm s) - T.τ t (z + Lm 0)) 0 :=
    Summable.of_norm_bounded (summable_sum fun e _ => summable_sliceU hT ‖Lm‖ e k)
      fun t => hc.bound hT (ContinuousLinearMap.opNorm_nonneg _) k t 0 h0
  rw [h1 k hk 0 h0]
  have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => P) ℝ m).map_tsum hs
  simp only [ContinuousMultilinearMap.apply_apply] at h4
  rw [h4]
  refine tsum_congr fun t => ?_
  have hτ : ContDiffAt ℝ k (T.τ t) (z + Lm 0) := by
    rw [map_zero, add_zero]
    exact ((hT.smooth t).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  have hτ' : ContDiffAt ℝ k (fun y => T.τ t (z + y)) (Lm 0) :=
    hτ.comp (Lm 0) (contDiffAt_const.add contDiffAt_id)
  have e1 : (fun s => T.τ t (z + Lm s) - T.τ t (z + Lm 0)) =
      fun s => ((fun y => T.τ t (z + y)) ∘ Lm) s + -T.τ t (z + Lm 0) := by
    funext s; simp [sub_eq_add_neg]
  rw [e1, YMFlow.Lib.Taylor.iteratedFDeriv_add_const_at (by omega) (hτ'.comp 0 Lm.contDiff.contDiffAt),
    YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at Lm hτ' le_rfl, iteratedFDeriv_comp_add_left, map_zero, add_zero]
  rfl

/-- **First derivative** along a line. -/
theorem hasDerivAt_line [FiniteDimensional ℝ V] (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ)
    {w : FZ 𝔏 Y V} (hw2 : w.2 = 0) {F : Finset 𝔏} (hF : ∀ e ∉ F, w.1 e = 0) :
    HasDerivAt (T.sliceDiff fun s : ℝ => z + s • w) (∑ e ∈ F, inner ℝ (T.gradAt e z) (w.1 e)) 0 := by
  obtain ⟨h1, h3⟩ := hT.iter_affine hz (ContinuousLinearMap.toSpanSingleton ℝ w) (F := F)
    (fun s => by simp [hw2]) (fun s e he => by simp [hF e he]) 1
  have e1 : (T.sliceDiff fun s : ℝ => z + s • w) =
      T.sliceDiff fun s => z + ContinuousLinearMap.toSpanSingleton ℝ w s := by
    funext s; simp [sliceDiff]
  rw [e1]
  have hd := (h1.differentiableAt (by simp)).hasDerivAt
  have e2 := h3 1 le_rfl le_rfl fun _ => 1
  rw [iteratedFDeriv_one_apply, fderiv_apply_one_eq_deriv] at e2
  rw [e2] at hd
  have e3 : ∑ e ∈ F, inner ℝ (T.gradAt e z) (w.1 e) = ∑' t, iteratedFDeriv ℝ 1 (T.τ t) z
      fun _ => ContinuousLinearMap.toSpanSingleton ℝ w (1 : ℝ) := by
    rw [← hT.tsum_fderiv_eq hz hw2 hF]
    refine tsum_congr fun t => ?_
    rw [iteratedFDeriv_one_apply]
    simp
  rw [e3]
  exact hd

/-- **Second derivative** along an affine slice. -/
theorem iter2_affine (hT : T.Good ρ) {z : FZ 𝔏 Y V} (hz : z ∈ Metric.ball 0 ρ) (Lm : P →L[ℝ] FZ 𝔏 Y V)
    (h2 : ∀ s, (Lm s).2 = 0) {F : Finset 𝔏} (hF : ∀ s, ∀ e ∉ F, (Lm s).1 e = 0) (m : Fin 2 → P) :
    iteratedFDeriv ℝ 2 (T.sliceDiff fun s => z + Lm s) 0 m = ∑' t, T.D2 t z (Lm (m 0)) (Lm (m 1)) := by
  rw [(hT.iter_affine hz Lm h2 hF 2).2 2 le_rfl one_le_two m]
  refine tsum_congr fun t => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ (T.τ t)) z :=
    (((hT.smooth t).fderiv_of_isOpen Metric.isOpen_ball top_succ_le).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  rw [iteratedFDeriv_two_apply, D2, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem gP_coarsePt (h : (Lf : ℕ) = b * Lc) (γ : Gauge (Torus Lc) N) (U : Field (Torus Lf) (SU N))
    (y : Pt (Torus Lc)) : YMFlow.Lib.Graphs.gP h γ U (coarsePt h y) = γ y := by
  simp only [YMFlow.Lib.Graphs.gP, YMFlow.Lib.Taylor.ptree, cellBase_coarsePt, cellOff_coarsePt, YMFlow.Lib.Misc.pathProd_zero, mul_one]

end YMFlow.Lib.Critical
