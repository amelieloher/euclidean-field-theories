module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Ob
public import YMFlow.M2.Proofs.CritCoeff.Lat.Main
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart01

/-!
# The coordinates `exp(B)V₀` of the coarse field along finite slices

`betaF V₀ fs Xs t` is the logarithm of `exp(Σ t_i X_i at f_i)V₀`. Its derivatives in `t` are bounded by numbers which do
not depend on `V₀`, on the lattice and on the links (`Chart`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {c₁ : ℝ}

/-- The logarithm of `exp(Σ t_i X_i at f_i)V₀`. -/
def betaF {Rc : Type} [DecidableEq Rc] (V₀ : Field Rc (SU N)) {k : ℕ} (fs : Fin k → Link Rc) (Xs : Fin k → Lie N)
    (t : Fin k → ℝ) : lp (fun _ : Link Rc => Lie N) ∞ :=
  Lib.Critical.logC (expMul (∑ i, t i • atLink (fs i) (Xs i)) V₀)

/-- The uniform properties of the coordinates: the radius `δ` and the bounds `Kb`. -/
structure Chart (N : ℕ) (ρB δ : ℝ) (Kb : ℕ → ℝ) : Prop where
  pos : 0 < δ
  bd : ∀ {Rc : Type} [DecidableEq Rc] (V₀ : Field Rc (SU N)), (∀ f, absSU (V₀ f) < δ) → ∀ {k : ℕ} (fs : Fin k → Link Rc)
    (Xs : Fin k → Lie N), ∑ i, ‖Xs i‖ ≤ 1 → Lib.Resolvent.BD Kb (betaF V₀ fs Xs) (Metric.ball 0 δ)
  mem : ∀ {Rc : Type} [DecidableEq Rc] (V₀ : Field Rc (SU N)), (∀ f, absSU (V₀ f) < δ) → ∀ {k : ℕ} (fs : Fin k → Link Rc)
    (Xs : Fin k → Lie N), ∑ i, ‖Xs i‖ ≤ 1 → ∀ t ∈ Metric.ball (0 : Fin k → ℝ) δ, ‖betaF V₀ fs Xs t‖ < ρB ∧
      ∀ f, betaF V₀ fs Xs t f = logSU (expMul (∑ i, t i • atLink (fs i) (Xs i)) V₀ f)

/-- The value at `f` of the direction as a linear function of the parameters. -/
def dirL {Rc : Type} [DecidableEq Rc] {k : ℕ} (fs : Fin k → Link Rc) (Xs : Fin k → Lie N) (f : Link Rc) :
    (Fin k → ℝ) →L[ℝ] Lie N :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight (atLink (fs i) (Xs i) f)

theorem dirL_apply {Rc : Type} [DecidableEq Rc] {k : ℕ} (fs : Fin k → Link Rc) (Xs : Fin k → Lie N) (f : Link Rc)
    (t : Fin k → ℝ) : dirL fs Xs f t = (∑ i, t i • atLink (fs i) (Xs i)) f := by
  unfold dirL
  rw [sum_apply, Finset.sum_apply]
  rfl

theorem norm_atLink_le {Rc : Type} [DecidableEq Rc] (f f' : Link Rc) (X : Lie N) : ‖atLink f X f'‖ ≤ ‖X‖ := by
  by_cases hf : f' = f
  · subst hf; rw [atLink, Pi.single_eq_same]
  · rw [atLink, Pi.single_eq_of_ne hf, norm_zero]; exact norm_nonneg _

theorem norm_dirL_le {Rc : Type} [DecidableEq Rc] {k : ℕ} (fs : Fin k → Link Rc) (Xs : Fin k → Lie N)
    (hX : ∑ i, ‖Xs i‖ ≤ 1) (f : Link Rc) : ‖dirL fs Xs f‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
  rw [dirL_apply, Finset.sum_apply, one_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ ‖Xs i‖ * ‖t‖)).trans ?_)
  · rw [Pi.smul_apply, norm_smul, mul_comm]
    exact mul_le_mul (norm_atLink_le _ _ _) (norm_le_pi_norm t i) (norm_nonneg _) (norm_nonneg _)
  · rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hX

/-- The logarithm of a product of two exponentials, with the second factor first. -/
def lgP (h : Lib.Critical.SUFacts N c₁) (q : Lie N × Lie N) : Lie N := h.Lg ((expSU q.2 * expSU q.1 : SU N) : Lib.SUChart.Mat N)

theorem lgP_smooth (h : Lib.Critical.SUFacts N c₁) {q : Lie N × Lie N} (hq : ‖q‖ ≤ c₁ / 8) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lgP h) q := by
  have hc := h.c₁_pos
  have h1 : absSU (expSU q.2 * expSU q.1) < c₁ := by
    refine (h.mul _ _).trans_lt (((add_le_add (h.exp _) (h.exp _)).trans (add_le_add ((norm_snd_le q).trans hq)
      ((norm_fst_le q).trans hq))).trans_lt (by linarith))
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : Lie N × Lie N => ((expSU q.2 * expSU q.1 : SU N) : Lib.SUChart.Mat N) := by
    have e1 := Lib.Critical.contDiff_expMat (N := N) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (ContinuousLinearMap.snd ℝ (Lie N) (Lie N))
    have e2 := Lib.Critical.contDiff_expMat (N := N) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (ContinuousLinearMap.fst ℝ (Lie N) (Lie N))
    exact e1.mul e2
  exact ContDiffAt.comp (g := h.Lg) q (h.Lg_smooth h1) h2.contDiffAt

/-- **The coordinates have uniformly bounded derivatives.** -/
theorem exists_chart (h : Lib.Critical.SUFacts N c₁) {ρB : ℝ} (hρ : 0 < ρB) : ∃ (δ : ℝ) (Kb : ℕ → ℝ), δ < c₁ / 8 ∧ Chart N ρB δ Kb := by
  have hc := h.c₁_pos
  obtain ⟨Kj, hKj0, hKj⟩ := Lib.Critical.jet_compact (f := lgP h) (isCompact_closedBall (0 : Lie N × Lie N) (c₁ / 8))
    fun q hq => lgP_smooth h (mem_closedBall_zero_iff.1 hq)
  set δ : ℝ := min (c₁ / 16) (ρB / 8)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ c₁ / 16 := min_le_left _ _
  have hδ2 : δ ≤ ρB / 8 := min_le_right _ _
  have key : ∀ {Rc : Type} [DecidableEq Rc] (V₀ : Field Rc (SU N)), (∀ f, absSU (V₀ f) < δ) → ∀ {k : ℕ}
      (fs : Fin k → Link Rc) (Xs : Fin k → Lie N), ∑ i, ‖Xs i‖ ≤ 1 → ∀ t ∈ Metric.ball (0 : Fin k → ℝ) δ, ∀ f,
      ‖dirL fs Xs f t‖ < δ ∧ absSU (expMul (∑ i, t i • atLink (fs i) (Xs i)) V₀ f) ≤ 2 * δ := by
    intro Rc _ V₀ hV k fs Xs hX t ht f
    have h1 : ‖dirL fs Xs f t‖ < δ := ((dirL fs Xs f).le_of_opNorm_le (norm_dirL_le fs Xs hX f) t).trans_lt
      (by rw [one_mul]; exact mem_ball_zero_iff.1 ht)
    refine ⟨h1, ?_⟩
    refine (h.mul _ _).trans ?_
    rw [dirL_apply] at h1
    have h2 := (h.exp ((∑ i, t i • atLink (fs i) (Xs i)) f)).trans h1.le
    linarith [hV f]
  refine ⟨δ, Lib.Critical.psum Kj, by linarith, hδ, ?_, ?_⟩
  · intro Rc _ V₀ hV k fs Xs hX
    have hB : ∀ f, ‖logSU (V₀ f)‖ ≤ 2 * δ := fun f =>
      (h.norm_log_le ((hV f).trans (by linarith))).trans (by linarith [hV f])
    have e1 : ∀ f, Lib.Resolvent.BD Kj (fun t => lgP h (logSU (V₀ f), dirL fs Xs f t)) (Metric.ball 0 δ) := fun f => by
      have h2 : Lib.Resolvent.BD Kj (fun A => lgP h (logSU (V₀ f), A)) (Metric.ball 0 δ) := by
        have h3 : ∀ A ∈ Metric.ball (0 : Lie N) δ, ‖((logSU (V₀ f), A) : Lie N × Lie N)‖ ≤ c₁ / 8 := fun A hA => by
          rw [Prod.norm_mk]
          exact max_le ((hB f).trans (by linarith)) ((mem_ball_zero_iff.1 hA).le.trans (by linarith))
        refine ⟨fun A hA => ?_, fun k A hA => ?_⟩
        · exact ((lgP_smooth h (h3 A hA)).comp A (contDiff_const.prodMk contDiff_id).contDiffAt).contDiffWithinAt
        · exact (Lib.Critical.jet_partial ((lgP_smooth h (h3 A hA)).of_le (by exact_mod_cast le_top))).2.trans
            (hKj k _ (mem_closedBall_zero_iff.2 (h3 A hA)))
      exact h2.comp_clm Metric.isOpen_ball (dirL fs Xs f) (norm_dirL_le fs Xs hX f)
        fun t ht => mem_ball_zero_iff.2 (key V₀ hV fs Xs hX t ht f).1
    have e2 : ∀ f, Lib.Resolvent.BD Kj (fun t : Fin k → ℝ => logSU (expMul (∑ i, t i • atLink (fs i) (Xs i)) V₀ f)) (Metric.ball 0 δ) := fun f =>
      (e1 f).congr Metric.isOpen_ball fun t ht => by
        have h4 := (key V₀ hV fs Xs hX t ht f).2
        unfold lgP
        rw [h.exp_log ((hV f).trans (by linarith)), dirL_apply]
        exact (h.Lg_eq (h4.trans_lt (by linarith))).symm
    obtain ⟨e3, e4⟩ := Lib.Critical.famLp_contDiffOn_top (fun f (t : Fin k → ℝ) => logSU (expMul (∑ i, t i • atLink (fs i) (Xs i)) V₀ f))
      Metric.isOpen_ball Kj hKj0 (fun f => (e2 f).smooth) fun f t ht k => (e2 f).bound k t ht
    exact ⟨e3, fun k t ht => e4 t ht k⟩
  · intro Rc _ V₀ hV k fs Xs hX t ht
    obtain ⟨h1, -, h3⟩ := Lib.Critical.logC_spec h (by linarith : 0 ≤ 2 * δ) (by linarith : 2 * δ < c₁)
      fun f => (key V₀ hV fs Xs hX t ht f).2
    exact ⟨h1.trans_lt (by linarith), h3⟩

/-- Where the directions agree the logarithms agree. -/
theorem Chart.sub_eq_zero {ρB δ : ℝ} {Kb : ℕ → ℝ} (hc : Chart N ρB δ Kb) {Rc : Type} [DecidableEq Rc]
    {V₀ : Field Rc (SU N)} (hV : ∀ f, absSU (V₀ f) < δ) {k : ℕ} {fs : Fin k → Link Rc}
    {Xs : Fin k → Lie N} (hX : ∑ i, ‖Xs i‖ ≤ 1) {t t' : Fin k → ℝ} (ht : t ∈ Metric.ball (0 : Fin k → ℝ) δ)
    (ht' : t' ∈ Metric.ball (0 : Fin k → ℝ) δ) {f : Link Rc} (hf : ∀ i, fs i = f → t i = t' i) :
    (betaF V₀ fs Xs t - betaF V₀ fs Xs t') f = 0 := by
  rw [lp.coeFn_sub, Pi.sub_apply, (hc.mem V₀ hV fs Xs hX t ht).2 f, (hc.mem V₀ hV fs Xs hX t' ht').2 f]
  have : (∑ i, t i • atLink (fs i) (Xs i)) f = (∑ i, t' i • atLink (fs i) (Xs i)) f := by
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply]
    by_cases h1 : fs i = f
    · rw [hf i h1]
    · rw [atLink, Pi.single_eq_of_ne (fun h2 => h1 h2.symm), smul_zero, smul_zero]
  unfold expMul
  rw [this, sub_self]

end YMFlow.M2.Proofs.CritCoeff
