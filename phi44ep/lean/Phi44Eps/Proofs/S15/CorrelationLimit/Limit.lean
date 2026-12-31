module

public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Proofs.S15.CorrelationLimit.Torus
import Phi44Eps.Proofs.S15.CorrelationLimit.Kernel
import Phi44Eps.Proofs.S15.CorrelationLimit.Taylor
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The time derivatives of the covariances converge

`IsCorrLimit ε g m C c l`: along the filter `l` the masses converge to `m`, the sides of the tori tend to infinity, and the covariances `C q` on the tori converge to `c` at all sites and times. Then `c` is differentiable
in `t > 0`, the derivatives converge (`IsCorrLimit.deriv`), and `-∂ₜ c` inherits the signs, the symmetries, the bound of the sum and the lower bound at the origin from the tori (Step 3 of the proof of Lemma 15.7,
`paper/phi44eps.tex`, lines 5770–5777).

The critical limit is an iterated limit, and its filter has no countable basis. `IsCorrLimit.exists_countable` passes to a coarser filter with a countable basis along which the covariances still converge; this is needed for
dominated convergence.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CorrelationLimit

/-- The covariances `C q` on the tori converge to `c` along the filter `l` on the masses and sides. -/
structure IsCorrLimit (ε : ℝ) (g : ℝ≥0∞) (m : ℝ) (C : ∀ q : ℝ × ℕ+, TorusSite q.2 → TorusSite q.2 → ℝ → ℝ) (c : Site → Site → ℝ → ℝ) (l : Filter (ℝ × ℕ+)) : Prop where
  torus : ∀ q, IsTorusCorr ε g q.1 (C q)
  mass : Tendsto Prod.fst l (𝓝 m)
  side : Tendsto Prod.snd l atTop
  corr : ∀ x y t, 0 ≤ t → Tendsto (fun q => C q (torusProj q.2 x) (torusProj q.2 y) t) l (𝓝 (c x y t))

variable {ε m : ℝ} {g : ℝ≥0∞} {C : ∀ q : ℝ × ℕ+, TorusSite q.2 → TorusSite q.2 → ℝ → ℝ} {c : Site → Site → ℝ → ℝ} {l : Filter (ℝ × ℕ+)}

namespace IsCorrLimit

/-- The limit is differentiable, and the derivatives converge. -/
theorem deriv [l.NeBot] (h : IsCorrLimit ε g m C c l) (x y : Site) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (c x y) t ∧ Tendsto (fun q => _root_.deriv (C q (torusProj q.2 x) (torusProj q.2 y)) t) l (𝓝 (_root_.deriv (c x y) t)) :=
  hasDerivAt_of_tendsto (f := fun q => C q (torusProj q.2 x) (torusProj q.2 y)) (half_pos ht) (fun q => (h.torus q).le_one _ _ ht) (fun q d hd => (h.torus q).taylor _ _ t d ht hd)
    fun d hd => h.corr x y _ (by linarith only [(abs_le.1 hd).1, ht])

theorem nonneg [l.NeBot] (h : IsCorrLimit ε g m C c l) (x y : Site) {t : ℝ} (ht : 0 < t) : 0 ≤ -_root_.deriv (c x y) t :=
  ge_of_tendsto' (h.deriv x y ht).2.neg fun q => (h.torus q).nonneg _ _ t ht

theorem sum_le [l.NeBot] (h : IsCorrLimit ε g m C c l) (x : Site) {t : ℝ} (ht : 0 < t) (S : Finset Site) : ∑ y ∈ S, -_root_.deriv (c x y) t ≤ 1 := by
  refine le_of_tendsto (tendsto_finsetSum S fun y _ => (h.deriv x y ht).2.neg) ?_
  filter_upwards [h.side.eventually (eventually_cube S)] with q hq
  rw [← sum_rep_mem hq fun y => -_root_.deriv (C q (torusProj q.2 x) y) t]
  exact (Finset.sum_le_univ_sum_of_nonneg fun y => (h.torus q).nonneg _ y t ht).trans ((h.torus q).sum_le _ t ht)

theorem symm [l.NeBot] (h : IsCorrLimit ε g m C c l) (x y : Site) {t : ℝ} (ht : 0 ≤ t) : c x y t = c y x t :=
  tendsto_nhds_unique (h.corr x y t ht) ((h.corr y x t ht).congr fun q => congrFun ((h.torus q).symm _ _) t)

theorem translation [l.NeBot] (h : IsCorrLimit ε g m C c l) (x y z : Site) {t : ℝ} (ht : 0 ≤ t) : c (x + z) (y + z) t = c x y t := by
  refine tendsto_nhds_unique (h.corr _ _ t ht) ((h.corr x y t ht).congr fun q => ?_)
  have e (x z : Site) : torusProj q.2 (x + z) = torusProj q.2 x + torusProj q.2 z := by
    funext k
    simp [torusProj]
  rw [e, e, (h.torus q).translation]

theorem pos [l.NeBot] (h : IsCorrLimit ε g m C c l) {t : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) : 0 < -_root_.deriv (c 0 0) t := by
  have hF : ContinuousOn (fun s : ℝ => s ^ (alphaExp ε / 2)) (Set.Ici 0) := (Real.continuous_rpow_const (by unfold alphaExp; positivity)).continuousOn
  have h1 : Tendsto (fun q : ℝ × ℕ+ => torusKineticKernel q.2 ε (torusProj q.2 0)) l (𝓝 (kineticKernel ε 0)) := (tendsto_torusLaplaceKernel hF 0).comp h.side
  have h2 := (((h1.add h.mass).add ((h.corr 0 0 0 le_rfl).const_mul (3 * g.toReal))).const_mul (-t)).rexp
  refine (Real.exp_pos _).trans_le (le_of_tendsto_of_tendsto' h2 (h.deriv 0 0 ht).2.neg fun q => ?_)
  rw [FiniteSet.torusProj_zero]
  exact (h.torus q).lower t ht

/-- On the tori the covariances are Lipschitz continuous with the constant one. -/
private theorem lipschitz {n : ℕ} [NeZero n] {lam : ℝ} {c : TorusSite n → TorusSite n → ℝ → ℝ} (h : IsTorusCorr ε g lam c) (x y : TorusSite n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |c x y t - c x y s| ≤ |t - s| := by
  have h1 := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (f := c x y) (C := 1) (fun r hr => h.differentiableAt x y r hr) (fun r hr => h.le_one x y hr) hs ht
  rwa [one_mul] at h1

/-- **A filter with a countable basis.** -/
theorem exists_countable [l.NeBot] (h : IsCorrLimit ε g m C c l) : ∃ l', l'.IsCountablyGenerated ∧ l ≤ l' ∧ IsCorrLimit ε g m C c l' := by
  let N : Site × Site × {r : ℚ // 0 ≤ r} → Filter (ℝ × ℕ+) := fun p => comap (fun q => C q (torusProj q.2 p.1) (torusProj q.2 p.2.1) (p.2.2.1 : ℝ)) (𝓝 (c p.1 p.2.1 p.2.2.1))
  have hN (p) : l ≤ N p := tendsto_iff_comap.1 (h.corr p.1 p.2.1 _ (by exact_mod_cast p.2.2.2))
  let l' := (⨅ p, N p) ⊓ (𝓝 m ×ˢ atTop)
  have hl' : l ≤ l' := le_inf (le_iInf hN) (h.mass.prodMk h.side)
  have hrat (x y : Site) (r : ℚ) (hr : 0 ≤ r) : Tendsto (fun q => C q (torusProj q.2 x) (torusProj q.2 y) (r : ℝ)) l' (𝓝 (c x y r)) :=
    tendsto_comap.mono_left (inf_le_left.trans (iInf_le N (x, y, ⟨r, hr⟩)))
  have hc (x y : Site) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : |c x y t - c x y s| ≤ |t - s| :=
    le_of_tendsto' ((h.corr x y t ht.le).sub (h.corr x y s hs.le)).abs fun q => lipschitz (h.torus q) _ _ hs ht
  refine ⟨l', inferInstance, hl', h.torus, tendsto_fst.mono_left inf_le_right, tendsto_snd.mono_left inf_le_right, fun x y t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact_mod_cast hrat x y 0 le_rfl
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right t (by positivity : 0 < η / 4))
  have hr0 : (0 : ℝ) < r := ht.trans hr1
  have hd : |t - r| ≤ η / 4 := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hr1)]
    linarith only [hr2]
  filter_upwards [Metric.tendsto_nhds.1 (hrat x y r (by exact_mod_cast hr0.le)) (η / 4) (by positivity)] with q hq
  rw [Real.dist_eq] at hq ⊢
  have h1 := (lipschitz (h.torus q) (torusProj q.2 x) (torusProj q.2 y) hr0 ht).trans hd
  have h2 := (hc x y hr0 ht).trans hd
  rw [abs_sub_comm] at h2
  have h3 := abs_sub_le (C q (torusProj q.2 x) (torusProj q.2 y) t) (C q (torusProj q.2 x) (torusProj q.2 y) r) (c x y t)
  have h4 := abs_sub_le (C q (torusProj q.2 x) (torusProj q.2 y) r) (c x y r) (c x y t)
  linarith only [h1, h2, h3, h4, hq, hη]

end IsCorrLimit

end Phi44Eps.Proofs.CorrelationLimit
