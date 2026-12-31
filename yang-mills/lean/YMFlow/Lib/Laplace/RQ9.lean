module

public import YMFlow.Lib.Laplace.RQ8
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Paper.Defs.S11Crit

/-!
# The integral of (e.laplace) in the exponential coordinates of the free links

`laplaceIntV(exp B) = ∫ 1_R(y) Π_f J(y_f) F(exp(ext y)) dy`, `y ∈ ℝ^{free links × basis}`, with
`R = {‖y_f‖ ≤ 2c₀, |exp y_f| ≤ c'}` and `F` the integrand at the fine field `exp(ext y)` (`ext y` is `y` on the
free links and `0` on the tree): Lib `integral_free` (the tree links integrate out), `integral_pi_haar`
(Haar measure in the chart) and `aesm_free` (measurability).

Taken from `YMFlow.M3.Proofs.Reproduction.Coords`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Topology
open YMFlow.Lib.SUChart (coordE coordE_apply)

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The fine field of the coordinates: `y_f` on the free link `f`, `0` on the tree. -/
def extL (b : ℕ) (L : ℕ+) : EuclideanSpace ℝ (FreeT b L × LieIdx N) →L[ℝ] Field (Torus L) (Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y e => if h : inTreeT b e then 0 else ∑ a, y (⟨e, h⟩, a) • lieBasis N a
      map_add' := fun y y' => by
        funext e
        by_cases h : inTreeT b e
        · simp [h]
        · simp [h, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        funext e
        by_cases h : inTreeT b e
        · simp [h]
        · simp [h, Finset.smul_sum, smul_smul] }

theorem extL_free {b : ℕ} {L : ℕ+} (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (f : FreeT b L) :
    extL b L y f.1 = coordE (FreeT b L) N y f := by
  rw [coordE_apply]
  show (if h : inTreeT b f.1 then 0 else _) = _
  rw [dif_neg f.2]

theorem extL_tree {b : ℕ} {L : ℕ+} (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) {e : Link (Torus L)}
    (he : inTreeT b e) : extL b L y e = 0 := by
  show (if h : inTreeT b e then 0 else _) = _
  rw [dif_pos he]

theorem treeExt_exp {b : ℕ} {L : ℕ+} (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    YMFlow.Lib.Resolvent.treeExt b L (fun f => expSU (coordE (FreeT b L) N y f)) = expField (extL b L y) := by
  funext e
  by_cases he : inTreeT b e
  · simp [YMFlow.Lib.Resolvent.treeExt, expField, he, extL_tree y he, YMFlow.Lib.SUChart.expSU_zero']
  · simp only [YMFlow.Lib.Resolvent.treeExt, he, dif_neg, not_false_eq_true, expField]
    rw [← extL_free y ⟨e, he⟩]

/-- The region of the coordinates. -/
def regionR (b : ℕ) (L : ℕ+) (N : ℕ) (c₀ c' : ℝ) : Set (EuclideanSpace ℝ (FreeT b L × LieIdx N)) :=
  {y | ∀ f, ‖coordE (FreeT b L) N y f‖ ≤ 2 * c₀ ∧ absSU (expSU (coordE (FreeT b L) N y f)) ≤ c'}

theorem isClosed_regionR (b : ℕ) (L : ℕ+) (N : ℕ) (c₀ c' : ℝ) : IsClosed (regionR b L N c₀ c') := by
  have hc : ∀ f : FreeT b L, Continuous fun y : EuclideanSpace ℝ (FreeT b L × LieIdx N) =>
      coordE (FreeT b L) N y f := fun f => by
    have : (fun y : EuclideanSpace ℝ (FreeT b L × LieIdx N) => coordE (FreeT b L) N y f) =
        fun y => extL b L y f.1 := funext fun y => (extL_free y f).symm
    rw [this]
    exact (continuous_apply f.1).comp (extL b L).continuous
  have : regionR b L N c₀ c' = ⋂ f, ({y | ‖coordE (FreeT b L) N y f‖ ≤ 2 * c₀} ∩
      {y | absSU (expSU (coordE (FreeT b L) N y f)) ≤ c'}) := by
    ext y; simp [regionR, forall_and]
  rw [this]
  exact isClosed_iInter fun f => (isClosed_le (hc f).norm continuous_const).inter
    (isClosed_le (YMFlow.Lib.Misc.continuous_absSU.comp
      (YMFlow.Lib.SUChart.continuous_expSU.comp (hc f))) continuous_const)

/-- The integrand of (e.laplace) at a fine field, for the coarse field `exp B`. -/
def lapFT (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (β : ℝ)
    (B : Field (Torus Lc) (Lie N)) (U : Field (Torus (K.fineSide Lc)) (SU N)) : ℝ :=
  Real.exp (-(∑ h : Fin (q + 1), β ^ ((1 : ℝ) - h) * (W h).onTorus U) -
    β * ∑ e, rho (expSU (B e) * (K.qLocal U e)⁻¹))

theorem continuousOn_lapFT (H : HaarChart N) (K : Construction N ε) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (β : ℝ) (B : Field (Torus Lc) (Lie N)) {r : ℝ}
    (hr : r ≤ K.δ₀ / 4) :
    ContinuousOn (fun A : Field (Torus (K.fineSide Lc)) (Lie N) => lapFT K W Lc β B (expField A))
      {A | ∀ e, ‖A e‖ ≤ r} := by
  intro A hA
  have hAn : ‖A‖ ≤ K.δ₀ / 4 :=
    (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (hA (Classical.arbitrary _)) |>.trans hr)).2
      fun e => (hA e).trans hr
  refine ContinuousAt.continuousWithinAt ?_
  unfold lapFT
  refine ContinuousAt.rexp (ContinuousAt.sub (ContinuousAt.neg ?_) (continuousAt_const.mul ?_))
  · exact continuous_finsetSum _ (fun h _ => continuous_const.mul
      (contDiff_onTorus_exp H (W h).toLocalTerms _).continuous) |>.continuousAt
  · have hcf : ∀ f : Link (Torus Lc), ContinuousAt (fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
        rho (expSU (B f) * (K.qLocal (expField A) f)⁻¹)) A := fun f => by
      have he : (fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
          rho (expSU (B f) * (K.qLocal (expField A) f)⁻¹)) =
          fun A => YMFlow.Lib.Torus.Hq K f.2 (YMFlow.Lib.Torus.piQ K f A, B f) :=
        funext fun A => YMFlow.Lib.Torus.rho_qLocal_eq K A B f
      rw [he]
      have hq := (contDiffAt_Hq H K f.2 (YMFlow.Lib.Torus.piQ K f A, B f)
        ((YMFlow.Lib.Torus.norm_piQ_apply_le K f A).trans hAn)).continuousAt
      exact ContinuousAt.comp (g := YMFlow.Lib.Torus.Hq K f.2)
        (f := fun A => (YMFlow.Lib.Torus.piQ K f A, B f)) hq
        ((YMFlow.Lib.Torus.piQ K f).continuous.continuousAt.prodMk continuousAt_const)
    exact tendsto_finsetSum _ fun f _ => hcf f

/-- **The integral of (e.laplace) in the exponential coordinates of the free links.** -/
theorem laplaceIntV_coords (H : HaarChart N) (K : Construction N ε) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) {c₀ c' : ℝ} (hc' : 0 ≤ c') (hcc : c' ≤ c₀)
    (hH : 2 * c₀ < H.r) (hδ : 2 * c₀ ≤ K.δ₀ / 4)
    (hlog : ∀ V : SU N, absSU V ≤ c' → ∃ X : Lie N, ‖X‖ ≤ 2 * c' ∧ expSU X = V) (β : ℝ)
    (B : Field (Torus Lc) (Lie N)) :
    laplaceIntV K W Lc c' β (expField B) =
      ∫ y, (regionR K.b (K.fineSide Lc) N c₀ c').indicator (fun y =>
        (∏ f, H.J (coordE (FreeT K.b (K.fineSide Lc)) N y f)) *
          lapFT K W Lc β B (expField (extL K.b (K.fineSide Lc) y))) y := by
  set Fr := FreeT K.b (K.fineSide Lc)
  set R' : Set (Fr → SU N) := {x | ∀ f, absSU (x f) ≤ c'} with hR'
  set G : (Fr → SU N) → ℝ := R'.indicator fun x =>
    lapFT K W Lc β B (YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x) with hG
  have h1 : laplaceIntV K W Lc c' β (expField B) = ∫ U, G (fun f => U f.1) ∂(haarField (K.fineSide Lc)) := by
    unfold laplaceIntV
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    have hiff : (∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c') ↔ (fun f : Fr => U f.1) ∈ R' :=
      ⟨fun h f => h f.1 f.2, fun h e he => h ⟨e, he⟩⟩
    simp only [hG, Set.indicator_apply, hiff]
    rfl
  have hm : AEStronglyMeasurable G (Measure.pi fun _ => haarSU N) :=
    YMFlow.Lib.Misc.aesm_free K Lc H hc' (by linarith) hlog
      (fun U => lapFT K W Lc β B U) (continuousOn_lapFT H K W Lc β B (by linarith))
  have hsupp : ∀ x, x ∉ univ.pi (fun _ : Fr => expSU '' closedBall (0 : Lie N) (2 * c₀)) → G x = 0 := by
    intro x hx
    refine indicator_of_notMem (fun hxR => hx fun f _ => ?_) _
    obtain ⟨X, hX, hXe⟩ := hlog _ (hxR f)
    exact ⟨X, by rw [mem_closedBall, dist_zero_right]; linarith, hXe⟩
  rw [h1, YMFlow.Lib.Haar.integral_free, YMFlow.Lib.SUChart.integral_pi_haar H hH Fr G hm hsupp]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hG]
  by_cases hy : y ∈ regionR K.b (K.fineSide Lc) N c₀ c'
  · rw [indicator_of_mem hy, indicator_of_mem (show (fun f => expSU (coordE Fr N y f)) ∈ R' from
      fun f => (hy f).2), treeExt_exp]
    congr 1
    exact Finset.prod_congr rfl fun f _ => indicator_of_mem (by simpa using (hy f).1) _
  · rw [indicator_of_notMem hy]
    have hy' : ¬ ∀ f : Fr, ‖coordE Fr N y f‖ ≤ 2 * c₀ ∧ absSU (expSU (coordE Fr N y f)) ≤ c' := hy
    rw [not_forall] at hy'
    obtain ⟨f, hf⟩ := hy'
    by_cases hf1 : ‖coordE Fr N y f‖ ≤ 2 * c₀
    · have hn : (fun f => expSU (coordE Fr N y f)) ∉ R' := fun h => hf ⟨hf1, h f⟩
      rw [indicator_of_notMem hn, mul_zero]
    · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ f) ?_) _
      exact indicator_of_notMem (by simpa using hf1) _

end YMFlow.Lib.Laplace
