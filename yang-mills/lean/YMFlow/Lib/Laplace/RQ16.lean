module

public import YMFlow.Lib.Laplace.RQ10
public import YMFlow.Lib.Laplace.RQ4

/-!
# The phase and the amplitude of the Laplace integral on a torus

In the coordinates `y` of the free links (`Coords`), with `s = β^{-1/2}` and a product cutoff `χ`:
`φ(y,B) = χ(y) Φ(exp(ext y), exp B)` and `A(y,B,s) = χ(y) Π_f J(y_f) exp(-Σ_{h≥1} s^{2(h-1)} W_h(exp(ext y)))`.
Both are `C^∞` (the cutoff lives where `Φ` and `J` are smooth), `A` is even in `s`, and
`lapI φ A R(c') B s = laplaceIntV(c', s^{-2}, exp B)` when `χ = 1` on `R(c')`.

Taken from `YMFlow.M3.Proofs.Reproduction.TSetup`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory
open YMFlow.Lib.SUChart (coordE coordE_apply)

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The phase. -/
def phiT (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+) (θ : ContDiffBump (0 : Lie N))
    (x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) : ℝ :=
  prodCut θ x.1 * YMFlow.Lib.Taylor.Fphi K W0 Lc (extL K.b (K.fineSide Lc) x.1, x.2)

/-- The sum of the terms `h ≥ 1` of the action, with `β^{1-h} = s^{2(h-1)}`. -/
def wRest (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (s : ℝ)
    (y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) : ℝ :=
  ∑ h : Fin (q + 1), if (h : ℕ) = 0 then 0 else
    (s ^ 2) ^ ((h : ℕ) - 1) * (W h).onTorus (expField (extL K.b (K.fineSide Lc) y))

/-- The amplitude. -/
def ampT (H : HaarChart N) (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (θ : ContDiffBump (0 : Lie N))
    (x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N) × ℝ) : ℝ :=
  prodCut θ x.1 * ((∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) x.1 f.1)) *
    Real.exp (-wRest K W Lc x.2.2 x.1))

/-- The open set where every coordinate has norm `< a`. -/
theorem isOpen_coordLt (b : ℕ) (L : ℕ+) (N : ℕ) (a : ℝ) :
    IsOpen {y : EuclideanSpace ℝ (FreeT b L × LieIdx N) | ∀ f : FreeT b L, ‖extL b L y f.1‖ < a} := by
  have : {y : EuclideanSpace ℝ (FreeT b L × LieIdx N) | ∀ f : FreeT b L, ‖extL b L y f.1‖ < a} =
      ⋂ f : FreeT b L, {y | ‖extL b L y f.1‖ < a} := by
    ext y; simp
  rw [this]
  exact isOpen_iInter_of_finite fun f =>
    isOpen_lt ((continuous_apply f.1).comp (extL b L).continuous).norm continuous_const

theorem norm_extL_lt {b : ℕ} {L : ℕ+} {y : EuclideanSpace ℝ (FreeT b L × LieIdx N)} {a : ℝ}
    (hy : ∀ f : FreeT b L, ‖extL b L y f.1‖ < a) (ha : 0 ≤ a) : ‖extL b L y‖ ≤ a := by
  refine (pi_norm_le_iff_of_nonneg ha).2 fun e => ?_
  by_cases he : inTreeT b e
  · rw [extL_tree y he, norm_zero]; exact ha
  · exact (hy ⟨e, he⟩).le

theorem tsupport_cut_fst {Z : Type} [TopologicalSpace Z] {b : ℕ} {L : ℕ+} (θ : ContDiffBump (0 : Lie N))
    {a : ℝ} (ha : θ.rOut < a) :
    tsupport (fun x : EuclideanSpace ℝ (FreeT b L × LieIdx N) × Z => prodCut θ x.1) ⊆
      Prod.fst ⁻¹' {y | ∀ f : FreeT b L, ‖extL b L y f.1‖ < a} := by
  refine (tsupport_comp_subset_preimage (prodCut θ) continuous_fst).trans (preimage_mono ?_)
  exact (tsupport_prodCut θ).trans fun y hy f => (hy f).trans_lt ha

theorem contDiff_phiT (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    (θ : ContDiffBump (0 : Lie N)) (hθ : θ.rOut < K.δ₀ / 4) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phiT K W0 Lc θ) := by
  have hδ : 0 ≤ K.δ₀ / 4 := by have := K.δ₀_pos; positivity
  refine contDiff_cutoff_mul ((isOpen_coordLt _ _ N (K.δ₀ / 4)).preimage continuous_fst)
    ((contDiff_prodCut θ).comp contDiff_fst) ?_ (tsupport_cut_fst θ hθ)
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 := contDiffAt_Fphi H K W0 Lc (extL K.b (K.fineSide Lc) x.1, x.2) (norm_extL_lt hx hδ)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) ×
      Field (Torus Lc) (Lie N) => (extL K.b (K.fineSide Lc) x.1, x.2)) :=
    ((extL K.b (K.fineSide Lc)).contDiff.comp contDiff_fst).prodMk contDiff_snd
  exact h1.comp x h2.contDiffAt

theorem contDiff_wRest (H : HaarChart N) (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) ×
      Field (Torus Lc) (Lie N) × ℝ => wRest K W Lc x.2.2 x.1) := by
  unfold wRest
  refine ContDiff.sum fun h _ => ?_
  split_ifs
  · exact contDiff_const
  · exact ((contDiff_snd.snd.pow 2).pow _).mul
      ((contDiff_onTorus_exp H (W h).toLocalTerms _).comp ((extL K.b (K.fineSide Lc)).contDiff.comp contDiff_fst))

theorem contDiff_ampT (H : HaarChart N) (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (θ : ContDiffBump (0 : Lie N)) (hθ : θ.rOut < H.r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ampT H K W Lc θ) := by
  refine contDiff_cutoff_mul ((isOpen_coordLt _ _ N H.r).preimage continuous_fst)
    ((contDiff_prodCut θ).comp contDiff_fst) ?_ (tsupport_cut_fst θ hθ)
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.mul ?_ (Real.contDiff_exp.comp (contDiff_wRest H K W Lc).neg).contDiffAt
  refine contDiffAt_prod fun f _ => ?_
  have hJ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H.J (extL K.b (K.fineSide Lc) x.1 f.1) :=
    H.J_smooth.contDiffAt (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; exact hx f))
  exact hJ.comp x ((contDiff_apply ℝ (Lie N) f.1).comp ((extL K.b (K.fineSide Lc)).contDiff.comp
    contDiff_fst)).contDiffAt

theorem ampT_even (H : HaarChart N) (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (θ : ContDiffBump (0 : Lie N)) (y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (B : Field (Torus Lc) (Lie N)) (s : ℝ) :
    ampT H K W Lc θ (y, B, -s) = ampT H K W Lc θ (y, B, s) := by
  simp [ampT, wRest]

/-- `Σ_h β^{1-h} W_h = β W_0 + Σ_{h ≥ 1} s^{2(h-1)} W_h` for `β = s^{-2}`. -/
theorem sum_beta_eq {q : ℕ} {s : ℝ} (hs : 0 < s) (w : Fin (q + 1) → ℝ) :
    ∑ h : Fin (q + 1), ((s ^ 2)⁻¹ : ℝ) ^ ((1 : ℝ) - (h : ℕ)) * w h =
      (s ^ 2)⁻¹ * w 0 + ∑ h : Fin (q + 1), if (h : ℕ) = 0 then 0 else (s ^ 2) ^ ((h : ℕ) - 1) * w h := by
  have hs2 : 0 ≤ s ^ 2 := by positivity
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Real.rpow_one, if_true, zero_add, Fin.val_succ,
    Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Nat.cast_add, Nat.cast_one, show (1 : ℝ) - ((i : ℕ) + 1) = -((i : ℕ) : ℝ) by ring,
    Real.rpow_neg (inv_nonneg.2 hs2), Real.inv_rpow hs2, inv_inv, Real.rpow_natCast]

/-- **The Laplace integral on a torus is `lapI`.** -/
theorem lapI_eq_laplaceIntV (H : HaarChart N) (K : Construction N ε) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (W0 : LocalAction N c Cj) (hW0 : W 0 = W0) (Lc : ℕ+)
    (θ : ContDiffBump (0 : Lie N)) {c₀ c' : ℝ} (hc' : 0 ≤ c') (hcc : c' ≤ c₀)
    (hH : 2 * c₀ < H.r) (hδ : 2 * c₀ ≤ K.δ₀ / 4) (hθ : 2 * c₀ ≤ θ.rIn)
    (hlog : ∀ V : SU N, absSU V ≤ c' → ∃ X : Lie N, ‖X‖ ≤ 2 * c' ∧ expSU X = V)
    (B : Field (Torus Lc) (Lie N)) {s : ℝ} (hs : 0 < s) :
    lapI (phiT K W0 Lc θ) (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c₀ c') B s =
      laplaceIntV K W Lc c' (s ^ 2)⁻¹ (expField B) := by
  rw [laplaceIntV_coords H K W Lc hc' hcc hH hδ hlog]
  unfold lapI
  congr 1
  funext y
  by_cases hy : y ∈ regionR K.b (K.fineSide Lc) N c₀ c'
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    have hcut : prodCut θ y = 1 := prodCut_eq_one θ fun f => by rw [extL_free]; exact (hy f).1.trans hθ
    have hJ : ∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) y f.1) =
        ∏ f, H.J (coordE (FreeT K.b (K.fineSide Lc)) N y f) :=
      Finset.prod_congr rfl fun f _ => by rw [extL_free]
    simp only [phiT, ampT, hcut, one_mul, hJ]
    rw [mul_assoc]
    congr 1
    rw [lapFT, ← Real.exp_add, ← YMFlow.Lib.Taylor.torusPhi_eq_Fphi, torusPhi,
      sum_beta_eq hs (fun h => (W h).onTorus (expField (extL K.b (K.fineSide Lc) y))), hW0]
    congr 1
    simp only [wRest, expField]
    field_simp
    ring
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]

theorem regionR_subset_kcSet (b : ℕ) (L : ℕ+) (N : ℕ) (c₀ c' : ℝ) :
    regionR b L N c₀ c' ⊆ kcSet b L N (2 * c₀) := fun y hy f => by
  rw [extL_free]; exact (hy f).1

theorem regionR_mono (b : ℕ) (L : ℕ+) (N : ℕ) {c₀ c' c'' : ℝ} (h : c' ≤ c'') :
    regionR b L N c₀ c' ⊆ regionR b L N c₀ c'' := fun _ hy f => ⟨(hy f).1, (hy f).2.trans h⟩

/-- The ball of radius `a/2` around a point of norm `≤ a/2` lies in `R(c')` when `a ≤ c'` and `a ≤ 2c₀`. -/
theorem closedBall_subset_regionR {b : ℕ} {L : ℕ+} (hN : 0 < N) {c₀ c' a : ℝ} (ha : a ≤ c') (ha' : a ≤ 2 * c₀)
    {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (hy₀ : ‖y₀‖ ≤ a / 2) :
    closedBall y₀ (a / 2) ⊆ regionR b L N c₀ c' := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  have hn : ‖y‖ ≤ a := by
    calc ‖y‖ = ‖(y - y₀) + y₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ ≤ a := by linarith
  intro f
  have h1 := (norm_coordE_le y f).trans hn
  exact ⟨h1.trans ha', (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans (h1.trans ha)⟩

end YMFlow.Lib.Laplace
