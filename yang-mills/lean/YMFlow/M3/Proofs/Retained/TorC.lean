module

public import YMFlow.M3.Proofs.Retained.ChgF
public import YMFlow.Lib.Ward.PK2

/-!
# x.retained, stage D4: the torus action in the charts at the critical field

At a coarse field `exp(B₀)` near the flat field, `y₀ = cc(B₀)` the critical point in the chart `exp(y)`: the action in the coordinates
`exp(a) exp(y₀)` of the free links and `exp(B) exp(B₀)` of the coarse links (`Phs`) has a critical family (`chg_tor`, with `Chg.fam`), and
`F₀`, `F₁` of x.reproduction (i) are its critical value and its one-loop function (`torF0`, `torF1`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Matrix
open YMFlow.Lib.Laplace YMFlow.Lib.Taylor
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Retained

open Cr

variable {N : ℕ}

/-- The radius of the product chart. -/
structure LgOk (N : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  sm : ∀ a b : Lie N, ‖a‖ < ρ → ‖b‖ < ρ → ContDiffAt ℝ (7 : ℕ) (Lg (N := N)) (a, b)
  ex : ∀ a b : Lie N, ‖a‖ < ρ → ‖b‖ < ρ → expSU (Lg (a, b)) = expSU a * expSU b
  inv : ∀ a b : Lie N, ‖a‖ < ρ → ‖b‖ < ρ → Lg (Lg (a, -b), b) = a
  zl : ∀ b : Lie N, ‖b‖ < ρ → Lg (0, b) = b

theorem LgOk.sm5 {N : ℕ} {ρ : ℝ} (O : LgOk N ρ) (a b : Lie N) (ha : ‖a‖ < ρ) (hb : ‖b‖ < ρ) : ContDiffAt ℝ (5 : ℕ) (Lg (N := N)) (a, b) :=
  (O.sm a b ha hb).of_le (by norm_num)

theorem exists_LgOk (N : ℕ) : ∃ ρ, LgOk N ρ := by
  obtain ⟨ρ₁, h1, h⟩ := YMFlow.Lib.Ward.Lg_near (N := N) 7
  obtain ⟨ρ₂, h2, hl⟩ := Metric.eventually_nhds_iff.1 (YMFlow.Lib.SUChart.eventually_logSU_expSU (N := N))
  have hl' : ∀ A : Lie N, ‖A‖ < ρ₂ → logSU (expSU A) = A := fun A hA => hl (by rwa [dist_zero_right])
  have hc : ContinuousAt (Lg (N := N)) 0 := contDiffAt_Lg.continuousAt
  have hz : Lg (0 : Lie N × Lie N) = 0 := Lg_zero_Ward
  have hm : 0 < min ρ₁ ρ₂ := lt_min h1 h2
  obtain ⟨ρ₃, h3, hs⟩ := Metric.continuousAt_iff.1 hc _ hm
  have hs' : ∀ q : Lie N × Lie N, ‖q‖ < ρ₃ → ‖Lg q‖ < min ρ₁ ρ₂ := fun q hq => by
    have := hs (x := q) (by rwa [dist_zero_right])
    rwa [hz, dist_zero_right] at this
  obtain ⟨ρ₄, h4, hs4⟩ := Metric.continuousAt_iff.1 hc _ (lt_min hm h3)
  have hs4' : ∀ q : Lie N × Lie N, ‖q‖ < ρ₄ → ‖Lg q‖ < min (min ρ₁ ρ₂) ρ₃ := fun q hq => by
    have := hs4 (x := q) (by rwa [dist_zero_right])
    rwa [hz, dist_zero_right] at this
  set ρ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄)
  have r1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : ρ ≤ ρ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hp : ∀ {a b : Lie N} {r : ℝ}, ‖a‖ < r → ‖b‖ < r → ‖(a, b)‖ < r := fun ha hb => max_lt ha hb
  refine ⟨ρ, lt_min hm (lt_min h3 h4), fun a b ha hb => (h _ (hp (ha.trans_le r1) (hb.trans_le r1))).1,
    fun a b ha hb => (h _ (hp (ha.trans_le r1) (hb.trans_le r1))).2.2, fun a b ha hb => ?_, fun b hb => ?_⟩
  · have hb' : ‖-b‖ < ρ := by rwa [norm_neg]
    have k1 := hs4' (a, -b) (hp (ha.trans_le r4) (hb'.trans_le r4))
    have k2 : ‖Lg (a, -b)‖ < ρ₁ := k1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have k3 : ‖Lg (a, -b)‖ < ρ₃ := k1.trans_le (min_le_right _ _)
    have k4 := hs' (Lg (a, -b), b) (hp k3 (hb.trans_le r3))
    have e1 := (h (a, -b) (hp (ha.trans_le r1) (hb'.trans_le r1))).2.2
    have e2 := (h (Lg (a, -b), b) (hp k2 (hb.trans_le r1))).2.2
    have e3 : expSU (Lg (Lg (a, -b), b)) = expSU a := by
      rw [e2]
      simp only
      rw [e1]
      simp only
      rw [YMFlow.Lib.SUChart.expSU_neg, inv_mul_cancel_right]
    rw [← hl' _ (k4.trans_le (min_le_right _ _)), e3, hl' _ (ha.trans_le r2)]
  · have h0 : ‖(0 : Lie N)‖ < ρ := by rw [norm_zero]; exact lt_min hm (lt_min h3 h4)
    have k4 := hs' (0, b) (hp (h0.trans_le r3) (hb.trans_le r3))
    have e1 := (h (0, b) (hp (h0.trans_le r1) (hb.trans_le r1))).2.2
    have e3 : expSU (Lg ((0 : Lie N), b)) = expSU b := by
      rw [e1]
      simp only
      rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]
    rw [← hl' _ (k4.trans_le (min_le_right _ _)), e3, hl' _ (hb.trans_le r2)]

section Crd

variable {b : ℕ} {L : ℕ+}

/-- The coordinates of the free links of a field. -/
def toE (b : ℕ) (L : ℕ+) (A : Field (Torus L) (Lie N)) : EuclideanSpace ℝ (FreeT b L × LieIdx N) :=
  WithLp.toLp 2 fun q => inner ℝ (lieBasis N q.2) (A q.1.1)

theorem extL_toE (A : Field (Torus L) (Lie N)) (hA : ∀ e, inTreeT b e → A e = 0) : extL b L (toE b L A) = A := by
  funext e
  by_cases he : inTreeT b e
  · rw [extL_tree _ he, hA e he]
  · rw [extL_eq_sum, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨e, he⟩]
    · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) ((lieBasis N).sum_repr (A e))
      simp [toE, atLink, OrthonormalBasis.repr_apply_apply]
    · intro f _ hf
      refine Finset.sum_eq_zero fun a _ => ?_
      have : e ≠ f.1 := fun h => hf (Subtype.ext h.symm)
      simp [atLink, this]
    · simp

theorem toE_extL (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) : toE b L (extL b L y) = y := by
  ext q
  have h := congrFun (extL_eq_sum (b := b) (L := L) y) q.1.1
  show inner ℝ (lieBasis N q.2) (extL b L y q.1.1) = y q
  rw [h, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp [atLink, inner_sum, inner_smul_right, orthonormal_iff_ite.1 (lieBasis N).orthonormal]
  · intro f _ hf
    refine Finset.sum_eq_zero fun a _ => ?_
    have : q.1.1 ≠ f.1 := fun h => hf (Subtype.ext h.symm)
    simp [atLink, this]
  · simp

/-- The chart of the free links. -/
def gTc (b : ℕ) (L : ℕ+) (y₀ a : EuclideanSpace ℝ (FreeT b L × LieIdx N)) : EuclideanSpace ℝ (FreeT b L × LieIdx N) :=
  toE b L fun e => Lg (extL b L a e, extL b L y₀ e)

/-- Its inverse. -/
def kTc (b : ℕ) (L : ℕ+) (y₀ y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) : EuclideanSpace ℝ (FreeT b L × LieIdx N) :=
  toE b L fun e => Lg (extL b L y e, -extL b L y₀ e)

/-- The chart of the coarse links. -/
def hTc (B₀ B : Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) := fun f => Lg (B f, B₀ f)

theorem ext_gTc (y₀ a : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (e) : extL b L (gTc b L y₀ a) e = Lg (extL b L a e, extL b L y₀ e) :=
  congrFun (extL_toE _ fun e he => by rw [extL_tree _ he, extL_tree _ he]; exact Lg_zero') e

theorem ext_kTc (y₀ y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (e) : extL b L (kTc b L y₀ y) e = Lg (extL b L y e, -extL b L y₀ e) :=
  congrFun (extL_toE _ fun e he => by rw [extL_tree _ he, extL_tree _ he, neg_zero]; exact Lg_zero') e

theorem sm_toE {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → Field (Torus L) (Lie N)} {x : X} {n : WithTop ℕ∞}
    (h : ∀ e, ContDiffAt ℝ n (fun x => F x e) x) : ContDiffAt ℝ n (fun x => toE b L (F x)) x :=
  contDiffAt_euclidean.2 fun q => contDiffAt_const.inner ℝ (h q.1.1)

theorem cd_ext (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (e) (n : WithTop ℕ∞) : ContDiffAt ℝ n (fun y => extL b L y e) y :=
  ((ContinuousLinearMap.proj (R := ℝ) e).comp (extL b L)).contDiff.contDiffAt

variable {ρ : ℝ} (O : LgOk N ρ)

include O

theorem gTc_sm {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (h : ∀ e, ‖extL b L y₀ e‖ < ρ) : ContDiffAt ℝ (5 : ℕ) (gTc b L y₀) 0 := by
  refine sm_toE fun e => ?_
  refine ContDiffAt.comp (g := Lg) (f := fun a => (extL b L a e, extL b L y₀ e)) 0 (O.sm5 _ _ ?_ (h e)) ((cd_ext _ e _).prodMk contDiffAt_const)
  rw [map_zero, Pi.zero_apply, norm_zero]; exact O.pos

theorem kTc_sm {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (h : ∀ e, ‖extL b L y₀ e‖ < ρ) : ContDiffAt ℝ (5 : ℕ) (kTc b L y₀) y₀ :=
  sm_toE fun e => ContDiffAt.comp (g := Lg) (f := fun y => (extL b L y e, -extL b L y₀ e)) y₀ (O.sm5 _ _ (h e) (by rw [norm_neg]; exact h e))
    ((cd_ext _ e _).prodMk contDiffAt_const)

theorem hTc_sm {B₀ : Field (Torus L) (Lie N)} (h : ∀ e, ‖B₀ e‖ < ρ) : ContDiffAt ℝ (5 : ℕ) (hTc B₀) 0 := by
  refine contDiffAt_pi.2 fun f => ContDiffAt.comp (g := Lg) (f := fun B : Field (Torus L) (Lie N) => (B f, B₀ f)) 0 (O.sm5 _ _ ?_ (h f))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) f).contDiff.contDiffAt.prodMk contDiffAt_const)
  rw [Pi.zero_apply, norm_zero]; exact O.pos

theorem hTc_zero {B₀ : Field (Torus L) (Lie N)} (h : ∀ e, ‖B₀ e‖ < ρ) : hTc B₀ 0 = B₀ := funext fun f => O.zl _ (h f)

theorem gTc_zero {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (h : ∀ e, ‖extL b L y₀ e‖ < ρ) : gTc b L y₀ 0 = y₀ := by
  rw [← toE_extL (gTc b L y₀ 0), ← toE_extL y₀]
  congr 1
  funext e
  rw [ext_gTc, toE_extL, map_zero]
  exact O.zl _ (h e)

omit O in
theorem near_lt {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)} {r : ℝ} (h : ∀ e, ‖extL b L y₀ e‖ < r) :
    ∀ᶠ y in 𝓝 y₀, ∀ e, ‖extL b L y e‖ < r :=
  eventually_all.2 fun e => (cd_ext y₀ e 0).continuousAt.norm.eventually (gt_mem_nhds (h e))

theorem gk_Tc {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (h : ∀ e, ‖extL b L y₀ e‖ < ρ) : ∀ᶠ y in 𝓝 y₀, gTc b L y₀ (kTc b L y₀ y) = y := by
  filter_upwards [near_lt h] with y hy
  rw [← toE_extL (gTc b L y₀ (kTc b L y₀ y))]
  conv_rhs => rw [← toE_extL y]
  congr 1
  funext e
  rw [ext_gTc, ext_kTc]
  exact O.inv _ _ (hy e) (h e)

end Crd

section Tor

variable {ε c : ℝ} {Cj : ℕ → ℝ} {Lc : ℕ+}

/-- **The action in the charts at `exp(y₀)`, `exp(B₀)`.** -/
def Phs (K : Construction N ε) (W0 : LocalAction N c Cj) (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (B₀ : Field (Torus Lc) (Lie N)) (x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) : ℝ :=
  torusPhi K W0 (expMul (extL K.b (K.fineSide Lc) x.1) (expField (extL K.b (K.fineSide Lc) y₀))) (expMul x.2 (expField B₀))

variable {H : HaarChart N} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {θ : ContDiffBump (0 : Lie N)}
  {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} {R Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))}
  {r₀ r₁ ρ₀ lam ρ : ℝ}

/-- **The change of chart on the torus.** -/
theorem chg_tor (S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) R Kc r₀ r₁ ρ₀ lam) (O : LgOk N ρ) {B₀ : Field (Torus Lc) (Lie N)}
    (hB : ∀ f, ‖B₀ f‖ < ρ) (hB1 : ‖B₀‖ < r₁) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) (cc B₀) e‖ < ρ)
    (hyθ : ∀ e, ‖extL K.b (K.fineSide Lc) (cc B₀) e‖ < θ.rIn) :
    Chg (phiT K (W 0) Lc θ) cc (Phs K (W 0) (cc B₀) B₀) (gTc K.b (K.fineSide Lc) (cc B₀)) (kTc K.b (K.fineSide Lc) (cc B₀)) (hTc B₀) where
  hφ := S.hφ
  hc := S.hc
  crit := by
    rw [hTc_zero O hB]
    have : closedBall (0 : Field (Torus Lc) (Lie N)) r₁ ∈ 𝓝 B₀ := mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hB1)) ball_subset_closedBall
    filter_upwards [this] with B hB' using S.crit B hB'
  hg := gTc_sm O hy
  hk := by rw [hTc_zero O hB]; exact kTc_sm O hy
  hh := hTc_sm O hB
  k0 := by
    rw [hTc_zero O hB, ← toE_extL (kTc K.b (K.fineSide Lc) (cc B₀) (cc B₀))]
    rw [← toE_extL (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))]
    congr 1
    funext e
    rw [ext_kTc, map_zero]
    exact YMFlow.Lib.Ward.Lg_self _
  gk := by rw [hTc_zero O hB]; exact gk_Tc O hy
  eq := by
    have h1 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)), ∀ e, ‖extL K.b (K.fineSide Lc) a e‖ < ρ :=
      near_lt fun e => by rw [map_zero, Pi.zero_apply, norm_zero]; exact O.pos
    have h2 : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), ∀ f, ‖B f‖ < ρ := eventually_all.2 fun f =>
      ((continuous_apply f).norm.continuousAt (x := (0 : Field (Torus Lc) (Lie N)))).eventually (gt_mem_nhds (by simpa using O.pos))
    have h3 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)), prodCut θ (gTc K.b (K.fineSide Lc) (cc B₀) a) = 1 :=
      (gTc_sm O hy).continuousAt.eventually (by rw [gTc_zero O hy]; exact prodCut_eventually_one θ fun f => hyθ f.1)
    filter_upwards [continuous_fst.continuousAt.eventually h1, continuous_snd.continuousAt.eventually h2, continuous_fst.continuousAt.eventually h3]
      with x h1 h2 h3
    have e1 : expField (extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) (cc B₀) x.1)) =
        expMul (extL K.b (K.fineSide Lc) x.1) (expField (extL K.b (K.fineSide Lc) (cc B₀))) := funext fun e => by
      show expSU _ = expSU _ * expSU _
      rw [ext_gTc, O.ex _ _ (h1 e) (hy e)]
    have e2 : expField (hTc B₀ x.2) = expMul x.2 (expField B₀) := funext fun f => O.ex _ _ (h2 f) (hB f)
    show _ = prodCut θ _ * Fphi K (W 0) Lc (_, _)
    rw [h3, one_mul, ← torusPhi_eq_Fphi, e1, e2]
    rfl

/-- The coarse chart near `0`. -/
theorem exp_hTc (O : LgOk N ρ) {B₀ : Field (Torus Lc) (Lie N)} (hB : ∀ f, ‖B₀ f‖ < ρ) :
    ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), expField (hTc B₀ B) = expMul B (expField B₀) := by
  have h2 : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), ∀ f, ‖B f‖ < ρ := eventually_all.2 fun f =>
    ((continuous_apply f).norm.continuousAt (x := (0 : Field (Torus Lc) (Lie N)))).eventually (gt_mem_nhds (by simpa using O.pos))
  filter_upwards [h2] with B h2 using funext fun f => O.ex _ _ (h2 f) (hB f)

variable {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} {B₀ : Field (Torus Lc) (Lie N)}

theorem near_hTc (C : Chg (phiT K (W 0) Lc θ) cc (Phs K (W 0) y₀ B₀) (gTc K.b (K.fineSide Lc) y₀) (kTc K.b (K.fineSide Lc) y₀) (hTc B₀))
    (O : LgOk N ρ) (hB : ∀ f, ‖B₀ f‖ < ρ) {r : ℝ} (hr : ‖B₀‖ < r) :
    ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), hTc B₀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r :=
  C.hh.continuousAt.eventually (by
    rw [hTc_zero O hB]
    exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr)) ball_subset_closedBall)

/-- **`F₀` along the coarse chart is the critical value.** -/
theorem torF0 (C : Chg (phiT K (W 0) Lc θ) cc (Phs K (W 0) y₀ B₀) (gTc K.b (K.fineSide Lc) y₀) (kTc K.b (K.fineSide Lc) y₀) (hTc B₀))
    (O : LgOk N ρ) (hB : ∀ f, ‖B₀ f‖ < ρ) {F : Field (Torus Lc) (SU N) → ℝ} {r κ κ' : ℝ} (hr : ‖B₀‖ < r)
    (hF : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r, F (expField B) - κ = phiT K (W 0) Lc θ (cc B, B) - κ') :
    ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), F (expMul B (expField B₀)) =
      Phs K (W 0) y₀ B₀ (chU cc (kTc K.b (K.fineSide Lc) y₀) (hTc B₀) B, B) + (κ - κ') := by
  filter_upwards [C.val, exp_hTc O hB, near_hTc C O hB hr] with B h1 h2 h3
  rw [h1, ← h2]
  linarith [hF _ h3]

/-- The density of the one-loop function in the new chart. -/
def oneD (H : HaarChart N) (K : Construction N ε) (W1 : LocalAction N c Cj) (y₀ a : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) : ℝ :=
  W1.onTorus (expMul (extL K.b (K.fineSide Lc) a) (expField (extL K.b (K.fineSide Lc) y₀))) -
    ∑ f : FreeT K.b (K.fineSide Lc), Real.log (H.J (extL K.b (K.fineSide Lc) a f.1))

theorem ampT_zero (y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (B : Field (Torus Lc) (Lie N)) : ampT H K W Lc θ (y, B, 0) =
    prodCut θ y * ((∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) y f.1)) *
      Real.exp (-(W 1).onTorus (expField (extL K.b (K.fineSide Lc) y)))) := by
  simp [ampT, wRest, Fin.sum_univ_three]

/-- The amplitude at the new chart, from the Jacobian identity of Haar measure. -/
theorem amp_chart (O : LgOk N ρ) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hyθ : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < θ.rIn) {κ : ℝ}
    (hJ : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)),
      (∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) y₀ a) f.1)) *
        |(fderiv ℝ (gTc K.b (K.fineSide Lc) y₀) a).det| = κ * ∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) a f.1)) :
    ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)),
      ampT H K W Lc θ (gTc K.b (K.fineSide Lc) y₀ a, (0 : Field (Torus Lc) (Lie N)), 0) * |(fderiv ℝ (gTc K.b (K.fineSide Lc) y₀) a).det| =
        κ * Real.exp (-oneD H K (W 1) y₀ a) := by
  have h1 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)), ∀ e, ‖extL K.b (K.fineSide Lc) a e‖ < ρ :=
    near_lt fun e => by rw [map_zero, Pi.zero_apply, norm_zero]; exact O.pos
  have h2 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)), ∀ e, ‖extL K.b (K.fineSide Lc) a e‖ < H.r :=
    near_lt fun e => by rw [map_zero, Pi.zero_apply, norm_zero]; exact H.r_pos
  have h3 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)), prodCut θ (gTc K.b (K.fineSide Lc) y₀ a) = 1 :=
    (gTc_sm O hy).continuousAt.eventually (by rw [gTc_zero O hy]; exact prodCut_eventually_one θ fun f => hyθ f.1)
  filter_upwards [hJ, h1, h2, h3] with a hJ h1 h2 h3
  have e1 : expField (extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) y₀ a)) =
      expMul (extL K.b (K.fineSide Lc) a) (expField (extL K.b (K.fineSide Lc) y₀)) := funext fun e => by
    show expSU _ = expSU _ * expSU _
    rw [ext_gTc, O.ex _ _ (h1 e) (hy e)]
  have e2 : Real.exp (∑ f : FreeT K.b (K.fineSide Lc), Real.log (H.J (extL K.b (K.fineSide Lc) a f.1))) =
      ∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) a f.1) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun f _ => Real.exp_log (H.J_pos _ (mem_ball_zero_iff.2 (h2 f.1)))
  rw [ampT_zero, h3, one_mul, e1, mul_right_comm, hJ, oneD, neg_sub, sub_eq_add_neg, Real.exp_add, e2]; ring

/-- **`F₁` along the coarse chart is the one-loop function at the critical point.** -/
theorem torF1 (S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) R Kc r₀ r₁ ρ₀ lam)
    (C : Chg (phiT K (W 0) Lc θ) cc (Phs K (W 0) y₀ B₀) (gTc K.b (K.fineSide Lc) y₀) (kTc K.b (K.fineSide Lc) y₀) (hTc B₀))
    (O : LgOk N ρ) (hB : ∀ f, ‖B₀ f‖ < ρ) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hyθ : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < θ.rIn)
    {κ₁ : ℝ} (hκ : 0 < κ₁) (hJ : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)),
      (∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) y₀ a) f.1)) *
        |(fderiv ℝ (gTc K.b (K.fineSide Lc) y₀) a).det| = κ₁ * ∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) a f.1))
    {F : Field (Torus Lc) (SU N) → ℝ} {r κ κ' : ℝ} (hr : ‖B₀‖ < r) (hr1 : ‖B₀‖ < r₁)
    (hF : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r, F (expField B) - κ = oneT H K W Lc θ cc B - κ') :
    ∃ κ'' : ℝ, ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), F (expMul B (expField B₀)) =
      oneD H K (W 1) y₀ (chU cc (kTc K.b (K.fineSide Lc) y₀) (hTc B₀) B) +
        Real.log (frM (Phs K (W 0) y₀ B₀) (chU cc (kTc K.b (K.fineSide Lc) y₀) (hTc B₀) B, B)).det / 2 + κ'' := by
  classical
  have hp : ∀ᶠ B in 𝓝 (hTc B₀ 0), 0 < (hesM (phiT K (W 0) Lc θ) cc B).det := by
    rw [hTc_zero O hB]
    have : closedBall (0 : Field (Torus Lc) (Lie N)) r₁ ∈ 𝓝 B₀ := mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr1)) ball_subset_closedBall
    filter_upwards [this] with B hB' using (hesM_pos S hB').det_pos
  have h0 := C.one (A := fun y => ampT H K W Lc θ (y, (0 : Field (Torus Lc) (Lie N)), 0)) hκ (amp_chart O hy hyθ hJ) hp
  refine ⟨-Real.log κ₁ + (κ - κ'), ?_⟩
  filter_upwards [h0, exp_hTc O hB, near_hTc C O hB hr] with B h1 h2 h3
  have h4 := hF _ h3
  have h5 : oneT H K W Lc θ cc (hTc B₀ B) = -Real.log (ampT H K W Lc θ (cc (hTc B₀ B), (0 : Field (Torus Lc) (Lie N)), 0)) +
      Real.log (hesM (phiT K (W 0) Lc θ) cc (hTc B₀ B)).det / 2 := by
    unfold oneT; rw [ampT_zero, ampT_zero]
  rw [h5, h1] at h4
  rw [← h2]
  linarith

end Tor

end YMFlow.M3.Proofs.Retained
