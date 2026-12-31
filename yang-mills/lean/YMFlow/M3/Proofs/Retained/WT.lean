module

public import YMFlow.M3.Proofs.Retained.VtL
public import YMFlow.M3.Proofs.Retained.PrT
public import YMFlow.M3.Proofs.Retained.TorI
public import YMFlow.Lib.Critical.RAC1

/-!
# x.retained, stage W3: the vertices of `W₁ - log J` along a sequence of tori

`WV`: the derivatives of the density `oneD` in the joint fields. `WV_fine`: with fine slots off the tree they are the derivatives of `W₁` and of
`-log(J/J(0))` at the critical point. `WV_VL`: they are of the class `VL`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

section One

variable {K : Construction N ε} {W1 : LocalAction N c Cj} {Lc : ℕ+} {ρ : ℝ}

/-- The density without its constant. -/
def oneL (H : HaarChart N) (K : Construction N ε) (W1 : LocalAction N c Cj) (Lc : ℕ+) (U : Field (Torus (K.fineSide Lc)) (SU N))
    (B : Field (Torus (K.fineSide Lc)) (Lie N)) : ℝ := W1.onTorus (expMul B U) + ∑ e, logUpsilonNeg H (B e)

theorem oneD_near (H : HaarChart N) (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) : ∃ C : ℝ, ∀ᶠ a in 𝓝 0, oneD H K W1 y₀ a =
    oneL H K W1 Lc (expField (extL K.b (K.fineSide Lc) y₀)) (extL K.b (K.fineSide Lc) a) + C := by
  refine ⟨-∑ _f : FreeT K.b (K.fineSide Lc), Real.log (H.J 0), ?_⟩
  have h2 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)), ∀ e, ‖extL K.b (K.fineSide Lc) a e‖ < H.r :=
    near_lt fun e => by rw [map_zero, Pi.zero_apply, norm_zero]; exact H.r_pos
  filter_upwards [h2] with a h2
  have hp : ∀ e, 0 < H.J (extL K.b (K.fineSide Lc) a e) := fun e => H.J_pos _ (mem_ball_zero_iff.2 (h2 e))
  have h0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
  have e1 : ∑ e, logUpsilonNeg H (extL K.b (K.fineSide Lc) a e) = ∑ f : FreeT K.b (K.fineSide Lc), logUpsilonNeg H (extL K.b (K.fineSide Lc) a f.1) := by
    refine (Fintype.sum_of_injective (fun f : FreeT K.b (K.fineSide Lc) => f.1) Subtype.val_injective _ _ (fun e he => ?_) fun _ => rfl).symm
    have ht : inTreeT K.b e := by
      by_contra ht
      exact he ⟨⟨e, ht⟩, rfl⟩
    rw [extL_tree _ ht, logUpsilonNeg_zero]
  unfold oneD oneL
  rw [e1, add_assoc, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold logUpsilonNeg
  rw [Real.log_div (hp f.1).ne' h0.ne']; ring

theorem oneD_sd {d : ℕ} (hd : d ≤ 7) (H : HaarChart N) (O : LgOk N ρ) {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) : ContDiffAt ℝ d (oneD H K W1 y₀) 0 :=
  (act_smd (W0 := W1) hd H O hy).sub (ContDiffAt.sum fun f _ => (logJ_sm H f).of_le (by exact_mod_cast hd))

/-- A derivative of the density with fine slots off the tree. -/
theorem one_fine {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) (H : HaarChart N) (O : LgOk N ρ) {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) {js : Fin d → FLabT (K.fineSide Lc) N} (hf : ∀ r, ¬ inTreeT K.b (js r).1) :
    iteratedFDeriv ℝ d (fun x : XT K Lc => oneD H K W1 y₀ x.1) 0 (fun r => eJ K Lc (inlT K Lc (js r))) =
      dirDeriv (fun B => W1.onTorus (expMul B (expField (extL K.b (K.fineSide Lc) y₀)))) 0 (lk js) (bs js) +
        dirDeriv (fun B : Field (Torus (K.fineSide Lc)) (Lie N) => ∑ e, logUpsilonNeg H (B e)) 0 (lk js) (bs js) := by
  have hs : ContDiffAt ℝ d (fun x : XT K Lc => oneD H K W1 y₀ x.1) 0 := sm_lin (fstC K Lc) (oneD_sd (W1 := W1) hd H O hy)
  have h := it_lin (sliceJ K Lc fun r => inlT K Lc (js r)) hs fun r => Pi.single r 1
  simp only [sliceJ_single] at h
  rw [← h]
  obtain ⟨C, hC⟩ := oneD_near (K := K) (W1 := W1) H y₀
  set U := expField (extL K.b (K.fineSide Lc) y₀)
  have ht : Tendsto (fun t : Fin d → ℝ => (sliceJ K Lc (fun r => inlT K Lc (js r)) t).1) (𝓝 0) (𝓝 0) := by
    have q : Continuous fun t : Fin d → ℝ => (sliceJ K Lc (fun r => inlT K Lc (js r)) t).1 := continuous_fst.comp (ContinuousLinearMap.continuous _)
    have q0 := q.tendsto 0
    rwa [map_zero] at q0
  have e : (fun t => oneD H K W1 y₀ (sliceJ K Lc (fun r => inlT K Lc (js r)) t).1) =ᶠ[𝓝 0] fun t =>
      W1.onTorus (expMul (0 + ∑ r, t r • atLink (lk js r) (bs js r)) U) +
        (∑ e, logUpsilonNeg H ((0 + ∑ r, t r • atLink (lk js r) (bs js r)) e) + C) := by
    filter_upwards [ht.eventually hC] with t h1
    rw [h1, (sliceJ_fine hf t).1]
    unfold oneL; rw [add_assoc]; rfl
  have s1 := onTorus_slice W1.toLocalTerms U (lk js) (bs js)
  have s2 : ContDiffAt ℝ d (fun t : Fin d → ℝ => ∑ e, logUpsilonNeg H ((0 + ∑ r, t r • atLink (lk js r) (bs js r)) e)) 0 := by
    refine ContDiffAt.sum fun e _ => ?_
    have l : ContDiffAt ℝ d (fun t : Fin d → ℝ => (0 + ∑ r, t r • atLink (lk js r) (bs js r)) e) 0 := by
      have : (fun t : Fin d → ℝ => (0 + ∑ r, t r • atLink (lk js r) (bs js r)) e) = fun t => ∑ r, t r • atLink (lk js r) (bs js r) e :=
        funext fun t => by rw [zero_add, Finset.sum_apply]; rfl
      rw [this]
      exact ContDiffAt.sum fun r _ => (contDiff_apply ℝ ℝ r).contDiffAt.smul contDiffAt_const
    refine ContDiffAt.comp (g := logUpsilonNeg H) (0 : Fin d → ℝ) ?_ l
    have : (0 + ∑ r, (0 : Fin d → ℝ) r • atLink (lk js r) (bs js r)) e = 0 := by simp
    rw [this]
    exact contDiffAt_logUps H d
  rw [it_congr e, fun_iteratedFDeriv_add_apply s1 (s2.add contDiffAt_const), fun_iteratedFDeriv_add_apply s2 contDiffAt_const,
    iteratedFDeriv_const_of_ne hd0.ne', Pi.zero_apply, add_zero]
  rfl

/-- A derivative of the density with a slot which does not move the fine field. -/
theorem one_zero {d : ℕ} (hd : d ≤ 7) (H : HaarChart N) (O : LgOk N ρ) {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) {v : Fin d → XT K Lc} {r₀ : Fin d} (h0 : (v r₀).1 = 0) :
    iteratedFDeriv ℝ d (fun x : XT K Lc => oneD H K W1 y₀ x.1) 0 v = 0 :=
  (it_lin (fstC K Lc) (oneD_sd (W1 := W1) hd H O hy) v).trans (ContinuousMultilinearMap.map_coord_zero _ r₀ h0)

/-- The derivatives of the density along a line. -/
def WV (H : HaarChart N) (K : Construction N ε) (W1 : LocalAction N c Cj)
    (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (A : Field (Torus Lc) (Lie N)) {d : ℕ}
    (is : Fin d → JT K Lc) : T3 :=
  tT fun s => iteratedFDeriv ℝ d (fun x : XT K Lc => oneD H K W1 (cc (s • A)) x.1) 0 fun r => eJ K Lc (is r)

end One

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {c' : ℝ} {Cj' : ℕ → ℝ} {W1 : LocalAction N c' Cj'} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ} {ρ : ℝ}

/-- The vertices of the density at the critical point, with fine slots. -/
def wPh (H : HaarChart N) (K : Construction N ε) (W1 : LocalAction N c' Cj') (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N))
    (A : ∀ m, Field (Torus (Lc m)) (Lie N)) {d : ℕ} (m : ℕ) (s : ℝ) (js : Fin d → FLabT (fS K Lc m) N) : ℝ :=
  dirDeriv (fun B => W1.onTorus (expMul B (expField (gam K UT A m s)))) 0 (lk js) (bs js) +
    dirDeriv (fun B : Field (Torus (fS K Lc m)) (Lie N) => ∑ e, logUpsilonNeg H (B e)) 0 (lk js) (bs js)

/-- Their limits. -/
def wPhZ (H : HaarChart N) (W1 : LocalAction N c' Cj') (w : ℕ → FLab N → ℝ) {d : ℕ} (n : ℕ) (js : Fin d → FLab N) : ℝ :=
  (∑' q : Pt ℤ × Finset (Link ℤ), wZ W1.toLocalTerms (fun _ => True) w n js q.1 q.2) + haarZ H n js

section Good

variable (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (H : HaarChart N) (hA : ∀ θ, 0 < θ → CLine h.hL θ A u)

include hA

theorem wPh_good {d : ℕ} (hd : 0 < d) {μ κ : ℝ} (hμ : 0 < μ) (hκ : 4 * μ < κ) (hc : μ + κ * d ≤ c' / 2) :
    VGood (d := d) h.hLf μ (κ / (4 * d)) (wPh H K W1 UT A) (wPhZ H W1 (ulim UZ u)) := by
  obtain ⟨a, ha, hac⟩ := exists_rate h.c10
  obtain ⟨θ', hθ', t1, t2⟩ : ∃ θ' : ℝ, 0 < θ' ∧ 8 * θ' ≤ μ ∧ 2 * θ' ≤ a :=
    ⟨min (μ / 8) (a / 2), lt_min (by positivity) (by positivity), by have := min_le_left (μ / 8) (a / 2); linarith,
      by have := min_le_right (μ / 8) (a / 2); linarith⟩
  have p := h.fpath H (hA θ' hθ') hθ' t2 hac
  exact (act_good W1.toLocalTerms hd p hθ'.le (by norm_num) (by linarith) hκ hc).add (logh_good H hd hμ.le)

variable (O : LgOk N ρ) (hcc : ∀ m, ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide (Lc m)) (cc m (s • A m)) = gam K UT A m s)

include h H O hcc

omit hA in
theorem base_lt (m : ℕ) : ∀ᶠ s : ℝ in 𝓝 0, ∀ e, ‖extL K.b (K.fineSide (Lc m)) (cc m (s • A m)) e‖ < ρ :=
  (base_ev H O (h.gam_smooth A m) (h.gam_zero H A m) (hcc m) 0).mono fun _ hs => hs.1

omit hA in
theorem WV_fine {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) (m : ℕ) {js : Fin d → FLabT (fS K Lc m) N} (hf : ∀ r, ¬ inTreeT K.b (js r).1) :
    WV H K W1 (cc m) (A m) (fun r => inlT K (Lc m) (js r)) = T3.mk fun n => taylorCoeff n fun s => wPh H K W1 UT A m s js := by
  have e : WV H K W1 (cc m) (A m) (fun r => inlT K (Lc m) (js r)) = tT fun s => wPh H K W1 UT A m s js := by
    refine tT_congr ?_
    filter_upwards [base_lt h H O hcc m, hcc m] with s hs hs'
    rw [one_fine hd hd0 H O hs hf]
    unfold wPh
    rw [← hs']
    rfl
  exact e

omit hA in
theorem WV_zero {d : ℕ} (hd : d ≤ 7) (m : ℕ) {is : Fin d → JT K (Lc m)} {r₀ : Fin d} (h0 : (eJ K (Lc m) (is r₀)).1 = 0) :
    WV H K W1 (cc m) (A m) is = 0 := by
  refine (tT_congr (g := fun _ => 0) ?_).trans tT_zero
  filter_upwards [base_lt h H O hcc m] with s hs
  exact one_zero hd H O hs h0

/-- The bound with fine slots. -/
theorem WV_fine_bd {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) : ∃ κ : ℝ, 0 < κ ∧ ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
    ∀ js : Fin d → FLabT (fS K Lc m) N, (∀ r, ¬ inTreeT K.b (js r).1) →
      n3 (WV H K W1 (cc m) (A m) fun r => inlT K (Lc m) (js r)) ≤ C * Real.exp (θ * vpT js - κ * vlT js) := by
  have hc := W1.c_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨κ, hκ, hκd⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * d = c' / 4 := ⟨c' / (4 * d), by positivity, by field_simp⟩
  refine ⟨κ / (4 * d), by positivity, fun θ hθ => ?_⟩
  obtain ⟨μ, hμ, m1, m2, m3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ θ ∧ μ ≤ κ / 8 ∧ μ ≤ c' / 4 :=
    ⟨min θ (min (κ / 8) (c' / 4)), lt_min hθ (lt_min (by positivity) (by positivity)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have g := wPh_good (W1 := W1) (d := d) h H hA hd0 hμ (by linarith : 4 * μ < κ) (by rw [hκd]; linarith)
  choose! D hD b using g.vb
  refine ⟨3 * (D 0 + D 1 + D 2), by have := hD 0 (by norm_num); have := hD 1 (by norm_num); have := hD 2 le_rfl; positivity,
    (((b 0 (by norm_num)).and (b 1 (by norm_num))).and (b 2 le_rfl)).mono fun m hm js hf => ?_⟩
  rw [WV_fine h H O hcc hd hd0 m hf, mul_assoc]
  refine n3_mk_le fun n => ?_
  have hE : Real.exp (μ * vpT js) * Real.exp (-(κ / (4 * d) * vlT js)) ≤ Real.exp (θ * vpT js - κ / (4 * d) * vlT js) := by
    rw [← Real.exp_add, Real.exp_le_exp, sub_eq_add_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right m1 (Finset.sum_nonneg fun r _ => Nat.cast_nonneg _)) le_rfl
  have h0 := hD 0 (by norm_num); have h1 := hD 1 (by norm_num); have h2 := hD 2 le_rfl
  have q : ∀ {E v : ℝ}, 0 ≤ E → E ≤ D 0 + D 1 + D 2 → |v| ≤ E * Real.exp (μ * vpT js) * Real.exp (-(κ / (4 * d) * vlT js)) →
      |v| ≤ (D 0 + D 1 + D 2) * Real.exp (θ * vpT js - κ / (4 * d) * vlT js) := fun hE0 hE' hv => by
    rw [mul_assoc] at hv
    exact hv.trans (mul_le_mul hE' hE (by positivity) (hE0.trans hE'))
  fin_cases n
  · exact q h0 (by linarith) (hm.1.1 js)
  · exact q h1 (by linarith) (hm.1.2 js)
  · exact q h2 (by linarith) (hm.2 js)

/-- The limits with fine slots. -/
theorem WV_fine_lim {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) {js : Fin d → FLab N} (hf : ∀ r, ¬ inTree K.b (js r).1) :
    Tendsto (fun m => WV H K W1 (cc m) (A m) fun r => inlT K (Lc m) ((fSys N h.hLf).pr m (js r))) atTop
      (𝓝 (T3.mk fun n => wPhZ H W1 (ulim UZ u) n js)) := by
  have hc := W1.c_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨κ, hκ, hκd⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * d = c' / 4 := ⟨c' / (4 * d), by positivity, by field_simp⟩
  obtain ⟨μ, hμ, m2, m3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ κ / 8 ∧ μ ≤ c' / 4 :=
    ⟨min (κ / 8) (c' / 4), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  have g := wPh_good (W1 := W1) (d := d) h H hA hd0 hμ (by linarith : 4 * μ < κ) (by rw [hκd]; linarith)
  have h1 := tends_mk (F := fun m n => taylorCoeff n fun s => wPh H K W1 UT A m s fun r => (fSys N h.hLf).pr m (js r))
    (G := fun n => wPhZ H W1 (ulim UZ u) n js) fun n hn => g.lim n hn js
  have h2 : ∀ m, WV H K W1 (cc m) (A m) (fun r => inlT K (Lc m) ((fSys N h.hLf).pr m (js r))) =
      T3.mk fun n => taylorCoeff n fun s => wPh H K W1 UT A m s fun r => (fSys N h.hLf).pr m (js r) := fun m =>
    WV_fine h H O hcc hd hd0 m (js := fun r => (fSys N h.hLf).pr m (js r)) fun r ht => hf r ((tree_pr m _).1 ht)
  simp only [h2]
  exact h1

/-- **The vertices of the density along a sequence of tori.** -/
theorem WV_VL {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) {V' : (Fin d → JLab N) → T3} (h1 : ∀ is r₀, ¬ Fr K.b (is r₀) → V' is = 0)
    (h3 : ∀ js : Fin d → FLab N, (∀ r, ¬ inTree K.b (js r).1) →
      V' (fun r => (.inl (js r).1, (js r).2)) = T3.mk fun n => wPhZ H W1 (ulim UZ u) n js) :
    VL (jSys K h.hL) (fun m is => WV H K W1 (cc m) (A m) is) V' where
  bd := by
    obtain ⟨κ, hκ, hfine⟩ := WV_fine_bd (W1 := W1) h H hA O hcc hd hd0
    refine ⟨κ, hκ, fun θ hθ => ?_⟩
    obtain ⟨C, hC, b⟩ := hfine θ hθ
    refine ⟨C, hC, b.mono fun m hm is => ?_⟩
    by_cases hz : ∃ r₀, (eJ K (Lc m) (is r₀)).1 = 0
    · obtain ⟨r₀, hz⟩ := hz
      rw [WV_zero h H O hcc hd m hz, n3_zero]; positivity
    push Not at hz
    have hj : ∀ r, ∃ j : FLabT (fS K Lc m) N, is r = inlT K (Lc m) j ∧ ¬ inTreeT K.b j.1 := fun r => by
      have q := hz r
      rcases hi : is r with ⟨e | f, α⟩
      · refine ⟨(e, α), rfl, fun ht => q ?_⟩
        rw [hi]; exact dif_pos ht
      · exact absurd (by rw [hi]; rfl) q
    choose js hjs hjt using hj
    obtain rfl : is = fun r => inlT K (Lc m) (js r) := funext hjs
    exact hm js hjt
  lim is := by
    by_cases hf : ∃ r₀, ¬ Fr K.b (is r₀)
    · obtain ⟨r₀, hf⟩ := hf
      rw [h1 is r₀ hf]
      refine tendsto_const_nhds.congr fun m => (WV_zero h H O hcc hd m (r₀ := r₀) ?_).symm
      rcases fr_not hf with ⟨e, α, hi, ht⟩ | ⟨f, α, hi⟩
      · rw [hi]; exact dif_pos ((tree_pr m e).2 ht)
      · rw [hi]; rfl
    push Not at hf
    choose js hjt hjs using hf
    obtain rfl : is = fun r => (.inl (js r).1, (js r).2) := funext fun r => (hjs r).symm
    rw [h3 js hjt]
    exact WV_fine_lim h H hA O hcc hd hd0 hjt

end Good

end YMFlow.M3.Proofs.Retained
