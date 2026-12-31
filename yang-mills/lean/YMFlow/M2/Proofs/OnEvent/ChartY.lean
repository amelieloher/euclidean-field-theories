module

public import YMFlow.M2.Proofs.OnEvent.Dict
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Torus.RM1
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# OnEvent: from the coordinates `exp(sB)` to the group chart (Step 5 of l.onevent, 09:372-378)

* `thG (y₀, y) = log(exp(y) exp(-y₀))`, smooth near `(0,0)`, with derivatives bounded near `0` (`thG_nice`);
* `itD_chart_le`: the derivatives of `B ↦ f(exp(sB))` on few links are at most a constant times the derivatives of
  `A ↦ f(exp(A)V)` at `A = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 Filter YMFlow.Lib.SUChart YMFlow.Lib.Torus
open scoped Topology Matrix.Norms.Frobenius

variable {N : ℕ}

theorem iteratedFDeriv_affine {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] E') (a : E') {f : E' → G} {x : E} {i : ℕ}
    (hf : ContDiffAt ℝ i f (a + T x)) : iteratedFDeriv ℝ i (fun y => f (a + T y)) x =
      (iteratedFDeriv ℝ i f (a + T x)).compContinuousLinearMap fun _ => T := by
  obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.1 (hf.eventually (by simp))
  have hg : ContDiffOn ℝ i (fun z => f (a + z)) ((fun z => a + z) ⁻¹' t) := fun z hz =>
    ((show ContDiffAt ℝ i f (a + z) from ht hz).comp z (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have ho : IsOpen ((fun z => a + z) ⁻¹' t) := hto.preimage (continuous_const.add continuous_id)
  have hx : T x ∈ (fun z => a + z) ⁻¹' t := hxt
  have h := T.iteratedFDerivWithin_comp_right hg ho.uniqueDiffOn (ho.preimage T.continuous).uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen i (ho.preimage T.continuous) hx, iteratedFDerivWithin_of_isOpen i ho hx,
    iteratedFDeriv_comp_add_left] at h
  exact h

/-- The bound for the derivatives of a composition, at one point. -/
theorem norm_comp_at {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {g : E' → ℝ} {f : E → E'} {x : E} {n : ℕ} (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x)
    {C D : ℝ} (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.1 (hg.eventually (by simp))
  obtain ⟨s, hs, hso, hxs⟩ := mem_nhds_iff.1 ((hf.eventually (by simp)).and
    (hf.continuousAt.preimage_mem_nhds (hto.mem_nhds hxt)))
  have h := norm_iteratedFDerivWithin_comp_le (g := g) (f := f) (s := s) (t := t) (x := x) (n := n) (C := C) (D := D)
    (fun z hz => (show ContDiffAt ℝ n g z from ht hz).contDiffWithinAt) (fun z hz => (hs hz).1.contDiffWithinAt) le_rfl hto.uniqueDiffOn
    hso.uniqueDiffOn (fun z hz => (hs hz).2) hxs
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hto hxt]; exact hC i hi)
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hso hxs]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hso hxs] at h

theorem iteratedFDeriv_sub_cst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} {y : E} {i : ℕ}
    (hi : i ≠ 0) (hh : ContDiffAt ℝ i h y) (c : ℝ) :
    iteratedFDeriv ℝ i (fun z => h z - c) y = iteratedFDeriv ℝ i h y := by
  rw [show (fun z => h z - c) = h - fun _ => c from rfl, iteratedFDeriv_sub_apply hh contDiffAt_const,
    iteratedFDeriv_const_of_ne hi, Pi.zero_apply, sub_zero]

theorem norm_comp_at' {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {g : E' → ℝ} {f : E → E'} {x : E} {n : ℕ} (hn : n ≠ 0) (hg : ContDiffAt ℝ n g (f x))
    (hf : ContDiffAt ℝ n f x) {C D : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  have h2 := norm_comp_at (g := fun z => g z - g (f x)) (hg.sub contDiffAt_const) hf (C := C) (D := D) (fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simpa using hC0
    · rw [iteratedFDeriv_sub_cst h0.ne' (hg.of_le (by exact_mod_cast hi))]; exact hC i h0 hi) hD
  rwa [show (fun z => g z - g (f x)) ∘ f = fun z => (g ∘ f) z - g (f x) from rfl,
    iteratedFDeriv_sub_cst hn (hg.comp x hf)] at h2

/-- `log(exp(y) exp(-y₀))`. -/
def thG (p : Lie N × Lie N) : Lie N := lg N (NormedSpace.exp p.2.mat * NormedSpace.exp (-p.1).mat)

/-- The product `exp(y) exp(-y₀)`. -/
def mG (p : Lie N × Lie N) : Mat N := NormedSpace.exp p.2.mat * NormedSpace.exp (-p.1).mat

theorem contDiff_mG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mG (N := N)) :=
  (contDiff_expProd (N := N)).comp (contDiff_snd.prodMk contDiff_fst.neg)

theorem mG_diag (y : Lie N) : mG (y, y) = 1 := exp_mul_neg y

theorem mG_eq (p : Lie N × Lie N) : mG p = ((expSU p.2 * expSU (-p.1) : SU N) : Mat N) := rfl

theorem contDiffAt_thG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (thG (N := N)) (0, 0) := by
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lg N) (mG ((0 : Lie N), (0 : Lie N))) := by
    rw [mG_diag]; exact contDiffAt_lg
  exact h.comp ((0 : Lie N), (0 : Lie N)) contDiff_mG.contDiffAt

/-- `y ↦ (y₀, y)` is affine. -/
theorem inr_affine (y₀ : Lie N) : (fun y : Lie N => thG (y₀, y)) =
    fun y => (fun p => thG (((y₀, 0) : Lie N × Lie N) + p)) (ContinuousLinearMap.inr ℝ (Lie N) (Lie N) y) := by
  funext y; simp

theorem norm_inr_le : ‖ContinuousLinearMap.inr ℝ (Lie N) (Lie N)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]

/-- **The chart change is uniformly smooth near the origin.** -/
theorem thG_nice (N : ℕ) : ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧ ∀ y₀ : Lie N, ‖y₀‖ < r →
    ContDiffAt ℝ 3 (fun y => thG (y₀, y)) y₀ ∧ thG (y₀, y₀) = 0 ∧
    (∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun y => thG (y₀, y)) y₀‖ ≤ M) ∧
    ∀ᶠ y in 𝓝 y₀, expSU (thG (y₀, y)) * expSU y₀ = expSU y := by
  have h3 : ContDiffAt ℝ 3 (thG (N := N)) (0, 0) := by
    exact_mod_cast contDiffAt_infty.1 contDiffAt_thG 3
  have e1 : ∀ᶠ p in 𝓝 ((0, 0) : Lie N × Lie N), ContDiffAt ℝ 3 (thG (N := N)) p := h3.eventually (by simp)
  have e2 : ∀ i ∈ range 4, ∀ᶠ p in 𝓝 ((0, 0) : Lie N × Lie N),
      ‖iteratedFDeriv ℝ i (thG (N := N)) p‖ < ‖iteratedFDeriv ℝ i (thG (N := N)) (0, 0)‖ + 1 := fun i hi =>
    (h3.continuousAt_iteratedFDeriv (k := i) (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi))).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  have e3 : ∀ᶠ p in 𝓝 ((0, 0) : Lie N × Lie N), ∀ h : mG p ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      expSU (lg N (mG p)) = ⟨mG p, h⟩ := by
    have hc : Tendsto (mG (N := N)) (𝓝 (0, 0)) (𝓝 1) := by
      have := (contDiff_mG (N := N)).continuous.tendsto ((0, 0) : Lie N × Lie N)
      rwa [mG_diag] at this
    exact hc.eventually eventually_expSU_lg
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 ((e1.and ((eventually_all_finset (range 4)).2 e2)).and e3)
  refine ⟨r, 1 + ∑ i ∈ range 4, (‖iteratedFDeriv ℝ i (thG (N := N)) (0, 0)‖ + 1), hr,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity), fun y₀ hy => ?_⟩
  have hd : ∀ y : Lie N, ‖y‖ < r → dist ((y₀, y) : Lie N × Lie N) (0, 0) < r := fun y h => by
    rw [Prod.dist_eq]; simpa [dist_zero_right] using ⟨hy, h⟩
  have h0 := hb (hd y₀ hy)
  have hG : ContDiffAt ℝ 3 (fun p => thG (((y₀, 0) : Lie N × Lie N) + p))
      (ContinuousLinearMap.inr ℝ (Lie N) (Lie N) y₀) := by
    refine ContDiffAt.comp (g := thG (N := N)) _ ?_ (contDiffAt_const.add contDiffAt_id)
    simpa using h0.1.1
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · rw [inr_affine]
    exact hG.comp y₀ (ContinuousLinearMap.inr ℝ (Lie N) (Lie N)).contDiff.contDiffAt
  · show lg N (mG (y₀, y₀)) = 0
    rw [mG_diag]; exact lg_one
  · have h1 := h0.1.2 i (mem_range.2 (Nat.lt_succ_of_le hi))
    have hcomp := iteratedFDeriv_affine (ContinuousLinearMap.inr ℝ (Lie N) (Lie N)) ((y₀, 0) : Lie N × Lie N)
      (f := thG (N := N)) (x := y₀) (i := i) (by simpa using h0.1.1.of_le (by exact_mod_cast hi))
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at hcomp
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_inr_le)).trans ?_
    have h2 := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i (thG (N := N)) (0, 0)‖ + 1)
      (fun i _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hi))
    linarith
  · have ho : ∀ᶠ y in 𝓝 y₀, ‖y‖ < r := continuous_norm.continuousAt.eventually (gt_mem_nhds hy)
    filter_upwards [ho] with y hyr
    have h1 := (hb (hd y hyr)).2 (by rw [mG_eq]; exact (expSU y * expSU (-y₀)).2)
    show expSU (lg N (mG (y₀, y))) * expSU y₀ = expSU y
    rw [h1, show (⟨mG (y₀, y), _⟩ : SU N) = expSU y * expSU (-y₀) from Subtype.ext rfl, mul_assoc]
    have h2 := expSU_mul_neg (-y₀)
    rw [neg_neg] at h2
    rw [h2, mul_one]

/-! ## The chart at a field of the torus -/

variable {L : ℕ+}

theorem exL_single (X : Finset (Link (Torus L))) (e : X) (Y : Lie N) : ezL X (Pi.single e Y) = atLink e.1 Y := by
  funext f
  rw [ezL_apply]
  by_cases h : f ∈ X
  · by_cases hf : f = e.1
    · subst hf; simp [extendZero, atLink]
    · have : (⟨f, h⟩ : X) ≠ e := fun h' => hf (by rw [← h'])
      simp [extendZero, atLink, h, hf, this]
  · have hf : f ≠ e.1 := fun h' => h (h' ▸ e.2)
    simp [extendZero, atLink, h, hf]

/-- A multilinear function on the fields on few links is bounded by its coefficients. -/
theorem opNorm_le_coef {X : Finset (Link (Torus L))} {i : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin i => (X → Lie N)) ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (h : ∀ (es : Fin i → X) (Ys : Fin i → Lie N), (∀ k, ‖Ys k‖ ≤ 1) → |M fun k => Pi.single (es k) (Ys k)| ≤ Q) :
    ‖M‖ ≤ (X.card : ℝ) ^ i * Q := by
  have h1 : ∀ (es : Fin i → X) (Ys : Fin i → Lie N), |M fun k => Pi.single (es k) (Ys k)| ≤ (∏ k, ‖Ys k‖) * Q :=
    fun es Ys => by
      have e : (fun k => (Pi.single (es k) (Ys k) : X → Lie N)) =
          fun k => ‖Ys k‖ • (Pi.single (es k) (‖Ys k‖⁻¹ • Ys k) : X → Lie N) := funext fun k => by
        rw [← Pi.single_smul]
        by_cases h0 : Ys k = 0
        · simp [h0]
        · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
      rw [e, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
      simp only [abs_norm]
      refine mul_le_mul_of_nonneg_left (h es _ fun k => ?_) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
  refine M.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = fun k => ∑ e : X, (Pi.single e (v k e) : X → Lie N) := funext fun k =>
    (Finset.univ_sum_single (v k)).symm
  conv_lhs => rw [hv, ContinuousMultilinearMap.map_sum]
  calc ‖∑ r : Fin i → X, M fun k => Pi.single (r k) (v k (r k))‖ ≤ ∑ _r : Fin i → X, (∏ k, ‖v k‖) * Q :=
        norm_sum_le_of_le _ fun r _ => (h1 r _).trans (mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => norm_le_pi_norm (v k) (r k)) hQ)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
      push_cast; ring

/-- The fields on few links, in the group chart at `exp(y₀)`. -/
def phX (X : Finset (Link (Torus L))) (s : ℝ) (B₀ : Field (Torus L) (Lie N)) (B : Field (Torus L) (Lie N)) :
    X → Lie N := fun e => thG (s • B₀ e.1, s • B e.1)

/-- `B ↦ s B_e`. -/
def prS (s : ℝ) (e : Link (Torus L)) : Field (Torus L) (Lie N) →L[ℝ] Lie N := s • ContinuousLinearMap.proj e

theorem norm_prS {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (e : Link (Torus L)) : ‖prS (N := N) s e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => by
    show ‖s • B e‖ ≤ 1 * ‖B‖
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul hs1 (norm_le_pi_norm B e) (norm_nonneg _) zero_le_one

theorem phX_nice {r M : ℝ} (h : ∀ y₀ : Lie N, ‖y₀‖ < r →
      ContDiffAt ℝ 3 (fun y => thG (y₀, y)) y₀ ∧ thG (y₀, y₀) = 0 ∧
      (∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun y => thG (y₀, y)) y₀‖ ≤ M) ∧
      ∀ᶠ y in 𝓝 y₀, expSU (thG (y₀, y)) * expSU y₀ = expSU y) (hM : 1 ≤ M)
    (X : Finset (Link (Torus L))) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {B₀ : Field (Torus L) (Lie N)}
    (hB : ∀ e ∈ X, ‖s • B₀ e‖ < r) : ContDiffAt ℝ 3 (phX X s B₀) B₀ ∧ phX X s B₀ B₀ = 0 ∧
    (∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (phX X s B₀) B₀‖ ≤ M ^ i) ∧
    ∀ᶠ B in 𝓝 B₀, ∀ e : X, expSU (phX X s B₀ B e) * expSU (s • B₀ e.1) = expSU (s • B e.1) := by
  have hc : ContDiffAt ℝ 3 (phX X s B₀) B₀ := contDiffAt_pi.2 fun e =>
    ContDiffAt.comp (g := fun y => thG (s • B₀ e.1, y)) B₀ (h _ (hB e.1 e.2)).1 (prS s e.1).contDiff.contDiffAt
  refine ⟨hc, funext fun e => (h _ (hB e.1 e.2)).2.1, fun i h1 hi => ?_, ?_⟩
  · refine (ContinuousMultilinearMap.opNorm_le_bound (M := M) (by linarith) fun v => ?_).trans
      (le_self_pow₀ hM (by omega))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => ?_
    have hci : ContDiffAt ℝ i (phX X s B₀) B₀ := hc.of_le (by exact_mod_cast hi)
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Lie N) e).iteratedFDeriv_comp_left hci le_rfl
    have h3 : iteratedFDeriv ℝ i (phX X s B₀) B₀ v e =
        iteratedFDeriv ℝ i (fun B => thG (s • B₀ e.1, (0 : Lie N) + prS s e.1 B)) B₀ v := by
      have h4 := congrArg (fun T => T v) h2
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.proj_apply] at h4
      rw [← h4]
      simp only [zero_add]
      rfl
    have h5 : ContDiffAt ℝ i (fun y => thG (s • B₀ e.1, y)) ((0 : Lie N) + prS s e.1 B₀) := by
      rw [zero_add]; exact (h _ (hB e.1 e.2)).1.of_le (by exact_mod_cast hi)
    rw [h3, iteratedFDeriv_affine (prS s e.1) 0 (f := fun y => thG (s • B₀ e.1, y)) h5, zero_add]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    rw [Finset.prod_const]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_prS hs hs1 _))).trans
      ((h _ (hB e.1 e.2)).2.2.1 i hi)
  · exact eventually_all.2 fun e =>
      ((prS s e.1).continuous.tendsto B₀).eventually (h _ (hB e.1 e.2)).2.2.2

/-- **The derivatives in the coordinates `exp(sB)`** on at most three links are bounded by the derivatives in the
group chart. -/
theorem itD_chart_le (N : ℕ) : ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ (L : ℕ+) (X : Finset (Link (Torus L))), X.card ≤ 3 →
    ∀ (f : Field (Torus L) (SU N) → ℝ) (V : Field (Torus L) (SU N)) (s : ℝ) (B₀ : Field (Torus L) (Lie N)), 0 ≤ s →
    s ≤ 1 → (∀ e ∈ X, ‖s • B₀ e‖ < r) → (∀ e ∈ X, expSU (s • B₀ e) = V e) →
    ContDiffAt ℝ 3 (fun A : Field (Torus L) (Lie N) => f (expMul A V)) 0 →
    ContDiffAt ℝ 3 (fun B => f (wB (· ∈ X) s V B)) B₀ ∧ ∀ Q : ℝ, 0 ≤ Q →
      (∀ i, 1 ≤ i → i ≤ 3 → ∀ es : Fin i → Link (Torus L), (∀ k, es k ∈ X) → ∀ Ys : Fin i → Lie N, (∀ k, ‖Ys k‖ ≤ 1) →
        |iteratedFDeriv ℝ i (fun A : Field (Torus L) (Lie N) => f (expMul A V)) 0 fun k => atLink (es k) (Ys k)| ≤ Q) →
      ∀ j, 1 ≤ j → j ≤ 3 → ∀ w : Fin j → Cs L N,
        |itD vC (fun B => f (wB (· ∈ X) s V B)) (List.ofFn w) B₀| ≤ C * Q := by
  classical
  obtain ⟨r, M, hr, hM, h⟩ := thG_nice N
  refine ⟨r, 6 * 27 * M ^ 3, hr, by nlinarith [one_le_pow₀ hM (n := 3)], ?_⟩
  intro L X hX f V s B₀ hs hs1 hB hV hf
  obtain ⟨h1, h2, h3, h4⟩ := phX_nice h hM X hs hs1 hB
  set Φ : Field (Torus L) (Lie N) → ℝ := fun A => f (expMul A V) with hΦ
  have hfX : ContDiffAt ℝ 3 (fun a : X → Lie N => Φ (0 + ezL X a)) 0 := by
    refine ContDiffAt.comp (g := Φ) _ ?_ (contDiff_const.add (ezL X).contDiff).contDiffAt
    simpa using hf
  have he : (fun B => f (wB (· ∈ X) s V B)) =ᶠ[𝓝 B₀] (fun a : X → Lie N => Φ (0 + ezL X a)) ∘ phX X s B₀ := by
    filter_upwards [h4] with B hBe
    show f _ = f _
    congr 1
    funext e
    simp only [wB, zero_add, expMul, ezL_apply, extendZero]
    by_cases hx : e ∈ X
    · rw [if_pos hx, dif_pos hx, ← hV e hx]; exact (hBe ⟨e, hx⟩).symm
    · rw [if_neg hx, dif_neg hx, expSU_zero', one_mul]
  have hfX' : ContDiffAt ℝ 3 (fun a : X → Lie N => Φ (0 + ezL X a)) (phX X s B₀ B₀) := by rw [h2]; exact hfX
  have hG : ContDiffAt ℝ 3 (fun B => f (wB (· ∈ X) s V B)) B₀ := (hfX'.comp B₀ h1).congr_of_eventuallyEq he
  refine ⟨hG, fun Q hQ hco j hj hj3 w => ?_⟩
  have hle : ((j : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj3
  rw [itD_ofFn w (hG.of_le hle), he.iteratedFDeriv ℝ j |>.self_of_nhds]
  have hcoef : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (fun a : X → Lie N => Φ (0 + ezL X a)) (phX X s B₀ B₀)‖ ≤
      27 * Q := fun i hi hij => by
    have hi3 : i ≤ 3 := hij.trans hj3
    have hfi : ContDiffAt ℝ i Φ (0 + ezL X (0 : X → Lie N)) := by
      rw [map_zero, zero_add]; exact hf.of_le (by exact_mod_cast hi3)
    rw [h2, iteratedFDeriv_affine (ezL X) 0 hfi]
    refine (opNorm_le_coef _ hQ fun es Ys hY => ?_).trans ?_
    · simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, exL_single, map_zero, zero_add]
      exact hco i hi hi3 (fun k => (es k).1) (fun k => (es k).2) Ys hY
    · refine mul_le_mul_of_nonneg_right ?_ hQ
      have hc : (X.card : ℝ) ≤ 3 := by exact_mod_cast hX
      calc (X.card : ℝ) ^ i ≤ 3 ^ i := pow_le_pow_left₀ (Nat.cast_nonneg _) hc i
        _ ≤ 3 ^ 3 := pow_le_pow_right₀ (by norm_num) hi3
        _ = 27 := by norm_num
  have hmain := norm_comp_at' (n := j) (by omega) (hfX'.of_le hle) (h1.of_le hle) (by positivity : 0 ≤ 27 * Q) hcoef
    (fun i hi hij => h3 i hi (hij.trans hj3))
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_)).trans (hmain.trans ?_))
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun e => ?_
    simp only [vC, atLink]
    by_cases hx : e = (w k).1
    · subst hx; simp
    · simp [hx]
  · have hfac : ((j.factorial : ℕ) : ℝ) ≤ 6 := by
      exact_mod_cast (Nat.factorial_le hj3).trans (by decide : Nat.factorial 3 ≤ 6)
    have hMj : M ^ j ≤ M ^ 3 := pow_le_pow_right₀ hM hj3
    calc (j.factorial : ℝ) * (27 * Q) * M ^ j ≤ 6 * (27 * Q) * M ^ 3 := by gcongr
      _ = _ := by ring

end YMFlow.M2.Proofs.OnEvent
