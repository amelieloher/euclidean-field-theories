module

public import YMFlow.M3.Proofs.Retained.LapU
public import YMFlow.Lib.Laplace.RQ19
public import YMFlow.Lib.Laplace.RQ20

/-!
# x.retained, stage D3: `F₀` and `F₁` on a torus near the flat field

`LapSetup.small`: the data of Laplace's method for a smaller region. `hesM_pos`: the second derivative at the critical point is positive
definite. `torF`: for the coefficients `F_h` of x.reproduction (i), `F₀(exp B) = Φ(U_*(B),B) + const` and
`F₁(exp B) = -log A(U_*(B)) + ½ log det Φ''(U_*(B),B) + const`, `A = e^{-W₁} ∏ J` the amplitude at `s = 0`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory Matrix
open YMFlow.Lib.Laplace YMFlow.Lib.Gaussian

namespace YMFlow.M3.Proofs.Retained

section Gen

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι × P × ℝ → ℝ} {R Kc : Set (EuclideanSpace ℝ ι)}
  {r₀ r₁ ρ lam : ℝ}

/-- A smaller region. -/
theorem LapSetup_small (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {R' : Set (EuclideanSpace ℝ ι)} (hm : MeasurableSet R') (hs : R' ⊆ R) {r ρ' : ℝ}
    (hr : 0 < r) (hrr : r ≤ r₁) (hρ : 0 < ρ') (hb : ∀ B ∈ closedBall (0 : P) r, closedBall (c B) ρ' ⊆ R') :
    LapSetup φ c A R' Kc (r / 2) r ρ' lam :=
  have hsub : closedBall (0 : P) r ⊆ closedBall 0 r₁ := closedBall_subset_closedBall hrr
  { hφ := h.hφ, hc := h.hc, hA := h.hA, hAe := h.hAe, hr₀ := half_pos hr, hr := half_lt_self hr, hρ := hρ, hlam := h.hlam, hR := hm
    hRK := hs.trans h.hRK, hKc := h.hKc, hKcv := h.hKcv, crit := fun B hB => h.crit B (hsub hB), conv := fun B hB => h.conv B (hsub hB)
    hball := hb, pos := fun B hB => h.pos B (hsub hB) }

/-- The second derivative in the first variable is symmetric. -/
theorem pd2_symm (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (x : EuclideanSpace ℝ ι × P) (v w : EuclideanSpace ℝ ι) :
    pd2 φ x v w = pd2 φ x w v := by
  have h2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x := ((h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have e : ∀ v w, pd2 φ x v w = fderiv ℝ (fderiv ℝ φ) x (v, 0) (w, 0) := fun v w => by
    have h := (hd.hasFDerivAt.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) P) x)).fderiv
    have h' : fderiv ℝ (pd1 φ) x = _ := h
    unfold pd2
    rw [h']
    simp
  rw [e, e]
  exact (h2.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem hesM_pos [DecidableEq ι] (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hB : B ∈ closedBall (0 : P) r₁) : (hesM φ c B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => ?_) fun x hx => ?_
  · rw [conjTranspose_apply, star_trivial]; exact pd2_symm h.hφ _ _ _
  · have h1 := h.conv B hB _ (h.c_mem hB) (WithLp.toLp 2 x)
    rw [hesM_quad] at h1
    rw [star_trivial]
    refine lt_of_lt_of_le (mul_pos h.hlam (pow_pos (norm_pos_iff.2 fun h0 => hx ?_) 2)) h1
    exact congrArg WithLp.ofLp h0

end Gen

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The function whose differences are those of `F₁`. -/
def oneT (H : HaarChart N) (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (Lc : ℕ+) (θ : ContDiffBump (0 : Lie N))
    (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  by classical exact -Real.log (ampT H K W Lc θ (cc B, B, 0)) + Real.log (hesM (phiT K (W 0) Lc θ) cc B).det / 2

theorem rpow_tail {s : ℝ} (hs : 0 < s) : ((s ^ 2)⁻¹) ^ (-3 : ℝ) = s ^ 6 := by
  rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← pow_mul]

/-- The terms of order two and four of the expansion are part of the error. -/
theorem lap_tail {s C Q a f₀ f₁ f₂ f₃ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (h2 : |f₂| + |f₃| ≤ Q)
    (h1 : |a - ((s ^ 2)⁻¹ * f₀ + f₁ + s ^ 2 * f₂ + s ^ 4 * f₃)| ≤ C * s ^ 6) : |a - ((s ^ 2)⁻¹ * f₀ + f₁)| ≤ (|C| + Q) * s ^ 2 := by
  have p6 : C * s ^ 6 ≤ |C| * s ^ 2 :=
    mul_le_mul (le_abs_self C) (pow_le_pow_of_le_one hs0.le hs1 (by norm_num)) (by positivity) (abs_nonneg C)
  have p4 : |s ^ 4 * f₃| ≤ s ^ 2 * |f₃| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0.le hs1 (by norm_num)) (abs_nonneg _)
  have p2 : |s ^ 2 * f₂| = s ^ 2 * |f₂| := by rw [abs_mul, abs_of_pos (by positivity)]
  have p3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
  have b1 := abs_le.1 h1
  have b2 := abs_le.1 p2.le
  have b3 := abs_le.1 p4
  rw [abs_le]
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- **The coefficients `F₀`, `F₁` near the flat field.** -/
theorem torF (H : HaarChart N) (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (Lc : ℕ+) {θ : ContDiffBump (0 : Lie N)}
    {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} {c₀ r₀ r₁ ρ lam : ℝ}
    (S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c₀ c₀) (kcSet K.b (K.fineSide Lc) N (2 * c₀)) r₀ r₁ ρ lam)
    (hc₀ : 0 < c₀) (hH : 2 * c₀ < H.r) (hδ : 2 * c₀ ≤ K.δ₀ / 4) (hθ : 2 * c₀ ≤ θ.rIn)
    (hsm : ∀ a > 0, ∃ r > 0, r ≤ r₀ ∧ ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r, ‖cc B‖ ≤ a)
    (hlog : ∀ c', 0 < c' → c' ≤ c₀ → ∀ V : SU N, absSU V ≤ c' → ∃ X : Lie N, ‖X‖ ≤ 2 * c' ∧ expSU X = V)
    {F : Fin 4 → Field (Torus Lc) (SU N) → ℝ} (hF : IsLaplaceCoeffs K W Lc F) :
    ∃ r > 0, r ≤ r₀ ∧ ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r,
      F 0 (expField B) - F 0 (expField 0) = phiT K (W 0) Lc θ (cc B, B) - phiT K (W 0) Lc θ (cc 0, 0) ∧
      F 1 (expField B) - F 1 (expField 0) = oneT H K W Lc θ cc B - oneT H K W Lc θ cc 0 := by
  classical
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨-, cF, hcF, -, hexp⟩ := hF
  set c' := min c₀ cF
  have hc' : 0 < c' := lt_min hc₀ hcF
  obtain ⟨r, hr, hrr, hcB⟩ := hsm (c' / 2) (by positivity)
  have hr1 : r ≤ r₁ := hrr.trans S.hr.le
  have S' := LapSetup_small S (isClosed_regionR K.b (K.fineSide Lc) N c₀ c').measurableSet (regionR_mono _ _ _ (min_le_left _ _)) hr hr1
    (half_pos hc') fun B hB => closedBall_subset_regionR hN le_rfl (by linarith [min_le_left c₀ cF]) (hcB B hB)
  obtain ⟨c'', C, β₀, κ, hc'', hβ₀, hb⟩ := hexp c' hc' (min_le_right _ _)
  refine ⟨min (r / 2) c'', lt_min (half_pos hr) hc'', (min_le_left _ _).trans (by linarith), fun B hB => ?_⟩
  have hB2 : B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) (r / 2) := closedBall_subset_closedBall (min_le_left _ _) hB
  have h0 : (0 : Field (Torus Lc) (Lie N)) ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r := mem_closedBall_self hr.le
  have hBr : B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r := closedBall_subset_closedBall (by linarith) hB2
  have hs₁ : 0 < min (Real.sqrt β₀⁻¹) 1 := lt_min (Real.sqrt_pos.2 (inv_pos.2 hβ₀)) one_pos
  have hE : ∀ B', B' = B ∨ B' = 0 → ∀ s ∈ Ioc 0 (min (Real.sqrt β₀⁻¹) 1),
      |-Real.log (lapI (phiT K (W 0) Lc θ) (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c₀ c') B' s) - κ ((s ^ 2)⁻¹) -
        ((s ^ 2)⁻¹ * F 0 (expField B') + F 1 (expField B'))| ≤
      (|C| + ∑ B' ∈ {B, 0}, (|F 2 (expField B')| + |F 3 (expField B')|)) * s ^ 2 := fun B' hB' s hs => by
    have hs0 := hs.1
    have hs1 : s ≤ 1 := hs.2.trans (min_le_right _ _)
    have hn : ‖B'‖ ≤ c'' := by
      rcases hB' with rfl | rfl
      · exact (mem_closedBall_zero_iff.1 hB).trans (min_le_right _ _)
      · rw [norm_zero]; exact hc''.le
    have hV : ∀ f, absSU (expField B' f) ≤ c'' := fun f => (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans ((norm_le_pi_norm B' f).trans hn)
    have hs2 : s ^ 2 ≤ β₀⁻¹ := by
      have := pow_le_pow_left₀ hs0.le (hs.2.trans (min_le_left _ _)) 2
      rwa [Real.sq_sqrt (inv_pos.2 hβ₀).le] at this
    have hβ : β₀ ≤ (s ^ 2)⁻¹ := by rw [le_inv_comm₀ hβ₀ (by positivity)]; exact hs2
    have h1 := (hb _ hβ _ hV).2
    rw [lapI_eq_laplaceIntV H K W (W 0) rfl Lc θ hc'.le (min_le_left _ _) hH hδ hθ (hlog c' hc' (min_le_left _ _)) B' hs0]
    rw [rpow_tail hs0, sum_four_rpow hs0 (fun h => F h (expField B'))] at h1
    have hm : B' ∈ ({B, 0} : Finset (Field (Torus Lc) (Lie N))) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact hB'
    have h2 : |F 2 (expField B')| + |F 3 (expField B')| ≤ ∑ B' ∈ {B, 0}, (|F 2 (expField B')| + |F 3 (expField B')|) :=
      Finset.single_le_sum (f := fun B' => |F 2 (expField B')| + |F 3 (expField B')|) (fun _ _ => by positivity) hm
    exact lap_tail hs0 hs1 h2 h1
  obtain ⟨e0, e1⟩ := coeffs_id S' hB2 (F0 := fun B => F 0 (expField B)) (F1 := fun B => F 1 (expField B)) (κ := fun s => κ ((s ^ 2)⁻¹))
    hs₁ hE
  refine ⟨e0, e1.trans ?_⟩
  rw [log_M S' hBr (hesM_pos S' hBr).posSemidef (hesM_pos S' hBr).det_pos.ne',
    log_M S' h0 (hesM_pos S' h0).posSemidef (hesM_pos S' h0).det_pos.ne']
  unfold oneT
  ring

end YMFlow.M3.Proofs.Retained
