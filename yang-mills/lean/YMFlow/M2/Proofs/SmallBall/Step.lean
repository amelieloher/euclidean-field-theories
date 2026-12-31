module

public import YMFlow.M2.Proofs.SmallBall.Group
public import YMFlow.Defs.BlockAverage

/-!
# SmallBall, helper: Steps 2 and 3 of Lemma 7.6 (07:372-386)

In the gauge `g(y) = g̃(by)`, `(gV)_e = ζ'_e q_e` with `ζ'_e = g(y) ζ_e g(y)⁻¹` and `q_e = Q_e(g̃U, ω)`
(`gauge_link`). If `ζ_e` lies in the ball of radius `s` around `g(y)⁻¹ W₀ q_e⁻¹ g(y)`, then `(gV)_e` lies in
the ball of radius `s` around `W₀` (`fd_conj`), and every element of this ball satisfies the condition of the
lemma when `W₀ = exp(a⁻¹ B_e)` (`log_claim`, from the Lipschitz bound of the logarithm).
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ}

theorem fd_conj (g ζ q W₀ : SU N) :
    fd (g * ζ * g⁻¹ * q) W₀ = fd ζ (g⁻¹ * W₀ * q⁻¹ * g) := by
  calc fd (g * ζ * g⁻¹ * q) W₀ =
        fd ((g * ζ) * (g⁻¹ * q)) ((g * (g⁻¹ * W₀ * q⁻¹ * g)) * (g⁻¹ * q)) := by
        congr 1 <;> group
    _ = _ := by rw [fd_mul_right, fd_mul_left]

theorem fd_center_le (g q W₀ : SU N) : fd (g⁻¹ * W₀ * q⁻¹ * g) 1 ≤ fd W₀ 1 + fd q 1 := by
  have e1 : fd (g⁻¹ * W₀ * q⁻¹ * g) 1 = fd (W₀ * q⁻¹) 1 := by
    calc fd (g⁻¹ * W₀ * q⁻¹ * g) 1 = fd (g⁻¹ * (W₀ * q⁻¹) * g) (g⁻¹ * 1 * g) := by
          congr 1 <;> group
      _ = _ := by rw [fd_mul_right, fd_mul_left]
  have e2 : fd (W₀ * q⁻¹) 1 = fd W₀ q := by
    calc fd (W₀ * q⁻¹) 1 = fd (W₀ * q⁻¹) (q * q⁻¹) := by rw [mul_inv_cancel]
      _ = _ := fd_mul_right _ _ _
  rw [e1, e2]
  calc fd W₀ q ≤ fd W₀ 1 + fd 1 q := fd_triangle _ _ _
    _ = _ := by rw [fd_comm 1 q]

theorem absSU_le_fd (hN : 0 < N) (V : SU N) : absSU V ≤ fd V 1 := by
  rw [absSU_eq_fd hN]
  have h1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact_mod_cast hN
  exact div_le_self (fd_nonneg _ _) h1

/-- The link `e` of the gauged block average, in the gauge `g(y) = g̃(by)`. -/
theorem gauge_link {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc)
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (U : Field (Torus Lf) (SU N)) (gU : Gauge (Torus Lf) N) (e : Link (Torus Lc)) (ω ω₀ : Ω Lc)
    (hQ1 : Q (gaugeAct gU U) ω e = Q (gaugeAct gU U) ω₀ e)
    (hQ2 : Q (gaugeAct gU U) ω e =
      gU (coarsePt h e.1) * Q U ω e * (gU (coarsePt h e.tgt))⁻¹)
    (ζ : Field (Torus Lc) (SU N)) :
    gaugeAct (fun y => gU (coarsePt h y)) (fun e => ζ e * Q U ω e) e =
      gU (coarsePt h e.1) * ζ e * (gU (coarsePt h e.1))⁻¹ * Q (gaugeAct gU U) ω₀ e := by
  rw [← hQ1, hQ2]
  simp only [gaugeAct]
  group

/-- **Step 3**: an element near `W₀ = exp(X₀)` satisfies the condition on the logarithm. -/
theorem log_claim (hN : 0 < N) {c₁ : ℝ} (hL : LogRadius N c₁) {KL rL : ℝ}
    (hlip : ∀ V W : SU N, fd V 1 < rL → fd W 1 < rL → absSU V < c₁ → absSU W < c₁ →
      ‖(logSU V).mat - (logSU W).mat‖ ≤ KL * fd V W)
    {a s r : ℝ} (ha : 0 ≤ a) (X₀ : Lie N) (hX₀ : ‖X₀‖ < c₁) (hW₀r : fd (expSU X₀) 1 < rL)
    (hW₀c : absSU (expSU X₀) < c₁) (W : SU N) (hW : fd W (expSU X₀) < s) (hWr : fd W 1 < rL)
    (hWc : absSU W < c₁) (hs : a * (KL * s) ≤ r) (hKL : 0 ≤ KL) :
    ‖a • logSU W - a • X₀‖ ≤ r := by
  have hlog : logSU (expSU X₀) = X₀ := hL.2.2.2.1 X₀ hX₀
  have h1 := hlip W (expSU X₀) hWr hW₀r hWc hW₀c
  rw [hlog] at h1
  have h2 : ‖logSU W - X₀‖ ≤ KL * s := by
    refine (norm_le_norm_mat hN _).trans ?_
    exact h1.trans (mul_le_mul_of_nonneg_left hW.le hKL)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left h2 ha).trans hs

end YMFlow.M2.Proofs.SmallBall
