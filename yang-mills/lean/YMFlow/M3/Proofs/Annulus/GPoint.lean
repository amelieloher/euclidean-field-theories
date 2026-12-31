module

public import YMFlow.M3.Proofs.Annulus.GClose

/-!
# l.annulus, helper: the ghost loop at one configuration against the continuum loop (B:976-982)

`point_est`: if the three lattice frames are within `R⁻¹` (relative, in the scaled norm) of three continuum lines and
the two phases are `O(R)`, the coefficients of `t²` of the two loops differ by `C R⁴ s₃s₂s₁R⁻¹`, `sᵢ` the sizes of the
lines.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

lemma mr_Ex_mul {R : ℝ} (hR : 1 ≤ R) (X : Lie N) {r ρ c s : ℝ} (hρ : 0 ≤ ρ) (hr : |r| ≤ ρ * R)
    {F L : ℝ → LieEnd N} (hcF : Lib.Taylor.SmoothM F) (b : MR R (tM L) ≤ c * s) (e : MR R (tM F - tM L) ≤ c * s * R⁻¹) :
    MR R (tM (fun t => Ex X (r * t) * F t) - tM L) ≤ (2 * KX X * (ρ + ρ ^ 2) + 1) * c * s * R⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hu : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hu0 : 0 < R⁻¹ := inv_pos.2 hR0
  rw [tM_mul (Lib.Taylor.smoothM_Ex X r) hcF]
  have split : mmul (tM fun t => Ex X (r * t)) (tM F) - tM L =
      mmul (tM (fun t => Ex X (r * t)) - IM) (tM F) + (tM F - tM L) := by
    rw [← mmul_sub_left, mmul_IM]; abel
  rw [split]
  have hF : MR R (tM F) ≤ c * s + c * s * R⁻¹ := by
    have := MR_add R (tM L) (tM F - tM L)
    rw [add_sub_cancel] at this
    linarith
  have hcs : 0 ≤ c * s := by
    have := (MR_nonneg R (tM F - tM L)).trans e
    have h' : 0 ≤ c * s * R⁻¹ := this
    exact nonneg_of_mul_nonneg_left h' hu0
  have hph : KX X * (|r| / R ^ 2 + r ^ 2 / R ^ 4) ≤ KX X * (ρ + ρ ^ 2) * R⁻¹ := by
    have hK := KX_nonneg X
    have a1 : |r| / R ^ 2 ≤ ρ * R⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc |r| ≤ ρ * R := hr
        _ = ρ * R⁻¹ * R ^ 2 := by field_simp
    have a2 : r ^ 2 / R ^ 4 ≤ ρ ^ 2 * R⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : r ^ 2 ≤ (ρ * R) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) hr 2
      calc r ^ 2 ≤ (ρ * R) ^ 2 := this
        _ ≤ ρ ^ 2 * R⁻¹ * R ^ 4 := by
          have : (ρ * R) ^ 2 = ρ ^ 2 * R⁻¹ * R ^ 3 := by field_simp
          rw [this]
          have : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
          exact mul_le_mul_of_nonneg_left this (by positivity)
    calc KX X * (|r| / R ^ 2 + r ^ 2 / R ^ 4) ≤ KX X * (ρ * R⁻¹ + ρ ^ 2 * R⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add a1 a2) hK
      _ = KX X * (ρ + ρ ^ 2) * R⁻¹ := by ring
  have m1 := MR_mmul hR0 (tM (fun t => Ex X (r * t)) - IM) (tM F)
  have m2 := MR_Ex_sub X r hR0
  have m3 : MR R (tM (fun t => Ex X (r * t)) - IM) * MR R (tM F) ≤
      KX X * (ρ + ρ ^ 2) * R⁻¹ * (c * s + c * s * R⁻¹) :=
    mul_le_mul (m2.trans hph) hF (MR_nonneg R _) (by have := KX_nonneg X; positivity)
  have m4 : KX X * (ρ + ρ ^ 2) * R⁻¹ * (c * s + c * s * R⁻¹) ≤ KX X * (ρ + ρ ^ 2) * R⁻¹ * (2 * (c * s)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by have := KX_nonneg X; positivity)
    nlinarith
  have := MR_add R (mmul (tM (fun t => Ex X (r * t)) - IM) (tM F)) (tM F - tM L)
  calc MR R (mmul (tM (fun t => Ex X (r * t)) - IM) (tM F) + (tM F - tM L)) ≤
        KX X * (ρ + ρ ^ 2) * R⁻¹ * (2 * (c * s)) + c * s * R⁻¹ := by linarith
    _ = (2 * KX X * (ρ + ρ ^ 2) + 1) * c * s * R⁻¹ := by ring

/-- **The loop at one configuration against the continuum loop.** -/
theorem point_est {R : ℝ} (hR : 1 ≤ R) (X : Lie N) {F3 F2 F1 L3 L2 L1 : ℝ → LieEnd N}
    (cF3 : Lib.Taylor.SmoothM F3) (cF2 : Lib.Taylor.SmoothM F2) (cF1 : Lib.Taylor.SmoothM F1) (cL3 : Lib.Taylor.SmoothM L3) (cL2 : Lib.Taylor.SmoothM L2) (cL1 : Lib.Taylor.SmoothM L1)
    {r₂ r₁ c ρ s3 s2 s1 : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (h3 : 0 ≤ s3) (h2 : 0 ≤ s2) (h1 : 0 ≤ s1)
    (hr₂ : |r₂| ≤ ρ * R) (hr₁ : |r₁| ≤ ρ * R)
    (b3 : MR R (tM L3) ≤ c * s3) (b2 : MR R (tM L2) ≤ c * s2) (b1 : MR R (tM L1) ≤ c * s1)
    (e3 : MR R (tM F3 - tM L3) ≤ c * s3 * R⁻¹) (e2 : MR R (tM F2 - tM L2) ≤ c * s2 * R⁻¹)
    (e1 : MR R (tM F1 - tM L1) ≤ c * s1 * R⁻¹) :
    |taylorCoeff 2 (fun t => (1 / 4 : ℝ) * ∑ γ, ∑ ε, F3 t γ ε *
        Matrix.trace (Cm N γ * (Ex X (r₂ * t) * F2 t) * Cm N ε * (Ex X (r₁ * t) * F1 t))) -
      taylorCoeff 2 (fun t => (1 / 4 : ℝ) * ∑ γ, ∑ ε, L3 t γ ε * Matrix.trace (Cm N γ * L2 t * Cm N ε * L1 t))| ≤
      (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (7 * ((2 * KX X * (ρ + ρ ^ 2) + 1) * c) ^ 3) *
        (s3 * s2 * s1) * R⁻¹ * R ^ 4 := by
  have hR0 : 0 < R := by linarith
  have hu : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hu0 : 0 < R⁻¹ := inv_pos.2 hR0
  have hB : c ≤ (2 * KX X * (ρ + ρ ^ 2) + 1) * c := by
    have : 0 ≤ 2 * KX X * (ρ + ρ ^ 2) := by have := KX_nonneg X; positivity
    exact le_mul_of_one_le_left hc (by linarith)
  have d2 := mr_Ex_mul hR X hρ hr₂ cF2 b2 e2
  have d1 := mr_Ex_mul hR X hρ hr₁ cF1 b1 e1
  generalize (2 * KX X * (ρ + ρ ^ 2) + 1) * c = B at hB d2 d1 ⊢
  have hB0 : 0 ≤ B := hc.trans hB
  have l1 := tT_loop cF3 ((Lib.Taylor.smoothM_Ex X r₂).mul cF2) ((Lib.Taylor.smoothM_Ex X r₁).mul cF1)
  have l2 := tT_loop cL3 cL2 cL1
  have ex : ∀ f : ℝ → ℝ, taylorCoeff 2 f = tT f 2 := fun f => rfl
  rw [ex, ex, l1, l2, ← T3.sub_apply]
  refine (abs_two_le hR0 _).trans ?_
  have lc := loop_close hR0 (tM F3) (tM fun t => Ex X (r₂ * t) * F2 t) (tM fun t => Ex X (r₁ * t) * F1 t)
    (tM L3) (tM L2) (tM L1) (c₃ := B * s3) (c₂ := B * s2) (c₁ := B * s1)
    (d₃ := B * s3 * R⁻¹) (d₂ := B * s2 * R⁻¹) (d₁ := B * s1 * R⁻¹)
    (b3.trans (mul_le_mul_of_nonneg_right hB h3)) (b2.trans (mul_le_mul_of_nonneg_right hB h2))
    (b1.trans (mul_le_mul_of_nonneg_right hB h1))
    (e3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB h3) hu0.le)) d2 d1
  have poly : B * s3 * R⁻¹ * (B * s2 + B * s2 * R⁻¹) * (B * s1 + B * s1 * R⁻¹) +
      B * s3 * (B * s2 * R⁻¹) * (B * s1 + B * s1 * R⁻¹) + B * s3 * (B * s2) * (B * s1 * R⁻¹) =
      B ^ 3 * (s3 * s2 * s1) * R⁻¹ * ((1 + R⁻¹) ^ 2 + (1 + R⁻¹) + 1) := by ring
  rw [poly] at lc
  have h7 : (1 + R⁻¹) ^ 2 + (1 + R⁻¹) + 1 ≤ 7 := by
    have : (1 + R⁻¹) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have hs : 0 ≤ B ^ 3 * (s3 * s2 * s1) * R⁻¹ := by positivity
  have hK : 0 ≤ (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 := by have := KC_nonneg N; positivity
  have lc' : nR R (loopT (tM F3) (tM fun t => Ex X (r₂ * t) * F2 t) (tM fun t => Ex X (r₁ * t) * F1 t) -
      loopT (tM L3) (tM L2) (tM L1)) ≤
      (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (7 * B ^ 3) * (s3 * s2 * s1) * R⁻¹ := by
    refine lc.trans ?_
    calc (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 *
          (B ^ 3 * (s3 * s2 * s1) * R⁻¹ * ((1 + R⁻¹) ^ 2 + (1 + R⁻¹) + 1)) ≤
        (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (B ^ 3 * (s3 * s2 * s1) * R⁻¹ * 7) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hs) hK
      _ = _ := by ring
  calc R ^ 4 * nR R _ ≤ R ^ 4 * ((Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (7 * B ^ 3) * (s3 * s2 * s1) * R⁻¹) :=
        mul_le_mul_of_nonneg_left lc' (by positivity)
    _ = _ := by ring

end YMFlow.M3.Proofs.Annulus
