module

public import YMFlow.M2.Proofs.Polynomials.Moment
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Gaussian.Gaussian05

/-!
# Gaussian `L²` norms of polynomials given by kernels

For a polynomial `P` of degree at most `D` on the mixed slots of a torus, a fine field `A` and a coarse field
`B` with `|A|, |B| ≤ ρ`, and a centred Gaussian vector `x` of the coordinates with variances at most `σ²`:
`‖P(A + Z(x), B)‖_{L²} ≤ (1 + ρ + σγ_D)^D Σ_{a ≤ D} Σ_s |P_a(s)|` (Minkowski over the monomials and
`Moment.lintegral_prod_le` for each of them).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Polynomials

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The coordinate of the Gaussian vector which bounds a slot (a fixed fine link `e₀` for a coarse slot). -/
def slotIdx (e₀ : Link (Torus Lf)) : MSlot (Link (Torus Lf)) (Link (Torus Lc)) N → Link (Torus Lf) × LieIdx N
  | (Sum.inl e, α) => (e, α)
  | (Sum.inr _, α) => (e₀, α)

/-- The Gaussian moment constant up to the degree `D`. -/
def gam (D : ℕ) : ℝ := ∑ a ∈ Finset.range (D + 1), (gK (2 * a)).toReal

theorem gam_nonneg (D : ℕ) : 0 ≤ gam D := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem abs_inner_slot_le (e₀ : Link (Torus Lf)) {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)}
    {ρ : ℝ} (hA : ∀ e, ‖A e‖ ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ) (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N))
    (k : MSlot (Link (Torus Lf)) (Link (Torus Lc)) N) :
    |inner ℝ (lieBasis N k.2) (Sum.elim (A + fieldOfCoord x) B k.1)| ≤ ρ + |x (slotIdx e₀ k)| := by
  rcases k with ⟨e | f, α⟩
  · simp only [Sum.elim_inl, Pi.add_apply, inner_add_right, slotIdx]
    rw [YMFlow.Lib.SUChart.inner_fieldOfCoord]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 α, one_mul]
    exact hA e
  · simp only [Sum.elim_inr]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 α, one_mul]
    exact (hB f).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- The pointwise bound by the monomials. -/
theorem abs_polyEvalT_le (e₀ : Link (Torus Lf)) (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ)
    {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hA : ∀ e, ‖A e‖ ≤ ρ)
    (hB : ∀ f, ‖B f‖ ≤ ρ) (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) :
    |M2.polyEvalT Q D (Sum.elim (A + fieldOfCoord x) B)| ≤
      ∑ a ∈ Finset.range (D + 1), ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N,
        |Q a s| * ∏ i, (ρ + |x (slotIdx e₀ (s i))|) := by
  unfold M2.polyEvalT M2.kernEvalT
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => abs_nonneg _)
    fun i _ => abs_inner_slot_le e₀ hA hB x (s i)) (abs_nonneg _)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eLpNorm_prod_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {m : ℕ} (l : Fin m → ι) {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hσ : ∀ k, Real.sqrt (S (l k) (l k)) ≤ σ) :
    eLpNorm (fun x : EuclideanSpace ℝ ι => ∏ k, (ρ + |x (l k)|)) 2 (multivariateGaussian 0 S) ≤
      (ENNReal.ofReal ρ + ENNReal.ofReal σ * gK (2 * m)) ^ m := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  have hpt : ∀ x : EuclideanSpace ℝ ι, ‖∏ k, (ρ + |x (l k)|)‖ₑ ^ ((2 : ℝ≥0∞).toReal) =
      ∏ k, (ENNReal.ofReal ρ + ‖x (l k)‖ₑ) ^ (2 : ℝ) := by
    intro x
    rw [Real.enorm_eq_ofReal (Finset.prod_nonneg fun k _ => add_nonneg hρ (abs_nonneg _)),
      ENNReal.ofReal_prod_of_nonneg fun k _ => add_nonneg hρ (abs_nonneg _), ENNReal.toReal_ofNat,
      ← ENNReal.prod_rpow_of_nonneg (by norm_num)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_add hρ (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  simp_rw [hpt]
  have h := lintegral_prod_le hS l (fun _ => ENNReal.ofReal ρ) (le_of_eq (by norm_num : (1 : ℝ) = 1) |>.trans
    (by norm_num : (1 : ℝ) ≤ 2)) hσ
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  rw [show (2 : ℝ) * (m * (1 / 2)) = m by ring, ENNReal.rpow_natCast]

theorem gK_le_gam {D a : ℕ} (ha : 1 ≤ a) (haD : a ≤ D) : gK (2 * a) ≤ ENNReal.ofReal (gam D) := by
  have hlt : gK (2 * a) < ∞ := gK_lt_top (by positivity)
  rw [← ENNReal.ofReal_toReal hlt.ne]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold gam
  have h := Finset.single_le_sum (f := fun a : ℕ => (gK (2 * (a : ℝ))).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_range.2 (Nat.lt_succ_of_le haD))
  simpa using h

/-- **The Gaussian `L²` norm of a polynomial.** -/
theorem eLpNorm_polyEvalT_le (e₀ : Link (Torus Lf)) (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ)
    {S : Matrix (Link (Torus Lf) × LieIdx N) (Link (Torus Lf) × LieIdx N) ℝ} (hS : S.PosSemidef) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : ∀ i, Real.sqrt (S i i) ≤ σ)
    {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A e‖ ≤ ρ)
    (hB : ∀ f, ‖B f‖ ≤ ρ) :
    eLpNorm (fun x => M2.polyEvalT Q D (Sum.elim (A + fieldOfCoord x) B)) 2 (multivariateGaussian 0 S) ≤
      ENNReal.ofReal ((1 + ρ + σ * gam D) ^ D *
        ∑ a ∈ Finset.range (D + 1), ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |Q a s|) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) S
  set T := 1 + ρ + σ * gam D
  have hT : 0 ≤ T := by have := gam_nonneg D; positivity
  have hT1 : ρ + σ * gam D ≤ T := by simp only [T]; linarith
  set g : (a : ℕ) → (Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N) →
      EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) → ℝ :=
    fun a s x => |Q a s| * ∏ i, (ρ + |x (slotIdx e₀ (s i))|)
  have hgm : ∀ a s, AEStronglyMeasurable (g a s) μ := fun a s =>
    (Continuous.aestronglyMeasurable (by
      refine continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_const.add ?_)
      exact (continuous_apply _ |>.comp (PiLp.continuous_ofLp 2 _)).abs))
  have h1 : eLpNorm (fun x => M2.polyEvalT Q D (Sum.elim (A + fieldOfCoord x) B)) 2 μ ≤
      eLpNorm (∑ a ∈ Finset.range (D + 1), ∑ s, g a s) 2 μ :=
    eLpNorm_mono_real fun x => by
      rw [Real.norm_eq_abs]
      refine (abs_polyEvalT_le e₀ Q D hA hB x).trans (le_of_eq ?_)
      simp [g, Finset.sum_apply]
  refine h1.trans ((eLpNorm_sum_le (fun a _ => Finset.aestronglyMeasurable_sum _ fun s _ => hgm a s)
    (by norm_num)).trans ?_)
  have hterm : ∀ a ∈ Finset.range (D + 1), eLpNorm (∑ s, g a s) 2 μ ≤
      ENNReal.ofReal (T ^ D * ∑ s, |Q a s|) := by
    intro a ha
    have haD : a ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    refine (eLpNorm_sum_le (fun s _ => hgm a s) (by norm_num)).trans ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun s _ => by positivity]
    refine Finset.sum_le_sum fun s _ => ?_
    have hgs : g a s = |Q a s| • fun x => ∏ i, (ρ + |x (slotIdx e₀ (s i))|) := rfl
    rw [hgs, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_abs]
    refine (mul_le_mul' le_rfl (eLpNorm_prod_le hS (fun i => slotIdx e₀ (s i)) hρ fun k => hσ _)).trans ?_
    rw [mul_comm (T ^ D), ENNReal.ofReal_mul (abs_nonneg _)]
    refine mul_le_mul' le_rfl ?_
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      simp only [pow_zero]
      rw [ENNReal.ofReal_pow hT]
      exact one_le_pow₀ (ENNReal.one_le_ofReal.2 (by have := gam_nonneg D; nlinarith [hσ0]))
    · have hg : ENNReal.ofReal ρ + ENNReal.ofReal σ * gK (2 * a) ≤ ENNReal.ofReal T := by
        refine (add_le_add le_rfl (mul_le_mul' le_rfl (gK_le_gam hpos haD))).trans ?_
        rw [← ENNReal.ofReal_mul hσ0, ← ENNReal.ofReal_add hρ (mul_nonneg hσ0 (gam_nonneg D))]
        exact ENNReal.ofReal_le_ofReal hT1
      refine (pow_le_pow_left₀ (zero_le) hg a).trans ?_
      rw [← ENNReal.ofReal_pow hT]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by simp only [T]; have := gam_nonneg D; nlinarith) haD)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]

end YMFlow.M2.Proofs.Polynomials
