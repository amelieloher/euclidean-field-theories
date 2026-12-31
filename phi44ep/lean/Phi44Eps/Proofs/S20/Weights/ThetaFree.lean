module

public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S8.Cutoff.Kernel
import Phi44Eps.Proofs.S8.Profile.Pointwise
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Periodic
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Fibre

/-!
# The deterministic difference `Θ_t⁰`

Paper `paper/phi44eps.tex`, e.lower.Thetazero (line 8810). On `ℤ³` Proposition 8.4 bounds `e^{r²Δ}(d_r Ḡ_r - d_r G_r⁰)` for the critical field, and `g_r + (r/R_*)^{-1/4} ≤ C ε`. The bound is summed over the images of a site, which is possible since `r ≤ n`. The covariance of
the torus differs from that of the critical field by at most `g_r² r^α ≤ C ε r^α` in the norm of (e.vol.zero), and the heat kernel of the torus has the decay that is stated.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace MovingWeights

open LowerKernel

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ}

/-- Proposition 8.4 with `j = 1` at the length `r`, with the factor `ε`. -/
private def ProfileBound (D ε : ℝ) (g : ℝ≥0∞) (r : ℝ) : Prop :=
  (Summable fun y => cutMass ε r * twoPoint (criticalCutLaw ε g r 0) y) ∧
  ∀ x : Site, |siteConv (smoothingKernel r) (fun y => cutMass ε r * twoPoint (criticalCutLaw ε g r 0) y - cutMass ε r * gaussianCutKernel ε r y) x| ≤
    D * ε * r ^ (-3 : ℝ) * ((1 + siteNorm x / r) ^ (100 + 6))⁻¹

private theorem eventually_profileBound : ForLowerConstants fun S G => ∃ c C D ε₁ : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ 0 < ε₁ ∧ ∀ (B : LowerBlock) (R : ℝ), B.Setting S G ε₁ R →
    Facts S G c C B R ∧ ∀ t ∈ Set.Icc (-1) B.last, ProfileBound D B.ε B.g (B.len t) := by
  filter_upwards [eventually_facts, profileComparisonPointwise] with Cw h1 h2 G
  obtain ⟨Ck, h2⟩ := h2
  refine ((h1 G).and h2).mono fun S _ h => ?_
  obtain ⟨⟨hS, c, C, ε₁, hc, hC, hε₁, h1⟩, ε₂, hε₂, h2⟩ := h
  refine ⟨c, C, (|Ck (100 + 6)| + 1) * (C + 1), min ε₁ ε₂, hc, hC, by positivity, lt_min hε₁ hε₂, fun B R hB => ?_⟩
  have hF := h1 B R (hB.mono (min_le_left _ _))
  refine ⟨hF, fun t ht => ?_⟩
  obtain ⟨-, h3⟩ := h2 B.ε hF.ε_pos.le (hB.ε_lt.trans_le (min_le_right _ _)) B.g hB.good.ferroParam.1
  have h4 (x : Site) := h3 (B.len t) (hF.Rstar_le t ht) (100 + 6) 1 x le_rfl (by norm_num)
  simp only [siteConvPow_one] at h4
  refine ⟨(h4 0).1, fun x => (h4 x).2.2.1.trans ?_⟩
  have hl := B.len_pos hF.r_pos t
  have hw : 0 ≤ siteNorm x / B.len t := div_nonneg (norm_nonneg _) hl.le
  have h5 : (1 + siteNorm x / B.len t) ^ (-((100 + 6 : ℕ) : ℝ)) = ((1 + siteNorm x / B.len t) ^ (100 + 6))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [h5]
  have h6 : runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) + (B.len t / S.Rstar) ^ (-(1 / 4 : ℝ)) ≤ (C + 1) * B.ε := by
    linarith [hF.coupling_le t ht, hF.tail_le t ht]
  have h7 : 0 ≤ runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) + (B.len t / S.Rstar) ^ (-(1 / 4 : ℝ)) :=
    add_nonneg (hF.coupling_pos t ht).le (Real.rpow_nonneg (div_nonneg hl.le (by linarith)) _)
  have h8 : 0 < B.len t ^ (-3 : ℝ) := Real.rpow_pos_of_pos hl _
  rw [mul_assoc (|Ck (100 + 6)| + 1)]
  gcongr
  linarith [le_abs_self (Ck (100 + 6))]

/-! ### The covariance of the torus -/

/-- The two-point function of the torus is the periodisation of that of its field in the cube. -/
private theorem isPeriodisation_twoPoint {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r : ℝ} (hr : 0 < r) :
    IsPeriodisation (twoPoint (torusFieldLaw N ε g lam (.ofReal r) 0)) (twoPoint (torusCutLaw N ε g lam r 0)) := by
  intro x
  have h := hasSum_single (f := fun z : Site => if torusProj N z = x then twoPoint (torusFieldLaw N ε g lam (.ofReal r) 0) z else 0) (torusRep x) fun z hz => by
    split_ifs with h
    · refine GoodBounds.twoPoint_notMem ?_
      rintro ⟨v, rfl⟩
      rw [torusProj_torusRep] at h
      exact hz (by rw [h])
    · rfl
  rwa [ite_eq_left (torusProj_torusRep x), GoodBounds.twoPoint_rep, ObsLaws.cutLawTop_ofReal hr] at h

/-- (e.vol.zero) in the polynomial norm, for the periodisation `P` of the critical two-point function. -/
private theorem wsum_twoPoint_sub_le (hB : Facts S G c C B R) {t : ℝ} (ht : t ∈ Set.Icc (-1) B.last) {P : B.Fld}
    (hP : IsPeriodisation (twoPoint (criticalCutLaw B.ε B.g (B.len t) 0)) P) :
    wsum (B.len t) 100 (fun x => twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x - P x) ≤
      (Nat.factorial 100 * (G.c⁻¹ ^ 100 * Real.exp G.c)) * (runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) ^ 2 * B.len t ^ alphaExp B.ε) := by
  have hl := B.len_pos hB.r_pos t
  have hc := G.c_pos
  set K : ℝ := Nat.factorial 100 * (G.c⁻¹ ^ 100 * Real.exp G.c) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨h1, h2⟩ := hB.good.covariance _ (hB.mem ht)
  set a : Site → ℝ := fun z => twoPoint (torusFieldLaw B.N B.ε B.g B.lam (.ofReal (B.len t)) 0) z - twoPoint (criticalCutLaw B.ε B.g (B.len t) 0) z with ha
  have h3 (z : Site) : |a z| * (1 + siteNorm z / B.len t) ^ 100 ≤ K * (Real.exp (G.c * siteNorm z / B.len t) * |a z|) := by
    have h4 := one_add_pow_le_exp 100 hc (div_nonneg (norm_nonneg (siteToSpace z)) hl.le)
    rw [← mul_div_assoc] at h4
    exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg (a z))).trans_eq (by rw [hK]; unfold siteNorm; ring)
  have h5 : Summable fun z => |a z| * (1 + siteNorm z / B.len t) ^ 100 :=
    (h1.mul_left K).of_nonneg_of_le (fun z => mul_nonneg (abs_nonneg _) (pow_nonneg (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hl.le)) _)) h3
  calc _ ≤ ∑' z, |a z| * (1 + siteNorm z / B.len t) ^ 100 := wsum_le_tsum ((isPeriodisation_twoPoint hl).sub hP) hl 100 h5
    _ ≤ ∑' z, K * (Real.exp (G.c * siteNorm z / B.len t) * |a z|) := h5.tsum_le_tsum h3 (h1.mul_left K)
    _ = K * ∑' z, Real.exp (G.c * siteNorm z / B.len t) * |a z| := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK0.le

/-! ### The kernel of `Θ_t⁰` -/

/-- The kernel of the convolution operator `Θ_t⁰`. -/
@[expose] noncomputable def freeKernel (B : LowerBlock) (t : ℝ) : B.Fld :=
  fun x => B.d t * (B.op (B.symG t) x - twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x)

theorem thetaFree_eq (hB : Facts S G c C B R) (t : ℝ) : B.thetaFree t = Matrix.circulant (freeKernel B t) := by
  funext x y
  have h : fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y = fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) y x := covariance_comm _ _
  rw [LowerBlock.thetaFree, h, fieldCov_zero hB, Matrix.circulant_apply, freeKernel, LowerBlock.mat, Matrix.circulant_apply]

private theorem conv_bound {E H : ℝ} (hH : 0 < H)
    (hdecay : ∀ (N : ℕ) [NeZero N] (r : ℝ), 0 < r → r ≤ N → ∀ (M : ℕ) (a : Site → ℝ) (A : TorusField N) (D : ℝ), 0 ≤ D →
      IsPeriodisation a A → (∀ z, |a z| ≤ D * ((1 + siteNorm z / r) ^ (M + 6))⁻¹) → ∀ x, |A x| ≤ E * D * (wt r x ^ M)⁻¹)
    (hheat : ∀ (N : ℕ) [NeZero N] (r : ℝ), 1 ≤ r → r ≤ N → ∀ x : TorusSite N, |torusHeatKernel N (r ^ 2) x| ≤ H * (r ^ 3)⁻¹ * (wt r x ^ 100)⁻¹)
    {D : ℝ} (hD : 0 < D) (hC : 0 < C) (hB : Facts S G c C B R) {t : ℝ} (ht : t ∈ Set.Icc (-1) B.last) (hP : ProfileBound D B.ε B.g (B.len t)) (x : TorusSite B.N) :
    |∑ y, B.op (B.symHeat t) (x - y) * freeKernel B t y| ≤
      (E * D + (Nat.factorial 100 * (G.c⁻¹ ^ 100 * Real.exp G.c)) * C ^ 3 * H) * B.ε * B.len t ^ (-3 : ℝ) * (wt (B.len t) x ^ 100)⁻¹ := by
  obtain ⟨hs, hP⟩ := hP
  set r := B.len t with hr
  have hr1 : 1 ≤ r := hB.one_le t ht
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrN : r ≤ B.N := hB.le_side ht
  have hε := hB.ε_pos
  have hε1 := hB.ε_le
  have hd : 0 < cutMass B.ε r := hB.d_pos t
  have hc := G.c_pos
  have hw := pow_pos (wt_pos hr0 x) 100
  have hr3 : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by rw [Real.rpow_neg hr0.le]; norm_cast
  set K : ℝ := Nat.factorial 100 * (G.c⁻¹ ^ 100 * Real.exp G.c) with hK
  have hK0 : 0 < K := by positivity
  set T := twoPoint (torusCutLaw B.N B.ε B.g B.lam r 0) with hT
  have hs' : Summable (twoPoint (criticalCutLaw B.ε B.g r 0)) := (summable_mul_left_iff hd.ne').1 hs
  obtain ⟨Q, hQ⟩ := exists_isPeriodisation (N := B.N) hs'
  have hop : B.op (B.symHeat t) = torusHeatKernel B.N (r ^ 2) := torusHeat_eq r
  have hheatP : IsPeriodisation (smoothingKernel r) (torusHeatKernel B.N (r ^ 2)) := Kernels.hasSum_torusHeatKernel B.N (sq_nonneg r)
  have hgauss : IsPeriodisation (gaussianCutKernel B.ε r) (B.op (B.symG t)) :=
    hasSum_fibre (Cutoff.continuousOn_inv_cutSymbol hε.le hε1 hr0) (Cutoff.summable_gaussianCutKernel hε.le hε1 hr0)
  have hsG := (Cutoff.summable_gaussianCutKernel hε.le hε1 hr0).mul_left (cutMass B.ε r)
  have h1 := hdecay B.N r hr0 hrN 100 _ _ (D * B.ε * r ^ (-3 : ℝ)) (by positivity)
    (hheatP.conv ((hQ.const_mul (cutMass B.ε r)).sub (hgauss.const_mul (cutMass B.ε r))) (Kernels.hasSum_heatKernel (sq_nonneg r)).summable (hs.sub hsG)) hP x
  have h2 := abs_conv_le hr0 100 (fun y => T y - Q y) _ (hheat B.N r hr1 hrN) x
  have h3 : ∑ y, B.op (B.symHeat t) (x - y) * freeKernel B t y =
      -(∑ y, torusHeatKernel B.N (r ^ 2) (x - y) * (cutMass B.ε r * Q y - cutMass B.ε r * B.op (B.symG t) y)) -
        cutMass B.ε r * ∑ y, (T y - Q y) * torusHeatKernel B.N (r ^ 2) (x - y) := by
    rw [hop, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [freeKernel, LowerBlock.d, ← hr, ← hT]
    ring
  have h4 : cutMass B.ε r * wsum r 100 (fun y => T y - Q y) ≤ K * C ^ 3 * B.ε := by
    have h5 := wsum_twoPoint_sub_le hB ht hQ
    have h6 := hB.mass_le t
    have hg := hB.coupling_pos t ht
    have hg' := hB.coupling_le t ht
    simp only [LowerBlock.d, ← hr] at h5 h6 hg hg'
    set γ := runningCoupling B.ε B.g (criticalMass B.ε B.g) r
    have h7 : γ ^ 2 ≤ C ^ 2 * B.ε := by
      calc γ ^ 2 ≤ (C * B.ε) ^ 2 := pow_le_pow_left₀ hg.le hg' 2
        _ = C ^ 2 * B.ε * B.ε := by ring
        _ ≤ C ^ 2 * B.ε * 1 := by gcongr; linarith
        _ = _ := mul_one _
    have h8 : 0 ≤ cutMass B.ε r * r ^ alphaExp B.ε := mul_nonneg hd.le (Real.rpow_nonneg hr0.le _)
    calc _ ≤ cutMass B.ε r * (K * (γ ^ 2 * r ^ alphaExp B.ε)) := mul_le_mul_of_nonneg_left h5 hd.le
      _ = K * (γ ^ 2 * (cutMass B.ε r * r ^ alphaExp B.ε)) := by ring
      _ ≤ K * (C ^ 2 * B.ε * C) := by gcongr
      _ = _ := by ring
  rw [h3]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_pos hd]
  calc _ ≤ E * (D * B.ε * r ^ (-3 : ℝ)) * (wt r x ^ 100)⁻¹ + cutMass B.ε r * (wsum r 100 (fun y => T y - Q y) * (H * (r ^ 3)⁻¹) * (wt r x ^ 100)⁻¹) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hd.le)
    _ = E * (D * B.ε * r ^ (-3 : ℝ)) * (wt r x ^ 100)⁻¹ + (cutMass B.ε r * wsum r 100 (fun y => T y - Q y)) * (H * r ^ (-3 : ℝ) * (wt r x ^ 100)⁻¹) := by rw [hr3]; ring
    _ ≤ E * (D * B.ε * r ^ (-3 : ℝ)) * (wt r x ^ 100)⁻¹ + K * C ^ 3 * B.ε * (H * r ^ (-3 : ℝ) * (wt r x ^ 100)⁻¹) := by gcongr
    _ = _ := by ring

end MovingWeights

open MovingWeights LowerKernel

/-- **The deterministic difference** (e.lower.Thetazero, line 8810). -/
theorem thetaFreeBound : Phi44Eps.ThetaFreeBound.Stmt := by
  obtain ⟨E, hE, hdecay⟩ := exists_decay
  obtain ⟨H, hH, hheat⟩ := heatPower_le 0 0 100
  refine eventually_profileBound.mono fun Cw h G => (h G).mono fun S _ h => ?_
  obtain ⟨c, C, D, ε₁, -, hC, hD, hε₁, h⟩ := h
  have hc := G.c_pos
  refine ⟨E * D + (Nat.factorial 100 * (G.c⁻¹ ^ 100 * Real.exp G.c)) * C ^ 3 * H, by positivity, fun _ _ => ⟨ε₁, hε₁, fun B R _ hB t ht x y => ?_⟩⟩
  obtain ⟨hF, hP⟩ := h B R hB
  have h1 := conv_bound hH hdecay (fun N _ r hr hrN x => by simpa [diffs_nil, torusHeat_eq] using hheat N r hr hrN [] rfl x) hD hC hF ht (hP t ht) (x - y)
  have h2 : (B.mat (B.symHeat t) * B.thetaFree t) x y = ∑ z, B.op (B.symHeat t) (x - y - z) * freeKernel B t z := by
    rw [thetaFree_eq hF, LowerBlock.mat, Matrix.circulant_mul, Matrix.circulant_apply]
    rfl
  rw [h2, div_eq_mul_inv]
  exact h1

end Phi44Eps.Proofs
