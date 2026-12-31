module

public import Phi44Eps.Proofs.S20.Mixed.Late
public import Phi44Eps.Proofs.S20.Weights.Fibre
import Phi44Eps.Proofs.S6.Cube.Compare
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Free.Sizes
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Mixed.Conv
import Phi44Eps.Proofs.S20.Weights.ThetaFree
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# The kernels and the two-point functions at one level

Paper `paper/phi44eps.tex`, lines 9100–9115. At a level `s` with `r = r_s` the kernel `𝒦_{s,t}` is small in `ℓ¹`, the kernel `𝒞_{s,t}` is bounded and Lipschitz continuous, and the convolutions of both kernels with the periodisation `P` of the
critical two-point function differ from those with `G_s⁰` by a factor `ε` (`conv_sub_free`). Here the factor `e^{r_s²Δ}` of the kernels is used, since (e.lower.Thetazero) bounds only `e^{r_s²Δ} Θ_s⁰`.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongWave

open MovingWeights LowerKernel

variable {S : StaticConstants} {G : GoodTorusConstants} {c C c₁ D : ℝ} {B : LowerBlock} {R : ℝ}

private theorem mem_Icc' {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) : t ∈ Set.Icc (-1) B.last := ⟨by linarith [ht.1], ht.2⟩

private theorem div_wt_le {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (x : TorusSite B.N) : a / (1 + torusNorm x / r) ^ 100 ≤ a :=
  div_le_self ha (one_le_pow₀ (one_le_wt hr x))

private theorem sum_wt_le {r a : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) {f : B.Fld} (h : ∀ x, |f x| ≤ a * r ^ (-3 : ℝ) / (1 + torusNorm x / r) ^ 100) : ∑ x, |f x| ≤ 64 * a := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h3 : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by rw [Real.rpow_neg hr0.le]; norm_cast
  have h1 := wsum_le_of_abs_le hr 94 (f := f) (B := a * r ^ (-3 : ℝ)) (mul_nonneg ha (Real.rpow_nonneg hr0.le _)) fun x => (h x).trans_eq (div_eq_mul_inv _ _)
  have h2 : ∑ x, |f x| ≤ wsum r 94 f := sum_le_sum fun x _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (one_le_wt hr0 x))
  refine (h2.trans h1).trans_eq ?_
  rw [h3]
  field_simp

/-- `𝒦_{s,t}` in `ℓ¹`; the size and the Lipschitz constant of `𝒞_{s,t}`. -/
theorem kernel_bounds (h : Late S G c C c₁ D B R) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) :
    ∑ x, |B.op (B.symKer s t) x| ≤ 64 * (B.Ξ ^ D * Real.exp (-(2 * (t - s)))) ∧ (∀ x, |B.op (B.symCov s t) x| ≤ B.Ξ ^ D * B.len s ^ (-3 : ℝ)) ∧
    ∀ x y, |B.op (B.symCov s t) x - B.op (B.symCov s t) y| ≤ 3 * (B.Ξ ^ D * B.len s ^ (-3 : ℝ)) * (torusNorm (x - y) / B.len s) := by
  have hl := B.len_pos h.r_pos s
  have hl1 : 1 ≤ B.len s := h.one_le s ⟨by linarith, hst.trans ht⟩
  have hΞ : 0 < B.Ξ ^ D := Real.rpow_pos_of_pos (by linarith [h.two_le]) _
  have hr3 : 0 < B.len s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hl _
  have he : Real.exp (-(2 * (t - s))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hk := (h.kernels s t hs hst ht).1
  have hg (x : TorusSite B.N) : 0 ≤ B.len s * B.gradAt (B.op (B.symCov s t)) x := mul_nonneg hl.le (Real.sqrt_nonneg _)
  have hk' (x : TorusSite B.N) := (hk x).trans (div_wt_le hl (by positivity) x)
  have h2 : B.Ξ ^ D * Real.exp (-(2 * (t - s))) * B.len s ^ (-3 : ℝ) ≤ B.Ξ ^ D * B.len s ^ (-3 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hΞ.le he) hr3.le
  refine ⟨sum_wt_le hl1 (by positivity) fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · linarith [hk x, hg x, abs_nonneg (B.op (B.symCov s t) x)]
  · linarith [hk' x, hg x, abs_nonneg (B.op (B.symKer s t) x)]
  · have h3 (i : Fin 3) (z : TorusSite B.N) : |torusDiff i (B.op (B.symCov s t)) z| ≤ B.Ξ ^ D * B.len s ^ (-3 : ℝ) / B.len s := by
      rw [le_div_iff₀ hl]
      have h4 : |torusDiff i (B.op (B.symCov s t)) z| ≤ B.gradAt (B.op (B.symCov s t)) z := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => torusDiff i (B.op (B.symCov s t)) z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
      nlinarith [hk' z, abs_nonneg (B.op (B.symKer s t) z), abs_nonneg (B.op (B.symCov s t) z)]
    refine (abs_sub_le_of_diff (by positivity) h3 x y).trans_eq ?_
    ring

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

private theorem sum_abs_le_tsum {N : ℕ} [NeZero N] {a : Site → ℝ} {A : TorusField N} (h : IsPeriodisation a A) (hs : Summable fun z => |a z|) : ∑ x, |A x| ≤ ∑' z, |a z| := by
  have h1 := wsum_le_tsum h one_pos 0 (by simpa using hs)
  simpa [wsum] using h1

private theorem twoPoint_sub_le (h : Late S G c C c₁ D B R) {s : ℝ} (hs : s ∈ Set.Icc 0 B.last) {P : B.Fld} (hP : IsPeriodisation (twoPoint (criticalCutLaw B.ε B.g (B.len s) 0)) P) :
    ∑ x, |twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) x - P x| ≤ C ^ 2 * B.ε ^ 2 * B.len s ^ B.α := by
  have hl := B.len_pos h.r_pos s
  obtain ⟨h1, h2⟩ := h.good.covariance _ (h.mem (mem_Icc' hs))
  have h3 (z : Site) : 1 ≤ Real.exp (G.c * siteNorm z / B.len s) := Real.one_le_exp (div_nonneg (mul_nonneg G.c_pos.le (norm_nonneg _)) hl.le)
  have h4 (z : Site) := le_mul_of_one_le_left (abs_nonneg (twoPoint (torusFieldLaw B.N B.ε B.g B.lam (.ofReal (B.len s)) 0) z - twoPoint (criticalCutLaw B.ε B.g (B.len s) 0) z)) (h3 z)
  have h5 := h1.of_nonneg_of_le (fun _ => abs_nonneg _) h4
  refine ((sum_abs_le_tsum ((isPeriodisation_twoPoint hl).sub hP) h5).trans ((h5.tsum_le_tsum h4 h1).trans h2)).trans ?_
  rw [← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.coupling_pos s (mem_Icc' hs)).le (h.coupling_le s (mem_Icc' hs)) 2) (Real.rpow_nonneg hl.le _)

/-- The kernel of `e^{r_s²Δ} Θ_s⁰`. -/
private noncomputable def heatFree (B : LowerBlock) (s : ℝ) : B.Fld := B.mat (B.symHeat s) *ᵥ freeKernel B s

private theorem heatFree_bounds (h : Late S G c C c₁ D B R) {s : ℝ} (hs : s ∈ Set.Icc 0 B.last) :
    ∑ w, |heatFree B s w| ≤ 64 * (D * B.ε) ∧ ∀ w, |heatFree B s w| ≤ D * B.ε * B.len s ^ (-3 : ℝ) := by
  have hl := B.len_pos h.r_pos s
  have hD : 0 ≤ D := zero_le_one.trans h.one_le_D
  have h1 (w : TorusSite B.N) : heatFree B s w = (B.mat (B.symHeat s) * B.thetaFree s) w 0 := by
    rw [heatFree, thetaFree_eq h.toFacts, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun y _ => by rw [Matrix.circulant_apply, sub_zero]
  have h2 (w : TorusSite B.N) : |heatFree B s w| ≤ D * B.ε * B.len s ^ (-3 : ℝ) / (1 + torusNorm w / B.len s) ^ 100 := by
    rw [h1]
    have h3 := h.free s hs w 0
    rwa [sub_zero] at h3
  have h4 := h.ε_pos
  exact ⟨sum_wt_le (h.one_le s (mem_Icc' hs)) (by positivity) h2, fun w => (h2 w).trans (div_wt_le hl (by positivity) w)⟩

private theorem mulVec_factor {q : B.Fld} {S : ℝ → ℝ} {s : ℝ} (h : B.mat S = B.mat (B.symHeat s) * Matrix.circulant q) (w : TorusSite B.N) :
    (B.mat S *ᵥ freeKernel B s) w = ∑ y, heatFree B s (w - y) * q y := by
  rw [h, LowerBlock.mat, Matrix.circulant_mul_comm, ← Matrix.mulVec_mulVec, conv_comm]
  exact sum_congr rfl fun y _ => mul_comm _ _

/-- The two-point function of the torus lies between `P` and `G_s⁰`. -/
private theorem split_free (h : Late S G c C c₁ D B R) {q : B.Fld} {U : ℝ → ℝ} {s : ℝ} (hU : B.mat U = B.mat (B.symHeat s) * Matrix.circulant q) (P : B.Fld) (w : TorusSite B.N) :
    ∑ y, B.op U (w - y) * P y - ∑ y, B.op U (w - y) * B.op (B.symG s) y =
      ∑ y, B.op U (w - y) * (P y - twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) y) - (B.d s)⁻¹ * ∑ y, heatFree B s (w - y) * q y := by
  have hd := (h.d_pos s).ne'
  have h1 : (B.mat U *ᵥ freeKernel B s) w = ∑ y, B.op U (w - y) * freeKernel B s y := rfl
  rw [← mulVec_factor hU, h1, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [freeKernel]
  field_simp
  ring

/-- The convolutions with `P` and with `G_s⁰`, for a kernel with the factor `e^{r_s²Δ}`. `p` is a bound for `d_s⁻¹`. -/
private theorem conv_sub_free (h : Late S G c C c₁ D B R) {q : B.Fld} {U : ℝ → ℝ} {s p u v a : ℝ} (hs : s ∈ Set.Icc 0 B.last) (hU : B.mat U = B.mat (B.symHeat s) * Matrix.circulant q) (hp : (B.d s)⁻¹ ≤ p)
    {P : B.Fld} (hP : IsPeriodisation (twoPoint (criticalCutLaw B.ε B.g (B.len s) 0)) P) (hq : ∑ y, |q y| ≤ a) :
    (∑ y, |B.op U y| ≤ u → ∑ w, |∑ y, B.op U (w - y) * P y - ∑ y, B.op U (w - y) * B.op (B.symG s) y| ≤ u * (C ^ 2 * B.ε ^ 2 * B.len s ^ B.α) + p * (64 * (D * B.ε) * a)) ∧
    ((∀ y, |B.op U y| ≤ v) → ∀ w, |∑ y, B.op U (w - y) * P y - ∑ y, B.op U (w - y) * B.op (B.symG s) y| ≤ v * (C ^ 2 * B.ε ^ 2 * B.len s ^ B.α) + p * (D * B.ε * B.len s ^ (-3 : ℝ) * a)) := by
  obtain ⟨b1, b2⟩ := heatFree_bounds h hs
  have hd := inv_pos.2 (h.d_pos s)
  have hp0 : 0 ≤ p := hd.le.trans hp
  have ha : 0 ≤ a := (sum_nonneg fun _ _ => abs_nonneg _).trans hq
  have hD : 0 ≤ D := zero_le_one.trans h.one_le_D
  have h4 := h.ε_pos
  have hr3 : 0 ≤ B.len s ^ (-3 : ℝ) := Real.rpow_nonneg (B.len_pos h.r_pos s).le _
  have hT : ∑ x, |P x - twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) x| ≤ C ^ 2 * B.ε ^ 2 * B.len s ^ B.α := by
    simp only [abs_sub_comm (P _)]
    exact twoPoint_sub_le h hs hP
  have h1 (w : TorusSite B.N) : |∑ y, B.op U (w - y) * P y - ∑ y, B.op U (w - y) * B.op (B.symG s) y| ≤
      |∑ y, B.op U (w - y) * (P y - twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) y)| + (B.d s)⁻¹ * |∑ y, heatFree B s (w - y) * q y| := by
    rw [split_free h hU]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hd]
  refine ⟨fun hu => (sum_le_sum fun w _ => h1 w).trans ?_, fun hv w => (h1 w).trans ?_⟩
  · rw [sum_add_distrib, ← mul_sum]
    have hu0 : 0 ≤ u := (sum_nonneg fun _ _ => abs_nonneg _).trans hu
    refine add_le_add ((sum_abs_conv_le _ _).trans ?_) (mul_le_mul hp ((sum_abs_conv_le _ _).trans ?_) (sum_nonneg fun _ _ => abs_nonneg _) hp0)
    · exact mul_le_mul hu hT (sum_nonneg fun _ _ => abs_nonneg _) hu0
    · exact mul_le_mul b1 hq (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · have hv0 : 0 ≤ v := (abs_nonneg _).trans (hv 0)
    refine add_le_add ((abs_conv_le_sup hv w).trans (mul_le_mul_of_nonneg_left hT hv0)) (mul_le_mul hp ((abs_conv_le_sup b2 w).trans ?_) (abs_nonneg _) hp0)
    exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- The sizes of `d_s`, `χ_s`, `G_s⁰` and of the periodisation of the critical two-point function. -/
theorem exists_sizes (hD : 1 ≤ D) : ∃ E : ℝ, 1 ≤ E ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants) (c c₁ : ℝ) (B : LowerBlock) (R : ℝ), Late S G c C c₁ D B R → ∀ s ∈ Set.Icc 0 B.last,
    B.d s * B.len s ^ B.α ≤ E ∧ (B.d s)⁻¹ ≤ E * B.len s ^ B.α ∧ cutChi B.ε B.g (criticalMass B.ε B.g) (B.len s) ≤ E * B.len s ^ B.α ∧ ∑ x, |B.op (B.symG s) x| ≤ E * B.len s ^ B.α ∧
    ∀ P : B.Fld, IsPeriodisation (twoPoint (criticalCutLaw B.ε B.g (B.len s) 0)) P → ∑ x, |P x| ≤ E * B.len s ^ B.α := by
  obtain ⟨M, hM, hdM⟩ := LowerFree.exists_d_bounds
  obtain ⟨M', hM', hG⟩ := symG_moments 0
  have hD0 : 0 < D := one_pos.trans_le hD
  have e1 := mul_pos hM' hM
  have e2 := mul_pos hD0 hM
  have e3 := le_abs_self C
  have e4 := abs_nonneg C
  refine ⟨1 + |C| + M + 2 * D * M + M' * M, by nlinarith, fun S G c c₁ B R h s hsm => ?_⟩
  set E := 1 + |C| + M + 2 * D * M + M' * M with hE
  have hl := B.len_pos h.r_pos s
  have h0 := h.ε_pos
  have hd := h.d_pos s
  set p := B.len s ^ B.α with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hl _
  have hdi : (B.d s)⁻¹ ≤ M * p := (hdM B h0 h.ε_le h.r_pos s).1
  have hχ : cutChi B.ε B.g (criticalMass B.ε B.g) (B.len s) ≤ 2 * D * M * p := by
    have h1 := (h.mass s hsm).2
    have h2 : 1 + D * B.ε ≤ 2 * D := by nlinarith [h.eps_le]
    have h3 : cutChi B.ε B.g (criticalMass B.ε B.g) (B.len s) ≤ 2 * D * (B.d s)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hd]
      linarith
    calc _ ≤ 2 * D * (B.d s)⁻¹ := h3
      _ ≤ 2 * D * (M * p) := by gcongr
      _ = _ := by ring
  have hG1 : ∑ x, |B.op (B.symG s) x| ≤ M' * M * p := by
    have h1 : ∑ x, |B.op (B.symG s) x| = wsum (B.len s) 0 (B.op (B.symG s)) := by simp [wsum]
    rw [h1, mul_assoc]
    exact (hG B h0 h.ε_le s (h.one_le s (mem_Icc' hsm))).2.trans (mul_le_mul_of_nonneg_left hdi hM'.le)
  have hmono {a : ℝ} (ha : a ≤ E) : a * p ≤ E * p := mul_le_mul_of_nonneg_right ha hp0.le
  refine ⟨(h.mass_le s).trans (by linarith), hdi.trans (hmono (by linarith)), hχ.trans (hmono (by linarith)), hG1.trans (hmono (by linarith)), fun P hP => ?_⟩
  have hs2 := CubeSet.hasSum_twoPoint ⟨h0.le, h.ε_le⟩ h.critical hl (h.chi s hsm)
  have hab (z : Site) : |twoPoint (criticalCutLaw B.ε B.g (B.len s) 0) z| = twoPoint (criticalCutLaw B.ε B.g (B.len s) 0) z :=
    abs_of_nonneg (FlowRunning.twoPoint_nonneg ⟨h0.le, h.eps_le, h.critical⟩ hl z)
  have h1 := sum_abs_le_tsum hP hs2.summable.abs
  simp only [hab] at h1
  rw [hs2.tsum_eq] at h1
  exact (h1.trans hχ).trans (hmono (by linarith))

/-- The constants of one level. -/
theorem exists_level (hC : 0 < C) (hD : 1 ≤ D) : ∃ E : ℝ, 1 ≤ E ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants) (c c₁ : ℝ) (B : LowerBlock) (R : ℝ), Late S G c C c₁ D B R → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last →
    B.d s * B.len s ^ B.α ≤ E ∧ (B.d s)⁻¹ ≤ E * B.len s ^ B.α ∧ cutChi B.ε B.g (criticalMass B.ε B.g) (B.len s) ≤ E * B.len s ^ B.α ∧ ∑ x, |B.op (B.symG s) x| ≤ E * B.len s ^ B.α ∧
    ∀ P : B.Fld, IsPeriodisation (twoPoint (criticalCutLaw B.ε B.g (B.len s) 0)) P → ∑ x, |P x| ≤ E * B.len s ^ B.α ∧
      ∑ w, |∑ y, B.op (B.symKer s t) (w - y) * P y - ∑ y, B.op (B.symKer s t) (w - y) * B.op (B.symG s) y| ≤ E * (B.Ξ ^ D * Real.exp (-(t - s))) * B.ε * B.len s ^ B.α ∧
      ∀ w, |∑ y, B.op (B.symCov s t) (w - y) * P y - ∑ y, B.op (B.symCov s t) (w - y) * B.op (B.symG s) y| ≤ E * (B.Ξ ^ D * B.len s ^ (-3 : ℝ)) * B.ε * B.len s ^ B.α := by
  obtain ⟨E, hE, hsize⟩ := exists_sizes (C := C) hD
  have hD0 : 0 < D := one_pos.trans_le hD
  have hE0 : 0 < E := one_pos.trans_le hE
  have hF : E ≤ E + 64 * (C ^ 2 + D * E) := le_add_of_nonneg_right (by positivity)
  refine ⟨E + 64 * (C ^ 2 + D * E), hE.trans hF, fun S G c c₁ B R h s t hs hst ht => ?_⟩
  have hsm : s ∈ Set.Icc 0 B.last := ⟨hs, hst.trans ht⟩
  obtain ⟨a1, a2, a3, a4, a5'⟩ := hsize S G c c₁ B R h s hsm
  obtain ⟨-, ⟨q, hq, hqe⟩, ⟨q', hq', hqe'⟩, -⟩ := h.kernels s t hs hst ht
  obtain ⟨k1, k2, -⟩ := kernel_bounds h hs hst ht
  have hl := B.len_pos h.r_pos s
  have h0 := h.ε_pos
  have hΞ : 0 < B.Ξ ^ D := Real.rpow_pos_of_pos (by linarith [h.two_le]) _
  have hx1 : Real.exp (-(2 * (t - s))) ≤ Real.exp (-(t - s)) := Real.exp_le_exp.2 (by linarith)
  have hx2 : Real.exp (-(B.α * (t - s))) ≤ Real.exp (-(t - s)) := Real.exp_le_exp.2 (by nlinarith [(alpha_bounds h0 h.ε_le).1])
  have hx0 := Real.exp_pos (-(t - s))
  have hε2 : B.ε ^ 2 ≤ B.ε := by nlinarith [h.eps_le]
  have hp0 : 0 < B.len s ^ B.α := Real.rpow_pos_of_pos hl _
  have hρ0 : 0 < B.len s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hl _
  have hq1 : ∑ x, |q x| ≤ B.Ξ ^ D * Real.exp (-(t - s)) := hq.trans (mul_le_mul_of_nonneg_left hx2 hΞ.le)
  have k1' : ∑ x, |B.op (B.symKer s t) x| ≤ 64 * (B.Ξ ^ D * Real.exp (-(t - s))) := k1.trans (by gcongr)
  have b1 (P : B.Fld) (hP : IsPeriodisation (twoPoint (criticalCutLaw B.ε B.g (B.len s) 0)) P) := (conv_sub_free (v := 0) h hsm hqe a2 hP hq1).1 k1'
  have b2 (P : B.Fld) (hP : IsPeriodisation (twoPoint (criticalCutLaw B.ε B.g (B.len s) 0)) P) := (conv_sub_free (u := 0) h hsm hqe' a2 hP hq').2 k2
  clear k1 k2 k1' hqe hqe' hq hq' hq1
  set p := B.len s ^ B.α with hp
  set ρ := B.len s ^ (-3 : ℝ) with hρ
  set M := B.Ξ ^ D
  set e := Real.exp (-(t - s))
  have hmono : E * p ≤ (E + 64 * (C ^ 2 + D * E)) * p := mul_le_mul_of_nonneg_right hF hp0.le
  refine ⟨a1.trans hF, a2.trans hmono, a3.trans hmono, a4.trans hmono, fun P hP => ⟨(a5' P hP).trans hmono, ?_, fun w => ?_⟩⟩
  · refine (b1 P hP).trans ?_
    calc 64 * (M * e) * (C ^ 2 * B.ε ^ 2 * p) + E * p * (64 * (D * B.ε) * (M * e)) ≤ 64 * (M * e) * (C ^ 2 * B.ε * p) + E * p * (64 * (D * B.ε) * (M * e)) := by gcongr
      _ = 64 * (C ^ 2 + D * E) * ((M * e) * B.ε * p) := by ring
      _ ≤ (E + 64 * (C ^ 2 + D * E)) * ((M * e) * B.ε * p) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE0.le) (by positivity)
      _ = _ := by ring
  · refine (b2 P hP w).trans ?_
    calc M * ρ * (C ^ 2 * B.ε ^ 2 * p) + E * p * (D * B.ε * ρ * M) ≤ M * ρ * (C ^ 2 * B.ε * p) + E * p * (D * B.ε * ρ * M) := by gcongr
      _ = (C ^ 2 + D * E) * ((M * ρ) * B.ε * p) := by ring
      _ ≤ (E + 64 * (C ^ 2 + D * E)) * ((M * ρ) * B.ε * p) := mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hD0 hE0, sq_nonneg C]) (by positivity)
      _ = _ := by ring

end Phi44Eps.Proofs.LongWave
