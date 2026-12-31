module

public import YMFlow.M456.Proofs.TheoremE.Lower
public import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Paper.Defs.S13Cube
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.Misc.Misc14

/-!
# Theorem E: the trial field `∂F/E‖∂F‖²` (13:447-451)

`cgm^D ≤ ⟨∂F,H∂F⟩/(E‖∂F‖²)²`, where Bochner's formula and `Hess H_m ≤ Cβ_m` give `⟨∂F,H∂F⟩ ≤ C`, and the second
and third moments of `F = ρ(U(p))` give `β_mE‖∂F‖² ≥ c`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.TheoremE

open YMFlow YMFlow.Lib.Haar YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ}

section Homogeneity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The energy is homogeneous of degree two. -/
theorem energy_scale {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ) {X : (ι → SU N) → (ι → Lie N)}
    (hX : HS.InFd μ X) (r : ℝ) : HS.energy μ (r • X) = ENNReal.ofReal (r ^ 2) * HS.energy μ X := by
  haveI := hμ.1
  obtain ⟨d⟩ := IsLaw.data hμ
  obtain ⟨-, -, ⟨g, hg⟩, ⟨G, hG, hG2⟩⟩ := id hX
  rw [energy_eq d hX hg hG hG2,
    energy_eq d (inFd_smul r hX) (isDiv_smul r hg) (isExt_smul r hG) (hG2.const_smul r),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun U => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, HS.twoNormSq, mul_pow, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The pairing of a gradient with itself. -/
theorem gradPair_self (F : (ι → SU N) → ℝ) (U : ι → SU N) :
    HS.gradPair F U (HS.grad F U) = HS.vNormSq (HS.grad F U) :=
  Finset.sum_congr rfl fun _ _ => real_inner_self_eq_norm_sq _

/-- **The trial field**: the least energy over `𝔡_S` is at most `⟨∂F,H∂F⟩/(E‖∂F‖²)²`. -/
theorem least_le_trial {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ) {F : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) {S : Set ι} (hX : HS.InFd μ (HS.grad F))
    (h0 : ∀ U e, e ∉ S → HS.grad F U e = 0)
    (hd : ∀ U U' : ι → SU N, (∀ e ∈ S, U e = U' e) → HS.grad F U = HS.grad F U') {En : ℝ}
    (hEn : HS.energy μ (HS.grad F) = ENNReal.ofReal En)
    (h1 : 0 < ∫ U, HS.vNormSq (HS.grad F U) ∂μ) :
    HS.leastEnergyIn μ F S ≤ ENNReal.ofReal (En / (∫ U, HS.vNormSq (HS.grad F U) ∂μ) ^ 2) := by
  set D := ∫ U, HS.vNormSq (HS.grad F U) ∂μ with hD
  obtain ⟨-, -, ⟨g, hg⟩, -⟩ := id hX
  have hgD : ∫ U, F U * g U ∂μ = D := by
    rw [← hg.2.2 F hF, hD]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => gradPair_self F U)
  have hone : ∫ U, F U * (D⁻¹ • g) U ∂μ = 1 := by
    have : (fun U => F U * (D⁻¹ • g) U) = fun U => D⁻¹ * (F U * g U) := funext fun U => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, integral_const_mul, hgD, inv_mul_cancel₀ h1.ne']
  have hz : ∀ (U : ι → SU N) (e : ι), e ∉ S → (D⁻¹ • HS.grad F) U e = 0 := fun U e he => by
    show D⁻¹ • HS.grad F U e = 0
    rw [h0 U e he, smul_zero]
  have hdd : ∀ U U' : ι → SU N, (∀ e ∈ S, U e = U' e) → (D⁻¹ • HS.grad F) U = (D⁻¹ • HS.grad F) U' :=
    fun U U' h => by
      show D⁻¹ • HS.grad F U = D⁻¹ • HS.grad F U'
      rw [hd U U' h]
  have hle : HS.leastEnergyIn μ F S ≤ HS.energy μ (D⁻¹ • HS.grad F) :=
    iInf₂_le (D⁻¹ • HS.grad F) ⟨inFd_smul _ hX, hz, hdd, D⁻¹ • g, isDiv_smul _ hg, hone⟩
  refine hle.trans ?_
  rw [energy_scale hμ hX, hEn, ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [inv_pow]; ring))

end Homogeneity

/-- The moments of a nonnegative function `a` with `E a² ≥ c`, `E a³ ≤ C`: `c²/C ≤ E a ≤ 1 + C`. -/
theorem moment_bounds {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ}
    (h0 : ∀ ω, 0 ≤ a ω) (h1 : Integrable a μ) (h2 : Integrable (fun ω => a ω ^ 2) μ)
    (h3 : Integrable (fun ω => a ω ^ 3) μ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hc2 : c ≤ ∫ ω, a ω ^ 2 ∂μ) (hC3 : ∫ ω, a ω ^ 3 ∂μ ≤ C) :
    c ^ 2 / C ≤ ∫ ω, a ω ∂μ ∧ ∫ ω, a ω ∂μ ≤ 1 + C := by
  constructor
  · set t := c / (2 * C) with ht
    have ht0 : 0 < t := by positivity
    have hp : ∀ ω, a ω ^ 2 ≤ t * a ω ^ 3 + 1 / (4 * t) * a ω := fun ω => by
      have e : t * a ω ^ 3 + 1 / (4 * t) * a ω - a ω ^ 2 = a ω * (t * a ω - 1 / 2) ^ 2 / t := by
        field_simp; ring
      have : 0 ≤ a ω * (t * a ω - 1 / 2) ^ 2 / t :=
        div_nonneg (mul_nonneg (h0 ω) (sq_nonneg _)) ht0.le
      linarith
    have hi : Integrable (fun ω => t * a ω ^ 3 + 1 / (4 * t) * a ω) μ :=
      (h3.const_mul t).add (h1.const_mul (1 / (4 * t)))
    have h := integral_mono h2 hi hp
    rw [integral_lin h3 h1] at h
    have h4 : t * ∫ ω, a ω ^ 3 ∂μ ≤ c / 2 :=
      (mul_le_mul_of_nonneg_left hC3 ht0.le).trans (le_of_eq (by rw [ht]; field_simp))
    have h5 : c / 2 ≤ 1 / (4 * t) * ∫ ω, a ω ∂μ := by linarith
    have h6 : 1 / (4 * t) = C / (2 * c) := by rw [ht]; field_simp; norm_num
    rw [h6, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)] at h5
    rw [div_le_iff₀ hC]
    nlinarith
  · have hp : ∀ ω, a ω ≤ 1 + a ω ^ 3 := fun ω => by
      rcases le_total (a ω) 1 with h | h
      · linarith [pow_nonneg (h0 ω) 3]
      · linarith [le_self_pow₀ h (by norm_num : 3 ≠ 0)]
    have hi : Integrable (fun ω => 1 + a ω ^ 3) μ := (integrable_const 1).add h3
    have h := integral_mono h1 hi hp
    rw [integral_add (integrable_const _) h3] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    linarith

/-- **The Hessian of the energy at every level**: `Hess H_m(B,B) ≤ Cβ_m‖B‖²` (13:451). -/
theorem exists_hess_energy_le (K : Construction N ε) (hU : _root_.YMFlow.M2.CgmUpper.Stmt N ε K)
    (hC : _root_.YMFlow.M2.Composed.Stmt N ε K) : ∃ C T : ℝ, 0 < C ∧
      ∀ (Fl : Flow K) (m : ℕ) (hm : Fl.Def m), T ≤ Fl.βs m →
        ∀ (U : Field (Torus (Fl.side m)) (SU N)) (B : Field (Torus (Fl.side m)) (Lie N)),
          HS.vHess (Fl.energyAt m hm) U B ≤ C * Fl.βs m * HS.vNormSq B := by
  obtain ⟨P, hP, hPb⟩ := exists_plaq_bounds N
  refine ⟨24 * P + 2, 2 * (kappa N * Real.log K.b), by positivity, fun Fl m hm hT U B => ?_⟩
  have hβ : 3 ≤ Fl.βs m := YMFlow.Lib.Misc.three_le_beta hm
  have hB := Lib.Misc.vNormSq_nonneg B
  have hPB : 0 ≤ P * Fl.βs m * HS.vNormSq B := by positivity
  have hBB : 0 ≤ Fl.βs m * HS.vNormSq B := by positivity
  cases m with
  | zero =>
    refine (wilson_hess_le hP.le (fun p U B => (hPb _ p U).1 B) (by linarith : 0 ≤ Fl.βs 0) U B).trans ?_
    linarith
  | succ m =>
    have h1 := ((hC.1 Fl 0 (m + 1) hm (Nat.succ_pos m)).2.2 U B)
    have h2 : HS.vHess (Fl.energyAt (m + 1) hm) U B ≤ Fl.βs m * HS.vNormSq B := by
      refine le_trans (le_of_eq (h1.1.trans h1.2)) ?_
      exact (hU Fl m hm U B).2.2.2.2.2
    have h3 := (abs_le.1 (Fl.rough m hm)).1
    have hk : 0 ≤ kappa N * Real.log K.b := by
      have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
      exact mul_nonneg (by unfold kappa; positivity) (Real.log_nonneg hb)
    have h4 := mul_le_mul_of_nonneg_right K.ε_le hk
    have h5 : Fl.βs m ≤ 2 * Fl.βs (m + 1) := by
      rw [mul_assoc] at h3
      linarith
    refine h2.trans ((mul_le_mul_of_nonneg_right h5 hB).trans ?_)
    linarith

/-- The energy of the gradient of `F = ρ(U(p))` (Bochner's formula). -/
theorem energy_grad_le {L : ℕ+} {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {H : Field (Torus L) (SU N) → ℝ} (hB : _root_.YMFlow.M2.HSForm.Bochner N) (hH : HS.IsSmooth H)
    (hμ : μ = (HS.haar (Link (Torus L)) N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U)))) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (p : Plaq (Torus L))
    (h1 : ∀ U, _root_.YMFlow.M2.HSForm.covDerivSq (HS.grad (rhoP (N := N) p)) U ≤ P)
    (h2 : ∀ U, HS.vHess H U (HS.grad (rhoP p) U) ≤ Q * HS.vNormSq (HS.grad (rhoP p) U)) :
    HS.InFd μ (HS.grad (rhoP (N := N) p)) ∧ ∃ En : ℝ,
      HS.energy μ (HS.grad (rhoP (N := N) p)) = ENNReal.ofReal En ∧
      En ≤ P + (Q + (N : ℝ) ^ 2 / 2) * ∫ U, HS.vNormSq (HS.grad (rhoP p) U) ∂μ := by
  have hs : HS.IsSmooth (rhoP (N := N) p) := isSmooth_rho_hol p
  obtain ⟨hIn, hEn⟩ := hB (Link (Torus L)) μ H hH inferInstance hμ (HS.grad (rhoP p)) fun a => by
    rw [show (fun U => inner ℝ (HS.grad (rhoP p) U a.1) (lieBasis N a.2)) = vD (rhoP p) a from
      funext fun U => cmp_grad hs U a]
    exact isSmooth_vD hs a
  refine ⟨hIn, _, hEn, ?_⟩
  have hi : Integrable (fun U => HS.vNormSq (HS.grad (rhoP (N := N) p) U)) μ := integrable_vNormSq hIn.2.1
  have hr : Integrable (fun U => P + (Q + (N : ℝ) ^ 2 / 2) * HS.vNormSq (HS.grad (rhoP (N := N) p) U)) μ :=
    (integrable_const P).add (hi.const_mul _)
  have e : ∫ U, (P + (Q + (N : ℝ) ^ 2 / 2) * HS.vNormSq (HS.grad (rhoP (N := N) p) U)) ∂μ =
      P + (Q + (N : ℝ) ^ 2 / 2) * ∫ U, HS.vNormSq (HS.grad (rhoP p) U) ∂μ := by
    rw [integral_add (integrable_const P) (hi.const_mul _), integral_const_mul]
    simp
  rw [← e]
  by_cases hl : Integrable (fun U => _root_.YMFlow.M2.HSForm.covDerivSq (HS.grad (rhoP (N := N) p)) U +
      HS.vHess H U (HS.grad (rhoP p) U) + (N : ℝ) ^ 2 / 2 * HS.vNormSq (HS.grad (rhoP p) U)) μ
  · refine integral_mono hl hr fun U => ?_
    show _ ≤ P + (Q + (N : ℝ) ^ 2 / 2) * HS.vNormSq (HS.grad (rhoP p) U)
    linarith [h1 U, h2 U]
  · rw [integral_undef hl]
    refine integral_nonneg fun U => ?_
    have := Lib.Misc.vNormSq_nonneg (HS.grad (rhoP (N := N) p) U)
    positivity

/-- **The lower bound of `‖𝖷_{F,R}‖²`** (13:447-451): if `β_m³E F³ ≤ C₃` and `β_m²E F² ≥ c₂`, then
`cgm^D = n⁻¹` implies `β_m²n ≥ c`. -/
theorem exists_dir_bound (K : Construction N ε) (hU : _root_.YMFlow.M2.CgmUpper.Stmt N ε K)
    (hC : _root_.YMFlow.M2.Composed.Stmt N ε K) (hB : _root_.YMFlow.M2.HSForm.Stmt N) {C₃ c₂ : ℝ}
    (hC₃ : 0 < C₃) (hc₂ : 0 < c₂) : ∃ c T : ℝ, 0 < c ∧
      ∀ (Fl : Flow K) (m : ℕ) (hm : Fl.Def m), T ≤ Fl.βs m → HS.IsLaw (Fl.law m hm) →
        ∀ S : Set (Link (Torus (Fl.side m))), InFdOn (Fl.law m hm) S (gradField plaqRho) →
          ∫ U, (Fl.βs m * plaqRho U) ^ 3 ∂(Fl.law m hm) ≤ C₃ →
          c₂ ≤ ∫ U, (Fl.βs m * plaqRho U) ^ 2 ∂(Fl.law m hm) →
          ∀ n : ℝ, 0 < n → leastEnergyIn (Fl.law m hm) plaqRho S = ENNReal.ofReal n⁻¹ →
            c ≤ Fl.βs m ^ 2 * n := by
  obtain ⟨P, hP, hPb⟩ := exists_plaq_bounds N
  obtain ⟨Q, T₀, hQ, hHe⟩ := exists_hess_energy_le K hU hC
  obtain ⟨K', hK', hlow⟩ := exists_grad_lower (N := N) (by have := K.two_le_N; omega)
  set d : ℝ := 1 / 4 * (c₂ ^ 2 / C₃) with hd
  set E₀ : ℝ := P + (Q + (N : ℝ) ^ 2 / 2) * (P * (1 + C₃)) with hE₀
  have hd0 : 0 < d := by positivity
  have hE0 : 0 < E₀ := by positivity
  refine ⟨d ^ 2 / E₀, max T₀ (K' * C₃ / d), by positivity,
    fun Fl m hm hT hL S hS h3 h2 n hn hleast => ?_⟩
  haveI := hL.1
  set μ := Fl.law m hm
  set α := Fl.βs m
  set p := plaq0 (Fl.side m)
  have hα : 3 ≤ α := YMFlow.Lib.Misc.three_le_beta hm
  have hα0 : 0 < α := by linarith
  have hs : HS.IsSmooth (rhoP (N := N) p) := isSmooth_rho_hol p
  have hcont : Continuous (rhoP (N := N) p) := IsSmooth.continuous hs
  have hint : ∀ {f : Field (Torus (Fl.side m)) (SU N) → ℝ}, Continuous f → Integrable f μ := fun hf =>
    memLp_one_iff_integrable.1 (memLp_of_continuous hf μ 1)
  have hρ0 : ∀ U, 0 ≤ rhoP (N := N) p U := fun U => (YMFlow.rho_mem_Icc (hol U p)).1
  obtain ⟨hm1, hm2⟩ := moment_bounds (μ := μ) (a := fun U => α * rhoP p U)
    (fun U => mul_nonneg hα0.le (hρ0 U)) (hint (continuous_const.mul hcont))
    (hint ((continuous_const.mul hcont).pow 2)) (hint ((continuous_const.mul hcont).pow 3)) hc₂ hC₃ h2 h3
  rw [integral_const_mul] at hm1 hm2
  have hgc : Integrable (fun U => HS.vNormSq (HS.grad (rhoP (N := N) p) U)) μ :=
    integrable_vNormSq (memLp_of_continuous (continuous_grad hs) μ 2)
  set D := ∫ U, HS.vNormSq (HS.grad (rhoP (N := N) p) U) ∂μ with hDdef
  -- the two bounds of `αD`
  have hDu : α * D ≤ P * (1 + C₃) := by
    have h := integral_mono hgc ((hint hcont).const_mul P) fun U => (hPb _ p U).2.1
    rw [integral_const_mul] at h
    calc α * D ≤ α * (P * ∫ U, rhoP p U ∂μ) := mul_le_mul_of_nonneg_left h hα0.le
      _ = P * (α * ∫ U, rhoP p U ∂μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm2 hP.le
  have hDl : d ≤ α * D := by
    have hi3 : Integrable (fun U => rhoP (N := N) p U ^ 3) μ := hint (hcont.pow 3)
    have hi : Integrable (fun U => HS.vNormSq (HS.grad (rhoP (N := N) p) U) + K' * rhoP p U ^ 3) μ :=
      hgc.add (hi3.const_mul K')
    have h := integral_mono ((hint hcont).const_mul (1 / 2)) hi
      fun U => hlow (Fl.side m) (by have := YMFlow.Lib.Misc.side_ge_four Fl m; omega) p U
    rw [integral_add hgc (hi3.const_mul K'), integral_const_mul, integral_const_mul] at h
    have e3 : ∫ U, (α * rhoP p U) ^ 3 ∂μ = α ^ 3 * ∫ U, rhoP p U ^ 3 ∂μ := by
      simp only [mul_pow]; rw [integral_const_mul]
    have h3' : α ^ 3 * ∫ U, rhoP p U ^ 3 ∂μ ≤ C₃ := e3 ▸ h3
    have hT2 : K' * C₃ ≤ α * d := (div_le_iff₀ hd0).1 ((le_max_right _ _).trans hT)
    have h5 : α * (K' * ∫ U, rhoP p U ^ 3 ∂μ) ≤ d := by
      have h6 : α * (K' * ∫ U, rhoP p U ^ 3 ∂μ) * α ^ 2 ≤ d * α ^ 2 := by
        calc _ = K' * (α ^ 3 * ∫ U, rhoP p U ^ 3 ∂μ) := by ring
          _ ≤ K' * C₃ := mul_le_mul_of_nonneg_left h3' hK'.le
          _ ≤ d * α := by linarith
          _ ≤ d * α ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hd0.le
      exact le_of_mul_le_mul_right h6 (by positivity)
    have h7 := mul_le_mul_of_nonneg_left h hα0.le
    rw [mul_add] at h7
    have h8 : 2 * d ≤ α * (1 / 2 * ∫ U, rhoP p U ∂μ) := by
      rw [hd]; linarith
    linarith
  have hD0 : 0 < D := (mul_pos_iff_of_pos_left hα0).1 (hd0.trans_le hDl)
  obtain ⟨hIn, En, hEn, hEnle⟩ := energy_grad_le hB.2.2.2.2.2.1 (isSmooth_energyAt Fl m hm) (law_eq Fl m hm)
    hP.le (mul_nonneg hQ.le hα0.le) p (fun U => (hPb _ p U).2.2)
    (fun U => hHe Fl m hm ((le_max_left _ _).trans hT) U _)
  have hEnE : En ≤ E₀ := by
    refine hEnle.trans ?_
    have h1 : (Q * α + (N : ℝ) ^ 2 / 2) * D ≤ (Q + (N : ℝ) ^ 2 / 2) * (α * D) := by
      have : 0 ≤ (N : ℝ) ^ 2 / 2 * D * (α - 1) := by
        have : 0 ≤ α - 1 := by linarith
        positivity
      nlinarith
    rw [hE₀]
    have := mul_le_mul_of_nonneg_left hDu (by positivity : 0 ≤ Q + (N : ℝ) ^ 2 / 2)
    linarith
  have hle := least_le_trial hL hs (S := S) hIn hS.2.1 hS.2.2 hEn hD0
  have hle2 : ENNReal.ofReal n⁻¹ ≤ ENNReal.ofReal (En / D ^ 2) := by rw [← hleast]; exact hle
  have hn' : 0 < n⁻¹ := inv_pos.2 hn
  have hle3 : n⁻¹ ≤ En / D ^ 2 := by
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hle2 with h | h
    · exact h
    · exact absurd h (not_le.2 hn')
  rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hn] at hle3
  rw [div_le_iff₀ hE0]
  calc d ^ 2 ≤ (α * D) ^ 2 := pow_le_pow_left₀ hd0.le hDl 2
    _ = α ^ 2 * D ^ 2 := by ring
    _ ≤ α ^ 2 * (n * E₀) := mul_le_mul_of_nonneg_left
        (hle3.trans (mul_le_mul_of_nonneg_left hEnE hn.le)) (by positivity)
    _ = _ := by ring

end YMFlow.M456.Proofs.TheoremE
