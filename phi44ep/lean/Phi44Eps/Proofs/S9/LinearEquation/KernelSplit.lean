module

public import Phi44Eps.Proofs.S9.LinearEquation.KernelSize
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The error of the kernel as a sum of products

Paper `paper/phi44eps.tex`, lines 3167 and 3276–3281. To bound `∑_{z,z'} E(z-z') Φ(δ_z,δ_{z'})` for a bilinear functional `Φ` that is known on unit probes only, the kernel `E` must be a sum of products `A_y(z) B_y(z')` over the sites `y`.
For the difference `K_M(z-z') - k_M(z-z')` of the heat kernels of `ℤ³` and `ℝ³` this comes from the semigroup property at the length `m = M/√2`. On `ℤ³` it is exact. On `ℝ³`, `∑_y k_m(z-y) k_m(z'-y) = θ k_M(z-z')`, where the factor `θ` depends only on the
parities of `z-z'`, and `|θ-1| ≤ C M^{-2}`. The functions `A_y`, `B_y` decay exponentially around `y`, and the prefactor is `C M^{-8}` (`exists_kernel_split`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.LinearEq

/-- `E(z,z') = κ ∑_y A_y(z) B_y(z')` with `|A_y|, |B_y| ≤ e^{-|·-y|/M}`. -/
@[expose] def IsProductSum (M κ : ℝ) (E : Site → Site → ℝ) : Prop :=
  ∃ A B : Site → Site → ℝ, (∀ y z, |A y z| ≤ siteDecay M (z - y)) ∧ (∀ y z, |B y z| ≤ siteDecay M (z - y)) ∧ ∀ z z', HasSum (fun y => κ * (A y z * B y z')) (E z z')

/-- The heat kernel of `ℤ³` minus the one of `ℝ³`. -/
@[expose] noncomputable def heatError (M : ℝ) (x : Site) : ℝ := smoothingKernel M x - siteHeat M x

variable {M m κ : ℝ}

private theorem isProductSum_of {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : κ = a * b) {A B : Site → Site → ℝ} (hA : ∀ y z, |A y z| ≤ a * siteDecay M (z - y)) (hB : ∀ y z, |B y z| ≤ b * siteDecay M (z - y))
    {E : Site → Site → ℝ} (h : ∀ z z', HasSum (fun y => A y z * B y z') (E z z')) : IsProductSum M κ E := by
  refine ⟨fun y z => a⁻¹ * A y z, fun y z => b⁻¹ * B y z, fun y z => ?_, fun y z => ?_, fun z z' => ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha]
    exact hA y z
  · rw [abs_mul, abs_of_pos (inv_pos.2 hb), inv_mul_le_iff₀ hb]
    exact hB y z
  · refine (h z z').congr_fun fun y => ?_
    rw [hκ]
    field_simp

private theorem isProductSum_mono {κ' : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ κ') {E : Site → Site → ℝ} (hE : IsProductSum M κ E) : IsProductSum M κ' E := by
  obtain ⟨A, B, hA, hB, hs⟩ := hE
  rcases hκ.eq_or_lt with h0 | h0
  · refine ⟨fun _ _ => 0, B, fun y z => by simpa using (siteDecay_pos M _).le, hB, fun z z' => ?_⟩
    have h1 := hs z z'
    simp only [← h0, zero_mul] at h1
    simpa using h1
  · have hκ' := h0.trans_le h
    refine ⟨fun y z => κ / κ' * A y z, B, fun y z => ?_, hB, fun z z' => (hs z z').congr_fun fun y => ?_⟩
    · rw [abs_mul, abs_of_pos (div_pos h0 hκ')]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hκ').2 h)).trans (hA y z)
    · field_simp

/-! ### Summability -/

private theorem summable_decay (hM : 1 ≤ M) (x : Site) : Summable fun y => siteDecay M (x - y) := by
  obtain ⟨C, -, h⟩ := exists_site_sum one_pos
  refine summable_of_sum_le (c := C * M ^ 3) (fun y => (siteDecay_pos _ _).le) fun F => (sum_le_sum fun y _ => le_of_eq ?_).trans (h M hM (scaledSite M x) F)
  have h1 : scaledSite M y - scaledSite M x = -scaledSite M (x - y) := by
    ext i
    simp [scaledSite, siteToSpace]
    ring
  rw [h1, norm_neg, one_mul, LocalLimit.norm_scaledSite (by linarith), siteDecay]

private theorem exists_decay_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∑' y, siteDecay M y ≤ C * M ^ 3 := by
  obtain ⟨C, hC, h⟩ := exists_site_sum one_pos
  refine ⟨C, hC, fun M hM => Real.tsum_le_of_sum_le (fun y => (siteDecay_pos _ _).le) fun F => (sum_le_sum fun y _ => le_of_eq ?_).trans (h M hM 0 F)⟩
  rw [sub_zero, one_mul, LocalLimit.norm_scaledSite (by linarith), siteDecay]

private theorem decay_le_one (hM : 0 < M) (x : Site) : siteDecay M x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (norm_nonneg _) hM.le))

private theorem summable_prod (hM : 1 ≤ M) {a b : ℝ} {f g : Site → ℝ} (hf : ∀ y, |f y| ≤ a * siteDecay M y) (hg : ∀ y, |g y| ≤ b * siteDecay M y) (z z' : Site) : Summable fun y => f (z - y) * g (z' - y) := by
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hg 0)) (siteDecay_pos _ _)
  refine Summable.of_norm_bounded ((summable_decay hM z).mul_left (a * b)) fun y => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul (hf _) ((hg _).trans (mul_le_of_le_one_right hb (decay_le_one (by linarith) _))) (abs_nonneg _) ((abs_nonneg _).trans (hf _))).trans_eq ?_
  ring

/-! ### The semigroup property -/

private theorem lattice_semigroup (hm : 2 * m ^ 2 = M ^ 2) (z z' : Site) : HasSum (fun y => smoothingKernel m (z - y) * smoothingKernel m (z' - y)) (smoothingKernel M (z - z')) := by
  have h := Kernels.hasSum_heatKernel_mul (s := m ^ 2) (t := m ^ 2) (sq_nonneg m) (z - z')
  rw [show m ^ 2 + m ^ 2 = M ^ 2 by linarith] at h
  refine ((Equiv.subRight z').hasSum_iff.2 h).congr_fun fun y => ?_
  simp only [Function.comp_apply, Equiv.subRight_apply]
  change _ = smoothingKernel m (y - z') * smoothingKernel m (z - z' - (y - z'))
  rw [← FlowRunning.smoothingKernel_neg m (y - z'), neg_sub, sub_sub_sub_cancel_right, mul_comm]

private theorem heat_exchange (hM : 0 < M) (hm : 2 * m ^ 2 = M ^ 2) {a b a' b' : Site} (h : a + b = a' + b') :
    siteHeat m a * siteHeat m b * siteHeat M (a' - b') = siteHeat m a' * siteHeat m b' * siteHeat M (a - b) := by
  have hm0 : 0 < m ^ 2 := by nlinarith [pow_pos hM 2]
  have key (a b : Site) : (siteNorm a ^ 2 + siteNorm b ^ 2) / (4 * m ^ 2) = (siteNorm (a + b) ^ 2 + siteNorm (a - b) ^ 2) / (4 * M ^ 2) := by
    have h1 : siteToSpace (a + b) = siteToSpace a + siteToSpace b := by
      ext i
      simp [siteToSpace]
    have h2 : siteToSpace (a - b) = siteToSpace a - siteToSpace b := by
      ext i
      simp [siteToSpace]
    have h3 := parallelogram_law_with_norm ℝ (siteToSpace a) (siteToSpace b)
    rw [siteNorm, siteNorm, siteNorm, siteNorm, h1, h2, ← hm]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-4 * m ^ 2) * h3
  have e (a b c : Site) : siteHeat m a * siteHeat m b * siteHeat M c =
      (4 * Real.pi * m ^ 2) ^ (-(3 / 2) : ℝ) * (4 * Real.pi * m ^ 2) ^ (-(3 / 2) : ℝ) * (4 * Real.pi * M ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (-((siteNorm a ^ 2 + siteNorm b ^ 2) / (4 * m ^ 2) + siteNorm c ^ 2 / (4 * M ^ 2))) := by
    rw [neg_add, add_div, neg_add, Real.exp_add, Real.exp_add]
    simp only [siteHeat, spaceHeatKernel, siteNorm]
    ring
  rw [e, e, key a b, key a' b', h]
  congr 3
  ring

/-- `∑_y k_m(z-y) k_m(z'-y)`. -/
private noncomputable def heatSum (m : ℝ) (z z' : Site) : ℝ := ∑' y, siteHeat m (z - y) * siteHeat m (z' - y)

/-- The parities of a site, in `{0,1}`. -/
private def parity (x : Site) : Site := fun i => x i % 2

private theorem heatSum_parity (hM : 0 < M) (hm : 2 * m ^ 2 = M ^ 2) (z z' : Site) : heatSum m z z' * siteHeat M (parity (z - z')) = heatSum m (parity (z - z')) 0 * siteHeat M (z - z') := by
  set d := parity (z - z') with hd
  obtain ⟨e, he⟩ : ∃ e : Site, z + z' - d = 2 * e := by
    refine ⟨fun i => (z i + z' i - d i) / 2, ?_⟩
    funext i
    have h1 : d i = (z i - z' i) % 2 := rfl
    have h2 : (z i + z' i - d i) % 2 = 0 := by omega
    change z i + z' i - d i = 2 * ((z i + z' i - d i) / 2)
    omega
  rw [heatSum, heatSum, ← tsum_mul_right, ← tsum_mul_right, ← (Equiv.subRight e).tsum_eq fun y => siteHeat m (d - y) * siteHeat m (0 - y) * siteHeat M (z - z')]
  refine tsum_congr fun y => ?_
  have h := heat_exchange (M := M) hM hm (a := z - y) (b := z' - y) (a' := d - (y - e)) (b' := 0 - (y - e)) (by linear_combination he)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_zero] at h
  exact h

/-! ### The factor `θ` -/

private theorem exists_half_size : ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℝ, 2 ≤ M → ∃ m : ℝ, 1 ≤ m ∧ 2 * m ^ 2 = M ^ 2 ∧ ∀ x : Site, |smoothingKernel m x| ≤ L * M⁻¹ ^ 3 * siteDecay M x ∧ |siteHeat m x| ≤ L * M⁻¹ ^ 3 * siteDecay M x ∧
    |heatError m x| ≤ L * M⁻¹ ^ 5 * siteDecay M x := by
  obtain ⟨L, hL, h⟩ := exists_kernel_size
  refine ⟨8 * L, by linarith, fun M hM => ?_⟩
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hM0 : 0 < M := by linarith
  have hm1 : 1 ≤ M / √2 := by
    rw [le_div_iff₀ h0]
    linarith
  have hm0 : 0 < M / √2 := by linarith
  have h1s : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hmM : M / √2 ≤ M := div_le_self hM0.le h1s
  have hi : 0 < M⁻¹ := inv_pos.2 hM0
  have hinv : (M / √2)⁻¹ ≤ 3 / 2 * M⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h3 hi.le
  have p3 : (M / √2)⁻¹ ^ 3 ≤ 8 * M⁻¹ ^ 3 := (pow_le_pow_left₀ (by positivity) hinv 3).trans (by rw [mul_pow]; gcongr; norm_num)
  have p5 : (M / √2)⁻¹ ^ 5 ≤ 8 * M⁻¹ ^ 5 := (pow_le_pow_left₀ (by positivity) hinv 5).trans (by rw [mul_pow]; gcongr; norm_num)
  refine ⟨M / √2, hm1, by rw [div_pow, h2]; ring, fun x => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h _ hm1 x
  have hd := siteDecay_mono hm0 hmM x
  have hd0 := siteDecay_pos (M / √2) x
  have e3 : L * (M / √2)⁻¹ ^ 3 * siteDecay (M / √2) x ≤ 8 * L * M⁻¹ ^ 3 * siteDecay M x := by
    calc _ ≤ L * (8 * M⁻¹ ^ 3) * siteDecay M x := by gcongr
      _ = _ := by ring
  have e5 : L * (M / √2)⁻¹ ^ 5 * siteDecay (M / √2) x ≤ 8 * L * M⁻¹ ^ 5 * siteDecay M x := by
    calc _ ≤ L * (8 * M⁻¹ ^ 5) * siteDecay M x := by gcongr
      _ = _ := by ring
  exact ⟨k1.trans e3, k2.trans e3, k3.trans e5⟩

private theorem exists_heat_lower : ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, 1 ≤ M → ∀ z : Site, c * M⁻¹ ^ 3 ≤ siteHeat M (parity z) := by
  refine ⟨(4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-1), by positivity, fun M hM z => ?_⟩
  have hM0 : 0 < M := by linarith
  have h1 := LocalLimit.scale_spaceHeatKernel hM0 (parity z)
  have h2 : siteNorm (parity z) ^ 2 ≤ 4 := by
    rw [siteNorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h3 (i : Fin 3) : ‖siteToSpace (parity z) i‖ ^ 2 ≤ 1 := by
      have h4 : siteToSpace (parity z) i = ((z i % 2 : ℤ) : ℝ) := rfl
      rw [h4]
      rcases Int.emod_two_eq_zero_or_one (z i) with h5 | h5 <;> simp [h5]
    linarith [h3 0, h3 1, h3 2]
  have h3 : ‖scaledSite M (parity z)‖ ^ 2 ≤ 4 := by
    rw [LocalLimit.norm_scaledSite hM0, div_pow]
    exact (div_le_self (sq_nonneg _) (one_le_pow₀ hM)).trans h2
  have h4 : (4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-1) ≤ M ^ 3 * siteHeat M (parity z) := by
    rw [siteHeat, h1, spaceHeatKernel, one_pow, mul_one, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    linarith
  calc _ ≤ M ^ 3 * siteHeat M (parity z) * M⁻¹ ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = siteHeat M (parity z) := by field_simp

private theorem split_eq (f f' g g' : ℝ) : f * f' - g * g' = (f - g) * f' + g * (f' - g') := by ring

/-- The two products from the semigroup property. -/
private theorem hasSum_difference (hM : 1 ≤ M) (hm : 2 * m ^ 2 = M ^ 2) {L : ℝ} (h : ∀ x : Site, |smoothingKernel m x| ≤ L * M⁻¹ ^ 3 * siteDecay M x ∧ |siteHeat m x| ≤ L * M⁻¹ ^ 3 * siteDecay M x ∧ |heatError m x| ≤ L * M⁻¹ ^ 5 * siteDecay M x) (z z' : Site) :
    smoothingKernel M (z - z') - heatSum m z z' = (∑' y, heatError m (z - y) * smoothingKernel m (z' - y)) + ∑' y, siteHeat m (z - y) * heatError m (z' - y) := by
  have h1 := summable_prod hM (fun x => (h x).2.2) (fun x => (h x).1) z z'
  have h2 := summable_prod hM (fun x => (h x).2.1) (fun x => (h x).2.2) z z'
  have h3 := summable_prod hM (fun x => (h x).2.1) (fun x => (h x).2.1) z z'
  rw [← h1.tsum_add h2, heatSum, ← (lattice_semigroup hm z z').tsum_eq, ← (lattice_semigroup hm z z').summable.tsum_sub h3]
  exact tsum_congr fun y => split_eq _ _ _ _

private theorem exists_factor : ∃ (L D M₀ : ℝ), 1 ≤ L ∧ 0 < D ∧ 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∃ (m : ℝ) (δ : Site → ℝ), 2 * m ^ 2 = M ^ 2 ∧
    (∀ x : Site, |smoothingKernel m x| ≤ L * M⁻¹ ^ 3 * siteDecay M x ∧ |siteHeat m x| ≤ L * M⁻¹ ^ 3 * siteDecay M x ∧ |heatError m x| ≤ L * M⁻¹ ^ 5 * siteDecay M x) ∧
    (∀ d, |δ (parity d)| ≤ D * M⁻¹ ^ 2) ∧ ∀ z z', heatSum m z z' - siteHeat M (z - z') = δ (parity (z - z')) * heatSum m z z' := by
  obtain ⟨L, hL, h⟩ := exists_half_size
  obtain ⟨L', hL', h'⟩ := exists_kernel_size
  obtain ⟨S, hS, hs⟩ := exists_decay_sum
  obtain ⟨c, hc, hl⟩ := exists_heat_lower
  let B : ℝ := 2 * L ^ 2 * S + L'
  have hB : 0 < B := by positivity
  let D : ℝ := 2 * (B / c)
  have hD : 0 < D := by positivity
  refine ⟨L, D, max 2 D, hL, hD, le_max_left _ _, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hi : 0 < M⁻¹ := inv_pos.2 hM0
  obtain ⟨m, hm1, hm, hx⟩ := h M hM2
  have hsmall : D * M⁻¹ ^ 2 ≤ 1 := by
    have h1 : D * M⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hM0]
      exact (le_max_right _ _).trans hM
    calc D * M⁻¹ ^ 2 = D * M⁻¹ * M⁻¹ := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 (inv_le_one_of_one_le₀ hM1) hi.le (by norm_num)
      _ = 1 := by norm_num
  -- the sum at a site
  have hsum (d : Site) : |heatSum m d 0 - siteHeat M d| ≤ B * M⁻¹ ^ 5 := by
    have h1 := hasSum_difference hM1 hm hx d 0
    rw [sub_zero] at h1
    have h2 : Summable fun y => siteDecay M y := by simpa [siteDecay_neg] using summable_decay hM1 0
    have hterm {f g : Site → ℝ} {a b : ℝ} (ha : ∀ x, |f x| ≤ a * siteDecay M x) (hb : ∀ x, |g x| ≤ b * siteDecay M x) (hab : a * b = L ^ 2 * M⁻¹ ^ 8) : |∑' y, f (d - y) * g (0 - y)| ≤ L ^ 2 * S * M⁻¹ ^ 5 := by
      have ha0 : 0 ≤ a := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ha 0)) (siteDecay_pos _ _)
      have h3 (y : Site) : ‖f (d - y) * g (0 - y)‖ ≤ L ^ 2 * M⁻¹ ^ 8 * siteDecay M y := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, zero_sub]
        have h4 := hb (-y)
        rw [siteDecay_neg] at h4
        refine (mul_le_mul ((ha _).trans (mul_le_of_le_one_right ha0 (decay_le_one hM0 _))) h4 (abs_nonneg _) ha0).trans_eq ?_
        rw [← hab]
        ring
      have h5 := tsum_of_norm_bounded (h2.hasSum.mul_left (L ^ 2 * M⁻¹ ^ 8)) h3
      rw [Real.norm_eq_abs] at h5
      refine h5.trans ((mul_le_mul_of_nonneg_left (hs M hM1) (by positivity)).trans_eq ?_)
      field_simp
    have h6 := hterm (fun x => (hx x).2.2) (fun x => (hx x).1) (by ring)
    have h7 := hterm (fun x => (hx x).2.1) (fun x => (hx x).2.2) (by ring)
    have h8 : |smoothingKernel M d - siteHeat M d| ≤ L' * M⁻¹ ^ 5 := (h' M hM1 d).2.2.trans (mul_le_of_le_one_right (by positivity) (decay_le_one hM0 _))
    have h9 : heatSum m d 0 - siteHeat M d = (smoothingKernel M d - siteHeat M d) - ((∑' y, heatError m (d - y) * smoothingKernel m (0 - y)) + ∑' y, siteHeat m (d - y) * heatError m (0 - y)) := by
      rw [← h1]
      ring
    rw [h9]
    refine (abs_sub _ _).trans ?_
    have h10 := abs_add_le (∑' y, heatError m (d - y) * smoothingKernel m (0 - y)) (∑' y, siteHeat m (d - y) * heatError m (0 - y))
    simp only [B]
    linarith
  refine ⟨m, fun d => 1 - siteHeat M d / heatSum m d 0, hm, hx, fun d => ?_, fun z z' => ?_⟩
  all_goals
    have hlow (d : Site) : 0 < siteHeat M (parity d) ∧ |heatSum m (parity d) 0 - siteHeat M (parity d)| ≤ D * M⁻¹ ^ 2 / 2 * siteHeat M (parity d) := by
      have h1 := hl M hM1 d
      refine ⟨lt_of_lt_of_le (by positivity) h1, (hsum _).trans ?_⟩
      calc B * M⁻¹ ^ 5 = D * M⁻¹ ^ 2 / 2 * (c * M⁻¹ ^ 3) := by
            simp only [D]
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hhalf (d : Site) : siteHeat M (parity d) ≤ 2 * heatSum m (parity d) 0 := by
      obtain ⟨h1, h2⟩ := hlow d
      have h3 := (abs_le.1 h2).1
      nlinarith
  · obtain ⟨h1, h2⟩ := hlow d
    have h3 := hhalf d
    have h4 : 0 < heatSum m (parity d) 0 := by linarith
    dsimp only
    rw [one_sub_div h4.ne', abs_div, abs_of_pos h4, div_le_iff₀ h4]
    refine h2.trans ?_
    have h5 : 0 ≤ D * M⁻¹ ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h5]
  · have h4 : 0 < heatSum m (parity (z - z')) 0 := by linarith [hhalf (z - z'), (hlow (z - z')).1]
    have h5 := heatSum_parity hM0 hm z z'
    dsimp only
    have h6 : siteHeat M (z - z') = siteHeat M (parity (z - z')) / heatSum m (parity (z - z')) 0 * heatSum m z z' := by
      rw [div_mul_eq_mul_div, eq_div_iff h4.ne']
      linarith
    rw [sub_mul, one_mul, ← h6]

/-! ### The decomposition -/

/-- The site with the parities `s`. -/
private def lift (s : Fin 3 → Fin 2) : Site := fun i => ((s i).val : ℤ)

private theorem sum_parity (z : Site) (F : Site → ℝ) : ∑ s : Fin 3 → Fin 2, (if parity z = lift s then F (lift s) else 0) = F (parity z) := by
  have h1 (i : Fin 3) : (z i % 2).toNat < 2 := by omega
  have h2 : parity z = lift fun i => ⟨(z i % 2).toNat, h1 i⟩ := by
    funext i
    change z i % 2 = (((z i % 2).toNat : ℕ) : ℤ)
    omega
  rw [sum_eq_single fun i => ⟨(z i % 2).toNat, h1 i⟩]
  · rw [← h2, ite_eq_left rfl]
  · intro s _ hs
    refine ite_eq_right fun h => hs ?_
    funext i
    have h3 : ((s i).val : ℤ) = (((z i % 2).toNat : ℕ) : ℤ) := congrFun (h.symm.trans h2) i
    exact Fin.ext (by exact_mod_cast h3)
  · exact fun h => (h (mem_univ _)).elim

/-- **The error of the kernel as a sum of products.** -/
theorem exists_kernel_split : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∃ E : Option (Option (Fin 3 → Fin 2)) → Site → Site → ℝ, (∀ τ, IsProductSum M (C * M⁻¹ ^ 8) (E τ)) ∧ ∀ z z', heatError M (z - z') = ∑ τ, E τ z z' := by
  obtain ⟨L, D, M₀, hL, hD, hM₀, h⟩ := exists_factor
  obtain ⟨L', hL', h'⟩ := exists_kernel_size
  refine ⟨L ^ 2 + L ^ 2 * D + L' * M₀ ^ 3, by positivity, fun M hM => ?_⟩
  have hM0 : 0 < M := by linarith
  have hi : 0 < M⁻¹ := inv_pos.2 hM0
  have hL0 : 0 < L := by linarith
  have hL0' : 0 < L' := by linarith
  have hM00 : 0 < M₀ := by linarith
  rcases le_total M₀ M with hc | hc
  · obtain ⟨m, δ, hm, hx, hδ, hf⟩ := h M hc
    let E : Option (Option (Fin 3 → Fin 2)) → Site → Site → ℝ
      | none => fun z z' => ∑' y, heatError m (z - y) * smoothingKernel m (z' - y)
      | some none => fun z z' => ∑' y, siteHeat m (z - y) * heatError m (z' - y)
      | some (some s) => fun z z' => ∑' y, (if parity z = lift s then siteHeat m (z - y) else 0) * (δ (parity (lift s - z')) * siteHeat m (z' - y))
    refine ⟨E, fun τ => ?_, fun z z' => ?_⟩
    · have e8 : 0 ≤ M⁻¹ ^ 8 := by positivity
      match τ with
      | none =>
        refine isProductSum_mono (κ := L ^ 2 * M⁻¹ ^ 8) (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith [mul_pos (pow_pos hL0 2) hD, mul_pos hL0' (pow_pos hM00 3)]) e8) ?_
        exact isProductSum_of (a := L * M⁻¹ ^ 5) (b := L * M⁻¹ ^ 3) (by positivity) (by positivity) (by ring) (A := fun y z => heatError m (z - y)) (B := fun y z => smoothingKernel m (z - y))
          (fun y z => (hx _).2.2) (fun y z => (hx _).1) fun z z' => (summable_prod hM (fun x => (hx x).2.2) (fun x => (hx x).1) z z').hasSum
      | some none =>
        refine isProductSum_mono (κ := L ^ 2 * M⁻¹ ^ 8) (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith [mul_pos (pow_pos hL0 2) hD, mul_pos hL0' (pow_pos hM00 3)]) e8) ?_
        exact isProductSum_of (a := L * M⁻¹ ^ 3) (b := L * M⁻¹ ^ 5) (by positivity) (by positivity) (by ring) (A := fun y z => siteHeat m (z - y)) (B := fun y z => heatError m (z - y))
          (fun y z => (hx _).2.1) (fun y z => (hx _).2.2) fun z z' => (summable_prod hM (fun x => (hx x).2.1) (fun x => (hx x).2.2) z z').hasSum
      | some (some s) =>
        refine isProductSum_mono (κ := L ^ 2 * D * M⁻¹ ^ 8) (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hL0 2, mul_pos hL0' (pow_pos hM00 3)]) e8) ?_
        refine isProductSum_of (a := L * M⁻¹ ^ 3) (b := D * M⁻¹ ^ 2 * (L * M⁻¹ ^ 3)) (by positivity) (by positivity) (by ring) (A := fun y z => if parity z = lift s then siteHeat m (z - y) else 0)
          (B := fun y z => δ (parity (lift s - z)) * siteHeat m (z - y)) (fun y z => ?_) (fun y z => ?_) fun z z' => ?_
        · split_ifs
          · exact (hx _).2.1
          · rw [abs_zero]
            exact mul_nonneg (by positivity) (siteDecay_pos _ _).le
        · rw [abs_mul, mul_assoc (D * M⁻¹ ^ 2)]
          exact mul_le_mul (hδ _) (hx _).2.1 (abs_nonneg _) (by positivity)
        · refine Summable.hasSum ?_
          have h1 := (summable_prod hM (fun x => (hx x).2.1) (fun x => (hx x).2.1) z z').mul_left ((if parity z = lift s then 1 else 0) * δ (parity (lift s - z')))
          refine h1.congr fun y => ?_
          split_ifs <;> ring
    · rw [Fintype.sum_option, Fintype.sum_option]
      have h1 := hasSum_difference hM hm hx z z'
      have h2 (s : Fin 3 → Fin 2) : E (some (some s)) z z' = if parity z = lift s then δ (parity (lift s - z')) * heatSum m z z' else 0 := by
        simp only [E, heatSum]
        split_ifs with hs
        · rw [← tsum_mul_left]
          exact tsum_congr fun y => by ring
        · simp
      simp only [h2]
      rw [sum_parity z fun x => δ (parity (x - z')) * heatSum m z z']
      have h3 : parity (parity z - z') = parity (z - z') := by
        funext i
        change (z i % 2 - z' i) % 2 = (z i - z' i) % 2
        omega
      rw [h3, ← hf, heatError, ← add_assoc]
      change _ = (∑' y, heatError m (z - y) * smoothingKernel m (z' - y)) + (∑' y, siteHeat m (z - y) * heatError m (z' - y)) + _
      rw [← h1]
      ring
  · let E : Option (Option (Fin 3 → Fin 2)) → Site → Site → ℝ
      | none => fun z z' => heatError M (z - z')
      | some _ => fun _ _ => 0
    have hκ : L' * M⁻¹ ^ 5 ≤ (L ^ 2 + L ^ 2 * D + L' * M₀ ^ 3) * M⁻¹ ^ 8 := by
      have h1 : L' * M⁻¹ ^ 5 = L' * M ^ 3 * M⁻¹ ^ 8 := by field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h2 : L' * M ^ 3 ≤ L' * M₀ ^ 3 := by gcongr
      nlinarith [pow_pos hL0 2, mul_pos (pow_pos hL0 2) hD]
    refine ⟨E, fun τ => ?_, fun z z' => ?_⟩
    · match τ with
      | none =>
        refine isProductSum_mono (by positivity) hκ ?_
        refine isProductSum_of (a := 1) (b := L' * M⁻¹ ^ 5) one_pos (by positivity) (by ring) (A := fun y z => if y = z then 1 else 0) (B := fun y z => heatError M (y - z)) (fun y z => ?_) (fun y z => ?_) fun z z' => ?_
        · split_ifs with hy
          · have h0 : siteToSpace 0 = 0 := by
              ext i
              simp [siteToSpace]
            rw [hy, sub_self, siteDecay, siteNorm, h0, norm_zero, zero_div, neg_zero, Real.exp_zero, abs_one, one_mul]
          · rw [abs_zero, one_mul]
            exact (siteDecay_pos _ _).le
        · rw [← siteDecay_neg, neg_sub]
          exact (h' M hM _).2.2
        · have h1 := hasSum_single (f := fun y => (if y = z then (1 : ℝ) else 0) * heatError M (y - z')) z fun y hy => by simp [hy]
          simpa using h1
      | some _ => exact ⟨fun _ _ => 0, fun _ _ => 0, fun y z => by simpa using (siteDecay_pos M _).le, fun y z => by simpa using (siteDecay_pos M _).le, fun z z' => by simp [E]⟩
    · rw [Fintype.sum_option]
      simp [E]

end Phi44Eps.Proofs.LinearEq
