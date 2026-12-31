module

public import Phi44Eps.Proofs.S7.Bounds.Absolute
import Phi44Eps.Proofs.S7.Coupling.Probability
import Phi44Eps.Proofs.S7.Norms.Proof
import Phi44Eps.Proofs.S7.Start.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Bounds.Numbers

/-!
# The norm of `E_{4,R}`

Paper `paper/phi44eps.tex`, lines 2213–2222. `F_{4,R}` has total mass zero, so a test function may vanish at coinciding points. Then all terms of `F_{4,R}` are bounded in absolute value by `C g_R²`, with first
moments of `P_R`, `η_R` and `μ_{3,R}`. Lemma 7.10 and Lemma 7.9 give `‖E_{4,R}‖_Lip ≤ C g_R²`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

variable {r₀ θ : ℝ}

/-! ### Test functions on the lattice -/

theorem norm_scaled {R : ℝ} (hR : 0 < R) (x : Site) : ‖scaledSite R x‖ = R⁻¹ * siteNorm x := by
  rw [scaledSite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), siteNorm]

theorem scaled_add (R : ℝ) (x y : Site) : scaledSite R (x + y) = scaledSite R x + scaledSite R y := by
  rw [scaledSite, scaledSite, scaledSite, siteToSpace_add, smul_add]

/-- A measure with a finite Lipschitz norm has total mass zero. -/
theorem mass_eq_zero {m : ℕ} {R : ℝ} {w : (Fin m → Site) → ℝ} (h : lipNorm R w < ⊤) : shapeMass w = 0 := by
  by_contra h0
  set t : ℝ := ((lipNorm R w).toReal + 1) / shapeMass w with ht
  have h1 : IsLipschitzTest fun _ : Fin m → Space => t := ⟨fun _ _ => rfl, fun _ _ => by rw [sub_self, abs_zero]; exact sum_nonneg fun _ _ => norm_nonneg _⟩
  have h2 : ENNReal.ofReal (shapeIntegral R w fun _ => t) ≤ lipNorm R w :=
    le_iSup₂ (f := fun (f : (Fin m → Space) → ℝ) (_ : IsLipschitzTest f) => ENNReal.ofReal (shapeIntegral R w f)) _ h1
  have h3 : shapeIntegral R w (fun _ => t) = (lipNorm R w).toReal + 1 := by
    rw [shapeIntegral, tsum_mul_right, ht]
    exact mul_div_cancel₀ _ h0
  rw [h3, ENNReal.ofReal_le_iff_le_toReal h.ne] at h2
  linarith

/-! ### The forcing term -/

/-- The sum of `|F_{4,R}|` against a function `G`, which is bounded by a sum over the points. -/
private theorem forcing_sum {c ε : ℝ} {g : ℝ≥0∞} {lam R M : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M) (hp : IsFlowParam ε g lam) (hR : 0 < R) (hg : 0 < runningCoupling ε g lam R) (hL : LoopData c ε g lam R)
    (N : Site → ℝ≥0∞) (S : ℝ≥0∞) (hP : ∑' y, ENNReal.ofReal |profileWeight ε g lam R y| * N y ≤ S)
    (hη : ∑' y, ENNReal.ofReal |profileDefect ε g lam R y| * N y ≤ ENNReal.ofReal (c * runningCoupling ε g lam R) * S)
    {G : (Fin 4 → Site) → ℝ≥0∞} (hG : Shift G) (hGN : ∀ v, G v ≤ ∑ j, N (v j)) (i₀ : Fin 4)
    (hμ : ∑' y : Pin (some (some i₀) : Option (Option (Fin 4))), ENNReal.ofReal (shapeWeight ε g lam R y.1) * G (fun i => y.1 (some (some i))) ≤
      ENNReal.ofReal (M * runningCoupling ε g lam R ^ 2) * S) :
    ∑' x : Pin i₀, ENNReal.ofReal |quarticForcing ε g lam R x.1| * G x.1 ≤ ENNReal.ofReal ((120 * c + c * (c * M)) * runningCoupling ε g lam R ^ 2) * S := by
  set γ := runningCoupling ε g lam R with hγ
  have hc0 : 0 < c := one_pos.trans_le hc
  have hw0 (x : Option (Option (Fin 4)) → Site) : 0 ≤ shapeWeight ε g lam R x := shapeWeight_nonneg (n := 3) hp hR (by norm_num) (by simp) x
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  have hC0 (x : Fin 4 → Site) : 0 ≤ contactShape R (shapeWeight ε g lam R) x := tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (hK0 _)) (hw0 _)
  let q (l : Fin 4) : Fin 4 → Site → ℝ := Function.update (fun _ => profileWeight ε g lam R) l (profileDefect ε g lam R)
  have hstar : ∑' x : Pin i₀, ENNReal.ofReal |(quarticTree ε g lam R x.1 : ℝ)| * G x.1 ≤ 4 * S := by
    refine (tsum_star_le (fun _ => profileWeight ε g lam R) hG i₀).trans ((ENNReal.tsum_le_tsum fun v => mul_le_mul' le_rfl (hGN v)).trans ?_)
    refine (tsum_prod_norm_le (fun (_ : Fin 4) y => ENNReal.ofReal |profileWeight ε g lam R y|) N (fun _ => 1) S (fun _ => hL.profile_mass.le) fun _ => by rwa [one_mul]).trans_eq ?_
    rw [prod_const_one, one_mul]
    norm_num
  have hder (l : Fin 4) : ∑' x : Pin i₀, ENNReal.ofReal |starShape (q l) x.1| * G x.1 ≤ 4 * (ENNReal.ofReal (c * γ) * S) := by
    refine (tsum_star_le (q l) hG i₀).trans ((ENNReal.tsum_le_tsum fun v => mul_le_mul' le_rfl (hGN v)).trans ?_)
    refine (tsum_prod_norm_le (fun i y => ENNReal.ofReal |q l i y|) N (fun i => if i = l then ENNReal.ofReal (c * γ) else 1) S (fun i => ?_) fun i => ?_).trans_eq ?_
    · by_cases hi : i = l
      · subst hi
        simpa only [q, Function.update_self, ite_true] using hL.defect_mass
      · simpa only [q, Function.update_of_ne hi, ite_eq_right hi] using hL.profile_mass.le
    · by_cases hi : i = l
      · subst hi
        simpa only [q, Function.update_self, ite_true] using hη
      · simpa only [q, Function.update_of_ne hi, ite_eq_right hi, one_mul] using hP
    · rw [prod_ite_eq' univ l fun _ => ENNReal.ofReal (c * γ), ite_eq_left (mem_univ l)]
      norm_num
  have hcon := (tsum_contact_le hR.le hL.kernel_le hK0 hw0 G i₀).trans (mul_le_mul' le_rfl hμ)
  have hpt (x : Pin i₀) : ENNReal.ofReal |quarticForcing ε g lam R x.1| * G x.1 ≤
      ENNReal.ofReal (6 * γ * (c * γ)) * (ENNReal.ofReal |(quarticTree ε g lam R x.1 : ℝ)| * G x.1) + ENNReal.ofReal c * (ENNReal.ofReal (contactShape R (shapeWeight ε g lam R) x.1) * G x.1) +
        ENNReal.ofReal (6 * γ) * ∑ l, ENNReal.ofReal |starShape (q l) x.1| * G x.1 := by
    have e (a b c d e s t : ℝ≥0∞) : a * (b * t) + c * (d * t) + e * (s * t) = (a * b + c * d + e * s) * t := by ring
    rw [← sum_mul, e]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_sum_of_nonneg fun l _ => abs_nonneg _, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc0.le (hC0 _)), ← ENNReal.ofReal_add (add_nonneg (by positivity) (mul_nonneg hc0.le (hC0 _))) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_))
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hL.couplingLoop_nonneg)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.couplingLoop_le (by positivity)) (abs_nonneg _)
    · rw [abs_of_nonneg (mul_nonneg (div_nonneg hL.factor_nonneg zero_le_two) (hC0 _))]
      exact mul_le_mul_of_nonneg_right ((half_le_self hL.factor_nonneg).trans hL.factor_le) (hC0 _)
    · rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl hstar) (mul_le_mul' le_rfl hcon)) (mul_le_mul' le_rfl (sum_le_card_nsmul univ _ _ fun l _ => hder l))).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have h4' : ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4', h4]
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- The test function on the lattice, normalised at coinciding points. -/
private noncomputable def siteTest {m : ℕ} (R : ℝ) (f : (Fin m → Space) → ℝ) (x : Fin m → Site) : ℝ := f (fun i => scaledSite R (x i)) - f 0

private theorem siteTest_shift {R : ℝ} {f : (Fin 4 → Space) → ℝ} (hf : IsLipschitzTest f) : Shift (siteTest R f) := fun x c => by
  simp only [siteTest, scaled_add]
  rw [hf.1 (fun i => scaledSite R (x i)) (scaledSite R c)]

private theorem siteTest_le {R : ℝ} (hR : 0 < R) {f : (Fin 4 → Space) → ℝ} (hf : IsLipschitzTest f) (v : Fin 4 → Site) :
    ENNReal.ofReal |siteTest R f v| ≤ ∑ j, ENNReal.ofReal (R⁻¹ * siteNorm (v j)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (inv_nonneg.2 hR.le) (siteNorm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((hf.2 _ _).trans_eq (sum_congr rfl fun j _ => ?_))
  rw [Pi.zero_apply, sub_zero, norm_scaled hR]

/-- For total mass zero, the integral of `f` is bounded by the absolute sum against the normalised test function. -/
private theorem integral_le {m : ℕ} (hm : 0 < m) {R A : ℝ} {F : (Fin m → Site) → ℝ} {f : (Fin m → Space) → ℝ} (h0 : shapeMass F = 0)
    (hF : ∑' x : Pin (⟨0, hm⟩ : Fin m), ENNReal.ofReal |F x.1| ≠ ⊤) (hA : 0 ≤ A)
    (h : ∑' x : Pin (⟨0, hm⟩ : Fin m), ENNReal.ofReal |F x.1| * ENNReal.ofReal |siteTest R f x.1| ≤ ENNReal.ofReal A) : shapeIntegral R F f ≤ A := by
  have hFs := (summable_of_ofReal (fun x : Pin (⟨0, hm⟩ : Fin m) => abs_nonneg (F x.1)) hF le_rfl).1.of_abs
  simp only [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul] at h
  obtain ⟨hs1, hs2⟩ := summable_of_ofReal (fun x : Pin (⟨0, hm⟩ : Fin m) => abs_nonneg (F x.1 * siteTest R f x.1)) ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hA] at hs2
  have e1 : shapeIntegral R F f = ∑' x : Pin (⟨0, hm⟩ : Fin m), F x.1 * f fun i => scaledSite R (x.1 i) :=
    tsum_pinned hm fun x : Fin m → Site => F x * f fun i => scaledSite R (x i)
  have e2 : ∑' x : Pin (⟨0, hm⟩ : Fin m), F x.1 = 0 := (tsum_pinned hm F).symm.trans h0
  have h3 (x : Pin (⟨0, hm⟩ : Fin m)) : (F x.1 * f fun i => scaledSite R (x.1 i)) = F x.1 * siteTest R f x.1 + F x.1 * f 0 := by rw [siteTest]; ring
  rw [e1, tsum_congr h3, hs1.of_abs.tsum_add (hFs.mul_right _), tsum_mul_right, e2, zero_mul, add_zero]
  have h4 := norm_tsum_le_tsum_norm hs1.of_abs.norm
  simp only [Real.norm_eq_abs] at h4
  exact (le_abs_self _).trans (h4.trans hs2)

/-- The first moment of `μ_{3,R}` against a test function of the first four points. -/
private theorem contact_test {ε : ℝ} {g : ℝ≥0∞} {lam R M c : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hc : 1 ≤ c) (hb : OrderBound ε g lam R 3 1 (M * (R ^ 1 * runningCoupling ε g lam R ^ (3 - 1))))
    (hg : 0 < runningCoupling ε g lam R) {f : (Fin 4 → Space) → ℝ} (hf : IsLipschitzTest f) (i₀ : Fin 4) :
    ∑' y : Pin (some (some i₀) : Option (Option (Fin 4))), ENNReal.ofReal (shapeWeight ε g lam R y.1) * ENNReal.ofReal |siteTest R f fun i => y.1 (some (some i))| ≤
      ENNReal.ofReal (4 * M * runningCoupling ε g lam R ^ 2) * ENNReal.ofReal c := by
  have h2 (y : Pin (some (some i₀) : Option (Option (Fin 4)))) : ENNReal.ofReal (shapeWeight ε g lam R y.1) * ENNReal.ofReal |siteTest R f fun i => y.1 (some (some i))| ≤
      ENNReal.ofReal R⁻¹ * ∑ j : Fin 4, ENNReal.ofReal (shapeWeight ε g lam R y.1) * ENNReal.ofReal (siteNorm (y.1 (some (some j)) - y.1 (some (some i₀))) ^ 1) := by
    rw [← mul_sum, mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [← (siteTest_shift hf).sub (fun i => y.1 (some (some i))) (y.1 (some (some i₀)))]
    refine (siteTest_le hR hf _).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [pow_one, ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine (mul_le_mul' le_rfl (sum_le_card_nsmul univ _ _ fun j _ => hb _ (by simp) (some (some i₀)) (some (some j)) (some (some i₀)))).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, show ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 4 * M * runningCoupling ε g lam R ^ 2 * 1 := by rw [pow_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

private theorem scale_moment {R c : ℝ} (hR : 0 < R) (a : Site → ℝ≥0∞) {A : ℝ≥0∞} (h : ∑' y, a y * ENNReal.ofReal (siteNorm y) ≤ A * ENNReal.ofReal (c * R)) :
    ∑' y, a y * ENNReal.ofReal (R⁻¹ * siteNorm y) ≤ A * ENNReal.ofReal c := by
  have h2 (y : Site) : a y * ENNReal.ofReal (R⁻¹ * siteNorm y) = ENNReal.ofReal R⁻¹ * (a y * ENNReal.ofReal (siteNorm y)) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]; ring
  rw [tsum_congr h2, ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]
  congr 2
  field_simp

/-- `‖F_{4,R}‖_Lip ≤ C g_R²`. -/
theorem exists_quartic_forcing (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    lipNorm R (quarticForcing ε g lam R) ≤ ENNReal.ofReal (C * runningCoupling ε g lam R ^ 2) := by
  obtain ⟨c, hc, hdata⟩ := exists_loopData hθ h1
  obtain ⟨M₀, hM₀, hmass⟩ := exists_order_bound hθ h1 3 0
  obtain ⟨M₁, hM₁, hmom⟩ := exists_order_bound hθ h1 3 1
  have hc0 : 0 < c := one_pos.trans_le hc
  refine ⟨(120 * c + c * (c * (4 * M₁))) * c, by positivity, fun {ε g lam R₁} hh R hR => ?_⟩
  obtain ⟨hR1, hχ, -, -, hg, -⟩ := hh.at hθ h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hL := hdata hh R hR
  have hzero := mass_eq_zero (remainderNorms ε g lam R hh.param hR0 hχ).2.2.1
  -- the total variation is finite
  have hT := forcing_sum (M := M₀) hc hM₀.le hh.param hR0 hg hL (fun _ => 1) 1 (by simpa only [mul_one] using hL.profile_mass.le) (by simpa only [mul_one] using hL.defect_mass)
    (G := fun _ => 1) (fun _ _ => rfl) (fun v => by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num) ⟨0, by norm_num⟩ (by
      have h2 := hmass 3 (by norm_num) le_rfl hh R hR (Option (Option (Fin 4))) (by simp) (some (some ⟨0, by norm_num⟩)) none none
      rw [pairSum_zero, pow_zero, one_mul] at h2
      simpa only [mul_one] using h2)
  simp only [mul_one] at hT
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  have hS := forcing_sum (M := 4 * M₁) hc (by positivity) hh.param hR0 hg hL (fun y => ENNReal.ofReal (R⁻¹ * siteNorm y)) (ENNReal.ofReal c)
    (by simpa only [one_mul] using scale_moment hR0 (fun y => ENNReal.ofReal |profileWeight ε g lam R y|) (A := 1) (by simpa only [one_mul] using hL.profile_moment))
    (scale_moment hR0 _ hL.defect_moment) (G := fun v => ENNReal.ofReal |siteTest R f v|) (fun x c => by simp only [siteTest_shift hf x c]) (siteTest_le hR0 hf) ⟨0, by norm_num⟩
    (contact_test hR0 hM₁.le hc (hmom 3 (by norm_num) le_rfl hh R hR) hg hf _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hS
  refine (integral_le (by norm_num) hzero (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT) (by positivity) hS).trans_eq ?_
  ring

/-! ### The remainder -/

/-- The remainders at the fixed length `r₀`, from Lemma 7.5. -/
theorem exists_remainder_start (h1 : 1 ≤ r₀) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}, IsFlowParam ε g lam → cutSusceptibility ε g lam r₀ < ⊤ →
    |runningMass ε g lam r₀ - 1| ≤ 1 / 10 → (lipNorm r₀ (quarticRemainder ε g lam r₀ : (Fin 4 → Site) → ℝ)).toReal ≤ K * runningCoupling ε g lam r₀ ^ 2 ∧
      (blNorm r₀ (sexticRemainder ε g lam r₀)).toReal ≤ K * runningCoupling ε g lam r₀ ^ 3 := by
  obtain ⟨c, hc, C, hC⟩ := fixedLengthBounds r₀ h1 1 le_rfl
  refine ⟨|C| * c⁻¹ ^ 2 + |C| * c⁻¹ ^ 3, by positivity, fun {ε g lam} hp hχ hy => ?_⟩
  obtain ⟨hg, -, -, h4, h6⟩ := hC ε g lam hp hχ hy
  have hm0 : 0 ≤ (min g 1).toReal := ENNReal.toReal_nonneg
  have h3 : (min g 1).toReal ≤ c⁻¹ * runningCoupling ε g lam r₀ := by rwa [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  have hγ : 0 ≤ runningCoupling ε g lam r₀ := (mul_nonneg hc.le hm0).trans hg
  have h5 (k : ℕ) : C * (min g 1).toReal ^ k ≤ |C| * c⁻¹ ^ k * runningCoupling ε g lam r₀ ^ k :=
    (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hm0 h3 k) (pow_nonneg hm0 _) (abs_nonneg C)).trans_eq (by rw [mul_pow]; ring)
  have h7 (k : ℕ) : 0 ≤ |C| * c⁻¹ ^ k * runningCoupling ε g lam r₀ ^ k := by positivity
  constructor
  · refine (ENNReal.toReal_le_of_le_ofReal (h7 2) (h4.trans (ENNReal.ofReal_le_ofReal (h5 2)))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine (ENNReal.toReal_le_of_le_ofReal (h7 3) (h6.trans (ENNReal.ofReal_le_ofReal (h5 3)))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- `‖E_{4,R}‖_Lip ≤ C g_R²`. -/
theorem exists_quartic_remainder (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    lipNorm R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) ≤ ENNReal.ofReal (C * runningCoupling ε g lam R ^ 2) := by
  obtain ⟨b, hb, hF⟩ := exists_quartic_forcing hθ h1
  obtain ⟨K, hK, hstart⟩ := exists_remainder_start h1
  obtain ⟨C, hC, hcomp⟩ := exists_compare 2
  refine ⟨C * (K + 8 * b), by positivity, fun {ε g lam R₁} hh R hR => ?_⟩
  have hmem : r₀ ∈ Set.Icc r₀ R₁ := ⟨le_rfl, hR.1.trans hR.2⟩
  have hfin := (remainderNorms ε g lam R hh.param (one_pos.trans_le (h1.trans hR.1)) (hh.strip R hR).1).1
  refine (ENNReal.le_ofReal_iff_toReal_le hfin.ne (mul_nonneg (by positivity) (sq_nonneg _))).2 ?_
  refine hcomp hθ.le_one h1 hh (fun r => (lipNorm r (quarticRemainder ε g lam r : (Fin 4 → Site) → ℝ)).toReal) K b hK hb (fun t ht => ?_) (hstart hh.param (hh.strip r₀ hmem).1 (hh.strip r₀ hmem).2).1 R hR
  obtain ⟨ht1, hχ, -, -, hg, -, hρ0, hρ, -⟩ := hh.at hθ h1 ht
  have ht0 : 0 < t := one_pos.trans_le ht1
  obtain ⟨-, -, -, -, hcont, -, hder, -⟩ := remainderNorms ε g lam t hh.param ht0 hχ
  refine ⟨ENNReal.toReal_nonneg, hcont, upperRight_mono hder ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (ENNReal.toReal_le_of_le_ofReal (by positivity) (hF hh t ht))) (inv_nonneg.2 ht0.le)
  have hε := hh.param.2.1
  exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg

end Phi44Eps.Proofs.Present
