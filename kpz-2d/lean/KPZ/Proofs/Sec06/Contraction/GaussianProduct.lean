module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Sec06.Contraction.Gaussian
import KPZ.Proofs.Sec06.Contraction.Product
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral

/-! Weighted estimates of product Gaussian expectations, in normalized units
(the proof of Lemma 6.5). -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Contraction

@[expose] public def gaussianTest {n : ℕ} (v : ℝ) (m : Fin n → Plane)
    (f : (Fin n → Plane) → ℝ) : ℝ :=
  ∫ X, (∏ i, heatKernel v (X i - m i)) * f X

private theorem heat_mass {v : ℝ} (hv : 0 < v) (m : Plane) :
    Integrable (fun x => heatKernel v (x-m)) ∧ ∫ x, heatKernel v (x-m) = 1 := by
  let g := fun x : Plane => heatKernel v (x-m)
  have he : (∫⁻ x, ENNReal.ofReal (g x)) = 1 := by
    simpa only [g, sub_eq_add_neg] using
      (lintegral_add_right_eq_self (μ := volume) (fun x : Plane => ENNReal.ofReal (heatKernel v x))
        (-m)).trans (resolvent_lintegral_heatKernel hv)
  have hg : Measurable g := resolvent_measurable_heatKernel.comp
    (measurable_const.prodMk (measurable_id.sub_const _))
  have hs (x : Plane) : 0 ≤ g x := resolvent_heatKernel_nonneg hv.le _
  have hi := integrable_toReal_of_lintegral_ne_top hg.ennreal_ofReal.aemeasurable
    (by rw [he]; exact ENNReal.one_ne_top)
  simp_rw [fun x => ENNReal.toReal_ofReal (hs x)] at hi
  refine ⟨hi, ?_⟩
  change (∫ x, g x) = 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hs) hg.aestronglyMeasurable,
    he, ENNReal.toReal_one]

private theorem weighted_heat_center {v : ℝ} (hv : 1/2 ≤ v) (hv₁ : v ≤ 1) (x : Plane) :
    (1+‖x‖) * heatKernel v x ≤ 32 * heatKernel 4 x := by
  have hv₀ : 0 < v := by linarith only [hv]
  have hc : (2 * Real.pi * v)⁻¹ ≤ 8 * (2 * Real.pi * 4)⁻¹ := by
    calc
      _ ≤ (2 * Real.pi * (1/2))⁻¹ := inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left hv (by positivity))
      _ = _ := by ring
  have hex : Real.exp (-‖x‖^2 / (2*v)) ≤ Real.exp (-‖x‖^2 / 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hv₁])
  have hw : 1 + ‖x‖ ≤ 4 * Real.exp (3*‖x‖^2/8) := by
    have hh := Real.add_one_le_exp (3*‖x‖^2/8)
    nlinarith only [hh, sq_nonneg (‖x‖ - 1)]
  have he : Real.exp (3*‖x‖^2/8) * Real.exp (-‖x‖^2/2) =
      Real.exp (-‖x‖^2 / (2*4)) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (1+‖x‖) * ((8 * (2 * Real.pi * 4)⁻¹) * Real.exp (-‖x‖^2/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hc hex (Real.exp_pos _).le (by positivity)) (by positivity)
    _ ≤ (4 * Real.exp (3*‖x‖^2/8)) * ((8 * (2 * Real.pi * 4)⁻¹) * Real.exp (-‖x‖^2/2)) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by
      change _ = 32 * ((2 * Real.pi * 4)⁻¹ * Real.exp (-‖x‖^2 / (2*4)))
      rw [← he]
      ring

private theorem heat_norm_bound {v : ℝ} (hv : 1/2 ≤ v) (hv₁ : v ≤ 1) (m : Plane) :
    Integrable (fun x => ‖x‖ * heatKernel v (x-m)) ∧
      ∫ x, ‖x‖ * heatKernel v (x-m) ≤ 32 + ‖m‖ := by
  have hv₀ : 0 < v := by linarith only [hv]
  have hdom (x : Plane) : ‖x‖ * heatKernel v (x-m) ≤
      32 * heatKernel 4 (x-m) + ‖m‖ * heatKernel v (x-m) := by
    have ht : ‖x‖ ≤ ‖x-m‖+‖m‖ := by simpa only [sub_add_cancel] using norm_add_le (x-m) m
    have h := weighted_heat_center hv hv₁ (x-m)
    have hp := resolvent_heatKernel_nonneg hv₀.le (x-m)
    nlinarith only [h, mul_le_mul_of_nonneg_right ht hp, hp]
  obtain ⟨h4i,h4m⟩ := heat_mass (by norm_num : (0 : ℝ) < 4) m
  obtain ⟨hvi,hvm⟩ := heat_mass hv₀ m
  have hI := (h4i.const_mul 32).add (hvi.const_mul ‖m‖)
  have hm : Measurable (fun x : Plane => ‖x‖ * heatKernel v (x-m)) := by unfold heatKernel; fun_prop
  have hi := hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (resolvent_heatKernel_nonneg hv₀.le _))]
    exact hdom x)
  refine ⟨hi, (integral_mono hi hI hdom).trans_eq ?_⟩
  change (∫ x, 32 * heatKernel 4 (x-m) + ‖m‖ * heatKernel v (x-m)) = _
  rw [integral_add (h4i.const_mul 32) (hvi.const_mul ‖m‖), integral_const_mul,
    integral_const_mul, h4m, hvm, mul_one, mul_one]

private abbrev P {n : ℕ} (v : ℝ) (m X : Fin n → Plane) := ∏ i, heatKernel v (X i - m i)
private abbrev W {n : ℕ} (X : Fin n → Plane) := 1 + ∑ i, ‖X i‖

private theorem weighted_product_mass {n : ℕ} {v : ℝ} (hv : 1/2 ≤ v) (hv₁ : v ≤ 1)
    (m : Fin n → Plane) :
    Integrable (fun X => P v m X * W X) ∧
      ∫ X, P v m X * W X ≤ 1 + 32*n + ∑ i, ‖m i‖ := by
  classical
  have hv₀ : 0 < v := by linarith only [hv]
  let g (i : Fin n) (x : Plane) := heatKernel v (x-m i)
  have hi (i : Fin n) : Integrable (g i) := (heat_mass hv₀ _).1
  have hg (i : Fin n) : ∫ x, g i x = 1 := (heat_mass hv₀ _).2
  have hP : Integrable (P v m) := Integrable.fintype_prod hi
  have hPm : ∫ X, P v m X = 1 := by
    change (∫ X : Fin n → Plane, ∏ i, g i (X i)) = 1
    rw [integral_fintype_prod_volume_eq_prod g]
    simp only [hg, Finset.prod_const_one]
  let H (i j : Fin n) (x : Plane) := if j = i then ‖x‖ * g j x else g j x
  have hH (i j : Fin n) : Integrable (H i j) := by
    by_cases h : j = i
    · simpa only [H, ite_eq_left h] using (heat_norm_bound hv hv₁ (m j)).1
    · simpa only [H, ite_eq_right h] using hi j
  have hEq (i : Fin n) (X : Fin n → Plane) : P v m X * ‖X i‖ = ∏ j, H i j (X j) := by
    change (∏ j, g j (X j)) * ‖X i‖ = _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => H i j (X j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => g j (X j)) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, H i j (X j)) =
        ∏ j ∈ Finset.univ.erase i, g j (X j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [H, ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [he]
    simp only [H, ite_eq_left rfl]
    ring
  have hPi (i : Fin n) : Integrable (fun X => P v m X * ‖X i‖) := by
    simp_rw [hEq i]
    exact Integrable.fintype_prod (hH i)
  have hPiM (i : Fin n) : ∫ X, P v m X * ‖X i‖ ≤ 32 + ‖m i‖ := by
    simp_rw [hEq i]
    rw [integral_fintype_prod_volume_eq_prod (H i),
      ← Finset.mul_prod_erase Finset.univ (fun j => ∫ x, H i j x) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, ∫ x, H i j x) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp only [H, ite_eq_right (Finset.ne_of_mem_erase hj), hg]
    rw [he, mul_one]
    simpa only [H, ite_eq_left rfl] using (heat_norm_bound hv hv₁ (m i)).2
  have he (X : Fin n → Plane) : P v m X * W X = P v m X + ∑ i, P v m X * ‖X i‖ := by
    rw [mul_add, mul_one, Finset.mul_sum]
  simp_rw [he]
  have hSum := integrable_finsetSum Finset.univ fun i _ => hPi i
  refine ⟨hP.add hSum, ?_⟩
  rw [integral_add hP hSum, integral_finsetSum _ (fun i _ => hPi i), hPm]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hPiM i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith only [h]

private theorem weight_le_prod {n : ℕ} (X : Fin n → Plane) :
    W X ≤ ∏ i, (1+‖X i‖) := by
  classical
  change 1 + ∑ i ∈ Finset.univ, ‖X i‖ ≤ ∏ i ∈ Finset.univ, (1+‖X i‖)
  generalize (Finset.univ : Finset (Fin n)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    calc
      _ ≤ (1+‖X j‖)*(1+∑ i ∈ S, ‖X i‖) := by
        nlinarith only [mul_nonneg (norm_nonneg (X j)) (Finset.sum_nonneg
          (s := S) fun i _ => norm_nonneg (X i))]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

public theorem normalized_gaussian_comparison (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      (∀ f : (Fin n → Plane) → ℝ, Measurable f → (∀ X, |f X| ≤ 1 + ∑ i, ‖X i‖) →
        |gaussianTest 1 0 f| ≤ B) ∧
      ∀ v : ℝ, 1/2 ≤ v → v ≤ 1 → ∀ (m : Fin n → Plane) (f : (Fin n → Plane) → ℝ),
        Measurable f → (∀ X, |f X| ≤ 1 + ∑ i, ‖X i‖) →
        |gaussianTest v m f - gaussianTest 1 0 f| ≤ B * (∑ i, ‖m i‖ + (1-v)) := by
  let K := 8192 * Real.exp 1
  let D := 32 + 2*K
  let B := (3+64*(n : ℝ)) + (n+1)*D^n
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hweight {v : ℝ} (hv : 1/2 ≤ v) (hv₁ : v ≤ 1) (m : Fin n → Plane)
      {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hfb : ∀ X, |f X| ≤ W X) :
      Integrable (fun X => P v m X * f X) ∧
        |gaussianTest v m f| ≤ 1 + 32*n + ∑ i, ‖m i‖ := by
    have hv₀ : 0 < v := by linarith only [hv]
    have hP (X : Fin n → Plane) : 0 ≤ P v m X :=
      Finset.prod_nonneg fun _ _ => resolvent_heatKernel_nonneg hv₀.le _
    have h := weighted_product_mass hv hv₁ m
    have hm : Measurable (fun X => P v m X * f X) := by
      change Measurable (fun X => (∏ i, heatKernel v (X i - m i)) * f X)
      unfold heatKernel
      fun_prop
    have hle (X : Fin n → Plane) : ‖P v m X * f X‖ ≤ P v m X * W X := by
      rw [norm_mul, Real.norm_of_nonneg (hP X), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hfb X) (hP X)
    have hi := h.1.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    refine ⟨hi, ?_⟩
    rw [gaussianTest, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm h.1 hle).trans h.2)
  have hb₀ : 0 ≤ (n+1)*D^n := by positivity
  refine ⟨B,hB,?_,?_⟩
  · intro f hf hfb
    have h := (hweight (by norm_num) le_rfl 0 hf hfb).2
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero, add_zero] at h
    exact h.trans (by dsimp only [B]; linarith only [hb₀, Nat.cast_nonneg (α := ℝ) n])
  · intro v hv hv₁ m f hf hfb
    have hω : 0 ≤ 1-v := sub_nonneg.mpr hv₁
    have hv₀ : 0 < v := by linarith only [hv]
    let M := ∑ i, ‖m i‖
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
    by_cases hm : M ≤ 1
    · have hsmall (i : Fin n) : ‖m i‖ ≤ 1 :=
        (Finset.single_le_sum (f := fun i => ‖m i‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)).trans hm
      let g := fun x : Plane => D * heatKernel 4 x
      have hdom (X : Fin n → Plane) : ‖(P v m X - P 1 0 X) * f X‖ ≤
          ((n+1)*(M+(1-v))) * ∏ i, g (X i) := by
        let a := fun i => (1+‖X i‖) * heatKernel v (X i - m i)
        let b := fun i => (1+‖X i‖) * heatKernel 1 (X i)
        let d := fun i => ‖m i‖+(1-v)
        have hNN (i : Fin n) : 0 ≤ heatKernel 4 (X i) := resolvent_heatKernel_nonneg (by norm_num) _
        have hb (i : Fin n) : b i ≤ 32 * heatKernel 4 (X i) :=
          weighted_heat_center (by norm_num) le_rfl _
        have hdiff (i : Fin n) : |a i - b i| ≤ K * d i * heatKernel 4 (X i) := by
          simp only [a,b, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1+‖X i‖)]
          exact gaussian_density_difference hv hv₁ _ _ (hsmall i)
        have hD32 : 32 ≤ D := by dsimp only [D]; linarith only [hK]
        have hDK : K ≤ D := by dsimp only [D]; linarith only [hK]
        have hDprod (i : Fin n) : 0 ≤ d i := add_nonneg (norm_nonneg _) hω
        have hdu (i : Fin n) : d i ≤ 2 := by dsimp only [d]; linarith only [hsmall i, hv]
        have hh := abs_prod_sub_le Finset.univ a b (fun i => g (X i)) d
          (fun i _ => ⟨mul_nonneg (by positivity) (resolvent_heatKernel_nonneg hv₀.le _), by
            have hi := le_abs_self (a i-b i)
            have hh := mul_le_mul_of_nonneg_right (hdu i) hK
            have hh' := mul_le_mul_of_nonneg_right hh (hNN i)
            dsimp only [g,D]
            linarith only [hi, hdiff i, hb i, hh']⟩)
          (fun i _ => ⟨mul_nonneg (by positivity) (resolvent_heatKernel_nonneg zero_le_one _),
            (hb i).trans (mul_le_mul_of_nonneg_right hD32 (hNN i))⟩)
          (fun i _ => ⟨hDprod i, (hdiff i).trans (by
            change K*d i*heatKernel 4 (X i) ≤ d i*(D*heatKernel 4 (X i))
            calc
              _ = d i*(K*heatKernel 4 (X i)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDK (hNN i))
                (hDprod i))⟩)
        have he : |(∏ i, a i) - ∏ i, b i| =
            (∏ i, (1+‖X i‖)) * |P v m X - P 1 0 X| := by
          simp only [a,b,P, Finset.prod_mul_distrib, ← mul_sub, abs_mul, Pi.zero_apply, sub_zero]
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
        rw [he] at hh
        have hsum : ∑ i, d i ≤ (n+1)*(M+(1-v)) := by
          simp only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          change M + ↑n*(1-v) ≤ _
          nlinarith only [hω, hM, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hM]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm _ |f X|]
        exact ((mul_le_mul_of_nonneg_right ((hfb X).trans (weight_le_prod X)) (abs_nonneg _)).trans hh).trans
          (mul_le_mul_of_nonneg_right hsum (Finset.prod_nonneg fun i _ => mul_nonneg hD (hNN i)))
      have hgI : Integrable (fun X : Fin n → Plane => ∏ i, g (X i)) :=
        Integrable.fintype_prod fun _ => (heat_mass (by norm_num : (0 : ℝ) < 4) 0).1.congr
          (ae_of_all _ fun x => by simp only [sub_zero]) |>.const_mul D
      have hgM : (∫ X : Fin n → Plane, ∏ i, g (X i)) = D^n := by
        rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin n => g)]
        have hg1 : ∫ x, g x = D := by
          have h4 := (heat_mass (by norm_num : (0 : ℝ) < 4) 0).2
          simp only [sub_zero] at h4
          rw [show g = fun x => D * heatKernel 4 x from rfl, integral_const_mul, h4, mul_one]
        simp only [hg1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hI := (hweight hv hv₁ m hf hfb).1.sub (hweight (by norm_num) le_rfl 0 hf hfb).1
      have hI' : Integrable (fun X => (P v m X - P 1 0 X) * f X) := by
        exact hI.congr (ae_of_all _ fun X => (sub_mul (P v m X) (P 1 0 X) (f X)).symm)
      rw [gaussianTest, gaussianTest, ← integral_sub (hweight hv hv₁ m hf hfb).1
        (hweight (by norm_num) le_rfl 0 hf hfb).1]
      change |∫ X, P v m X * f X - P 1 0 X * f X| ≤ _
      simp_rw [← sub_mul]
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hI'.norm
        (hgI.const_mul ((n+1)*(M+(1-v)))) hdom).trans ?_)
      rw [integral_const_mul, hgM]
      have hc : (n+1)*D^n ≤ B := by dsimp only [B]; linarith only [Nat.cast_nonneg (α := ℝ) n]
      calc
        _ = ((n+1)*D^n)*(M+(1-v)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (add_nonneg hM hω)
    · have hm₁ : 1 ≤ M := le_of_lt (lt_of_not_ge hm)
      have hL := (hweight hv hv₁ m hf hfb).2
      have hR := (hweight (by norm_num) le_rfl 0 hf hfb).2
      simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero, add_zero] at hR
      refine (abs_sub _ _).trans ((add_le_add hL hR).trans ?_)
      change (1 + 32*n + M) + (1 + 32*n) ≤ B*(M+(1-v))
      have hc : 0 ≤ 2 + 64*(n : ℝ) := by positivity
      have htt := mul_le_mul_of_nonneg_left hm₁ hc
      have he := mul_nonneg hB.le hω
      have hh := mul_nonneg hb₀ hM
      dsimp only [B] at he ⊢
      nlinarith only [htt, he, hh]

end KPZ.Contraction
