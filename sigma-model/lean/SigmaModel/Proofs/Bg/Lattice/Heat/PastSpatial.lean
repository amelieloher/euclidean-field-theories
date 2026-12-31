module

public import SigmaModel.Proofs.Bg.Lattice.Heat.PlaneHeat

/-!
# Spatial estimates for the anchored heat profile

The first-moment bounds of L8148–L8153.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped Convolution

namespace SigmaModel.Bg.Heat

local notation "E" => Amb 2
local notation "K" => planeHeatKernel
local notation "S" => planeHeat
local notation:70 f:70 " ⋆ₘ " g:71 => convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

private theorem kernel_sqrt {t : ℝ} (ht : 0 < t) (x : E) :
    Real.sqrt (K t x) = Real.sqrt (16 * Real.pi * t) * K (2 * t) x := by
  have hp := Real.pi_pos
  refine (Real.sqrt_eq_iff_eq_sq (kernel_nonneg ht.le x)
    (mul_nonneg (Real.sqrt_nonneg _) (kernel_nonneg (by positivity) _))).2 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold planeHeatKernel
  rw [mul_pow, ← Real.exp_nat_mul]
  rw [← mul_assoc]
  have hc : (16 * Real.pi * t) * ((4 * Real.pi * (2 * t))⁻¹) ^ 2 =
      (4 * Real.pi * t)⁻¹ := by
    field_simp
    ring
  rw [hc]
  congr 2
  push_cast
  ring

private theorem kernel_affinity {t : ℝ} (ht : 0 < t) (y : E) :
    (∫ x, Real.sqrt (K t x) * Real.sqrt (K t (x - y))) =
      Real.exp (-‖y‖ ^ 2 / (16 * t)) := by
  have hp := Real.pi_pos
  simp_rw [kernel_sqrt ht, show ∀ x : E, K (2 * t) (x - y) = K (2 * t) (y - x) from
    fun x => by unfold planeHeatKernel; rw [norm_sub_rev]]
  simp_rw [mul_mul_mul_comm (Real.sqrt (16 * Real.pi * t)), ← sq,
    Real.sq_sqrt (by positivity : 0 ≤ 16 * Real.pi * t)]
  rw [integral_const_mul, ← convolution_mul, kernel_convolution
    (by positivity : 0 < 2 * t) (by positivity : 0 < 2 * t)]
  unfold planeHeatKernel
  rw [show 4 * Real.pi * (2 * t + 2 * t) = 16 * Real.pi * t by ring,
    show 4 * (2 * t + 2 * t) = 16 * t by ring, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

private theorem memLp_sqrt_kernel {t : ℝ} (ht : 0 < t) (y : E) :
    MemLp (fun x : E => Real.sqrt (K t (x - y))) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.comp ((kernel_space_continuous t).comp
      (continuous_id.sub continuous_const))).aestronglyMeasurable)).2 ?_
  change Integrable (fun x : E => Real.sqrt (K t (x - y)) ^ 2)
  simpa only [Real.sq_sqrt (kernel_nonneg ht.le _)] using
    (kernel_integrable ht).comp_sub_right y

private theorem kernel_translation {t : ℝ} (ht : 0 < t) (y : E) :
    (∫ x, |K t (x - y) - K t x|) ≤ ‖y‖ / Real.sqrt t := by
  let a : E → ℝ := fun x => Real.sqrt (K t (x - y))
  let b : E → ℝ := fun x => Real.sqrt (K t x)
  have ha : MemLp a 2 volume := memLp_sqrt_kernel ht y
  have hb : MemLp b 2 volume := by simpa only [sub_zero] using memLp_sqrt_kernel ht 0
  have ha' : ∀ x, a x ^ 2 = K t (x - y) := fun x => Real.sq_sqrt (kernel_nonneg ht.le _)
  have hb' : ∀ x, b x ^ 2 = K t x := fun x => Real.sq_sqrt (kernel_nonneg ht.le _)
  have hab : Integrable (fun x => a x * b x) := memLp_one_iff_integrable.mp (ha.mul hb)
  have hm (s : ℝ) :
      (∫ x, a x ^ 2 + b x ^ 2 + s * (a x * b x)) =
        2 + s * Real.exp (-‖y‖ ^ 2 / (16 * t)) := by
    have hsum : Integrable (fun x => a x ^ 2 + b x ^ 2) :=
      ha.integrable_sq.add hb.integrable_sq
    rw [integral_add hsum (hab.const_mul s),
      integral_add ha.integrable_sq hb.integrable_sq, integral_const_mul]
    simp_rw [ha', hb']
    rw [integral_sub_right_eq_self, kernel_integral ht]
    have h : (∫ x, a x * b x) = Real.exp (-‖y‖ ^ 2 / (16 * t)) := by
      simpa only [a, b, mul_comm] using kernel_affinity ht y
    rw [h]
    ring
  have hminus : (∫ x, |a x - b x| ^ 2) =
      2 - 2 * Real.exp (-‖y‖ ^ 2 / (16 * t)) := by
    rw [show (fun x => |a x - b x| ^ 2) =
      (fun x => a x ^ 2 + b x ^ 2 + (-2) * (a x * b x)) by
        ext x; rw [sq_abs]; ring, hm]
    ring
  have hplus : (∫ x, |a x + b x| ^ 2) =
      2 + 2 * Real.exp (-‖y‖ ^ 2 / (16 * t)) := by
    rw [show (fun x => |a x + b x| ^ 2) =
      (fun x => a x ^ 2 + b x ^ 2 + 2 * (a x * b x)) by
        ext x; rw [sq_abs]; ring, hm]
  have h₁ : (∫ x, |a x - b x| ^ 2) ≤ ‖y‖ ^ 2 / (8 * t) := by
    rw [hminus]
    have he := Real.add_one_le_exp (-‖y‖ ^ 2 / (16 * t))
    rw [show ‖y‖ ^ 2 / (8 * t) = -2 * (-‖y‖ ^ 2 / (16 * t)) by ring]
    linarith only [he]
  have h₂ : (∫ x, |a x + b x| ^ 2) ≤ 4 := by
    rw [hplus]
    have he : Real.exp (-‖y‖ ^ 2 / (16 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    linarith only [he]
  have hh := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (by simpa using ha.sub hb : MemLp (a - b) (ENNReal.ofReal 2) volume)
    (by simpa using ha.add hb : MemLp (a + b) (ENNReal.ofReal 2) volume)
  simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, Real.rpow_two,
    ← Real.sqrt_eq_rpow] at hh
  calc
    _ = ∫ x, |a x - b x| * |a x + b x| := by
      congr 1
      ext x
      rw [← abs_mul, ← ha', ← hb']
      congr 1
      ring
    _ ≤ _ := hh
    _ ≤ Real.sqrt (‖y‖ ^ 2 / (8 * t)) * Real.sqrt 4 := by
      gcongr
    _ ≤ ‖y‖ / Real.sqrt t := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      have h4 : Real.sqrt 4 ≤ Real.sqrt 8 := Real.sqrt_le_sqrt (by norm_num)
      have ht' := Real.sqrt_pos.2 ht
      calc
        _ = ‖y‖ / Real.sqrt t * (Real.sqrt 4 / Real.sqrt 8) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 h4)

private theorem heat_zero_mass {f : E → ℝ} (hf : Integrable f) (hzero : (∫ y, f y) = 0)
    (hm : Integrable (fun y => ‖y‖ * |f y|)) {t : ℝ} (ht : 0 < t) :
    (∫ x, |S t f x|) ≤ (∫ y, ‖y‖ * |f y|) / Real.sqrt t := by
  let F := fun z : E × E => f z.2 * (K t (z.1 - z.2) - K t z.1)
  have hi : Integrable F (volume.prod volume) := by
    have h₁ := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (kernel_integrable ht)
    have h₂ : Integrable (fun z : E × E => f z.2 * K t z.1) (volume.prod volume) := by
      simpa only [mul_comm] using (kernel_integrable ht).mul_prod hf
    exact (h₁.sub h₂).congr (Filter.Eventually.of_forall fun z => by
      change f z.2 * K t (z.1 - z.2) - f z.2 * K t z.1 = F z
      dsimp [F]
      rw [mul_sub])
  have he (x : E) : S t f x = ∫ y, F (x, y) := by
    rw [apply_pos ht]
    have h₁ : Integrable (fun y => f y * K t (x - y)) := by
      simpa only [mul_comm] using heat_integrand ht hf x
    change _ = ∫ y, f y * (K t (x - y) - K t x)
    simp_rw [mul_sub]
    rw [integral_sub h₁ (hf.mul_const (K t x)), integral_mul_const, hzero, zero_mul, sub_zero]
    simp only [mul_comm]
  have hbound (y : E) : (∫ x, |F (x, y)|) ≤ (Real.sqrt t)⁻¹ * (‖y‖ * |f y|) := by
    simp only [F, abs_mul, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (kernel_translation ht y) (abs_nonneg _)).trans_eq
      (by ring)
  simp_rw [he]
  calc
    _ ≤ ∫ x, ∫ y, |F (x, y)| := integral_mono hi.integral_prod_left.abs
      hi.abs.integral_prod_left fun _ => abs_integral_le_integral_abs
    _ = ∫ y, ∫ x, |F (x, y)| := integral_integral_swap hi.abs
    _ ≤ ∫ y, (Real.sqrt t)⁻¹ * (‖y‖ * |f y|) :=
      integral_mono hi.abs.integral_prod_right (hm.const_mul _) hbound
    _ = _ := by rw [integral_const_mul, div_eq_mul_inv, mul_comm]

private theorem kernel_time_difference {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (∫ x : E, |K (s + t) x - K s x|) ≤ 2 * t / (s + t) := by
  have hp : 0 < s + t := by positivity
  let q := s / (s + t)
  have hq : q ≤ 1 := (div_le_one hp).2 (by linarith)
  have hpoint (x : E) : q * K s x ≤ K (s + t) x := by
    unfold planeHeatKernel
    have hcoef : q * (4 * Real.pi * s)⁻¹ = (4 * Real.pi * (s + t))⁻¹ := by
      dsimp [q]
      field_simp [Real.pi_ne_zero]
    rw [← mul_assoc, hcoef]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have hx := sq_nonneg ‖x‖
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  have hlarge := kernel_integrable hp
  have hsmall := kernel_integrable hs
  calc
    _ ≤ ∫ x, (K (s + t) x - q * K s x) + (1 - q) * K s x := by
      apply integral_mono (hlarge.sub hsmall).abs
        ((hlarge.sub (hsmall.const_mul q)).add (hsmall.const_mul (1 - q)))
      intro x
      have he : K (s + t) x - K s x =
          (K (s + t) x - q * K s x) - (1 - q) * K s x := by ring
      change |K (s + t) x - K s x| ≤ K (s + t) x - q * K s x + (1 - q) * K s x
      rw [he]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (sub_nonneg.mpr (hpoint x)),
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq) (kernel_nonneg hs.le x))])
    _ = _ := by
      have hi : Integrable (fun x => K (s + t) x - q * K s x) :=
        hlarge.sub (hsmall.const_mul q)
      rw [integral_add hi (hsmall.const_mul (1 - q)),
        integral_sub hlarge (hsmall.const_mul q), integral_const_mul, integral_const_mul,
        kernel_integral hp, kernel_integral hs]
      dsimp [q]
      field_simp
      ring

private theorem heat_time_difference {f : E → ℝ} (hf : Integrable f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (∫ x, |S (s + t) f x - S s f x|) ≤ (∫ x, |f x|) * (2 * t / (s + t)) := by
  let k := K (s + t) - K s
  have he (x : E) : S (s + t) f x - S s f x = (f ⋆ₘ k) x := by
    have hp : 0 < s + t := by positivity
    rw [apply_pos hp, apply_pos hs, ← integral_sub (heat_integrand hp hf x)
      (heat_integrand hs hf x), convolution_mul]
    congr 1
    ext y
    change K (s + t) (x - y) * f y - K s (x - y) * f y =
      f y * (K (s + t) (x - y) - K s (x - y))
    ring
  simp_rw [he]
  refine (convolution_l1 ((kernel_integrable (by positivity)).sub (kernel_integrable hs))
    hf).2.trans ?_
  exact mul_le_mul_of_nonneg_left (kernel_time_difference hs ht)
    (integral_nonneg fun _ => abs_nonneg _)

theorem slice_l2 {f h : E → ℝ} (hf : Integrable f) (hh : Integrable h)
    (hf₂ : MemLp f 2 volume) (hh₂ : MemLp h 2 volume) (t u : ℝ) :
    MemLp (fun x => limitKernel h t f (u, x)) 2 volume ∧
      (∫ x, limitKernel h t f (u, x) ^ 2) ≤
        2 * ((∫ x, f x ^ 2) + (∫ x, f x) ^ 2 * (∫ x, h x ^ 2)) := by
  let F : E → ℝ := fun x => if u ≤ t then S (t - u) f x else 0
  let H : E → ℝ := fun x => if u ≤ 0 then S (-u) h x else 0
  let m := ∫ x, f x
  have hF : MemLp F 2 volume ∧ (∫ x, F x ^ 2) ≤ ∫ x, f x ^ 2 := by
    by_cases hu : u ≤ t
    · simpa only [F, ite_eq_left hu] using heat_l2 hf hf₂ (sub_nonneg.mpr hu)
    · simp only [F, ite_eq_right hu, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨MemLp.zero, integral_nonneg fun _ => sq_nonneg _⟩
  have hH : MemLp H 2 volume ∧ (∫ x, H x ^ 2) ≤ ∫ x, h x ^ 2 := by
    by_cases hu : u ≤ 0
    · simpa only [H, ite_eq_left hu] using heat_l2 hh hh₂ (neg_nonneg.mpr hu)
    · simp only [H, ite_eq_right hu, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨MemLp.zero, integral_nonneg fun _ => sq_nonneg _⟩
  have hm : MemLp (fun x => F x - m * H x) 2 volume := hF.1.sub (hH.1.const_mul m)
  refine ⟨hm, ?_⟩
  change (∫ x, (F x - m * H x) ^ 2) ≤ _
  calc
    _ ≤ ∫ x, 2 * (F x ^ 2 + m ^ 2 * H x ^ 2) := by
      refine integral_mono hm.integrable_sq
        ((hF.1.integrable_sq.add (hH.1.integrable_sq.const_mul _)).const_mul _) fun x => ?_
      nlinarith only [sq_nonneg (F x + m * H x)]
    _ ≤ _ := by
      rw [integral_const_mul,
        integral_add hF.1.integrable_sq (hH.1.integrable_sq.const_mul (m ^ 2)), integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hF.2 (mul_le_mul_of_nonneg_left hH.2 (sq_nonneg m))) (by norm_num)

private theorem moment_budget {f h : E → ℝ} (hf : Integrable f)
    (hw : Integrable (fun x => ‖x‖ * (|f x| + |h x|))) {M : ℝ}
    (hM : (∫ x, (1 + ‖x‖) * |f x|) + (∫ x, ‖x‖ * |h x|) * (∫ x, |f x|) ≤ M) :
    Integrable (fun x => ‖x‖ * |f x|) ∧ Integrable (fun x => ‖x‖ * |h x|) ∧
      (∫ x, |f x|) + ((∫ x, ‖x‖ * |f x|) + |∫ x, f x| * (∫ x, ‖x‖ * |h x|)) ≤ M := by
  have hnormf : AEStronglyMeasurable (fun x : E => |f x|) volume := hf.abs.aestronglyMeasurable
  have hmf : Integrable (fun x => ‖x‖ * |f x|) := by
    refine hw.mono' (continuous_norm.aestronglyMeasurable.mul hnormf) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact le_add_of_nonneg_right (abs_nonneg _)
  have hmh : Integrable (fun x => ‖x‖ * |h x|) := by
    simp_rw [mul_add] at hw
    exact hw.sub hmf |>.congr (Filter.Eventually.of_forall fun x => by
      change ‖x‖ * |f x| + ‖x‖ * |h x| - ‖x‖ * |f x| = _
      ring)
  refine ⟨hmf, hmh, ?_⟩
  simp_rw [add_mul, one_mul] at hM
  rw [integral_add hf.abs hmf] at hM
  have ha : |∫ x, f x| ≤ ∫ x, |f x| := abs_integral_le_integral_abs
  have hnonneg : 0 ≤ ∫ x, ‖x‖ * |h x| := integral_nonneg fun _ => by positivity
  linarith only [hM, mul_le_mul_of_nonneg_right ha hnonneg]

theorem past_slice {f h : E → ℝ} (hf : Integrable f) (hh : Integrable h)
    (hmass : (∫ x, h x) = 1) {M : ℝ}
    (hw : Integrable (fun x => ‖x‖ * (|f x| + |h x|)))
    (hM : (∫ x, (1 + ‖x‖) * |f x|) + (∫ x, ‖x‖ * |h x|) * (∫ x, |f x|) ≤ M)
    {t T v : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hv : 1 ≤ v) :
    let g := fun x => limitKernel h t f (-v, x)
    Integrable g ∧ MemLp g 2 volume ∧ (∫ x, g x) = 0 ∧
      Real.sqrt v * (∫ x, |g x|) + v * planeL2 g ≤
        (2 * (1 + 4 * T) * (1 + Real.sqrt ((4 * Real.pi)⁻¹))) * M := by
  let m := ∫ x, f x
  let p := fun s : ℝ => fun x => S (s + t) f x - m * S s h x
  let w := fun x => f x - m * h x
  let s := v / 2
  let D := 1 + 4 * T
  have hT := ht.trans htT
  have hs : 0 < s := by dsimp [s]; linarith
  have hss : s + s = v := by dsimp [s]; ring
  have hp (r : ℝ) (hr : 0 ≤ r) : Integrable (p r) :=
    (heat_l1 hf (add_nonneg hr ht)).1.sub ((heat_l1 hh hr).1.const_mul m)
  have hbudget := moment_budget hf hw hM
  have hwint : Integrable w := hf.sub (hh.const_mul m)
  have hwzero : (∫ x, w x) = 0 := by
    change (∫ x, f x - m * h x) = 0
    rw [integral_sub hf (hh.const_mul m), integral_const_mul, hmass, mul_one, sub_self]
  have hwbound (x : E) : ‖x‖ * |w x| ≤ ‖x‖ * |f x| + |m| * (‖x‖ * |h x|) := by
    calc
      _ ≤ ‖x‖ * (|f x| + |m * h x|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (norm_nonneg _)
      _ = _ := by rw [abs_mul]; ring
  have hwmajor := hbudget.1.add (hbudget.2.1.const_mul |m|)
  have hwm : Integrable (fun x => ‖x‖ * |w x|) := by
    refine hwmajor.mono' (continuous_norm.aestronglyMeasurable.mul hwint.abs.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hwbound x
  have hmoment : (∫ x, |f x|) + ∫ x, ‖x‖ * |w x| ≤ M := by
    refine (add_le_add le_rfl (integral_mono hwm hwmajor hwbound)).trans ?_
    rw [integral_add' hbudget.1 (hbudget.2.1.const_mul |m|), integral_const_mul]
    exact hbudget.2.2
  have hbdd : (∫ x, |p s x|) ≤ D * M / Real.sqrt s := by
    have hdiff := (heat_l1 hf (add_nonneg hs.le ht)).1.sub (heat_l1 hf hs.le).1
    have hlin := heat_sub_smul hf hh m s
    have hsrt : Real.sqrt s ≤ 2 * s := by
      have hsq := Real.sq_sqrt hs.le
      have hhalf : (1 : ℝ) / 2 ≤ s := by dsimp [s]; linarith
      nlinarith only [hsq, sq_nonneg (Real.sqrt s - 1), hhalf]
    have hratio : 2 * t / (s + t) ≤ 4 * T / Real.sqrt s := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      calc
        2 * t * Real.sqrt s ≤ 2 * t * (2 * s) := by gcongr
        _ ≤ 4 * T * (s + t) := by
          have h₁ := mul_nonneg (sub_nonneg.mpr htT) hs.le
          have h₂ := mul_nonneg hT ht
          nlinarith only [h₁, h₂]
    have hA : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ => abs_nonneg _
    have hW : 0 ≤ ∫ x, ‖x‖ * |w x| := integral_nonneg fun _ => by positivity
    calc
      _ ≤ (∫ x, |S (s + t) f x - S s f x|) + ∫ x, |S s w x| := by
        have hdiff' : Integrable (fun x => |S (s + t) f x - S s f x|) := hdiff.abs
        rw [← integral_add hdiff' (heat_l1 hwint hs.le).1.abs]
        apply integral_mono (hp s hs.le).abs
          (hdiff.abs.add (heat_l1 hwint hs.le).1.abs)
        intro x
        change |S (s + t) f x - m * S s h x| ≤
          |S (s + t) f x - S s f x| + |S s w x|
        have hhx := congrFun hlin x
        change S s w x = _ at hhx
        rw [hhx]
        convert abs_add_le (S (s + t) f x - S s f x) (S s f x - m * S s h x) using 2
        ring
      _ ≤ (∫ x, |f x|) * (2 * t / (s + t)) +
          (∫ x, ‖x‖ * |w x|) / Real.sqrt s :=
        add_le_add (heat_time_difference hf hs ht) (heat_zero_mass hwint hwzero hwm hs)
      _ ≤ D * M / Real.sqrt s := by
        refine (add_le_add (mul_le_mul_of_nonneg_left hratio hA) le_rfl).trans ?_
        have hh₁ : (∫ x, |f x|) ≤ M := by linarith only [hmoment, hW]
        have hh₂ : (∫ x, ‖x‖ * |w x|) ≤ M := by linarith only [hmoment, hA]
        have hmul := mul_le_mul_of_nonneg_left hh₁ (show 0 ≤ 4 * T by positivity)
        apply (le_div_iff₀ (Real.sqrt_pos.2 hs)).2
        rw [add_mul, div_mul_cancel₀ _ (by positivity),
          mul_assoc, div_mul_cancel₀ _ (by positivity)]
        dsimp [D]
        linarith only [hmul, hh₂]
  have hflow : S s (p s) = p v := by
    rw [show p s = (fun x => S (s + t) f x - m * S s h x) from rfl,
      heat_sub_smul (heat_l1 hf (add_nonneg hs.le ht)).1
        (heat_l1 hh hs.le).1 m s, semigroup hf hs.le (add_nonneg hs.le ht),
      semigroup hh hs.le hs.le, ← add_assoc, hss]
  have hg : (fun x => limitKernel h t f (-v, x)) = p v := by
    ext x
    have h₀ : -v ≤ 0 := by linarith
    have h₁ := h₀.trans ht
    simp [limitKernel, h₀, h₁, p, m, add_comm]
  dsimp only
  rw [hg]
  have hl1 := heat_l1 (hp s hs.le) hs.le
  have hl2 := heat_smoothing (hp s hs.le) hs
  rw [hflow] at hl1 hl2
  refine ⟨hp v (by linarith), hl2.1, ?_, ?_⟩
  · change (∫ x, S (v + t) f x - m * S v h x) = 0
    have hv₀ : 0 ≤ v := by linarith
    have hf₁ := heat_l1 hf (add_nonneg hv₀ ht)
    have hh₁ := heat_l1 hh hv₀
    rw [integral_sub hf₁.1 (hh₁.1.const_mul m), integral_const_mul, hf₁.2.1,
      hh₁.2.1, hmass, mul_one, sub_self]
  · have hroot : Real.sqrt v ≤ 2 * Real.sqrt s := by
      have h₁ := Real.sq_sqrt (show 0 ≤ v by linarith)
      have h₂ := Real.sq_sqrt hs.le
      have hz : v ≤ (2 * Real.sqrt s) ^ 2 := by nlinarith only [hss, h₂, hs.le]
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) (h₁.trans_le hz)
    have hL₁ : Real.sqrt v * (∫ x, |p v x|) ≤ 2 * D * M := by
      calc
        _ ≤ (2 * Real.sqrt s) * (D * M / Real.sqrt s) :=
          mul_le_mul hroot (hl1.2.2.trans hbdd) (integral_nonneg fun _ => abs_nonneg _)
            (by positivity)
        _ = _ := by field_simp
    have hL₂ : v * planeL2 (p v) ≤ 2 * D * M * Real.sqrt ((4 * Real.pi)⁻¹) := by
      let A := Real.sqrt ((4 * Real.pi)⁻¹)
      have hA : 0 ≤ A := by positivity
      calc
        _ ≤ v * (A * (D * M / Real.sqrt s) / Real.sqrt s) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact hl2.2.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbdd hA) (by positivity))
        _ = _ := by
          change v * (A * (D * M / Real.sqrt s) / Real.sqrt s) = 2 * D * M * A
          rw [mul_div_assoc, div_div, ← sq, Real.sq_sqrt hs.le, ← hss]
          field_simp
          ring
    simp_rw [congrFun hg]
    dsimp [D] at hL₁ hL₂
    linarith only [hL₁, hL₂]

end SigmaModel.Bg.Heat
