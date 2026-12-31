module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Sec06.Contraction.GaussianProduct
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec06.Contraction.Lifts
import KPZ.Proofs.Sec06.Contraction.Tests
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-! The free transfer before saturation (the proof of Lemma 6.5). -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Contraction

private theorem planar_density {r t : ℝ} (hr : 0 < r) (hrt : r < t) (z x : Plane) :
    transferDensity ⊤ r t z x = heatKernel (r*(1-r/t)) (x - (r/t) • z) := by
  have ht := hr.trans hrt
  have hs := sub_pos.mpr hrt
  have hv : 0 < r*(1-r/t) := mul_pos hr (sub_pos.mpr ((div_lt_one ht).mpr hrt))
  have he : -‖x-z‖^2 / (2*(t-r)) + -‖x‖^2 / (2*r) - (-‖z‖^2/(2*t)) =
      -‖x-(r/t) • z‖^2/(2*(r*(1-r/t))) := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change -((x 0-z 0)^2+(x 1-z 1)^2)/(2*(t-r)) +
      -((x 0)^2+(x 1)^2)/(2*r) - (-((z 0)^2+(z 1)^2)/(2*t)) =
      -((x 0-(r/t)*z 0)^2+(x 1-(r/t)*z 1)^2)/(2*(r*(1-r/t)))
    field_simp [hr.ne', ht.ne', hs.ne', hv.ne']
    ring
  simp only [transferDensity, periodize_top, heatKernel]
  rw [mul_mul_mul_comm, mul_div_mul_comm, ← Real.exp_add, ← Real.exp_sub, he]
  congr 1
  field_simp [Real.pi_ne_zero, hr.ne', ht.ne', hs.ne', hv.ne']

private theorem gaussian_rescale {n : ℕ} {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (m : Fin n → Plane) (f : (Fin n → Plane) → ℝ) :
    gaussianTest v m f = gaussianTest (v/a^2) (a⁻¹ • m) (fun X => f (a • X)) := by
  have hdim : Module.finrank ℝ (Fin n → Plane) = 2*n := by
    simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Nat.mul_comm n 2
  let F : (Fin n → Plane) → ℝ := fun X => (∏ i, heatKernel v (X i-m i)) * f X
  have he (X : Fin n → Plane) : F (a • X) = (a^(2*n))⁻¹ *
      ((∏ i, heatKernel (v/a^2) (X i - (a⁻¹ • m) i)) * f (a • X)) := by
    have hh (i : Fin n) : (a • X) i - m i = a • (X i - (a⁻¹ • m) i) := by
      simp only [Pi.smul_apply, smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    simp only [F, hh, heat_rescale ha hv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul, mul_assoc]
  have h := Measure.integral_comp_smul_of_nonneg volume F a (hR := ha.le)
  rw [hdim, smul_eq_mul] at h
  simp_rw [he] at h
  rw [integral_const_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ha.ne')) h).symm

private theorem planar_transfer_normalized {n : ℕ} {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (Z : Fin n → Plane) (f : (Fin n → Plane) → ℝ) :
    freeTransfer ⊤ r 2 f Z =
      gaussianTest (1-r/2) (fun i => (Real.sqrt r/2) • Z i) (fun X => f (Real.sqrt r • X)) := by
  have hrt : r < 2 := by linarith only [hr₁]
  have hv : 0 < r*(1-r/2) := mul_pos hr (by linarith only [hr₁])
  have ha := Real.sqrt_pos.mpr hr
  have hplane : cellPi ⊤ n = Set.univ := by simp [cellPi, cell_top]
  rw [freeTransfer, ite_eq_left hrt, hplane, Measure.restrict_univ]
  simp_rw [planar_density hr hrt]
  change gaussianTest (r*(1-r/2)) ((r/2) • Z) f = _
  rw [gaussian_rescale ha hv, Real.sq_sqrt hr.le, mul_div_cancel_left₀ _ hr.ne']
  congr 1
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, smul_smul]
  congr 1
  have h := Real.sq_sqrt hr.le
  field_simp [ha.ne']
  nlinarith only [h]

private theorem torusNorm_le_norm (l : ℝ≥0∞) (x : Plane) :
    torusNorm l x ≤ ‖x‖ :=
  Metric.infDist_le_dist_of_mem (WeightAux.zero_mem_lattice l) |>.trans_eq (dist_zero_right _)

private theorem early_normalized (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
        (∃ M, ∀ X, |f X| ≤ M) →
        (∀ X, |f X| ≤ 1 + (Real.sqrt r)⁻¹ * ∑ i, torusNorm l (X i)) →
        ∃ b : ℝ, |b| ≤ B ∧ ∀ Z : Fin n → Plane,
          |freeTransfer l r 2 f Z - b| ≤ B * Real.sqrt (r/2) *
            (1 + (Real.sqrt 2)⁻¹ * ∑ i, torusNorm l (Z i)) := by
  obtain ⟨A,hA,hbase,hcmp⟩ := normalized_gaussian_comparison n
  let C := 2*freeHeatBound
  let B := A*(1+2*C*(n+1))
  have hC : 0 ≤ C := mul_nonneg (by norm_num) freeHeatBound_pos.le
  have hAB : A ≤ B := by
    dsimp only [B]
    have hh : 0 ≤ 2*C*((n : ℝ)+1) := by positivity
    exact le_mul_of_one_le_right hA.le (by linarith only [hh])
  refine ⟨B,hA.trans_le hAB,?_⟩
  intro l hl hlt r hr hr₁ f hf hp ⟨M,hM⟩ hb
  let g := fun X : Fin n → Plane => f (Real.sqrt r • X)
  let b := gaussianTest 1 0 g
  have ha := Real.sqrt_pos.mpr hr
  have hg : Measurable g := hf.comp (measurable_const_smul _)
  have hgb (X : Fin n → Plane) : |g X| ≤ 1+∑ i, ‖X i‖ := by
    refine (hb (Real.sqrt r • X)).trans ?_
    have h (i : Fin n) : torusNorm l ((Real.sqrt r • X) i) ≤ Real.sqrt r * ‖X i‖ := by
      rw [Pi.smul_apply]
      exact (torusNorm_le_norm l _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ha.le])
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [← Finset.mul_sum] at hs
    have hh := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr ha.le)
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hh
    linarith only [hh]
  refine ⟨b, (hbase g hg hgb).trans hAB, ?_⟩
  intro Z
  let p := fun β : Fin n → lattice l => ∏ i, heatKernel 2 (Z i + β i) /
    periodize l (heatKernel 2) (Z i)
  let T := fun β : Fin n → lattice l => freeTransfer ⊤ r 2 f (fun i => Z i + β i)
  let E := fun β : Fin n → lattice l => ∑ i, ‖Z i + β i‖
  let ω := Real.sqrt (r/2)
  have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω2 : r/2 ≤ ω := by
    have h := Real.sq_sqrt (show 0 ≤ r/2 by positivity)
    have h' : ω ≤ 1 := by
      dsimp only [ω]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith only [hr₁])
    nlinarith only [h, mul_nonneg hω.le (sub_nonneg.mpr h')]
  have hcoef : Real.sqrt r / 2 ≤ ω := by
    have h₁ := Real.sq_sqrt hr.le
    have h₂ := Real.sq_sqrt (show 0 ≤ r/2 by positivity)
    have hs : (Real.sqrt r / 2)^2 ≤ ω^2 := by dsimp only [ω]; nlinarith only [h₁,h₂,hr.le]
    exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) hω.le hs
  have hlat : 1 ≤ l.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
  obtain ⟨hpS,hpM,hE,hEM⟩ := lift_product_moment hlat Z
  change Summable p at hpS
  change ∑' β, p β = 1 at hpM
  change Summable (fun β => p β * E β) at hE
  change (∑' β, p β*E β) ≤ C*((n : ℝ)+∑ i, torusNorm l (Z i)) at hEM
  have hp₀ (β : Fin n → lattice l) : 0 ≤ p β :=
    Finset.prod_nonneg fun i _ => div_nonneg (resolvent_heatKernel_nonneg (by norm_num) _)
      (freeHeat_periodized_pos (zero_lt_one.trans_le hlat).ne' (by norm_num) _).le
  have hfixed (β : Fin n → lattice l) : |T β - b| ≤ A * (ω * (1+E β)) := by
    dsimp only [T]
    rw [planar_transfer_normalized hr hr₁]
    have h := hcmp (1-r/2) (by linarith only [hr₁]) (by linarith only [hr.le])
      (fun i => (Real.sqrt r / 2) • (Z i + β i)) g hg hgb
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    simp only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt r/2),
      ← Finset.mul_sum]
    change (Real.sqrt r/2)*E β + (1 - (1-r/2)) ≤ _
    have h₀ : 0 ≤ E β := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right hcoef h₀, hω2]
  have hM' : 0 < M+1 := by
    have h := (abs_nonneg (f 0)).trans (hM 0)
    linarith only [h]
  obtain ⟨hL,hid⟩ := transfer_lifts hl hlt hr (by linarith only [hr₁])
    hf hp hM' (fun X => (hM X).trans (le_add_of_nonneg_right zero_le_one)) Z
  change Summable (fun β => p β*T β) at hL
  change freeTransfer l r 2 f Z = ∑' β, p β*T β at hid
  let J := fun β => p β*(T β-b)
  have hJ : Summable J := by
    simpa only [J, mul_sub] using hL.sub (hpS.mul_right b)
  have he : freeTransfer l r 2 f Z - b = ∑' β, J β := by
    simp only [J, mul_sub, hL.tsum_sub (hpS.mul_right b), hid, tsum_mul_right, hpM, one_mul]
  have hmaj (β : Fin n → lattice l) : |J β| ≤ (A*ω) * (p β + p β*E β) := by
    dsimp only [J]
    rw [abs_mul, abs_of_nonneg (hp₀ β)]
    exact (mul_le_mul_of_nonneg_left (hfixed β) (hp₀ β)).trans_eq (by ring)
  have hS := (hpS.add hE).mul_left (A*ω)
  have hnorm := hS.of_nonneg_of_le (fun β => abs_nonneg (J β)) hmaj
  rw [he]
  refine ((by simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm
    (f := J) (by simpa only [Real.norm_eq_abs] using hnorm)) :
      |∑' β, J β| ≤ ∑' β, |J β|).trans ?_)
  refine (hnorm.tsum_le_tsum hmaj hS).trans ?_
  rw [tsum_mul_left, hpS.tsum_add hE, hpM]
  let S := ∑ i, torusNorm l (Z i)
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
  have hs : S ≤ 2 * ((Real.sqrt 2)⁻¹ * S) := by
    have hh : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have ha₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ ha₂]
    exact (mul_le_mul_of_nonneg_left hh hS₀).trans_eq (mul_comm _ _)
  have hstep : 1 + C*((n : ℝ)+S) ≤ (1+2*C*(n+1))*(1+(Real.sqrt 2)⁻¹*S) := by
    have hnn : 0 ≤ (Real.sqrt 2)⁻¹ * S := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hs hC
    have h₂ := mul_nonneg (mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)) hnn
    nlinarith only [h₁, h₂, hnn, hC, Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ (A*ω) * (1+C*((n : ℝ)+S)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hEM 1) (mul_nonneg hA.le hω.le)
    _ ≤ (A*ω) * ((1+2*C*(n+1))*(1+(Real.sqrt 2)⁻¹*S)) :=
      mul_le_mul_of_nonneg_left hstep (mul_nonneg hA.le hω.le)
    _ = _ := by dsimp only [B,S]; ring

public theorem early_tests (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      ∀ r t : ℝ, 0 < r → 2*r ≤ t → t ≤ 2*l.toReal^2 →
      ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
        (∃ M, ∀ X, |f X| ≤ M) →
        (∀ X, |f X| ≤ 1+(Real.sqrt r)⁻¹ * ∑ i, torusNorm l (X i)) →
        ∃ b : ℝ, |b| ≤ B ∧ ∀ Z : Fin n → Plane,
          |freeTransfer l r t f Z - b| ≤ B * Real.sqrt (r/t) *
            (1+(Real.sqrt t)⁻¹ * ∑ i, torusNorm l (Z i)) := by
  obtain ⟨B,hB,h⟩ := early_normalized n
  refine ⟨B,hB,?_⟩
  intro l hl hlt r t hr hrt ht f hf hp hbnd hb
  have ht₀ : 0 < t := by linarith only [hr,hrt]
  let a := Real.sqrt (t/2)
  let l' := l / ENNReal.ofReal a
  let g := fun X : Fin n → Plane => f (a • X)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha₂ : a^2 = t/2 := Real.sq_sqrt (by positivity)
  have hl₀ := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have hal : a ≤ l.toReal := by
    dsimp only [a]
    rw [← Real.sqrt_sq hl₀.le]
    exact Real.sqrt_le_sqrt (by linarith only [ht])
  have hlt' : l' < ⊤ := ENNReal.div_lt_top hlt.ne (by simp [ha])
  have hl' : 1 ≤ l' := by
    have hh : 1 ≤ l'.toReal := by
      change 1 ≤ (l / ENNReal.ofReal a).toReal
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, le_div_iff₀ ha, one_mul]
      exact hal
    rw [← ENNReal.ofReal_toReal hlt'.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hh
  have hpos : 0 < r/a^2 := by positivity
  have htime : t/a^2 = 2 := by rw [ha₂]; field_simp
  have hratio : (r/a^2)/2 = r/t := by rw [ha₂]; field_simp
  have hsc (u : ℝ) (hu : 0 < u) (X : Fin n → Plane) :
      (Real.sqrt u)⁻¹ * ∑ i, torusNorm l ((a • X) i) =
        (Real.sqrt (u/a^2))⁻¹ * ∑ i, torusNorm l' (X i) := by
    simp only [Pi.smul_apply, OneStep.torusNorm_rescale l ha, ← Finset.mul_sum]
    have he : Real.sqrt (u/a^2) = Real.sqrt u/a := by
      rw [Real.sqrt_div hu.le, Real.sqrt_sq ha.le]
    change (Real.sqrt u)⁻¹ * (a * ∑ i, torusNorm l' (X i)) = _
    rw [he, inv_div, div_eq_mul_inv]
    ring
  obtain ⟨b,hb₀,hbZ⟩ := h l' hl' hlt' (r/a^2) hpos
    ((div_le_iff₀ (pow_pos ha _)).mpr (by rw [one_mul,ha₂]; linarith only [hrt]))
    g (hf.comp (measurable_const_smul a)) (OneStep.periodic_test_rescale ha hp)
    (by obtain ⟨M,hM⟩ := hbnd; exact ⟨M, fun X => hM (a • X)⟩)
    (fun X => (hb (a • X)).trans_eq (congrArg (1 + ·) (hsc r hr X)))
  refine ⟨b,hb₀,fun Z => ?_⟩
  have hZZ : a • (a⁻¹ • Z) = Z := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hz := hsc t ht₀ (a⁻¹ • Z)
  rw [hZZ, htime] at hz
  rw [OneStep.freeTransfer_rescale hlt ha hr, htime]
  exact (hbZ (a⁻¹ • Z)).trans_eq (by rw [hratio, hz])

end KPZ.Contraction
