module

public import SigmaModel.Proofs.Replace.Compare.Normalize
public import SigmaModel.Proofs.Replace.Compare.Coercivity
public import SigmaModel.Proofs.Replace.Compare.Geometry
public import SigmaModel.Proofs.Replace.Compare.Routing
import SigmaModel.Proofs.Loc.Chords.ChartChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform local force control (P2:L1292–1299). -/

public section

open SigmaModel.Compact SigmaModel.CompactProfiles SigmaModel.Bg
open scoped Matrix

namespace SigmaModel.Replace.Compare

noncomputable section

variable {R : ℕ} [NeZero R]

private theorem matrixPair_single (K : Matrix (Site R R) (Site R R) ℝ)
    (q : Site R R → Amb 3) (x : Site R R) (w : Amb 3) :
    matrixPair K (Pi.single x w) q = ∑ y, K x y * inner ℝ w (q y) := by
  classical
  unfold matrixPair
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne hy]
  · simp

private theorem inner_spin_sub (a b : Sph 3) :
    inner ℝ (a : Amb 3) (b : Amb 3) = 1-‖(b : Amb 3)-(a : Amb 3)‖^2/2 := by
  rw [norm_sub_sq_real, real_inner_comm (a : Amb 3) (b : Amb 3)]
  simp
  ring

private theorem matrix_normal_bound {C rate D : ℝ} (hC : 0 < C) {P : Problem R}
    {l : ℝ} (H : LocalBox P l) (hK : ∀ x y, |P.K x y| ≤
      C*Real.exp (-2*rate*siteDist x y)) (hzero : ∀ x, ∑ y, P.K x y = 0)
    (hD : ∀ x : Site R R, ∑ y, (siteDist x y : ℝ)^2 *
      Real.exp (-2*rate*siteDist x y) ≤ D)
    {x : Site R R} (hx : x ∈ ball P.x (radius (l/2))) :
    |matrixPair P.K (Pi.single x (P.q x : Amb 3)) (Replace.ambient P.q)| ≤
      2*C*D*P.u^2 := by
  rw [matrixPair_single]
  simp only [Replace.ambient, inner_spin_sub, mul_sub, mul_one, Finset.sum_sub_distrib,
    hzero, zero_sub, abs_neg]
  calc
    _ ≤ ∑ y, |P.K x y * (‖(P.q y : Amb 3)-(P.q x : Amb 3)‖^2/2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, 2*C*P.u^2 * ((siteDist x y : ℝ)^2 *
        Real.exp (-2*rate*siteDist x y)) := by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖(P.q y : Amb 3)-P.q x‖^2/2)]
      calc
        _ ≤ (C*Real.exp (-2*rate*siteDist x y))*((2*P.u*siteDist x y)^2/2) := by
          have hch := H.chord_dist_bound hx y
          have hu := H.u_pos
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hch 2
          exact mul_le_mul (hK x y)
            (div_le_div_of_nonneg_right hpow (by norm_num)) (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (2*C*P.u^2)*D := mul_le_mul_of_nonneg_left (hD x) (by positivity)
        _ = _ := by ring

omit [NeZero R] in
private theorem diff_single (x : Site R R) (w : Amb 3) (e : Bond R) :
    diff (Pi.single x w) e = gradKer (step R R) e x • w := by
  classical
  simp only [diff, gradKer, Bond.tip, Pi.single_apply, sub_smul]
  by_cases h₁ : x = e.1 + step R R e.2 <;> by_cases h₂ : x = e.1 <;>
    simp [h₁,h₂, eq_comm]

private theorem incident_count (x : Site R R) :
    (∑ e : Bond R, ((if x = e.tip then 1 else 0 : ℝ) +
      (if x = e.1 then 1 else 0))) = 4 := by
  classical
  rw [Finset.sum_add_distrib]
  have htip : (∑ e : Bond R, (if x = e.tip then 1 else 0 : ℝ)) = 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have he (i : Fin 2) : (∑ y : Site R R, (if x = Bond.tip (y,i) then 1 else 0 : ℝ)) =
        1 := by
      have hiff (y : Site R R) : x = Bond.tip (y,i) ↔ x-step R R i = y := by
        change x = y + step R R i ↔ _
        constructor <;> intro h
        · rw [h]; abel
        · rw [← h]; abel
      simp_rw [hiff]
      simp
    simp_rw [he]
    norm_num
  have hbase : (∑ e : Bond R, (if x = e.1 then 1 else 0 : ℝ)) = 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  rw [htip, hbase]
  norm_num

private theorem radial_coeff_bound {d : Tests} {c a B : ℝ} (hc : 0 < c)
    (hζ : 0 < d.ζ) (hδ : 0 < d.δ) (hg : GradientBounds d c a B)
    {v : Amb 3} (hv : v ≠ 0) :
    0 ≤ radialCoeff d c v-c ∧ radialCoeff d c v-c ≤ B*scale (lambda d) ‖v‖ := by
  have hnon : 0 ≤ radialCoeff d c v-c := by
    unfold radialCoeff
    linarith [mul_nonneg hζ.le (sub_nonneg.mpr (growth_ge_one d.penProfile
      (show 0 ≤ ‖v‖^2/2/d.δ by positivity)))]
  have h := gradient_bound_zero hg v
  rw [gradient_Xi, norm_smul, Real.norm_of_nonneg (by linarith)] at h
  have hv' := norm_pos_iff.mpr hv
  exact ⟨hnon, by linarith [(mul_le_mul_iff_left₀ hv').mp h]⟩

omit [NeZero R] in
private theorem inner_diff_spin (q : Config (Site R R) 3) (e : Bond R) (x : Site R R) :
    inner ℝ (diff (Replace.ambient q) e) (diff (Pi.single x (q x : Amb 3)) e) =
      ((if x = e.tip then 1 else 0 : ℝ)+(if x = e.1 then 1 else 0 : ℝ)) *
        ‖diff (Replace.ambient q) e‖^2/2 := by
  classical
  have hker : gradKer (step R R) e x =
      (if x = e.tip then 1 else 0) - (if x = e.1 then 1 else 0) := by
    by_cases ht : x = e.tip
    · have ht' : x = e.1 + step R R e.2 := ht
      simp only [gradKer, ite_eq_left ht, ite_eq_left ht']
      by_cases hb : x = e.1
      · simp only [ite_eq_left hb]
      · simp only [ite_eq_right hb]
    · have ht' : x ≠ e.1 + step R R e.2 := ht
      simp only [gradKer, ite_eq_right ht, ite_eq_right ht']
      by_cases hb : x = e.1
      · simp only [ite_eq_left hb]
      · simp only [ite_eq_right hb]
  rw [diff_single, real_inner_smul_right, hker]
  by_cases ht : x = e.tip <;> by_cases hb : x = e.1
  · have he : e.tip = e.1 := ht.symm.trans hb
    simp [diff, Replace.ambient, he]
  · subst x
    have he : e.tip ≠ e.1 := hb
    simp [he, diff, Replace.ambient, inner_sub_left, inner_spin_sub, norm_sub_rev]
  · subst x
    have he : e.1 ≠ e.tip := ht
    simp [he, diff, Replace.ambient, inner_sub_left, inner_spin_sub, norm_sub_rev]
  · simp [ht, hb]

private theorem scale_two_le {lam u t : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u)
    (_ht : 0 ≤ t) (ht' : t ≤ 2*u) : scale lam t ≤ 2*scale lam u := by
  have h : Real.sqrt t ≤ 2*Real.sqrt u := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hu]
    linarith
  unfold scale
  linarith [mul_le_mul_of_nonneg_left h hlam]

private theorem penalty_normal_bound {c a B : ℝ} (hc : 0 < c) (hB : 0 < B)
    {P : Problem R} {l : ℝ} (H : LocalBox P l) (hg : GradientBounds P.d c a B)
    {x : Site R R} (hx : x ∈ ball P.x (radius (l/2))) :
    |∑ e : Bond R, inner ℝ (gradient (Xi P.d c) (diff (Replace.ambient P.q) e) -
      c • diff (Replace.ambient P.q) e) (diff (Pi.single x (P.q x : Amb 3)) e)| ≤
      16*B*scale (lambda P.d) P.u*P.u^2 := by
  classical
  have hu := H.u_pos
  have hlam := H.lam_pos
  have hsc : 0 ≤ scale (lambda P.d) P.u := by unfold scale; positivity
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ e : Bond R, (4*B*scale (lambda P.d) P.u*P.u^2) *
        ((if x = e.tip then 1 else 0 : ℝ)+(if x = e.1 then 1 else 0 : ℝ)) := by
      apply Finset.sum_le_sum
      intro e _
      let v := diff (Replace.ambient P.q) e
      let I := (if x = e.tip then 1 else 0 : ℝ)+(if x = e.1 then 1 else 0 : ℝ)
      have hI : 0 ≤ I := by dsimp [I]; split <;> split <;> norm_num
      rw [gradient_Xi, ← sub_smul, real_inner_smul_left, inner_diff_spin]
      change |(radialCoeff P.d c v-c)*(I*‖v‖^2/2)| ≤ _
      by_cases hv : v = 0
      · simp [hv]
        positivity
      have hb := radial_coeff_bound hc H.localData.1.2.2.1 H.delta_pos hg hv
      rw [abs_of_nonneg (mul_nonneg hb.1 (by positivity))]
      by_cases hi : x = e.tip ∨ x = e.1
      · have hdist : bondDistance x e = 0 := by
          rcases hi with h | h <;> simp [bondDistance, h, siteDist]
        have hshort := H.short_chord_near hx e (by simp [hdist, hu.le])
        have hvshort : ‖v‖ ≤ 2*P.u := by
          simpa [v, diff, chord, Replace.ambient, norm_sub_rev] using hshort
        have hscale := scale_two_le H.lam_pos.le H.u_pos.le (norm_nonneg _) hvshort
        calc
          _ ≤ (B*(2*scale (lambda P.d) P.u))*(I*(2*P.u)^2/2) := by
            apply mul_le_mul (hb.2.trans (mul_le_mul_of_nonneg_left hscale hB.le))
            · gcongr
            · positivity
            · positivity
          _ = _ := by dsimp [I]; ring
      · have he := not_or.mp hi
        simp [I, he.1, he.2]
    _ = _ := by
      rw [← Finset.mul_sum, incident_count]
      ring

theorem objective_normal_bound {c C rate a B D : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hB : 0 < B) (hD : 0 < D) {P : Problem R} {l : ℝ} (H : LocalBox P l)
    (hK : IsQuadratic c C rate P.K) (hg : GradientBounds P.d c a B)
    (hm : ∀ x : Site R R, ∑ y, (siteDist x y : ℝ)^2 *
      Real.exp (-2*rate*siteDist x y) ≤ D) {x : Site R R}
    (hx : x ∈ ball P.x (radius (l/2))) :
    |fderiv ℝ (objective P.d c P.K) (Replace.ambient P.q) (Pi.single x (P.q x : Amb 3))| ≤
      (2*C*D+16*B)*scale (lambda P.d) P.u*P.u^2 := by
  rw [fderiv_objective hK.1 (hg.smooth.differentiable (by norm_num)),
    matrixPair_sub_matrix, matrixPair_smul_matrix, matrixPair_lapMatrix]
  have hsplit (z : Site R R → Amb 3) :
      -(c * ∑ e : Bond R, inner ℝ (diff z e) (diff (Replace.ambient P.q) e)) +
        ∑ e : Bond R, inner ℝ (gradient (Xi P.d c) (diff (Replace.ambient P.q) e))
          (diff z e) =
      ∑ e : Bond R, inner ℝ (gradient (Xi P.d c) (diff (Replace.ambient P.q) e) -
          c • diff (Replace.ambient P.q) e) (diff z e) := by
    simp only [inner_sub_left, real_inner_smul_left, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [real_inner_comm (diff z _) (diff (Replace.ambient P.q) _)]
    ring
  rw [sub_eq_add_neg, add_assoc, hsplit]
  have hmat := matrix_normal_bound hC H hK.2.2.2 hK.2.1 hm hx
  have hpen := penalty_normal_bound hc hB H hg hx
  apply (abs_add_le _ _).trans (add_le_add hmat hpen |>.trans ?_)
  have hs : 1 ≤ scale (lambda P.d) P.u := by
    unfold scale
    linarith [mul_nonneg H.lam_pos.le (Real.sqrt_nonneg P.u)]
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*C*D*P.u^2 by positivity)]

end
end SigmaModel.Replace.Compare


