module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.Analytic.Critical
import Phi44Eps.Proofs.S1112.Analytic.Powers

/-!
# Lemma 11.6: the two-point function is analytic along lattice directions

Paper `paper/phi44eps.tex`, `l.scal.analytic`, lines 4104–4142. For `v ∈ {e₁, e₁+e₂, e₁+e₃}` let `ϑ` be the reflection in the plane `y·v = 0`, and `ϑ'` that in the plane `y·v = -|v|²/2`
(`IsDirection`). The kernel `K(y,y') = G_∞(y'-ϑy)` on the half-space `y·v ≥ 0` and the shift by `v` satisfy the hypotheses of `exists_holomorphic_shift`. With `x = z + nv` and `l = ⌊n/4⌋` the function of the lemma
is `w ↦ F(n - 2l + w)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace LatticeAnalytic

/-- `P` is the plane `y·v = 0`, and `P'` is the plane `y·v = -|v|²/2` (lines 4119–4130). -/
private structure IsDirection (v : Site) (P P' : MirrorPlane) : Prop where
  first : v 0 = 1
  reflect_add : ∀ y, P.reflect (y + v) = P.reflect y - v
  reflect_shift : ∀ y, P'.reflect y = P.reflect y - v
  height_add : ∀ y, 0 ≤ P.height y → 0 ≤ P.height (y + v)
  height_shift : ∀ y, 0 ≤ P.height y → 0 ≤ P'.height y
  reflect_zero : P.reflect 0 = 0
  height_zero : 0 ≤ P.height 0
  split : ∀ (x : Site) (R : ℝ), 4 ≤ R → R / 2 ≤ ((∑ k, x k * v k : ℤ) : ℝ) →
    ∃ (n m : ℕ) (z : Site), x = z + (n : ℤ) • v ∧ 0 ≤ P.height z ∧ R / 4 - 1 ≤ n ∧ z - P.reflect z = (m : ℤ) • v

private theorem isDirection_coord : IsDirection ![1, 0, 0] (.lattice (.coord 0 0)) (.lattice (.coord 0 (-1))) where
  first := rfl
  reflect_add y := by
    funext k
    fin_cases k <;> simp [MirrorPlane.reflect, LatticePlane.reflect]
    ring
  reflect_shift y := by
    funext k
    fin_cases k <;> simp [MirrorPlane.reflect, LatticePlane.reflect]
    ring
  height_add y h := by
    simp [MirrorPlane.height, LatticePlane.height] at h ⊢
    omega
  height_shift y h := by
    simp [MirrorPlane.height, LatticePlane.height] at h ⊢
    omega
  reflect_zero := by
    funext k
    fin_cases k <;> simp [MirrorPlane.reflect, LatticePlane.reflect]
  height_zero := by simp [MirrorPlane.height, LatticePlane.height]
  split x R hR hx := by
    simp [Fin.sum_univ_three] at hx
    have h0 : 0 ≤ x 0 := by
      have : (0 : ℝ) < x 0 := by linarith
      exact_mod_cast this.le
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    have hn' : (x 0 : ℝ) = n := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hn
    refine ⟨n, 0, ![0, x 1, x 2], ?_, ?_, by linarith, ?_⟩
    · funext k
      fin_cases k <;> simp [hn]
    · simp [MirrorPlane.height, LatticePlane.height]
    · funext k
      fin_cases k <;> simp [MirrorPlane.reflect, LatticePlane.reflect]

private theorem isDirection_diag (j : Fin 3) (hj : 0 ≠ j) :
    IsDirection (fun k => if k = 0 ∨ k = j then 1 else 0) (.antidiag 0 j hj 0) (.antidiag 0 j hj (-1)) where
  first := by simp
  reflect_add y := by
    funext k
    simp only [MirrorPlane.reflect, Pi.add_apply, Pi.sub_apply]
    split_ifs <;> simp_all <;> ring
  reflect_shift y := by
    funext k
    simp only [MirrorPlane.reflect, Pi.sub_apply]
    split_ifs <;> simp_all <;> ring
  height_add y h := by
    simp [MirrorPlane.height] at h ⊢
    omega
  height_shift y h := by
    simp [MirrorPlane.height] at h ⊢
    omega
  reflect_zero := by
    funext k
    simp [MirrorPlane.reflect]
  height_zero := by simp [MirrorPlane.height]
  split x R hR hx := by
    have hsum : ∑ k, x k * (if k = 0 ∨ k = j then 1 else 0) = x 0 + x j := by
      fin_cases j <;> simp_all [Fin.sum_univ_three]
    rw [hsum] at hx
    have h0 : 0 ≤ x 0 + x j := by
      have : (0 : ℝ) < ((x 0 + x j : ℤ) : ℝ) := by linarith
      exact_mod_cast this.le
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg h0 (by norm_num : (0 : ℤ) ≤ 2))
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (x 0 + x j) (by norm_num : (2 : ℤ) ≠ 0))
    have hm2 := Int.emod_lt_of_pos (x 0 + x j) (by norm_num : (0 : ℤ) < 2)
    have hnm : x 0 + x j = 2 * n + m := by omega
    have hle : ((x 0 + x j : ℤ) : ℝ) ≤ 2 * n + 1 := by exact_mod_cast (by omega : x 0 + x j ≤ 2 * n + 1)
    refine ⟨n, m, x - (n : ℤ) • fun k => if k = 0 ∨ k = j then 1 else 0, by simp, ?_, by linarith, ?_⟩
    · simp [MirrorPlane.height]
      omega
    · funext k
      simp only [MirrorPlane.reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all <;> omega

private theorem exists_direction {v : Site} (hv : v ∈ ({![1, 0, 0], ![1, 1, 0], ![1, 0, 1]} : Set Site)) : ∃ P P', IsDirection v P P' := by
  rcases hv with rfl | rfl | rfl
  · exact ⟨_, _, isDirection_coord⟩
  · have h : (![1, 1, 0] : Site) = fun k => if k = 0 ∨ k = 1 then 1 else 0 := by decide
    exact ⟨_, _, h ▸ isDirection_diag 1 (by decide)⟩
  · have h : (![1, 0, 1] : Site) = fun k => if k = 0 ∨ k = 2 then 1 else 0 := by decide
    exact ⟨_, _, h ▸ isDirection_diag 2 (by decide)⟩

/-- The interpolation for the critical field (lines 4119–4141). -/
private theorem IsDirection.exists_holomorphic {v : Site} {P P' : MirrorPlane} (H : IsDirection v P P') {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} (hg : 0 < g)
    (l m : ℕ) {z : Site} (hz : 0 ≤ P.height z) (hzm : z - P.reflect z = (m : ℤ) • v) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {w | 0 < w.re} ∧ (∀ j : ℕ, 1 ≤ j → F j = (twoPoint (criticalLaw ε g) (z + ((2 * l + j : ℕ) : ℤ) • v) : ℝ)) ∧
      ∀ w : ℂ, 0 < w.re → ‖F w‖ ^ 2 ≤ twoPoint (criticalLaw ε g) (((2 * l : ℕ) : ℤ) • v) * twoPoint (criticalLaw ε g) (((2 * l + m : ℕ) : ℤ) • v) := by
  let S := {y : Site // 0 ≤ P.height y}
  let σ : S → S := fun y => ⟨y.1 + v, H.height_add y.1 y.2⟩
  let K : S → S → ℝ := fun y y' => twoPoint (criticalLaw ε g) (y'.1 - P.reflect y.1)
  have hσ (n : ℕ) (y : S) : (σ^[n] y).1 = y.1 + (n : ℤ) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (σ^[n] y).1 + v = _
      rw [ih, Nat.cast_succ, add_smul, one_smul, add_assoc]
  obtain ⟨F, h1, h2, h3⟩ := exists_holomorphic_shift K σ (twoPoint (criticalLaw ε g) 0)
    (fun y y' => by
      change twoPoint _ (y'.1 - P.reflect y.1) = twoPoint _ (y.1 - P.reflect y'.1)
      rw [← pairMoment_critical hε hg, ← pairMoment_critical hε hg, ← pairMoment_reflect hε hg P, P.reflect_reflect, pairMoment_comm])
    (fun y y' => by
      change twoPoint _ (y'.1 + v - P.reflect y.1) = twoPoint _ (y'.1 - P.reflect (y.1 + v))
      rw [H.reflect_add]
      congr 1
      abel)
    (fun s a => sum_reflect_nonneg hε hg P (fun y : S => y.1) (fun y => y.2) s a)
    (fun s a => by
      refine (sum_reflect_nonneg hε hg P' (fun y : S => y.1) (fun y => H.height_shift y.1 y.2) s a).trans_eq ?_
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      change _ = a y * (a y' * twoPoint _ (y'.1 + v - P.reflect y.1))
      rw [H.reflect_shift, sub_sub_eq_add_sub])
    (fun y y' => by
      rw [abs_of_nonneg (twoPoint_critical_nonneg hε hg _)]
      exact twoPoint_critical_le_zero hε hg _)
    l ⟨0, H.height_zero⟩ ⟨z, hz⟩
  refine ⟨F, h1, fun j hj => ?_, fun w hw => (h3 w hw).trans_eq ?_⟩
  · rw [h2 j hj]
    simp only [K, hσ, H.reflect_zero, sub_zero]
  · simp only [K, hσ, H.reflect_zero, sub_zero, zero_add]
    rw [add_sub_right_comm, hzm, ← add_smul, add_comm (m : ℤ), Nat.cast_add]

private theorem le_supNorm {v : Site} (hv : v 0 = 1) {k n : ℕ} (h : k ≤ n) : (k : ℝ) ≤ siteSupNorm ((n : ℤ) • v) := by
  have h1 : ‖((n : ℤ) • v) 0‖ ≤ ‖(n : ℤ) • v‖ := norm_le_pi_norm _ 0
  have h2 : ‖((n : ℤ) • v) 0‖ = n := by simp [hv]
  rw [siteSupNorm]
  rw [h2] at h1
  exact (Nat.cast_le.2 h).trans h1

end LatticeAnalytic

open LatticeAnalytic

/-- **Lemma 11.6, Analyticity along lattice directions** (`l.scal.analytic`, line 4106). -/
theorem twoPointAnalytic : Phi44Eps.TwoPointAnalytic.Stmt := by
  obtain ⟨C, hC, hG⟩ := exists_twoPoint_le
  refine ⟨C * 400 + 200, 1 / 5, by positivity, by norm_num, fun ε h0 hlt g hg R hR v hv x hx => ?_⟩
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, hlt.le⟩
  have hR200 : 200 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨P, P', H⟩ := exists_direction hv
  obtain ⟨n, m, z, rfl, hz, hn, hzm⟩ := H.split x R (by linarith) hx
  set l := n / 4 with hl
  have hnl : n < 4 * l + 4 := by omega
  have hln : 4 * l ≤ n := by omega
  have hnl' : (n : ℝ) < 4 * l + 4 := by exact_mod_cast hnl
  have hln' : 4 * (l : ℝ) ≤ n := by exact_mod_cast hln
  have hlR : R / 20 ≤ l := by linarith
  have hl1 : 1 ≤ l := by
    have : (0 : ℝ) < l := by linarith
    exact_mod_cast this
  obtain ⟨F, h1, h2, h3⟩ := H.exists_holomorphic hε hg l m hz hzm
  have hre {w : ℂ} (hw : ‖w‖ < R / 20) : 0 < (((n - 2 * l : ℕ) : ℂ) + w).re := by
    have h4 := (abs_le.1 (Complex.abs_re_le_norm w)).1
    rw [Complex.add_re, Complex.natCast_re, Nat.cast_sub (by omega)]
    push_cast
    linarith
  -- the size at the distance `2l`
  have hα : alphaExp ε - 3 ≤ 0 := by unfold alphaExp; linarith
  have hα' : -2 ≤ alphaExp ε - 3 := by unfold alphaExp; linarith
  have hsize (k : ℕ) (hk : l ≤ k) : twoPoint (criticalLaw ε g) ((k : ℤ) • v) ≤ C * 400 * R ^ (alphaExp ε - 3) := by
    refine (hG ε hε g hg l _ hl1 (le_supNorm H.first hk)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc (l : ℝ) ^ (alphaExp ε - 3) ≤ (20⁻¹ * R) ^ (alphaExp ε - 3) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hα
      _ = (20⁻¹ : ℝ) ^ (alphaExp ε - 3) * R ^ (alphaExp ε - 3) := Real.mul_rpow (by norm_num) hR0.le
      _ ≤ (20⁻¹ : ℝ) ^ (-2 : ℝ) * R ^ (alphaExp ε - 3) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα') (by positivity)
      _ = 400 * R ^ (alphaExp ε - 3) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]
        norm_num
  have hP : 0 ≤ R ^ (alphaExp ε - 3) := by positivity
  refine ⟨fun w => F (((n - 2 * l : ℕ) : ℂ) + w), ?_, fun w hw => ?_, fun j hj => ?_⟩
  · refine h1.comp (by fun_prop) fun w hw => ?_
    exact hre (mem_ball_zero_iff.1 hw)
  · have hB : 0 ≤ C * 400 * R ^ (alphaExp ε - 3) := by positivity
    have h5 : ‖F (((n - 2 * l : ℕ) : ℂ) + w)‖ ≤ C * 400 * R ^ (alphaExp ε - 3) := by
      refine (sq_le_sq₀ (norm_nonneg _) hB).1 ((h3 _ (hre (mem_ball_zero_iff.1 hw))).trans ?_)
      rw [pow_two]
      exact mul_le_mul (hsize _ (by omega)) (hsize _ (by omega)) (twoPoint_critical_nonneg hε hg _) hB
    refine h5.trans (mul_le_mul_of_nonneg_right (by linarith) hP)
  · have hj' : (0 : ℤ) < (n - 2 * l : ℕ) + j := by
      have h4 := (abs_lt.1 hj).1
      have h5 : (0 : ℝ) < ((n - 2 * l : ℕ) : ℝ) + j := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
      exact_mod_cast h5
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hj'.le
    have hk1 : 1 ≤ k := by omega
    have hkc : ((n - 2 * l : ℕ) : ℂ) + (j : ℂ) = (k : ℂ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
    change F (((n - 2 * l : ℕ) : ℂ) + (j : ℂ)) = _
    rw [hkc, h2 k hk1, add_assoc, ← add_smul]
    have hkn : ((2 * l + k : ℕ) : ℤ) = (n : ℤ) + j := by omega
    rw [hkn]

end Phi44Eps.Proofs
