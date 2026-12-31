module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Cal.Cancel
public import SigmaModel.Proofs.Cal.ScalarLong.Norms

/-!
# Clock bounds, the long lag and rank one tensors
For `CalScalarLong`, P2:L5041–5062. The strengths of later levels are comparable with the
earlier ones, `L` to the long lag beats every power of the strength, and a vector is a symmetric
traceless tensor of rank one.
-/

public section

namespace SigmaModel.CalScalarLong

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}

theorem clock_bounds {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1)) :
    s.H ≤ D.b i.val ∧ (s.H + (s.J - i.val : ℕ)) / r.CL ≤ D.b i.val ∧
      D.b i.val ≤ r.CL * (s.H + (s.J - i.val : ℕ)) := by
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  have hi : i.val ≤ s.J := by omega
  exact ⟨hclock.2.2.1 i.val hi, (hclock.2.2.2.2.1 i.val hi).2⟩

theorem one_le_strength {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1)) :
    1 ≤ D.b i.val :=
  hs.2.2.2.2.1.trans (clock_bounds hE i).1

/-- Strengths of coarser levels are bounded by the finer ones. -/
theorem strength_le {E : Reference D true} (hE : E.Valid r) (hCL : 0 < r.CL)
    {i m : Fin (s.J+1)} (him : i ≤ m) : D.b m.val ≤ r.CL^2 * D.b i.val := by
  have h1 := (clock_bounds hE m).2.2
  have h2 := (clock_bounds hE i).2.1
  rw [div_le_iff₀ hCL] at h2
  have h3 : ((s.J - m.val : ℕ) : ℝ) ≤ ((s.J - i.val : ℕ) : ℝ) := by
    have : i.val ≤ m.val := him
    exact_mod_cast (by omega : s.J - m.val ≤ s.J - i.val)
  have h4 : r.CL * (s.H + (s.J - m.val : ℕ)) ≤ r.CL * (D.b i.val * r.CL) :=
    mul_le_mul_of_nonneg_left (le_trans (by linarith) h2) hCL.le
  refine h1.trans (h4.trans (le_of_eq ?_))
  ring

/-- The bond term of the starting level is absorbed, P2:L5046. -/
theorem bond_scale {E : Reference D true} (hE : E.Valid r) (hCL : 0 < r.CL)
    {i w : Fin (s.J+1)} (hiw : i ≤ w) :
    (1/2 : ℝ)^(w.val - i.val) * spinNoise (D.b w.val) ≤ r.CL * spinNoise (D.b i.val) := by
  set m := w.val - i.val with hm
  have hbi : 0 < D.b i.val := lt_of_lt_of_le one_pos (one_le_strength hE i)
  have hbw : 0 < D.b w.val := lt_of_lt_of_le one_pos (one_le_strength hE w)
  have hkey : D.b i.val ≤ (r.CL * 2^m)^2 * D.b w.val := by
    have h1 := (clock_bounds hE i).2.2
    have h2 := (clock_bounds hE w).2.1
    rw [div_le_iff₀ hCL] at h2
    set t : ℝ := s.H + (s.J - w.val : ℕ) with ht
    have ht1 : 1 ≤ t := le_add_of_le_of_nonneg hs.2.2.2.2.1 (Nat.cast_nonneg _)
    have h3 : s.H + ((s.J - i.val : ℕ) : ℝ) = t + m := by
      have hw : i.val ≤ w.val := hiw
      have : s.J - i.val = (s.J - w.val) + m := by omega
      rw [ht, this]
      push_cast
      ring
    have h4 : t + m ≤ (2^m)^2 * t := by
      have h5 : (1 : ℝ) + m ≤ (2^m)^2 := by
        have h6 : 1 + m ≤ (2^m)^2 := by
          have := Nat.lt_two_pow_self (n := m)
          have h7 : 2^m ≤ (2^m)^2 := Nat.le_self_pow two_ne_zero _
          omega
        exact_mod_cast h6
      have h8 : (m : ℝ) ≤ m * t := le_mul_of_one_le_right (Nat.cast_nonneg _) ht1
      have h9 := mul_le_mul_of_nonneg_right h5 (zero_le_one.trans ht1)
      linarith
    rw [h3] at h1
    calc D.b i.val ≤ r.CL * ((2^m)^2 * t) := h1.trans (mul_le_mul_of_nonneg_left h4 hCL.le)
      _ ≤ r.CL * ((2^m)^2 * (D.b w.val * r.CL)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hCL.le
      _ = (r.CL * 2^m)^2 * D.b w.val := by ring
  have hsq : Real.sqrt (D.b i.val) ≤ r.CL * 2^m * Real.sqrt (D.b w.val) := by
    refine (Real.sqrt_le_sqrt hkey).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold spinNoise
  rw [one_div, inv_pow, ← mul_inv, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hbw)) (Real.sqrt_pos.mpr hbi),
    one_mul]
  exact hsq.trans_eq (by ring)

/-- `L` to the long lag beats every power of the strength, P2:L5058. -/
theorem rpow_le_pow_longLag {L b E : ℝ} (hL : 1 < L) (hb : 1 ≤ b) (hE : 0 ≤ E) :
    b^E ≤ Real.exp (E^2 / (4 * Real.log L)) * L ^ longLag b := by
  have hlam : 0 < Real.log L := Real.log_pos hL
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb
  set t := Real.log (2 + b) with ht
  have h1 : b^E ≤ Real.exp (E * t) := by
    rw [Real.rpow_def_of_pos hb0, mul_comm]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.log_le_log hb0 (by linarith)) hE)
  have h2 : E * t ≤ E^2 / (4 * Real.log L) + (longLag b : ℕ) * Real.log L := by
    have h3 : t^2 ≤ (longLag b : ℝ) := Nat.le_ceil _
    have h4 : E * t ≤ E^2 / (4 * Real.log L) + t^2 * Real.log L := by
      have h5 : E^2 / (4 * Real.log L) + t^2 * Real.log L - E * t =
          (2 * Real.log L * t - E)^2 / (4 * Real.log L) := by
        field_simp
        ring
      have h6 : 0 ≤ (2 * Real.log L * t - E)^2 / (4 * Real.log L) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith
    have h7 := mul_le_mul_of_nonneg_right h3 hlam.le
    linarith
  refine h1.trans ((Real.exp_le_exp.mpr h2).trans_eq ?_)
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (lt_trans one_pos hL)]

theorem setDistance_singleton {R : ℕ} (x y : Site R R) :
    Hist.setDistance {x} {y} = siteDist x y := by
  unfold Hist.setDistance
  simp

/-- A vector as a tensor of rank one. -/
@[expose] noncomputable def vecTensor (n : ℕ) : Amb n →ₗᵢ[ℝ] Tensor n 1 where
  toFun v := WithLp.toLp 2 fun i => v (i 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖(WithLp.toLp 2 fun i : Fin 1 → Fin n => v (i 0) : Tensor n 1)‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact (Equiv.funUnique (Fin 1) (Fin n)).sum_comp (fun j => ‖v j‖^2)

theorem vecTensor_mem (n : ℕ) (v : Amb n) : vecTensor n v ∈ symTraceless n 1 :=
  ⟨fun σ I => by
    rw [Subsingleton.elim (σ : Fin 1 → Fin 1) id]
    rfl,
    fun a b hab => (hab (Subsingleton.elim a b)).elim⟩

theorem tensorRot_vecTensor (n : ℕ) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) :
    Bg.tensorRot g (vecTensor n v) = vecTensor n (g v) := by
  ext i
  change (∑ j : Fin 1 → Fin n, v (j 0) *
      ∏ a, g (EuclideanSpace.single (j a) 1) (i a)) = g v (i 0)
  simp only [Fin.prod_univ_one]
  refine (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n))
    (fun j => v j * g (EuclideanSpace.single j 1) (i 0))).trans ?_
  have hv := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

end SigmaModel.CalScalarLong
