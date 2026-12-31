module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Rescale
public import SigmaModel.Proofs.FieldLimit.LiftLocal.ScaleData

/-! FieldLiftLocal, L8008–L8012, L8030–L8033: final numerical error budgets. -/

public section

namespace SigmaModel.FieldLiftLocalAux

theorem inverse_scale {m B : ℝ} {L : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B)
    (hmB : m ≤ L * B^(1/6 : ℝ)) :
    B^(-(1/6 : ℝ)) ≤ L/m ∧ (Real.sqrt B)⁻¹ ≤ L/m := by
  have hm0 : 0 < m := by linarith
  have hB0 : 0 < B := by linarith
  have hb : 0 < B^(1/6 : ℝ) := Real.rpow_pos_of_pos hB0 _
  have h₁ : B^(-(1/6 : ℝ)) ≤ L/m := by
    rw [Real.rpow_neg hB0.le, inv_eq_one_div]
    exact (div_le_div_iff₀ hb hm0).mpr (by simpa using hmB)
  refine ⟨h₁,?_⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hB0.le]
  exact (Real.rpow_le_rpow_of_exponent_le hB (by norm_num)).trans h₁

/-- The square-root time is exactly the product of the cell normalization and
the relative field scale. -/
theorem field_time_scale {L k : ℕ} [NeZero L] {r m B β : ℝ}
    (hm : 0 < m) (hB : 0 < B) (_hβ : 0 < β) (hr : r = m*(L : ℝ)^k) :
    Real.sqrt (pointTime β r) * Real.sqrt B =
      m * ((L : ℝ)^k * Real.sqrt (B/β)) := by
  rw [pointTime,hr,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),
    Real.sqrt_div hB.le]
  ring

/-- A coefficient common to the normalized copy and the spatial gradient bound
can be taken outside the sum over lift levels. -/
theorem scaled_telescope {L k : ℕ} [NeZero L] {m B β ρ C G K D : ℝ}
    (hm : 1 ≤ m) (hB : 1 ≤ B) (hβ : 0 < β) (hρ : 0 < ρ)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (S : ℕ → ℝ) (hS : ∀ i ≤ k, 0 < S i)
    (hG' : G ≤ K * (m⁻¹^2 + m⁻¹ / Real.sqrt B) * D)
    (hs : m * (m⁻¹^2+m⁻¹ / Real.sqrt B) *
      (∑ i ∈ Finset.range k, Real.sqrt (S i/B) * ρ^(k-i-1)) ≤ C * (1+L) / m)
    (A : ℝ) (hA : 0 ≤ A) :
    m / ((L : ℝ)^k * Real.sqrt (B/β)) *
      (∑ i : Fin k, A * (L : ℝ)^k * Real.sqrt (S i/β) * ρ^(k-i.val-1) * G) ≤
      A * K * C * (1+L) / m * D := by
  have hB0 : 0 < B := by linarith
  have hL : 0 < (L : ℝ)^k := pow_pos (by exact_mod_cast NeZero.pos L) _
  have ht : 0 < Real.sqrt (B/β) := Real.sqrt_pos.mpr (div_pos hB0 hβ)
  have he (i : Fin k) : Real.sqrt (S i/β) / Real.sqrt (B/β) = Real.sqrt (S i/B) := by
    rw [Real.sqrt_div (hS i i.isLt.le).le,Real.sqrt_div hB0.le, Real.sqrt_div (hS i i.isLt.le).le]
    field_simp [Real.sqrt_ne_zero'.mpr hβ, Real.sqrt_ne_zero'.mpr hB0]
  have he' : m / ((L : ℝ)^k * Real.sqrt (B/β)) *
      (∑ i : Fin k, A * (L : ℝ)^k * Real.sqrt (S i/β) * ρ^(k-i.val-1) * G) =
      m * A * G * ∑ i : Fin k, Real.sqrt (S i/B) * ρ^(k-i.val-1) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← he i]
    field_simp [hL.ne',ht.ne']
  rw [he']
  have hsum : 0 ≤ ∑ i : Fin k, Real.sqrt (S i/B) * ρ^(k-i.val-1) := by positivity
  calc
    _ ≤ m * A * (K * (m⁻¹^2 + m⁻¹/Real.sqrt B) * D) *
        ∑ i : Fin k, Real.sqrt (S i/B) * ρ^(k-i.val-1) := by gcongr
    _ = A*K*D * (m * (m⁻¹^2 + m⁻¹/Real.sqrt B) *
        ∑ i : Fin k, Real.sqrt (S i/B) * ρ^(k-i.val-1)) := by ring
    _ ≤ A*K*D * (C*(1+L)/m) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.sqrt (S i/B) * ρ^(k-i-1))]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- Combine all three error estimates at the selected scale. -/
theorem three_error_budget {L k : ℕ} [NeZero L] {m B β ρ Cp Cg Cch Cs Cc Cw Dc Cr P M : ℝ}
    (hm : 1 ≤ m) (hB : 1 ≤ B) (hβ : 0 < β) (hρ : 0 < ρ) (hmB : m ≤ L*B^(1/6 : ℝ))
    (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg) (hCch : 0 ≤ Cch) (_hCs : 0 ≤ Cs) (hCc : 0 ≤ Cc)
    (hCw : 0 ≤ Cw) (hDc : 0 ≤ Dc) (hCr : 0 ≤ Cr) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (S : ℕ → ℝ) (hS : ∀ i ≤ k, 0 < S i)
    (hs : m*(m⁻¹^2+m⁻¹/Real.sqrt B)*
      (∑ i ∈ Finset.range k, Real.sqrt (S i/B)*ρ^(k-i-1)) ≤ Cs*(1+L)/m)
    (W W' w G N : ℝ) (hw : w ≤ Cw*M/m) (hW : W ≤ Cw*M/m)
    (hW' : W' ≤ 2*Cw*M/m^2)
    (hG : G ≤ 2*P*(W'+Cch/Real.sqrt B*(Real.sqrt 2*W)))
    (hN : N ≤ 2*P*(Cch/Real.sqrt B*W)) :
    let t := (L : ℝ)^k * Real.sqrt (B/β)
    let Kg := 2*P*(2*Cw+Real.sqrt 2*Cch*Cw)
    let K₁ := Cp*P*Cg*Kg*Cs*(1+L)
    let K₂ := Cp*P*(2*P*Cch*Cw)*L
    let K₃ := Cc*(1+Dc)*Cw*L
    let C := 1+Cr+K₁+K₂+K₃
    let d := ∑ i : Fin k, Cp*P*Cg*(L : ℝ)^k*Real.sqrt (S i/β)*ρ^(k-i.val-1)*G
    let e := Cp*t*P*N
    let fErr := m*Cc*(1+Dc)*B^(-(1/6 : ℝ))*w
    fErr+(m/t)*(d+e) ≤ C/m*M := by
  intro t Kg K₁ K₂ K₃ C d e fErr
  have hm0 : 0 < m := by linarith
  have hB0 : 0 < B := by linarith
  have hroot : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB0
  have ht : 0 < t := mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _)
    (Real.sqrt_pos.mpr (div_pos hB0 hβ))
  have hG' : G ≤ Kg*(m⁻¹^2+m⁻¹/Real.sqrt B)*M := by
    refine hG.trans ?_
    calc
      _ ≤ 2*P*(2*Cw*M/m^2+(Cch/Real.sqrt B)*(Real.sqrt 2*(Cw*M/m))) := by
        gcongr
      _ = 2*P*(2*Cw*(m⁻¹^2*M) + Real.sqrt 2*Cch*Cw*(m⁻¹/Real.sqrt B*M)) := by
        field_simp [hm0.ne',hroot.ne']
      _ ≤ Kg*(m⁻¹^2+m⁻¹/Real.sqrt B)*M := by
        calc
          _ ≤ 2*P*((2*Cw+Real.sqrt 2*Cch*Cw)*(m⁻¹^2*M) +
              (2*Cw+Real.sqrt 2*Cch*Cw)*(m⁻¹/Real.sqrt B*M)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add
            · apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact le_add_of_nonneg_right (by positivity)
            · apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact le_add_of_nonneg_left (by positivity)
          _ = _ := by dsimp [Kg]; ring
  have hD' : (m/t)*d ≤ K₁/m*M :=
    scaled_telescope hm hB hβ hρ (by dsimp [Kg]; positivity) hM S hS hG' hs
      (Cp*P*Cg) (by positivity)
  obtain ⟨hpow,hsqrt⟩ := inverse_scale hm hB hmB
  have hE' : (m/t)*e ≤ K₂/m*M := by
    have hn' : N ≤ 2*P*(Cch/Real.sqrt B*(Cw*M/m)) := hN.trans (by gcongr)
    calc
      _ = m*Cp*P*N := by dsimp [e]; field_simp [ht.ne']
      _ ≤ m*Cp*P*(2*P*(Cch/Real.sqrt B*(Cw*M/m))) := by gcongr
      _ = Cp*P*(2*P*Cch*Cw)*M*(Real.sqrt B)⁻¹ := by field_simp [hm0.ne',hroot.ne']
      _ ≤ _ := by
        dsimp [K₂]
        calc
          _ ≤ Cp*P*(2*P*Cch*Cw)*M*(L/m) := by gcongr
          _ = _ := by ring
  have hF' : fErr ≤ K₃/m*M := by
    calc
      _ ≤ m*Cc*(1+Dc)*B^(-(1/6 : ℝ))*(Cw*M/m) := by
        dsimp [fErr]; gcongr
      _ = Cc*(1+Dc)*Cw*M*B^(-(1/6 : ℝ)) := by field_simp [hm0.ne']
      _ ≤ Cc*(1+Dc)*Cw*M*(L/m) := by gcongr
      _ = _ := by dsimp [K₃]; ring
  rw [mul_add]
  refine (add_le_add hF' (add_le_add hD' hE')).trans ?_
  have hc' : K₃+K₁+K₂ ≤ C := by dsimp [C]; linarith
  calc
    _ = (K₃+K₁+K₂)/m*M := by ring
    _ ≤ _ := by gcongr

end SigmaModel.FieldLiftLocalAux
