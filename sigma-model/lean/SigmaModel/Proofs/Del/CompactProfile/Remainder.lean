module

public import SigmaModel.Proofs.Del.CompactProfile.Locality
public import SigmaModel.Proofs.Compact.Increment.Closed.CompactEnergyIncrement
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Pred.Incoming.Regular

/-!
# Remainder and tail bounds for DelCompactProfileEnergy, P2:L3990
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

open Compact Del SigmaModel.Pred

noncomputable section

variable {R : ℕ} [NeZero R]

theorem exp_neg_le_six_div_cube {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 6 / x ^ 3 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 3
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx 3), inv_mul_eq_div,
    div_le_iff₀ (Real.exp_pos _)]
  norm_num [Nat.factorial] at h
  linarith

private theorem regular_restrict {τ τ' C c : ℝ} {U : Spins R 3 → ℝ}
    (h : IsRegularEnergy τ C c U) (hτ : τ' ≤ τ) : IsRegularEnergy τ' C c U := by
  have hc : chart τ' ⊆ (chart τ : Set (Spins R 3)) :=
    fun _ hq e => (hq e).trans_le hτ
  refine ⟨h.1.mono ?_, fun a q hq => h.2.1 a q (hc hq), ?_, ?_⟩
  · rintro w ⟨hne, hw⟩
    exact ⟨hne, hc hw⟩
  · intro q hq
    exact h.2.2.1 q (hc hq)
  · intro q hq q' hq'
    exact h.2.2.2 q (hc hq) q' (hc hq')

private theorem increment_restrict {τ τ' C a : ℝ} {s₀ : ℕ} {U : Spins R 3 → ℝ}
    (hτ : τ' ≤ τ) (_hC : 1 ≤ C)
    (h₁ : IncrementMatch true τ 1 a s₀ U U) : IncrementMatch true τ' C a s₀ U U := by
  intro A A' s hs m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hq hv h0 h1
  have hc : chart τ' ⊆ (chart τ : Set (Spins R 3)) :=
    fun _ hq e => (hq e).trans_le hτ
  refine (h₁ A A' s hs m hm q₀ q₁ v₀ v₁ (hc hq₀) (hc hq₁) (hc hv₀) (hc hv₁) hq hv h0 h1).trans ?_
  gcongr

theorem stepRegular_rate {τ rate rate' b M' p : ℝ} {M : ℕ → ℝ}
    {U : Spins R 3 → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : StepRegular τ rate b M M' p U K) (hr : rate' ≤ rate)
    (hM : ∀ m, 0 ≤ M m) (hM' : 0 ≤ M') (hb : 0 ≤ b) :
    StepRegular τ rate' b M M' p U K := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro m hm hm' I v hv q hq
  obtain ⟨hd, hl⟩ := h.2.2.2 m hm hm' I v hv q hq
  constructor
  · refine hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hM _))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)
  · intro q' hq' j l ha
    refine (hl q' hq' j l ha).trans (mul_le_mul_of_nonneg_right
       (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _))) ?_)
    split <;> first | exact hM' | positivity

theorem remainder_bound {τ C c B a agr : ℝ} (hτ : 0 < τ)
    (hC : 0 < C) (hc : 0 < c) (hB : 0 < B) (ha : 0 < a) (hagr : 0 < agr)
    (s₀ : ℕ) {Ap : ℝ} (hAp : 0 < Ap) {ratio : ℝ} (hr : 1 ≤ ratio) :
    ∃ (D smin : ℝ), 0 < D ∧ 1 ≤ smin ∧ (s₀ : ℝ) + 2 ≤ smin ∧
    ∀ (R : ℕ) [NeZero R] (P : Patch R),
      smin ≤ P.scale → P.u = ratio*P.scale → P.A = Ap →
      100000*(P.u+s₀+1) < (R : ℝ) →
      ∀ (U : Spins R 3 → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K →
      (∀ x y, |K x y| ≤ B * Real.exp (-2*a*siteDist x y)) →
      IncrementMatch true τ 1 agr s₀ U U →
      |remainder K U (P.insert P.flat) - remainder K U P.flat| ≤ D / P.scale := by
  let C' := max C 1
  have hC' : 0 < C' := lt_max_of_lt_left hC
  obtain ⟨_, ρ, τ₀, _, hρ, hτ₀, _, hinc⟩ :=
    CompactEnergyIncrement.proof 3 (by decide) C' c B a agr hC' hc hB ha hagr
  obtain ⟨Br, hBr, hrem⟩ := hinc (Ap+2) (by positivity)
  let t := min τ τ₀
  have ht : 0 < t := lt_min hτ hτ₀
  let smin := max ((s₀ : ℝ)+2) (8*(Ap+2)/t+1)
  let D := Br * ((4*ratio+5)^3 + 6/ρ^3)
  have hr' : 0 ≤ ratio := by linarith
  refine ⟨D, smin, by dsimp [D]; positivity, (by
    dsimp [smin]
    exact le_max_of_le_left (by linarith [Nat.cast_nonneg (α := ℝ) s₀])), le_max_left _ _, ?_⟩
  intro R _ P hs hPu hPA hR U K hReg hHess hK hInc
  have hscale : 0 < P.scale := by linarith [P.scale_one]
  have hsmall : (P.A+2)/P.scale < t/8 := by
    rw [hPA, div_lt_iff₀ hscale]
    have h := (le_max_right ((s₀ : ℝ)+2) (8*(Ap+2)/t+1)).trans hs
    have h' := mul_le_mul_of_nonneg_left h ht.le
    have he : t * (8*(Ap+2)/t+1) = 8*(Ap+2)+t := by field_simp
    rw [he] at h'
    linarith
  have hreg' : IsRegularEnergy τ C' c U := by
    refine ⟨hReg.1, hReg.2.1, ?_, ?_⟩
    · intro q hq m hm hm' I v hv
      exact (hReg.2.2.1 q hq m hm hm' I v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · intro q hq q' hq' m hm hm' I v hv j l he
      exact (hReg.2.2.2 q hq q' hq' m hm hm' I v hv j l he).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  let l := ⌈4*P.u+4⌉₊
  have hu : 1 ≤ P.u := P.scale_one.trans P.scale_le_radius
  have hll : 4*P.u+4 ≤ (l : ℝ) := Nat.le_ceil _
  have hlu : (l : ℝ) ≤ 4*P.u+5 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4*P.u+4 by linarith)
    linarith
  have hside : 2000*(l+s₀+1) ≤ R := by
    exact_mod_cast (show (2000 : ℝ)*((l : ℝ)+s₀+1) ≤ R by linarith)
  have hl : 2 ≤ l := by exact_mod_cast (show (2 : ℝ) ≤ l by linarith)
  have hl₀ : 2*s₀+4 ≤ l := by
    have h := (le_max_left ((s₀ : ℝ)+2) (8*(Ap+2)/t+1)).trans hs
    exact_mod_cast (show (2 : ℝ)*s₀+4 ≤ l by linarith [P.scale_le_radius])
  have hflat : P.flat ∈ chart (t/8) := fun e => by
    simpa [Patch.flat, chord] using (show 0 < t/8 by positivity)
  have hv : P.insert P.flat ∈ chart (t/8) :=
    fun e => (P.flat_bond_chord e).trans_lt hsmall
  have hout (x : Site R R) (hx : x ∉ ball P.p (3*l)) : P.flat x = P.insert P.flat x := by
    apply Eq.symm
    apply P.insert_off
    intro hm
    apply hx
    apply CompactPass.ball_of_dist
    have h := faceLift_stepNorm_le (p := P.p) (x := x) P.offset_le
    rw [faceLift_stepNorm] at h
    have hm' := mem_changedDisk.mp hm
    rw [Bg.PathGeometry.dist_comm]
    exact_mod_cast (show (siteDist x P.p : ℝ) ≤ 3*(l : ℝ) by linarith)
  have he := (hrem t ht (min_le_right _ _) s₀ R U K
    (regular_restrict hreg' (min_le_left _ _)) hHess hK
    (increment_restrict (min_le_left _ _) (le_max_right _ _) hInc)
    l hl hside P.p P.flat (P.insert P.flat) hflat hv hout).2
    hl₀ P.scale⁻¹ (inv_nonneg.mpr hscale.le) (fun e _ _ => by
      constructor
      · simp [Patch.flat, chord]
        positivity
      · simpa only [hPA, div_eq_mul_inv] using P.flat_bond_chord e)
  refine he.trans ?_
  have hsL : (l : ℝ) ≤ (4*ratio+5)*P.scale := by
    rw [hPu] at hlu
    nlinarith [P.scale_one]
  have htaylor : (l : ℝ)^3 * P.scale⁻¹^4 ≤ (4*ratio+5)^3 / P.scale := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsL 3)
      (by positivity)).trans_eq ?_
    field_simp
  have hexp : Real.exp (-ρ*(l : ℝ)) ≤ (6/ρ^3)/P.scale := by
    have hh : P.scale ≤ (l : ℝ) := by linarith [P.scale_le_radius]
    have h := exp_neg_le_six_div_cube (show 0 < ρ*(l : ℝ) by positivity)
    rw [← neg_mul, mul_pow, ← div_div] at h
    refine h.trans (div_le_div_of_nonneg_left (by positivity) hscale ?_)
    nlinarith [pow_le_pow_left₀ hscale.le hh 3, P.scale_one, pow_le_pow_left₀
      (by norm_num : (0 : ℝ) ≤ 1) P.scale_one 2]
  exact (mul_le_mul_of_nonneg_left (add_le_add htaylor hexp) hBr.le).trans_eq
    (by dsimp [D]; ring)

end
end SigmaModel.DelCompactProfileEnergy
