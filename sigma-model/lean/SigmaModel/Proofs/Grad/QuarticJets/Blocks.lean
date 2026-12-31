module

public import SigmaModel.Proofs.Grad.QuarticJets.Terms

/-!
# Geometric quartic terms for GradQuarticJets, P2:L2532–2534

Adapted from `SigmaModel/Proofs/Stiff/Taylor/Blocks.lean` in the sigma-model
repository. The pair bounds retain the small rate
needed to sum them against the precision entries.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.GradQuarticJets

open SigmaModel.Compact SigmaModel.Stiff
open ConditionalTaylor (Consts Funs JetData hat_contDiffOn norm_hat_sub_unit norm_spin)

namespace Pt

variable {K : Consts} {d : ℕ} (P : Pt K d)

/-- The block part of the observation term. -/
noncomputable def blockTerm (Y : P.g.Y) (p : P.Par) : ℝ :=
  (1 - ‖P.mY Y p‖) *
    (‖P.Vh Y p - hat (P.mY Y p)‖ ^ 2 / 2 - (1 - ‖P.mY Y p‖) / 2)

variable (F : Funs d K.χ)

include F

theorem mY_sub_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ Y, P.Q.Bd Y 4 (fun p => P.mY Y p - P.mY Y P.p₀) 1 C 0 := by
  obtain ⟨Cq, hCq, hq⟩ := qx_sub_bd F
  refine ⟨Cq, hCq, fun P Y => ?_⟩
  have h : ∀ x, P.Q.Bd Y 4
      (fun p => P.g.Q P.D.φ Y x • (P.qx x p - P.qx x P.p₀)) 1 (P.g.Q P.D.φ Y x * Cq) 0 := by
    intro x
    by_cases h0 : P.g.Q P.D.φ Y x = 0
    · have hz : P.Q.Bd Y 4 (fun _ => (0 : Amb (d+1))) 1 0 0 :=
        JetData.Bd.const le_rfl (by simp)
      refine (hz.congr fun p _ => ?_).mono le_rfl le_rfl (by rw [h0, zero_mul])
      rw [h0, zero_smul]
    · have hx := (hq P x).const_smul (P.g.Q P.D.φ Y x)
      rw [P.Q_index h0, abs_of_nonneg (P.Q_nonneg Y x)] at hx
      exact hx
  refine ((JetData.Bd.sum (Q := P.Q) Finset.univ fun x _ => h x).congr
    fun p _ => ?_).mono le_rfl le_rfl ?_
  · simp only [mY, smul_sub, Finset.sum_sub_distrib]
  · rw [← Finset.sum_mul, P.Q_sum, one_mul]

theorem mY_norm_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ Y, P.Q.Bd Y 4 (fun p => ‖P.mY Y p‖ - 1) 2 C 0 := by
  obtain ⟨Cd, hCd, hd⟩ := qx_diff_bd F
  have hΓ := Γ_nonneg F
  let Ct : ℝ := 2 ^ 4 * Cd * Cd
  refine ⟨max Ct (JetData.compConst 4 F.Γ Ct),
    le_max_of_le_right (JetData.compConst_nonneg hΓ _), fun P Y => ?_⟩
  let c : P.g.X → ℝ := fun x => P.g.Q P.D.φ Y x
  have hpair : ∀ x x', P.Q.Bd Y 4
      (fun p => (-(c x * c x') / 2) • inner ℝ (P.qx x p - P.qx x' p) (P.qx x p - P.qx x' p))
      2 (c x * c x' * Ct) 0 := by
    intro x x'
    have hc : 0 ≤ c x * c x' := mul_nonneg (P.Q_nonneg Y x) (P.Q_nonneg Y x')
    have hCt : 0 ≤ Ct := by positivity
    by_cases h0 : c x * c x' = 0
    · have hz : P.Q.Bd Y 4 (fun _ => (0 : ℝ)) 2 0 0 := JetData.Bd.const le_rfl (by simp)
      refine (hz.congr fun p _ => ?_).mono le_rfl le_rfl (by rw [h0, zero_mul])
      rw [h0, neg_zero, zero_div, zero_smul]
    obtain ⟨hx, hx'⟩ := mul_ne_zero_iff.mp h0
    have h1 := P.Q_index hx
    have h2 := P.Q_index hx'
    have h := hd P x x' (h2.trans h1.symm)
    rw [h1] at h
    refine ((h.inner h).const_smul (-(c x * c x') / 2)).mono le_rfl le_rfl ?_
    rw [abs_div, abs_neg, abs_of_nonneg hc, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith) hCt
  have ht : P.Q.Bd Y 4 (fun p => ‖P.mY Y p‖ ^ 2 - 1) 2 Ct 0 := by
    refine ((JetData.Bd.sum (Q := P.Q) Finset.univ fun x _ =>
      JetData.Bd.sum (Q := P.Q) Finset.univ fun x' _ => hpair x x').congr
        fun p hp => ?_).mono le_rfl le_rfl ?_
    · have hs : ∑ x, c x = 1 := P.Q_sum Y
      have hn : ‖P.mY Y p‖ ^ 2 = ∑ x, ∑ x', c x * c x' * inner ℝ (P.qx x p) (P.qx x' p) := by
        rw [← real_inner_self_eq_norm_sq, mY, sum_inner]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
      have he : ∀ x x', (-(c x * c x') / 2) •
          inner ℝ (P.qx x p - P.qx x' p) (P.qx x p - P.qx x' p) =
          c x * c x' * inner ℝ (P.qx x p) (P.qx x' p) - c x * c x' := by
        intro x x'
        rw [smul_eq_mul, real_inner_self_eq_norm_sq, norm_sub_sq_real, P.norm_qx hp,
          P.norm_qx hp]
        ring
      simp only [he, Finset.sum_sub_distrib]
      rw [hn, ← Finset.sum_mul_sum, hs, one_mul]
    · simp only [← Finset.sum_mul, ← Finset.mul_sum, c, P.Q_sum, mul_one, one_mul, le_refl]
  refine P.norm_sub_one_bd F ht (fun p hp => P.mY_ne hp Y) ?_
  rw [P.mY_base]
  have h := P.m0_norm P.z Y
  exact ⟨h.1.le, h.2⟩

theorem mean_residual_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ Y, P.Q.Bd Y 4 (fun p => P.Vh Y p - hat (P.mY Y p)) 1 C 0 := by
  obtain ⟨CV, hCV, hV⟩ := Vh_sub_bd F
  obtain ⟨Cm, hCm, hm⟩ := mY_sub_bd F
  have hΓ := Γ_nonneg F
  have hB : 0 ≤ K.B := K.B_pos.le
  have hS : 0 ≤ K.S := zero_le_one.trans K.S_pos
  let Ch : ℝ := JetData.compConst 4 F.Γ Cm
  have hCh : 0 ≤ Ch := JetData.compConst_nonneg hΓ _
  refine ⟨CV + Ch + 2 * (1 + 4 * (K.B * K.S)), by positivity, fun P Y => ?_⟩
  have hms : ContDiffOn ℝ (⊤ : ℕ∞) (P.mY Y) P.Q.U :=
    ((hm P Y).smooth.add (contDiffOn_const (c := P.mY Y P.p₀))).congr
      fun p _ => (sub_add_cancel _ _).symm
  have h0 : 3 / 4 < ‖P.mY Y P.p₀‖ ∧ ‖P.mY Y P.p₀‖ ≤ 5 / 4 := by
    rw [P.mY_base]
    exact P.m0_norm P.z Y
  have hh := JetData.bd_comp_sub (g := hat) (f := P.mY Y) (W := {v | v ≠ 0}) (Γ := F.Γ)
    isOpen_ne (hat_contDiffOn _) hms (fun p hp => P.mY_ne hp Y) hΓ (fun k hk => by
      refine F.hatB _ ?_ k hk
      change (1/2 ≤ ‖P.mY Y P.p₀‖ ∧ ‖P.mY Y P.p₀‖ ≤ 2)
      constructor <;> linarith [h0.1, h0.2]) (hm P Y) zero_le_one
  have h3 : P.Q.Bd Y 4 (fun _ => P.Vh Y P.p₀ - hat (P.mY Y P.p₀)) 1
      (2 * (1 + 4 * (K.B * K.S))) 0 := by
    refine JetData.Bd.const (by positivity) ?_
    change ‖P.Vh Y P.p₀ - hat (P.mY Y P.p₀)‖ ≤ 2 * (1 + 4 * (K.B * K.S)) * P.τ ^ (1 : ℤ)
    have hne : P.mY Y P.p₀ ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) h0.1)
    have h := norm_hat_sub_unit hne (norm_spin (P.V Y))
    have hn := P.m0_near P.z Y
    rw [← P.mY_base] at hn
    rw [P.Vh_base, norm_sub_rev, zpow_one]
    linarith
  refine (((hV P Y).sub hh).add h3).congr fun p _ => ?_
  change P.Vh Y p - hat (P.mY Y p) = (P.Vh Y p - P.Vh Y P.p₀) -
    (hat (P.mY Y p) - hat (P.mY Y P.p₀)) + (P.Vh Y P.p₀ - hat (P.mY Y P.p₀))
  abel

theorem blockTerm_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ Y, P.Q.Bd Y 4 (P.blockTerm Y) 4 C 0 := by
  obtain ⟨Cn, hCn, hn⟩ := mY_norm_bd F
  obtain ⟨Cs, hCs, hs⟩ := mean_residual_bd F
  refine ⟨2 ^ 4 * Cn * (2⁻¹ * (2 ^ 4 * Cs * Cs) + 2⁻¹ * Cn), by positivity, fun P Y => ?_⟩
  have h1 := (hn P Y).neg
  have h2 := (((hs P Y).inner (hs P Y)).const_smul 2⁻¹).mono le_rfl le_rfl
    (show |(2⁻¹ : ℝ)| * (2 ^ 4 * Cs * Cs) ≤ 2⁻¹ * (2 ^ 4 * Cs * Cs) by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)])
  have h3 := ((hn P Y).const_smul 2⁻¹).mono le_rfl le_rfl
    (show |(2⁻¹ : ℝ)| * Cn ≤ 2⁻¹ * Cn by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)])
  have h := h1.mul (h2.add h3)
  refine h.congr fun p _ => ?_
  unfold blockTerm
  simp only [real_inner_self_eq_norm_sq, smul_eq_mul]
  ring

/-- The product of two radial defects. -/
theorem pairAA_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d, ∀ x x' : P.g.X,
    P.Q.Bd (P.g.index x) 4
      (fun p => (P.hh x p - ‖P.PV x p‖) * (P.hh x' p - ‖P.PV x' p‖) *
        inner ℝ (P.Th x p) (P.Th x' p)) 4
      (C * Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index x'))) 0 := by
  obtain ⟨Ca, hCa, ha⟩ := a_bd F
  obtain ⟨CT, hCT, hT⟩ := Th_bd F
  refine ⟨2 ^ 4 * (2 ^ 4 * Ca * Ca) * (2 ^ 4 * CT * CT), by positivity, fun P x x' => ?_⟩
  set δ := P.dist (P.g.index x) (P.g.index x') with hδ
  have h1 := (ha P x').anchor (P.g.index x)
  have h2 := (hT P x').anchor (P.g.index x)
  have h := ((ha P x).mul h1).mul ((hT P x).inner h2)
  refine h.mono le_rfl (by norm_num) ?_
  change 2 ^ 4 * (2 ^ 4 * Ca * (Ca * Real.exp (K.r * δ))) *
    (2 ^ 4 * CT * (CT * Real.exp (K.r * δ))) ≤
      2 ^ 4 * (2 ^ 4 * Ca * Ca) * (2 ^ 4 * CT * CT) * Real.exp (2 * K.r * δ)
  have he : Real.exp (K.r * δ) * Real.exp (K.r * δ) ≤ Real.exp (2 * K.r * δ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    ring_nf
    exact le_rfl
  refine le_of_eq_of_le (b := 2 ^ 4 * (2 ^ 4 * Ca * Ca) * (2 ^ 4 * CT * CT) *
    (Real.exp (K.r * δ) * Real.exp (K.r * δ))) (by ring) ?_
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- A radial defect times the normal part of a neighbouring tangential spin. -/
theorem pairAE_bd (hr : 0 < K.r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d, ∀ x x' : P.g.X,
    P.Q.Bd (P.g.index x) 4
      (fun p => (P.hh x p - ‖P.PV x p‖) * inner ℝ (P.Th x p - P.Th x' p) (P.ex x' p)) 4
      (C * Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index x'))) 0 := by
  obtain ⟨Ca, hCa, ha⟩ := a_bd F
  obtain ⟨CT, hCT, hT⟩ := Th_diff_bd F hr
  obtain ⟨Ce, hCe, he⟩ := ex_bd F
  refine ⟨2 ^ 4 * Ca * (2 ^ 4 * CT * Ce), by positivity, fun P x x' => ?_⟩
  set δ := P.dist (P.g.index x) (P.g.index x') with hδ
  have h2 := (he P x').anchor (P.g.index x)
  have h := (ha P x).mul ((hT P x x').inner h2)
  refine h.mono le_rfl (by norm_num) ?_
  change 2 ^ 4 * Ca * (2 ^ 4 * (CT * Real.exp (K.r * δ)) * (Ce * Real.exp (K.r * δ))) ≤
    2 ^ 4 * Ca * (2 ^ 4 * CT * Ce) * Real.exp (2 * K.r * δ)
  have hex : Real.exp (K.r * δ) * Real.exp (K.r * δ) ≤ Real.exp (2 * K.r * δ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    ring_nf
    exact le_rfl
  refine le_of_eq_of_le (b := 2 ^ 4 * Ca * (2 ^ 4 * CT * Ce) *
    (Real.exp (K.r * δ) * Real.exp (K.r * δ))) (by ring) ?_
  exact mul_le_mul_of_nonneg_left hex (by positivity)


end Pt

end SigmaModel.GradQuarticJets
