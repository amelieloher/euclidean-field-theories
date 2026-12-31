module

public import SigmaModel.Proofs.Stiff.WallDerivatives.Centres
public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Profile

/-! # PenaltyPairMoments: radial chord and scalar profile calculus, P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments

open Compact Stiff ConditionalTaylor ConditionalConvexity Set
open scoped Topology

noncomputable section

private theorem radial_jets (d : ℕ) (χ : PassProfile (1/4) (1/2)) :
    ∃ (M : ℝ) (n : ℕ), 0 ≤ M ∧ ∀ i ≤ 8, ∀ w : Amb d,
      ‖iteratedFDeriv ℝ i (radialNorm χ : Amb d → ℝ) w‖ ≤ M * (1 + ‖w‖)^n := by
  have h := (radialNorm_temperate χ : Function.HasTemperateGrowth
    (radialNorm χ : Amb d → ℝ)).2
  choose k M hM using h
  refine ⟨∑ i ∈ Finset.range 9, |M i|, ∑ i ∈ Finset.range 9, k i,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i hi w => ?_⟩
  have hm : i ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
  refine (hM i w).trans (mul_le_mul ((le_abs_self _).trans ?_) ?_ (by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) hm
  · exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
      (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hm)

/-- Radial-chord jets on the ball where the centre coordinates are valid. -/
theorem radial_chord_bd (d : ℕ) (χ : PassProfile (1/4) (1/2)) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (K : ℝ) (n : ℕ), 0 ≤ K ∧
      ∀ {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
      ∀ {Q : JetData E α} {x : α} {v w : E → Amb d},
      Q.Bd x 8 v 0 C 0 → (∀ p ∈ Q.U, ‖v p‖ < 1/2) →
      ContDiffOn ℝ (⊤ : ℕ∞) w Q.U → Q.DJ x 8 w 0 1 0 →
      Q.Bd x 8 (fun p => radialChord χ (w p) (v p)) 0 (K*(1+‖w Q.p‖)^n) 0 := by
  obtain ⟨M, n, hM, hr⟩ := radial_jets d χ
  let f := fun s : ℝ => Real.sqrt (1-s)
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) f (Iio 1) := by
    intro s hs
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => 1-s) s :=
      contDiffAt_const.sub contDiffAt_id
    exact (hc.sqrt (sub_ne_zero.mpr (ne_of_gt (show s < 1 from hs)))).contDiffWithinAt
  obtain ⟨Γ, hΓ, hΓb⟩ := JetData.compact_jets isOpen_Iio
    (isCompact_Icc (a := (0 : ℝ)) (b := 1/4))
    (fun s hs => lt_of_le_of_lt hs.2 (by norm_num)) hsm 8
  let A := max 1 (JetData.compConst 8 Γ (2^8*C*C))
  let R := max 1 (JetData.compConst 8 1 1) * M
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hR : 0 ≤ R := by positivity
  refine ⟨1+A+2^8*A*R+2^8*C, n+1, by positivity, ?_⟩
  intro E α _ _ Q x v w hv hvsmall hw hwd
  let B := 1 + ‖w Q.p‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have ha : Q.Bd x 8 (fun p => Real.sqrt (1 - ‖v p‖^2)) 0 A 0 := by
    unfold A
    have hsq : Q.Bd x 8 (fun p => ‖v p‖^2) 0 (2^8*C*C) 0 := by
      simpa only [add_zero, real_inner_self_eq_norm_sq] using hv.inner hv
    have hrange : ∀ p ∈ Q.U, ‖v p‖^2 ∈ Icc (0 : ℝ) (1/4) := fun p hp =>
      ⟨sq_nonneg _, by nlinarith [hvsmall p hp, norm_nonneg (v p)]⟩
    refine ConditionalWallDerivatives.bd_outer (g := f) isOpen_Iio hsm hsq.smooth
      (fun p hp => (hrange p hp).2.trans_lt (by norm_num)) hΓ.le
      (fun k hk => hΓb _ (hrange _ Q.mem) k hk)
      hsq.toDJ hsq.nonneg ?_ zero_le_one
    rw [show f (‖v Q.p‖^2) = Real.sqrt (1-‖v Q.p‖^2) from rfl,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact sub_le_self _ (sq_nonneg _)
  have hb : Q.Bd x 8 w 0 B 0 :=
    JetData.bd_of_DJ hw hB₀ (hwd.mono le_rfl le_rfl zero_le_one hB) (by simp [B])
  have hMb : 0 ≤ M * B^n := by positivity
  have hh := ConditionalWallDerivatives.bd_outer (R := Q) (z := x)
    (g := (radialNorm χ : Amb d → ℝ)) isOpen_univ (radialNorm_contDiff χ).contDiffOn
    hw (mapsTo_univ _ _) hMb (fun k hk => hr k hk _) hwd zero_le_one
    (by simpa [norm_iteratedFDeriv_zero] using hr 0 (by omega) (w Q.p)) hMb
  have hc : Q.Bd x 8 (fun p => radialNorm χ (w p)) 0 (R*B^n) 0 := by
    refine hh.mono le_rfl le_rfl ?_
    have he : JetData.compConst 8 (M * B^n) 1 =
        JetData.compConst 8 1 1 * (M * B^n) := by unfold JetData.compConst; ring
    change max (M*B^n) _ ≤ (max 1 (JetData.compConst 8 1 1) * M)*B^n
    rw [he, mul_assoc, max_mul_of_nonneg _ _ hMb, one_mul]
  have hone : Q.Bd x 8 (fun _ => (1 : ℝ)) 0 1 0 := JetData.Bd.const zero_le_one (by simp)
  have h := ((hone.sub ha).add ((ha.mul hc).mono le_rfl (by norm_num) le_rfl)).sub
    ((hv.inner hb).mono le_rfl (by norm_num) le_rfl)
  have he : (fun p => radialChord χ (w p) (v p)) = fun p =>
      1 - Real.sqrt (1 - ‖v p‖^2) + Real.sqrt (1 - ‖v p‖^2) * radialNorm χ (w p) -
        inner ℝ (v p) (w p) := by
    funext p
    rw [radialChord, radialNorm, radialG_eq χ (norm_nonneg _)]
  rw [he]
  refine h.mono le_rfl le_rfl ?_
  have h1 := le_mul_of_one_le_right (show 0 ≤ 1+A by positivity) (one_le_pow₀ hB (n := n+1))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ n))
    (show 0 ≤ 2^8*A*R by positivity)
  have h3 := mul_le_mul_of_nonneg_left (le_self_pow₀ hB (Nat.succ_ne_zero n))
    (show 0 ≤ 2^8*C by positivity)
  exact (by
    calc
      _ ≤ (1+A)*B^(n+1) + 2^8*A*R*B^(n+1) + 2^8*C*B^(n+1) := by
        simpa only [mul_assoc] using add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring)

end

end SigmaModel.PenaltyPairMoments
