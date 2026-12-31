module

public import SigmaModel.Proofs.Grad.TaylorJetsZero.Bounds

/-!
# Jet bounds for the predicted spin, the transported frame and the fine spin

P2:L3110–3121, for `GradTaylorJetsZero`.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.LiftFlatScore

theorem coeff_pow_le {x c w : ℝ} {m n : ℕ} (hx : x ≤ c) (hc : 0 ≤ c) (h : m ≤ n)
    (hw : 1 ≤ w) : x * w ^ m ≤ c * w ^ n :=
  mul_le_mul hx (pow_le_pow_right₀ hw h) (pow_nonneg (zero_le_one.trans hw) _) hc

/-- The jets of the predicted spin, the transported frame and the fine spin. -/
theorem site_jets (d : ℕ) {a B κ M : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hκa : 12 * κ ≤ a) (hM : Mass a M) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (S : Setup d a B κ) (s : ℝ), 0 < s → s ≤ 1 → Chords S s → ∀ (y : S.g.X),
      Scaled s 1 (c * S.om (S.g.index y) ^ 30)
        (fun t => pdir S.D y (S.path t) - hat ((S.path t).1 S.X)) ∧
      Scaled s 0 (c * S.om (S.g.index y) ^ 30) (fun t => pdir S.D y (S.path t)) ∧
      Scaled s 2 (c * S.om (S.g.index y) ^ 30) (fun t => mu S.D y (S.path t)) ∧
      Scaled s 1 (c * S.om (S.g.index y) ^ 151) (fun t => fr S.D S.V S.E y (S.path t)) ∧
      Scaled s 1 (c * S.om (S.g.index y) ^ 151)
        (fun t => spin S.D S.V S.E y (S.path t) - hat ((S.path t).1 S.X)) ∧
      Scaled s 0 (c * S.om (S.g.index y) ^ 151)
        (fun t => spin S.D S.V S.E y (S.path t)) := by
  obtain ⟨c4, hc4, hpred⟩ := pred_jets d ha hB hκ hκa hM
  obtain ⟨c5, hc5, hnorm⟩ := normalize_scaled ((B * M) ^ 2)
  obtain ⟨ce, hce, hchord⟩ := coarse_chord d a B κ hκ
  have h3 : ∀ y ∈ ({0} : Set ℝ),
      ContDiffAt ℝ 3 (fun r : ℝ => -(1 + Real.sqrt (1 - r))⁻¹) y := by
    rintro y rfl
    have h : ContDiffAt ℝ 3 (fun r : ℝ => Real.sqrt (1 - r)) 0 :=
      (contDiffAt_const.sub contDiffAt_id).sqrt (by norm_num)
    exact ((contDiffAt_const.add h).inv (by positivity)).neg
  have h4 : ∀ y ∈ ({1} : Set ℝ), ContDiffAt ℝ 3 (fun r : ℝ => (1 + r)⁻¹) y := by
    rintro y rfl
    exact (contDiffAt_const.add contDiffAt_id).inv (by norm_num)
  obtain ⟨C3, hC3, comp3⟩ := scaled_comp isCompact_singleton h3
  obtain ⟨C4, hC4, comp4⟩ := scaled_comp isCompact_singleton h4
  set a1 : ℝ := c5 * c4 ^ 5 with ha1
  set a2 : ℝ := 8 * 72 * (C3 * 72 ^ 3) with ha2
  set a3 : ℝ := 8 * a1 with ha3
  set a4 : ℝ := C4 * a3 ^ 3 with ha4
  set a5 : ℝ := 8 * a1 * 3 with ha5
  set a6 : ℝ := 8 * a5 * a4 with ha6
  set a7 : ℝ := 1 + a1 with ha7
  set a8 : ℝ := 8 * a6 * a7 with ha8
  set a9 : ℝ := 3 + a8 with ha9
  set a10 : ℝ := a1 + 8 * a2 * a1 + a9 with ha10
  set a11 : ℝ := a10 + ce with ha11
  have hc50 : 0 ≤ c5 := zero_le_one.trans hc5
  have hC30 : 0 ≤ C3 := zero_le_one.trans hC3
  have hC40 : 0 ≤ C4 := zero_le_one.trans hC4
  have e1 : 1 ≤ a1 := one_le_mul_of_one_le_of_one_le hc5 (one_le_pow₀ hc4)
  have e10 : 0 ≤ a1 := zero_le_one.trans e1
  have e2 : 0 ≤ a2 := by positivity
  have e3 : 0 ≤ a3 := by positivity
  have e4 : 0 ≤ a4 := by positivity
  have e5 : 0 ≤ a5 := by positivity
  have e6 : 0 ≤ a6 := by positivity
  have e7 : 0 ≤ a7 := by positivity
  have e8 : 0 ≤ a8 := by positivity
  have e9 : 0 ≤ a9 := by positivity
  have e11 : 0 ≤ a10 := by positivity
  have e12 : 0 ≤ a11 := by positivity
  set c : ℝ := a1 + a2 + a9 + a10 + a11 + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, by linarith, fun S s hs hs1 hch y => ?_⟩
  set w := S.om (S.g.index y) with hw
  have hw1 : 1 ≤ w := S.one_le_om hκ _
  have hw0 : 0 ≤ w := zero_le_one.trans hw1
  have hpow (n : ℕ) : 1 ≤ w ^ n := one_le_pow₀ hw1
  set e := fun t => hat ((S.path t).1 S.X) with he
  have E0 : Scaled s 0 ce e := (hchord S s hs hs1 hch S.X).2
  obtain ⟨P0, P1, P2⟩ := hpred S s hs hs1 hch y
  have hrange : ‖predv S.D y (S.path 0)‖ ^ 2 - 1 ∈ Icc (-(3/4) : ℝ) ((B * M) ^ 2) := by
    rw [S.predv_zero]
    have hlow := S.hpred y
    have hup : ‖S.g.predict S.D.φ S.D.incoming.K S.V y‖ ≤ B * M := by
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun Y _ => ?_)
        (S.sum_P_one ha hB hκ hM hκa y))
      rw [norm_smul, show ‖(S.V Y : Amb (d+1))‖ = 1 by simp, mul_one]
    constructor
    · nlinarith
    · have := pow_le_pow_left₀ (norm_nonneg _) hup 2
      linarith
  have hA : 1 ≤ c4 * w ^ 6 := one_le_mul_of_one_le_of_one_le hc4 (hpow 6)
  obtain ⟨R, T0, T1⟩ := hnorm (e := e) (b := fun t => predv S.D y (S.path t))
    hs hs1 hA P0 P1 P2 hrange
  have hA5 : c5 * (c4 * w ^ 6) ^ 5 = a1 * w ^ 30 := by
    rw [mul_pow, ← pow_mul, ha1, mul_assoc]
  rw [hA5] at R T0 T1
  change Scaled s 0 (a1 * w ^ 30) (fun t => pdir S.D y (S.path t)) at T0
  change Scaled s 1 (a1 * w ^ 30) (fun t => pdir S.D y (S.path t) - e t) at T1
  -- the fine coordinate
  have hz : Scaled s 1 (3 * w) (fun t => (S.path t).2 y) := by
    have h := Scaled.of_value (A := 0) (S.jet_fine hκ y) hs hs1
      (by rw [S.fine_zero, norm_zero, zero_mul])
    exact h.mono (max_le (by positivity) le_rfl)
  have hnz : Scaled s 2 (72 * w ^ 2) (fun t => inner ℝ ((S.path t).2 y) ((S.path t).2 y)) :=
    (hz.inner hz).mono (le_of_eq (by ring))
  have hnzA : 1 ≤ 72 * w ^ 2 := one_le_mul_of_one_le_of_one_le (by norm_num) (hpow 2)
  have hψ := comp3 hnzA (hnz.lower (m := 0) (by norm_num) hs hs1) (by
    rw [S.fine_zero, inner_zero_left]
    rfl)
  have hsmall : ∀ᶠ t in 𝓝 0, ‖(S.path t).2 y‖ < 1 := by
    have hc' : ContinuousAt (fun t => ‖(S.path t).2 y‖) 0 :=
      (((continuous_apply y).comp (continuous_snd.comp S.path_continuous)).norm).continuousAt
    refine hc'.eventually_lt_const ?_
    change ‖(S.path 0).2 y‖ < 1
    rw [S.fine_zero, norm_zero]
    exact zero_lt_one
  have hkap : Scaled s 2 (a2 * w ^ 8) (fun t => kap y (S.path t)) := by
    refine ((hnz.mul hψ).congr ?_).mono (le_of_eq (by rw [ha2]; ring))
    filter_upwards [hsmall] with t ht
    simp only [kap, real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ 1 - ‖(S.path t).2 y‖ ^ 2 := by
      nlinarith [norm_nonneg ((S.path t).2 y)]
    have h2 := Real.sq_sqrt h1
    have h3 : (1 : ℝ) + Real.sqrt (1 - ‖(S.path t).2 y‖ ^ 2) ≠ 0 := by positivity
    field_simp
    linear_combination h2
  have hmu : Scaled s 2 (c * w ^ 30) (fun t => mu S.D y (S.path t)) := by
    refine (hkap.add R).mono ?_
    calc a2 * w ^ 8 + a1 * w ^ 30 ≤ a2 * w ^ 30 + a1 * w ^ 30 :=
          add_le_add (coeff_pow_le le_rfl e2 (by norm_num) hw1) le_rfl
      _ = (a2 + a1) * w ^ 30 := by ring
      _ ≤ c * w ^ 30 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hw0 _)
  -- the transported frame
  obtain ⟨_, ⟨iso, hiso⟩, _⟩ := S.hE y
  have hEz : Scaled s 1 (3 * w) (fun t => S.E y ((S.path t).2 y)) := by
    rw [hiso]
    exact hz.map iso.toContinuousLinearMap iso.norm_toContinuousLinearMap_le
  set T := S.D.pred S.V y with hT
  have hTn : ‖T‖ = 1 := S.norm_pred y
  have hconst : Scaled s 0 1 (fun _ : Fin S.j → ℝ => T) := hTn ▸ Scaled.const hs.le hs1 T
  have hh : Scaled s 0 (a3 * w ^ 30) (fun t => inner ℝ T (pdir S.D y (S.path t))) :=
    (hconst.inner T0).mono (le_of_eq (by rw [ha3]; ring))
  have ha31 : 1 ≤ a3 := by rw [ha3]; linarith
  have hinv := comp4 (one_le_mul_of_one_le_of_one_le ha31 (hpow 30)) hh (by
    change inner ℝ T (pdir S.D y (S.path 0)) ∈ ({1} : Set ℝ)
    rw [S.pdir_zero, ← hT, real_inner_self_eq_norm_sq, hTn, one_pow]
    rfl)
  have hTE : Scaled s 1 (a5 * w ^ 31)
      (fun t => inner ℝ (pdir S.D y (S.path t)) (S.E y ((S.path t).2 y))) :=
    (T0.inner hEz).mono (le_of_eq (by rw [ha5]; ring))
  have hcoef : Scaled s 1 (a6 * w ^ 121)
      (fun t => inner ℝ (pdir S.D y (S.path t)) (S.E y ((S.path t).2 y)) *
        (1 + inner ℝ T (pdir S.D y (S.path t)))⁻¹) :=
    (hTE.mul hinv).mono (le_of_eq (by rw [ha6, ha4]; ring))
  have hsum : Scaled s 0 (a7 * w ^ 30) (fun t => T + pdir S.D y (S.path t)) := by
    refine (hconst.add T0).mono ?_
    calc 1 + a1 * w ^ 30 ≤ 1 * w ^ 30 + a1 * w ^ 30 := by
          rw [one_mul]
          exact add_le_add (hpow 30) le_rfl
      _ = a7 * w ^ 30 := by rw [ha7]; ring
  have hfr : Scaled s 1 (a9 * w ^ 151) (fun t => fr S.D S.V S.E y (S.path t)) := by
    have h := hEz.sub (hcoef.smul_fun hsum)
    refine (h.congr (Eventually.of_forall fun t => ?_)).mono ?_
    · simp only [fr, transport, ← hT, div_eq_mul_inv]
    · have h1 : 3 * w ≤ 3 * w ^ 151 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hw1 (by norm_num)) (by norm_num)
      calc _ ≤ 3 * w ^ 151 + a8 * w ^ 151 := add_le_add h1 (le_of_eq (by rw [ha8]; ring))
        _ = a9 * w ^ 151 := by rw [ha9]; ring
  have hspin : Scaled s 1 (a10 * w ^ 151)
      (fun t => spin S.D S.V S.E y (S.path t) - e t) := by
    have h := (T1.add ((hkap.smul_fun T0).lower (m := 1) (by norm_num) hs hs1)).add hfr
    refine (h.congr (Eventually.of_forall fun t => ?_)).mono ?_
    · simp only [spin]
      abel
    · have h1 : a1 * w ^ 30 ≤ a1 * w ^ 151 := coeff_pow_le le_rfl e10 (by norm_num) hw1
      have h2 : 8 * (a2 * w ^ 8) * (a1 * w ^ 30) ≤ 8 * a2 * a1 * w ^ 151 := by
        have h := coeff_pow_le (x := 8 * a2 * a1) le_rfl (by positivity)
          (show 38 ≤ 151 by norm_num) hw1
        refine le_trans (le_of_eq ?_) h
        ring
      calc _ ≤ a1 * w ^ 151 + 8 * a2 * a1 * w ^ 151 + a9 * w ^ 151 :=
            add_le_add (add_le_add h1 h2) le_rfl
        _ = a10 * w ^ 151 := by rw [ha10]; ring
  have hq : Scaled s 0 (a11 * w ^ 151) (fun t => spin S.D S.V S.E y (S.path t)) := by
    have h := (hspin.lower (m := 0) (by norm_num) hs hs1).add E0
    refine (h.congr (Eventually.of_forall fun t => (sub_add_cancel _ _).symm)).mono ?_
    calc a10 * w ^ 151 + ce ≤ a10 * w ^ 151 + ce * w ^ 151 :=
          add_le_add le_rfl (le_mul_of_one_le_right (zero_le_one.trans hce) (hpow 151))
      _ = a11 * w ^ 151 := by rw [ha11]; ring
  refine ⟨T1.mono ?_, T0.mono ?_, hmu, hfr.mono ?_, hspin.mono ?_, hq.mono ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hw0 _)

end SigmaModel.GradTaylorJetsZero
