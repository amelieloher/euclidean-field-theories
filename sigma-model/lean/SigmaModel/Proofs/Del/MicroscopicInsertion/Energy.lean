module

public import SigmaModel.Proofs.Del.MicroscopicInsertion.Box
public import SigmaModel.Proofs.Del.MicroscopicInsertion.Profile
import SigmaModel.Proofs.Del.InsertionImage.Profile

/-! Energy of the microscopic insertion on the insertion event, P2:L3960–3992. -/

public section

namespace SigmaModel.DelMicroscopicInsertion

open Del Compact Bg DelInsertionImage

noncomputable section

variable {R : ℕ} [NeZero R]

private theorem bondEnergy_le {a b a' b' : Sph 3} {k : ℝ}
    (ha : ‖(a : Amb 3) - a'‖ ≤ k) (hb : ‖(b : Amb 3) - b'‖ ≤ k) :
    1 / 2 * ‖(a : Amb 3) - b‖ ^ 2 ≤ 1 / 2 * ‖(a' : Amb 3) - b'‖ ^ 2 + 4 * k := by
  have h₀ : 0 ≤ k := (norm_nonneg _).trans ha
  have h₂ (v w : Sph 3) : ‖(v : Amb 3) - w‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num)
  have hdiff : ‖(a : Amb 3) - b‖ - ‖(a' : Amb 3) - b'‖ ≤ 2 * k := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [show ((a : Amb 3) - b) - ((a' : Amb 3) - b') = (a - a') - (b - b') by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hsum : ‖(a : Amb 3) - b‖ + ‖(a' : Amb 3) - b'‖ ≤ 4 := by linarith [h₂ a b, h₂ a' b']
  have hmul := mul_le_mul hdiff hsum (by positivity) (show 0 ≤ 2 * k by positivity)
  nlinarith only [hmul]

private theorem energy_le_of_bond_le (q q' w : Spins R 3) (A : Finset (Site R R))
    (k : ℝ) (h :
      ∀ x i, bondEnergy 1 q' x i ≤ bondEnergy 1 q x i + bondEnergy 1 w x i +
        if x ∈ A then 4 * k else 0) :
    torusEnergy 1 q' ≤ torusEnergy 1 q + torusEnergy 1 w + 8 * A.card * k := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  calc
    _ ≤ ∑ i : Fin 2, ∑ x : Site R R, (bondEnergy 1 q x i + bondEnergy 1 w x i +
        if x ∈ A then 4 * k else 0) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => h x i
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      ring

theorem energy_increment {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) {D s t : ℝ}
    (hD : 1 ≤ D) (hs : 1 ≤ s) (hbox : Box R D s)
    (p : Site R R) (v : Sph 2) (sign : Fin 2) {q : Spins R 3} (hq : q ∈ insertionEvent D s p) :
    let b := q (baseSite D s p)
    let w := exactInsert ψ (D * s) t frame p 0 b v sign (fun _ => b)
    torusEnergy 1 (insertionMap ψ (D * s) t frame p (baseSite D s p) v sign q) ≤
      torusEnergy 1 q + torusEnergy 1 w + 20000 * D^3 / s := by
  classical
  intro b w
  have hr : 0 < D * s := by linarith [hbox.radius_one]
  have hs' : 0 < s := by linarith
  let q' := insertionMap ψ (D * s) t frame p (baseSite D s p) v sign q
  let A := Finset.univ.filter fun x => InBox p (boxWidth D s) x
  let k := 20 * D / s^3
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hclose (x : Site R R) (hx : InBox p (boxWidth D s) x) :
      ‖(q' x : Amb 3) - (w x : Amb 3)‖ ≤ k := by
    rw [show (w x : Amb 3) = _ from exact_coord hψ hr hf t p x b v sign]
    have hunit : ‖profileAt ψ (D * s) t frame b v sign (faceOffset p x)‖ = 1 := by
      rw [profileAt_norm hf]
      exact (plane_unit_far hψ hr t (faceOffset_ne_zero p x)).1
    change ‖(q' x : Amb 3) - profileAt ψ (D * s) t frame b v sign (faceOffset p x)‖ ≤ k
    rw [insertionMap_dist_profile hf ψ _ _ p (baseSite D s p) v sign q x
      (faceOffset_ne_zero p x) hunit]
    exact hbox.oscillation hq hx hs'
  have hb (x : Site R R) (i : Fin 2) :
      bondEnergy 1 q' x i ≤ bondEnergy 1 q x i + bondEnergy 1 w x i +
        if x ∈ A then 4 * k else 0 := by
    let e : Bond R := (x, i)
    by_cases he : ‖faceOffset p e.1‖ < 2 * (D * s) ∨ ‖faceOffset p e.tip‖ < 2 * (D * s)
    · obtain ⟨hx, hy⟩ := hbox.touches p e he
      have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hle := bondEnergy_le (hclose e.1 hx) (hclose e.tip hy)
      rw [ite_eq_left hxA]
      have hq0 : 0 ≤ bondEnergy 1 q x i := by unfold bondEnergy; positivity
      change bondEnergy 1 q' x i ≤ bondEnergy 1 q x i + bondEnergy 1 w x i + 4 * k
      change bondEnergy 1 q' x i ≤ bondEnergy 1 w x i + 4 * k at hle
      exact hle.trans (by linarith)
    · push Not at he
      have hfix (y : Site R R) (hy : 2 * (D * s) ≤ ‖faceOffset p y‖) : q' y = q y :=
        insertion_fixed hψ hr hf t p (baseSite D s p) y v sign q (Or.inr hy)
      have heq : bondEnergy 1 q' x i = bondEnergy 1 q x i := by
        unfold bondEnergy
        rw [hfix x he.1, hfix (x + step R R i) he.2]
      rw [heq]
      have h₁ : 0 ≤ bondEnergy 1 w x i := by unfold bondEnergy; positivity
      have h₂ : 0 ≤ if x ∈ A then 4 * k else 0 := by split <;> positivity
      linarith
  have hA : (A.card : ℝ) ≤ (11 * (D * s)) ^ 2 := by
    refine (card_le_of_inBox hbox.width_nonneg A (fun x hx => (Finset.mem_filter.mp hx).2)).trans ?_
    apply pow_le_pow_left₀ (by exact add_nonneg (mul_nonneg two_pos.le
      (by exact_mod_cast hbox.width_nonneg)) zero_le_one)
    linarith [hbox.narrow, hbox.radius_one]
  refine (energy_le_of_bond_le q q' w A k hb).trans (add_le_add_right ?_ _)
  calc
    8 * (A.card : ℝ) * k ≤ 8 * (11 * (D * s))^2 * k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hk
    _ = 19360 * D^3 / s := by dsimp [k]; field_simp; ring
    _ ≤ 20000 * D^3 / s := by gcongr; norm_num

end

end SigmaModel.DelMicroscopicInsertion
