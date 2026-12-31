module

public import Phi44Eps.Statements.S10.Comparison
import Phi44Eps.Proofs.S10.LateLaw.Configs
import Phi44Eps.Proofs.S10.LateLaw.JetForms
import Phi44Eps.Proofs.S10.LateLaw.Late
import Phi44Eps.Proofs.S10.LateLaw.Rotate
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S9.LogZ.Jet

/-!
# The distance of two late laws is bounded

Paper `paper/phi44eps.tex`, lines 3452–3460: "By Lemma 10.4 it is at most `C`." Each term of the distance is the norm of a difference. The norm of the difference is at most the norm of the first term plus a constant times the norm of the
second one, because an orthogonal transformation changes the norms of the forms by at most a factor. The powers of `ε` in Lemma 10.4 compensate the factors `ε⁻¹` and `ε⁻²`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace LateFixed

/-- The largest factor of an orthogonal transformation for the orders in the distance. -/
private noncomputable def turn : ℝ≥0∞ := ∑ l ∈ range 9, ENNReal.ofReal (9 ^ l * 9 ^ (40 * l))

private theorem turn_ne_top : turn ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top

private theorem le_turn {l : ℕ} (hl : l ≤ 8) : ENNReal.ofReal (9 ^ l * 9 ^ (40 * l)) ≤ turn :=
  single_le_sum (f := fun l : ℕ => ENNReal.ofReal (9 ^ l * 9 ^ (40 * l))) (fun _ _ => zero_le) (mem_range.2 (by omega))

private theorem add_turn_le {l : ℕ} (hl : l ≤ 8) {X Y A : ℝ≥0∞} (hX : X ≤ A) (hY : Y ≤ A) : X + ENNReal.ofReal (9 ^ l * 9 ^ (40 * l)) * Y ≤ (1 + turn) * A := by
  rw [add_mul, one_mul]
  exact add_le_add hX (mul_le_mul' (le_turn hl) hY)

private theorem jet_sub_le {c C ε : ℝ} (h5 : ε ≤ 1 / 5) {g g' : ℝ≥0∞} {lam lam' R R' : ℝ} (H : LateBounds c C ε g lam R) (H' : LateBounds c C ε g' lam' R') (O : Space ≃ₗᵢ[ℝ] Space) {l : ℕ}
    (hl : 1 ≤ l) (hl' : l ≤ 8) {A : ℝ≥0∞} (h : jetNorm ε R (logZJet ε g lam R) l ≤ A) (h' : jetNorm ε R' (logZJet ε g' lam' R') l ≤ A) :
    formNorm (jetForm ε R (logZJet ε g lam R) l - rotateForm O (jetForm ε R' (logZJet ε g' lam' R') l)) ≤ (1 + turn) * A := by
  have hJ := (logZIsLocalJet ε ⟨H.param.1, h5⟩ g lam R H.param.2.2 (one_pos.trans_le H.one_le) H.finite).2.1
  have hJ' := (logZIsLocalJet ε ⟨H'.param.1, h5⟩ g' lam' R' H'.param.2.2 (one_pos.trans_le H'.one_le) H'.finite).2.1
  refine (formNorm_sub_le _ (jetForm_measurable hJ hl H.one_le)).trans ((add_le_add le_rfl (formNorm_rotate O (jetForm_homogeneous hJ' hl H'.one_le))).trans ?_)
  exact add_turn_le hl' h h'

/-- The distance of two laws with the bounds of Lemma 10.4. -/
private theorem exists_distance_le (c C : ℝ) : ∃ D : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 5 → ∀ (g g' : ℝ≥0∞) (lam lam' R R' : ℝ), LateBounds c C ε g lam R → LateBounds c C ε g' lam' R' →
    ∀ O : Space ≃ₗᵢ[ℝ] Space, lawDistance ε O g lam R g' lam' R' ≤ ENNReal.ofReal D := by
  obtain ⟨B, hB, hdis⟩ := exists_displacement_le
  set A : ℝ≥0∞ := (1 + turn) * ENNReal.ofReal C with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, turn_ne_top⟩) ENNReal.ofReal_ne_top
  set Z : ℝ≥0∞ := ENNReal.ofReal 2 + B * (ENNReal.ofReal C + ENNReal.ofReal C) + 4 * A + 3 * A + 3 * A with hZ
  have hZt : Z ≠ ⊤ := by finiteness
  refine ⟨Z.toReal, fun ε h0 h5 g g' lam lam' R R' H H' O => ?_⟩
  rw [ENNReal.ofReal_toReal hZt]
  have h1 : ε ≤ 1 := by linarith
  have hpow {a b : ℕ} (hab : b ≤ a) : ENNReal.ofReal (C * ε ^ a) ≤ ENNReal.ofReal C * ENNReal.ofReal (ε ^ b) := by
    rw [ENNReal.ofReal_mul' (by positivity)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one h0.le h1 hab))
  have hlow : ∀ l ∈ Icc 1 4, formNorm (jetForm ε R (logZJet ε g lam R) l - rotateForm O (jetForm ε R' (logZJet ε g' lam' R') l)) ≤ A := fun l hl => by
    obtain ⟨l1, l4⟩ := mem_Icc.1 hl
    refine jet_sub_le h5 H H' O l1 (by omega) ?_ ?_
    · rcases le_or_gt l 2 with h2 | h2
      · exact H.jet_low l ⟨l1, h2⟩
      · simpa using (H.jet_high l ⟨h2, by omega⟩).trans (hpow (b := 0) (Nat.zero_le _))
    · rcases le_or_gt l 2 with h2 | h2
      · exact H'.jet_low l ⟨l1, h2⟩
      · simpa using (H'.jet_high l ⟨h2, by omega⟩).trans (hpow (b := 0) (Nat.zero_le _))
  have hhigh (l k : ℕ) (hl : 3 ≤ l) (hl' : l ≤ 8) (hk : k ≤ (l + 1) / 2 - 1) :
      formNorm (jetForm ε R (logZJet ε g lam R) l - rotateForm O (jetForm ε R' (logZJet ε g' lam' R') l)) ≤ A * ENNReal.ofReal (ε ^ k) := by
    rw [hA, mul_assoc]
    exact jet_sub_le h5 H H' O (by omega) hl' ((H.jet_high l ⟨hl, hl'⟩).trans (hpow hk)) ((H'.jet_high l ⟨hl, hl'⟩).trans (hpow hk))
  have hE4 : configNorm (latticeMeasure R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) - (latticeMeasure R' (quarticRemainder ε g' lam' R' : (Fin 4 → Site) → ℝ)).map (rotateConfig O)) ≤ A * ENNReal.ofReal (ε ^ 1) := by
    rw [hA, mul_assoc]
    exact (configNorm_sub_rotate_le (by norm_num) O _ _).trans (add_turn_le (by norm_num) (H.quartic.trans (hpow (by norm_num))) (H'.quartic.trans (hpow (by norm_num))))
  have hE6 : configNorm (latticeMeasure R (sexticRemainder ε g lam R) - (latticeMeasure R' (sexticRemainder ε g' lam' R')).map (rotateConfig O)) ≤ A * ENNReal.ofReal (ε ^ 2) := by
    rw [hA, mul_assoc]
    exact (configNorm_sub_rotate_le (by norm_num) O _ _).trans (add_turn_le (by norm_num) (H.sextic.trans (hpow le_rfl)) (H'.sextic.trans (hpow le_rfl)))
  have hdiv (k : ℕ) {x y z : ℝ≥0∞} (hx : x ≤ A * ENNReal.ofReal (ε ^ k)) (hy : y ≤ A * ENNReal.ofReal (ε ^ k)) (hz : z ≤ A * ENNReal.ofReal (ε ^ k)) :
      ENNReal.ofReal (ε ^ k)⁻¹ * (x + y + z) ≤ 3 * A := by
    have h2 : ENNReal.ofReal (ε ^ k)⁻¹ * ENNReal.ofReal (ε ^ k) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
    calc _ ≤ ENNReal.ofReal (ε ^ k)⁻¹ * (A * ENNReal.ofReal (ε ^ k) + A * ENNReal.ofReal (ε ^ k) + A * ENNReal.ofReal (ε ^ k)) := mul_le_mul' le_rfl (add_le_add (add_le_add hx hy) hz)
      _ = 3 * A * (ENNReal.ofReal (ε ^ k)⁻¹ * ENNReal.ofReal (ε ^ k)) := by ring
      _ = 3 * A := by rw [h2, mul_one]
  have hmass : ENNReal.ofReal |runningMass ε g lam R - runningMass ε g' lam' R'| ≤ ENNReal.ofReal 2 := by
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 := abs_le.1 H.mass
    have e2 := abs_le.1 H'.mass
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsum := sum_le_card_nsmul (Icc 1 4) _ A hlow
  rw [Nat.card_Icc, nsmul_eq_mul] at hsum
  unfold lawDistance
  refine add_le_add (add_le_add (add_le_add (add_le_add hmass ?_) ?_) ?_) ?_
  · exact (hdis O _ _).trans (mul_le_mul' le_rfl (add_le_add H.profile H'.profile))
  · exact hsum
  · have h3 := hdiv 1 hE4 (hhigh 5 1 (by norm_num) (by norm_num) (by norm_num)) (hhigh 6 1 (by norm_num) (by norm_num) (by norm_num))
    rwa [show (ε ^ 1)⁻¹ = ε⁻¹ by rw [pow_one]] at h3
  · exact hdiv 2 hE6 (hhigh 7 2 (by norm_num) (by norm_num) (by norm_num)) (hhigh 8 2 (by norm_num) (by norm_num) (by norm_num))

end LateFixed

open LateFixed

/-- **The distance of two late laws is bounded** (line 3458). -/
theorem lateLawDistance : Phi44Eps.LateLawDistance.Stmt := by
  filter_upwards [exists_lateBounds, criticalMassFlowCritical] with Cw h1 ⟨_, h2⟩
  refine (h1.and h2).mono fun K _ ⟨⟨c, _, C, _, ε₁, hε₁, H1⟩, ε₂, hε₂, H2⟩ => ?_
  obtain ⟨D, hD⟩ := exists_distance_le c C
  refine ⟨D, min (min ε₁ ε₂) (1 / 5), by positivity, fun ε h0 hε g₁ g₂ lam₁ hf hg₂ R₁ hw R R' hR hR₁ hR' O => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 5 := by simpa only [lt_min_iff] using hε
  obtain ⟨-, hf', hw', -⟩ := H2 ε h0.le e2 g₂ hg₂
  exact hD ε h0 e3.le g₁ g₂ lam₁ _ R R' (H1 ε h0 e1 g₁ lam₁ hf R (hw.mono fun r hr => ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR₁⟩) hR).2
    (H1 ε h0 e1 g₂ _ hf' R' (hw'.mono Set.Icc_subset_Ici_self) hR').2 O

end Phi44Eps.Proofs
