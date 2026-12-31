module

public import SigmaModel.Proofs.Stiff.RegularSize.SchurSubtraction
public import SigmaModel.Proofs.Stiff.RegularAgreement.Quadratic
public import SigmaModel.Proofs.Compact.Minimum.Chart

/-!
# Fine-field jets for RegularFieldControl

P2:L2440–2444, L2465–2471. The quadratic and the step remainder give separate
size and agreement constants, so the size bound is uniform in the agreement amplitude.
-/

public section

namespace SigmaModel.RegularFieldControl

open Compact

private theorem jet_energy_split {R n m : ℕ} [NeZero R]
    {τ : ℝ} {U : Config (Site R R) n → ℝ} (K : Matrix (Site R R) (Site R R) ℝ)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (I : Fin m → Site R R) (v : Fin m → Amb n) :
    jet U q I v = jet (remainder K U) q I v + jet (spinQuadratic K) q I v := by
  have ho := CompactMinimumTools.isOpen_ambientChart
    (CompactMinimumTools.isOpen_chart (R := R) (n := n) τ)
  have hmem := CompactMinimumTools.chart_ambient_coe _ hq
  have hnhds := ho.mem_nhds hmem
  have hm : (m : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hu := (hU.contDiffAt hnhds).of_le hm
  have hk := ((CompactQuartic.quadratic_smooth K).contDiffAt hnhds).of_le hm
  unfold jet
  rw [CompactQuartic.remainder_extension, iteratedFDeriv_sub_apply hu hk, sub_apply,
    sub_add_cancel]

/-- Fine-site jet bounds from the regular remainder and the decaying spin quadratic.
The agreement amplitude is used only through order seven. -/
theorem fine_jet_bounds (n : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℕ) [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ),
        (∀ x y, |K x y| ≤ B * Real.exp (-2 * a * siteDist x y)) →
        ∀ {τ b M' p : ℝ} {U : Config (Site R R) n → ℝ}, 0 < M' →
          Pred.StepRegular τ a b M M' p U K →
          ∀ q ∈ chart τ, ∀ m : ℕ, 1 ≤ m → m ≤ 8 →
            ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
              |jet U q I v| ≤ C * Real.exp (-a * diameter I) ∧
              (m ≤ 7 → ∀ q' ∈ chart τ, ∀ i l, (∀ x, siteDist x (I i) ≤ l → q x = q' x) →
                |jet U q I v - jet U q' I v| ≤ C * (1 + M') * Real.exp (-a * l)) := by
  classical
  choose S hS hsize using fun j : Fin 8 =>
    RegularSizeEstimate.spinQuadratic_jet_size n (j.val + 1) (by omega) ha
  choose A hA hagreement using fun j : Fin 8 =>
    RegularAgreement.quadratic_jet_agreement n (j.val + 1)
  obtain ⟨P, hP, hmass⟩ := CompactQuartic.exp_mass ha
  let C := 1 + (∑ k ∈ Finset.range 9, |M k|) + ∑ j : Fin 8, (S j * B + 2 * A j * B * P)
  have hterm (j : Fin 8) : 0 ≤ S j * B + 2 * A j * B * P := by
    exact add_nonneg (mul_nonneg (hS j).le hB)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hA j)) hB) hP.le)
  have hC : 0 < C := by
    have hm0 : 0 ≤ ∑ k ∈ Finset.range 9, |M k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs0 : 0 ≤ ∑ j, (S j * B + 2 * A j * B * P) :=
      Finset.sum_nonneg fun j _ => hterm j
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro R _ K hK τ b M' p U hM' hreg q hq m hm1 hm8 I v hv
  let j : Fin 8 := ⟨m - 1, by omega⟩
  have hj : j.val + 1 = m := by dsimp [j]; omega
  have hMj : M (max 4 m) ≤ ∑ k ∈ Finset.range 9, |M k| :=
    (le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (M k)) (Finset.mem_range.mpr (by omega)))
  have hSj := Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ j)
  have hweak (x y : Site R R) : |K x y| ≤ B * Real.exp (-a * siteDist x y) :=
    (hK x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hd : (0 : ℝ) ≤ siteDist x y := by positivity
      nlinarith [mul_nonneg ha.le hd])) hB)
  have hsize' := hsize j
  rw [hj] at hsize'
  have hA' := hagreement j
  rw [hj] at hA'
  have hrem := hreg.2.2.2 m hm1 hm8 I v hv q hq
  constructor
  · rw [jet_energy_split K hreg.1 hq]
    refine (abs_add_le _ _).trans ((add_le_add hrem.1 (hsize' R K B hB hweak q I v hv)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    dsimp only [C]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hA j)) hB) hP.le]
  · intro hm7 q' hq' i l hagree
    have harate : 0 ≤ 2 * a := by positivity
    have hhalf : 2 * a / 2 = a := by ring
    have hs : (∑ y : Site R R, Real.exp (-(2 * a / 2) * siteDist (I i) y)) ≤ P := by
      rw [hhalf]
      exact hmass R (I i)
    have hqdiff := hA' R K B (2 * a) P hB harate
      (by simpa only [neg_mul] using hK) q q' I v hv i l hagree hs
    rw [hhalf] at hqdiff
    have hrdiff := hrem.2 q' hq' i l hagree
    rw [ite_eq_left (show m < 8 by omega), mul_comm] at hrdiff
    rw [jet_energy_split K hreg.1 hq, jet_energy_split K hreg.1 hq', add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add hrdiff hqdiff).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have hC1 : 1 ≤ C := by
      have hm0 : 0 ≤ ∑ k ∈ Finset.range 9, |M k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [C]
      linarith [hterm j]
    have hCQ : 2 * A j * B * P ≤ C := by
      have hm0 : 0 ≤ ∑ k ∈ Finset.range 9, |M k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [C]
      linarith [mul_nonneg (hS j).le hB]
    nlinarith [mul_nonneg (sub_nonneg.mpr hC1) hM'.le]

end SigmaModel.RegularFieldControl
