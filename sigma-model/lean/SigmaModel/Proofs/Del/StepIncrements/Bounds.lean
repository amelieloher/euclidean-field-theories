module

public import SigmaModel.Defs.Del.Removal
public import SigmaModel.Proofs.Del.StepIncrements.Pairs
public import SigmaModel.Proofs.Del.StepIncrements.Sums

/-!
# `DelStepIncrements`: the bounds of one step (p.del.removal, P2:L3708–3724)

`step_increments` is the conclusion of the target for one step with any data: a domination of
the pair laws by omitted inputs (`n = 3`), a bound of the increments by the site gradients
(`n ≥ 4`), disks which contain the moved spins and the overlap of the labels.  `M j` is the
supremum over imposed successes and prefix lengths of the increment with the weight
`exp (c b (t-1))`.
-/

public section

namespace SigmaModel.DelStepIncrements

open Compact Hist Grad Del MeasureTheory
open scoped ENNReal

theorem step_increments {Rf Rb n : ℕ} [NeZero Rf] [NeZero Rb] {Y J : Type} [Fintype Y]
    [DecidableEq Y] [Fintype J] [LinearOrder J]
    (p : StepData (Site Rf Rf) Y (Site Rb Rb) J n) (o : PrefixOrder p)
    (ν : Finset (Site Rf Rf) → Measure (Spins Rf n)) (f : Spins Rf n → ℂ)
    {b c ce cp Be Bp C mB Pc Cn : ℝ} {radius b₁ : ℕ}
    (hb : 0 < b) (hBe : 0 ≤ Be) (hBp : 0 ≤ Bp) (hC : 0 ≤ C) (hmB : 0 ≤ mB)
    (hce : c ≤ ce) (hcp : c ≤ cp) (hmr : radius ≤ b₁)
    (hCn₃ : Be * ((2 * radius + 1) ^ 2 * C) ≤ Cn) (hCn₄ : Bp * C * (mB + 1) ≤ Cn)
    (hdom : ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j,
      PairDomination (o.pairLaw p F t j) ν (Be * Real.exp (-ce * b * (t - 1 : ℕ))))
    (hag : ∀ (F : Finset (J × ℕ)) (t : ℕ) (j : J) (A : Finset (Site Rf Rf)),
      (∀ x, p.block x ∈ (p.rules j).moving → x ∈ A) →
      ∀ᵐ z ∂o.pairLaw p F t j, agreesOff A z.1 z.2)
    (hcentre : ∀ j, ∃ y : Site Rf Rf, ∀ x, p.block x ∈ (p.rules j).moving →
      siteDist y x ≤ radius)
    (hov : ∀ z : Site Rb Rb,
      ((Finset.univ.filter fun j => z ∈ (p.rules j).moving).card : ℝ) ≤ C)
    (hgrad : 4 ≤ n → ∃ σ : Site Rf Rf → ℝ, (∀ x, 0 ≤ σ x) ∧ ∑ x, σ x ≤ (mB + 1) * Pc ∧
      ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j,
        (∫⁻ z, ENNReal.ofReal (‖f z.1 - f z.2‖ ^ 2) ∂o.pairLaw p F t j) ≤
          ENNReal.ofReal (Bp / b * Real.exp (-cp * b * (t - 1 : ℕ))) *
            ∑ x, if p.block x ∈ (p.rules j).moving then ENNReal.ofReal (σ x) else 0) :
    ∃ M : J → ℝ≥0∞, IncrementBound p o f c b M ∧
      (4 ≤ n → 0 ≤ Pc ∧ ∑ j, M j ≤ ENNReal.ofReal (Cn * Pc / b)) ∧
      (n = 3 → ∑ j, M j ≤ ENNReal.ofReal Cn * diskCost ν f b₁) := by
  set M : J → ℝ≥0∞ := fun j =>
    ⨆ (F : Finset (J × ℕ)) (t : ℕ) (_ : 1 ≤ t),
      ENNReal.ofReal (Real.exp (c * b * ((t - 1 : ℕ) : ℝ))) *
        pairCost f (o.pairLaw p F t j) with hM
  have hMle (j : J) (B : ℝ≥0∞)
      (h : ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t →
        ENNReal.ofReal (Real.exp (c * b * ((t - 1 : ℕ) : ℝ))) *
          pairCost f (o.pairLaw p F t j) ≤ B) : M j ≤ B :=
    iSup_le fun F => iSup_le fun t => iSup_le fun ht => h F t ht
  set moves : J → Finset (Site Rf Rf) := fun j =>
    Finset.univ.filter fun x => p.block x ∈ (p.rules j).moving with hmoves
  have hmem (j : J) (x : Site Rf Rf) : x ∈ moves j ↔ p.block x ∈ (p.rules j).moving := by
    simp [hmoves]
  have hov' (x : Site Rf Rf) : ((Finset.univ.filter fun j => x ∈ moves j).card : ℝ) ≤ C := by
    have he : (Finset.univ.filter fun j => x ∈ moves j) =
        Finset.univ.filter fun j => p.block x ∈ (p.rules j).moving := by
      ext j
      simp [hmem]
    rw [he]
    exact hov (p.block x)
  refine ⟨M, fun F t ht j => ?_, fun h4 => ?_, fun _ => ?_⟩
  · have h : ENNReal.ofReal (Real.exp (c * b * ((t - 1 : ℕ) : ℝ))) *
        pairCost f (o.pairLaw p F t j) ≤ M j :=
      le_iSup_of_le F (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
    refine (le_of_weighted h).trans_eq ?_
    congr 3
    ring
  · -- `n ≥ 4`: along the paths
    obtain ⟨σ, hσ0, hsum, hcost⟩ := hgrad h4
    have hP0 : 0 ≤ Pc := by
      have h := (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hσ0 x).trans hsum
      exact nonneg_of_mul_nonneg_right h (by linarith)
    refine ⟨hP0, ?_⟩
    have hMj (j : J) :
        M j ≤ ENNReal.ofReal (Bp / b) * ∑ x ∈ moves j, ENNReal.ofReal (σ x) := by
      refine hMle j _ fun F t ht => ?_
      refine le_weighted hcp hb.le (div_nonneg hBp hb.le) ?_
      rw [hmoves, Finset.sum_filter]
      exact hcost F t ht j
    calc ∑ j, M j
        ≤ ∑ j, ENNReal.ofReal (Bp / b) * ∑ x ∈ moves j, ENNReal.ofReal (σ x) :=
          Finset.sum_le_sum fun j _ => hMj j
      _ = ENNReal.ofReal (Bp / b) * ∑ j, ∑ x ∈ moves j, ENNReal.ofReal (σ x) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal (Bp / b) * (ENNReal.ofReal C * ∑ x, ENNReal.ofReal (σ x)) :=
          mul_le_mul_right (sum_moved_le moves C hov' _) _
      _ ≤ ENNReal.ofReal (Bp / b) *
          (ENNReal.ofReal C * ENNReal.ofReal ((mB + 1) * Pc)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hσ0 x]
          exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hsum) _) _
      _ ≤ ENNReal.ofReal (Cn * Pc / b) := by
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (div_nonneg hBp hb.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := mul_le_mul_of_nonneg_right hCn₄ (div_nonneg hP0 hb.le)
          calc _ = Bp * C * (mB + 1) * (Pc / b) := by ring
            _ ≤ Cn * (Pc / b) := h
            _ = _ := by ring
  · -- `n = 3`: the endpoint laws
    choose y hy using hcentre
    have hMj (j : J) : M j ≤ if (moves j).Nonempty then
        ENNReal.ofReal Be * diskCostAt ν f b₁ (y j) else 0 := by
      refine hMle j _ fun F t ht => ?_
      split_ifs with hne
      · have hag' : ∀ᵐ z ∂o.pairLaw p F t j,
            agreesOff (Compact.neighbourhood {y j} b₁) z.1 z.2 :=
          hag F t j _ fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y j,
            Finset.mem_singleton_self _,
            (CompactHistoryInput.siteDist_comm _ _).le.trans ((hy j x hx).trans hmr)⟩
        refine le_weighted hce hb.le hBe ?_
        exact pairCost_le_of_pairDomination (hdom F t ht j) hag' f
      · have h0 : pairCost f (o.pairLaw p F t j) = 0 := by
          refine (lintegral_congr_ae ?_).trans lintegral_zero
          filter_upwards [hag F t j ∅ fun x hx => (hne ⟨x, (hmem j x).mpr hx⟩).elim] with z hz
          have he : z.1 = z.2 := funext fun x => hz x (Finset.notMem_empty x)
          simp [he]
        rw [h0, mul_zero]
    have h := sum_disk_le moves radius C hov' y (fun j x hx => hy j x ((hmem j x).mp hx))
      (fun z => diskCostAt ν f b₁ z) (ENNReal.ofReal Be) M hMj
    refine h.trans ?_
    change _ ≤ ENNReal.ofReal Cn * ∑ z, diskCostAt ν f b₁ z
    rw [← ENNReal.ofReal_mul hBe]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCn₃) _

end SigmaModel.DelStepIncrements
