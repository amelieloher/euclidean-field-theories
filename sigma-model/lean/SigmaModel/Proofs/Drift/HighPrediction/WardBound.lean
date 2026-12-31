module

public import SigmaModel.Proofs.Drift.HighPrediction.WardRemainder
public import SigmaModel.Proofs.Drift.HighPrediction.TensorNorm

/-!
# Locality of the Ward remainder for `DriftHighPrediction`

L2373. The lower-order entry contains every site of the remaining list
because all differentiations of the chart height use the common site.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftHighPrediction

theorem wardRemainder_bound (d k : ℕ) (hk : k = 3 ∨ k = 5) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {X : Type} [DecidableEq X] (dist : X → X → ℝ) {h : ℝ} ( _hh : 0 ≤ h)
        (T : DriftTensors d X) (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d),
        (∀ i, ‖u i‖ ≤ 1) → ‖w‖ ≤ 1 →
        ∀ R : ℝ, 0 ≤ R →
          (∀ l, l = 1 ∨ l = 3 → l < k →
            driftTensorNorm dist h (T.entry (l + 1)) ≠ ∞ ∧
              (driftTensorNorm dist h (T.entry (l + 1))).toReal ≤ R) →
          |driftWardRemainder T I u w| ≤ B * R * Real.exp (-h * tupleDiameter dist I) := by
  classical
  obtain ⟨M, hM, hb⟩ := wardRemainder_expansion d k
  let S := ({1, 3} : Finset ℕ).filter (fun l => l < k)
  let W : ℝ := ∑ l ∈ S, Fintype.card (Fin l → Fin k)
  refine ⟨(k : ℝ) * W * M, by positivity, ?_⟩
  intro X _ dist h hh T I u w hu hw R hR hr
  have : Nonempty (Fin k) := ⟨⟨0, by rcases hk with hk | hk <;> omega⟩⟩
  obtain ⟨b, hb₁, hb₂, he⟩ := hb T I u w hu
  let C := M * R * Real.exp (-h * tupleDiameter dist I)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (x : X) (l : ℕ) (hl : l ∈ S) (J : Fin l → Fin k) :
      |b x l J * T.entry (l + 1) (Fin.cons (α := fun _ => X) x (I ∘ J))
        (Fin.cons w (u ∘ J))| ≤ C := by
    by_cases hz : b x l J = 0
    · simpa [hz] using hC
    have hs (i : Fin k) : ∃ j : Fin (l + 1), Fin.cons (α := fun _ => X) x (I ∘ J) j = I i := by
      by_cases hi : I i = x
      · exact ⟨0, by simpa only [Fin.cons_zero] using hi.symm⟩
      · by_contra! hn
        apply hz (hb₂ x l J i hi fun j hj => hn j.succ ?_)
        simp [hj]
    have hdiam : tupleDiameter dist I ≤
        tupleDiameter dist (Fin.cons (α := fun _ => X) x (I ∘ J)) := by
      apply tupleDiameter_le
      intro i j
      obtain ⟨i', hi⟩ := hs i
      obtain ⟨j', hj⟩ := hs j
      rw [← hi, ← hj]
      exact dist_le_tupleDiameter _ i' j'
    have hls : l = 1 ∨ l = 3 := by simpa using (Finset.mem_filter.mp hl).1
    obtain ⟨ht, htr⟩ := hr l hls (Finset.mem_filter.mp hl).2
    have he' := entry_le ht (Fin.cons (α := fun _ => X) x (I ∘ J)) (Fin.cons w (u ∘ J))
      (fun i => Fin.cases (by simpa only [Fin.cons_zero] using hw)
        (fun j => by simpa only [Fin.cons_succ, Function.comp_apply] using hu (J j)) i)
    rw [abs_mul]
    have hlt := mul_le_mul htr
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdiam (neg_nonpos.mpr hh)))
      (Real.exp_nonneg _) hR
    exact (mul_le_mul (hb₁ x l J hls) (he'.trans hlt) (abs_nonneg _) hM).trans_eq
      (by unfold C; ring)
  let f (x : X) (l : ℕ) (J : Fin l → Fin k) :=
    b x l J * T.entry (l + 1) (Fin.cons (α := fun _ => X) x (I ∘ J)) (Fin.cons w (u ∘ J))
  have hsum (x : X) : |∑ l ∈ S, ∑ J, f x l J| ≤ W * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
      (b := ∑ l ∈ S, ∑ _ : Fin l → Fin k, C) ?_ ?_)
    · exact Finset.sum_le_sum (g := fun l => ∑ _ : Fin l → Fin k, C) (fun l hl =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => hterm x l hl J))
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, W]
      exact le_rfl
  rw [he]
  change |∑ x ∈ Finset.univ.image I, ∑ l ∈ S, ∑ J, f x l J| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (Finset.sum_le_sum (g := fun _ => W * C) fun x _ => hsum x) ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.image I).card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_image_le (f := I) (s := Finset.univ)).trans_eq (by simp)
  have hbW : 0 ≤ W := by dsimp [W]; positivity
  refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hbW hC)).trans_eq ?_
  dsimp only [C]
  ring

end SigmaModel.DriftHighPrediction

