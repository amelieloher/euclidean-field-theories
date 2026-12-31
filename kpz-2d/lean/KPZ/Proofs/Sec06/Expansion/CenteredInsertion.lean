module

public import KPZ.Proofs.Sec06.Expansion.CenteredAlgebra
public import KPZ.Defs.TrialOperators

/-! The three formal heights of an insertion consume at most two, one,
and zero retained coordinates, respectively (Step 5 of the proof of Theorem 6.4). -/

open MeasureTheory Set

namespace KPZ.Expansion

private theorem centered_pair {n : ℕ} (e : Fin n ↪ Fin (n+2)) (i j : Fin (n+2))
    (μ : Measure Plane) {q p : ℕ} {W : Plane → ℝ} (hW : Measurable W)
    {U : ℝ} (hU : ∀ x, |W x| ≤ U)
    (hcard : ∀ [DecidablePred (· ∈ Set.range e)],
      (({i,j} : Finset _).filter (· ∈ Set.range e)).card ≤ p)
    {f : (Fin n → Plane) → ℝ} (hf : BoundedCentered (fun _ => μ) (q+p) f) :
    BoundedCentered (fun _ => μ) q (fun X => f (X ∘ e)*W (X i-X j)) := by
  classical
  have hh := hf.weighted_comp (μ := fun _ => μ) e {i,j}
    (g := fun X => W (X i-X j)) (hgm := hW.comp
    ((measurable_pi_apply i).sub (measurable_pi_apply j))) (fun X => hU (X i-X j))
    (fun X Y h => by rw [h i (by simp), h j (by simp)])
  have hcard' : (({i,j} : Finset _).filter (· ∈ Set.range e)).card ≤ p := hcard
  have hq : q ≤ q+p-(({i,j} : Finset _).filter (· ∈ Set.range e)).card := by omega
  simpa only [mul_comm] using hh.mono hq

/-- A formal insertion preserves (q) orders of centring when its input
orders pay the number of retained coordinates each term can use. -/
public theorem insertionJet_centered {n q : ℕ} (μ : Measure Plane) {W : Plane → ℝ}
    (hW : Measurable W) {U : ℝ} (hU : ∀ x, |W x| ≤ U)
    {f₀ f₁ f₂ : (Fin n → Plane) → ℝ}
    (h₀ : BoundedCentered (fun _ => μ) (q+2) f₀)
    (h₁ : BoundedCentered (fun _ => μ) (q+1) f₁)
    (h₂ : BoundedCentered (fun _ => μ) q f₂) :
    BoundedCentered (fun _ => μ) q (insertionJet W f₀ f₁ f₂) := by
  classical
  unfold insertionJet
  apply BoundedCentered.const_mul
  refine BoundedCentered.sum _ fun σ _ => ?_
  let e : Fin n ↪ Fin (n+2) := ⟨fun i => σ (i.castAdd 2),σ.injective.comp (Fin.castAdd_injective n 2)⟩
  let a := σ (Fin.natAdd n (0 : Fin 2))
  let b := σ (Fin.natAdd n (1 : Fin 2))
  have ha : a ∉ Set.range e := by
    rintro ⟨i,hi⟩
    have hc := congrArg Fin.val (σ.injective hi)
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,add_zero] at hc
    exact (ne_of_lt i.isLt) hc
  have hb : b ∉ Set.range e := by
    rintro ⟨i,hi⟩
    have hc := congrArg Fin.val (σ.injective hi)
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_one] at hc
    omega
  let g₁ (X : Fin n → Plane) := f₁ X-(n:ℝ)*f₀ X
  have hg₁ : BoundedCentered (fun _ => μ) (q+1) g₁ := by
    simpa only [g₁,sub_eq_add_neg,neg_mul] using h₁.add
      ((h₀.mono (by omega : q+1 ≤ q+2)).const_mul (-(n:ℝ)))
  let g₂ (X : Fin n → Plane) :=
    (f₂ X-(2*(n:ℝ)+1)*f₁ X+(n:ℝ)*(n+1)*f₀ X)/2
  have hg₂ : BoundedCentered (fun _ => μ) q g₂ := by
    simpa only [g₂,sub_eq_add_neg,neg_mul,div_eq_inv_mul] using
      ((h₂.add ((h₁.mono (by omega : q ≤ q+1)).const_mul (-(2*(n:ℝ)+1)))).add
        ((h₀.mono (by omega : q ≤ q+2)).const_mul ((n:ℝ)*(n+1)))).const_mul (2⁻¹:ℝ)
  have he (X : Fin (n+2) → Plane) : firstPositions (X ∘ σ) = X ∘ e := rfl
  simp only [he]
  refine BoundedCentered.add (BoundedCentered.add ?_ ?_) ?_
  · simp only [Finset.mul_sum]
    refine BoundedCentered.sum _ fun i _ => BoundedCentered.sum _ fun j _ => ?_
    apply centered_pair e (e i) (e j) μ hW hU ?_ h₀
    intro _
    exact (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)
  · change BoundedCentered (fun _ => μ) q (fun X => g₁ (X ∘ e)*∑ i, W (X (e i)-X a))
    simp only [Finset.mul_sum]
    refine BoundedCentered.sum _ fun i _ => ?_
    apply centered_pair e (e i) a μ hW hU ?_ hg₁
    intro _
    have hs : ({a} : Finset _).filter (· ∈ Set.range e) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (by simpa only [Finset.mem_singleton] using fun i hi => hi ▸ ha)
    rw [Finset.filter_insert,hs]
    split <;> simp
  · change BoundedCentered (fun _ => μ) q (fun X => g₂ (X ∘ e)*W (X a-X b))
    apply centered_pair (p := 0) e a b μ hW hU ?_ hg₂
    intro _
    rw [Finset.filter_insert,ite_eq_right ha,Finset.filter_singleton,ite_eq_right hb]
    exact le_rfl

end KPZ.Expansion
