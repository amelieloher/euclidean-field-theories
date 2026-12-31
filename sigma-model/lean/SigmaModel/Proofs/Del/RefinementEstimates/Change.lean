module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Del.ChildFaces.Faces
import SigmaModel.Proofs.Del.DiskChange.Children
import SigmaModel.Proofs.Del.RefinementEstimates.Radius
import SigmaModel.Proofs.Del.RefinementEstimates.Width

/-!
# DelRefinementEstimates: support of the changes
The change region stays bounded in physical coordinates, P2:L4400–4412.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Stiff Del

private theorem wider_ball {L : ℕ} (hL : 2 ≤ L) {η C C₀ τ t₀ M : ℝ} {b : ℕ}
    (hη : 0 < η) (hτ : 0 < τ) (ht₀ : 0 < t₀) (hC₀ : 0 ≤ C₀)
    (hM : 1 ≤ M) (hbd : ∀ j, refineRadius L η C b j ≤ M) :
    ∃ B : ℝ, 2*M+4 ≤ B ∧ ∀ (g : Grid), g.L = L → g.Legal →
    ∀ (o : g.Y) (j : ℕ),
      let A := ball o (Nat.ceil (refineRadius L η C b j*(L : ℝ)^j))
      let w := reverseWidth C₀ (reverseTolerance η (j+1)) (reverseAccuracy L τ t₀ (j+1)) A
      ∀ x, g.index x ∈ neighbourhood A w →
        x ∈ ball (refineCorner g o) (Nat.ceil (B * (L : ℝ)^(j+1))) := by
  obtain ⟨W, hW, hw⟩ := reverseWidth_le_scaled hL hη hτ ht₀ hC₀ hM
  let B := 4*(M+1+W)+6
  refine ⟨B, by dsimp [B]; linarith, fun g hgl hg o j => ?_⟩
  dsimp only
  let a := Nat.ceil (refineRadius L η C b j*(L : ℝ)^j)
  let A := ball o a
  let w := reverseWidth C₀ (reverseTolerance η (j+1)) (reverseAccuracy L τ t₀ (j+1)) A
  intro x hx
  change g.index x ∈ neighbourhood A w at hx
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hp : 1 ≤ (L : ℝ)^j := one_le_pow₀ hL'
  have hpos : 0 ≤ M*(L : ℝ)^j := by positivity
  have ha : (a : ℝ) ≤ (M+1)*(L : ℝ)^j := by
    have hc := Nat.ceil_mono (mul_le_mul_of_nonneg_right (hbd j) (by positivity :
      0 ≤ (L : ℝ)^j))
    have hc' : (a : ℝ) ≤ (⌈M*(L : ℝ)^j⌉₊ : ℝ) := Nat.cast_le.mpr hc
    have hr := Nat.ceil_lt_add_one hpos
    nlinarith
  have hA : (A.card : ℝ) ≤ (2*M+3)^2*((L : ℝ)^j)^2 := by
    have hc : (A.card : ℝ) ≤ (2*(a : ℝ)+1)^2 := by
      exact_mod_cast DelPairedReverse.card_ball o a
    refine hc.trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith
  have hwidth := hw j A hA
  have hh : ((2*(g.L*(2*(a+w))+3*g.L) : ℕ) : ℝ) ≤ B*(L : ℝ)^(j+1) := by
    rw [hgl, pow_succ]
    push_cast
    dsimp [B]
    have hr : (a : ℝ) + (w : ℝ) ≤ (M+1+W)*(L : ℝ)^j := by
      change (w : ℝ) ≤ _ at hwidth
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (L : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ (L : ℝ) by positivity)]
  apply DelPairedReverse.ball_mono (Nat.cast_le.mp (hh.trans (Nat.le_ceil _)))
  exact DelDiskChange.children_ball DelChildFaces.proof hg o a w x hx

/-- The difference at every positive depth has a uniform physical radius. -/
theorem change_bound {L : ℕ} {r : Rules 3 L} (hr : r.Valid)
    {η C C₀ t₀ : ℝ} {b : ℕ} (hη : 0 < η) (hC : 0 < C)
    (hC₀ : 0 ≤ C₀) (ht₀ : 0 < t₀) :
    ∃ B : ℝ, 4 ≤ B ∧ (∀ j, 2*refineRadius L η C b j ≤ B-4) ∧
    ∀ (H β : ℝ) (R : ℕ) {hs : (r.schedule H β R).Valid}
      (D : Chain (r.schedule H β R) hs), r.ChainValid D →
    ∀ (i : Fin ((r.schedule H β R).J+1)) (k : ℕ)
      (o : SiteTower (r.schedule H β R)) (u v : SpinTower (r.schedule H β R)) (window : ℝ),
      RefinedPair D r.φ r.t b η C₀ C r.τzero t₀ window i k o u v →
    ∀ (l : Fin (r.schedule H β R).J), i.val-k ≤ l.val → l.val < i.val →
      agreesOff (ball (o l.castSucc) (Nat.ceil (B*(L : ℝ)^(i.val-l.val))))
        (u l.castSucc) (v l.castSucc) := by
  have hL : 2 ≤ L := by have := hr.2.1; omega
  have hτ : 0 < r.τzero := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      _,_,_,_,_,_,hτ,_⟩ := hr
    exact hτ
  obtain ⟨M, hM, hm⟩ := radius_bounded hL η hC.le b
  obtain ⟨B, hB, hcover⟩ := wider_ball hL hη hτ ht₀ hC₀ hM hm
  refine ⟨B, by linarith, fun j => by linarith [hm j], ?_⟩
  intro H β R hs D hD i k o u v window hp l hl hli
  let g := (r.schedule H β R).grid hs false l
  let j := i.val-l.val-1
  have hj : j+1 = i.val-l.val := by dsimp [j]; omega
  have hleg : g.Legal := (hD.2.2.1 false l).1
  obtain ⟨hc, hpair, _⟩ := hp.2.2.2 l hl hli
  intro x hx
  refine hpair x fun hx' => hx ?_
  rw [hc, ← hj]
  apply hcover g rfl hleg (o l.succ) j x
  dsimp only [j, Rules.schedule, g] at hx' ⊢
  rw [Nat.sub_add_cancel (show 1 ≤ i.val-l.val by omega)]
  exact hx'

end SigmaModel.DelRefinementEstimates
