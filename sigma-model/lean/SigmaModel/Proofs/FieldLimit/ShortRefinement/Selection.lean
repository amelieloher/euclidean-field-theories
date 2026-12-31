module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Scales
public import SigmaModel.Proofs.FieldLimit.Scale.Scale

/-! FieldShortRefinement, L8114. Compare the grid and observation strengths
and select a level and ancestor with the required separation. -/

public section

namespace SigmaModel.FieldShortRefinementAux

structure SelectedScale (n L : ℕ) (β r B δ : ℝ) (S : ℕ → ℝ)
    (i j k : ℕ) : Prop where
  grid : k = fieldLevel L r B
  top : (L : ℝ)^k ≤ r
  base : S 0 = β
  strength : B ≤ S k
  first : i ≤ j
  second : j ≤ k
  remaining : ∀ l ≤ k, IsRemaining n β ((L : ℝ)^l) (S l)
  lower : 4*B/Real.sqrt δ ≤ S i
  upper : S i ≤ (4+2*stiffGamma n L)*B/Real.sqrt δ
  decay : (L : ℝ)^j/r ≤ (S i)⁻¹^3

theorem choose_scales {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H gap : ℝ} (hH : 2 ≤ H) (hgap : 0 < gap) :
    ∃ M : ℝ, H ≤ M ∧ ∀ β r B δ : ℝ, M ≤ B → IsRemaining n β r B →
    0 < δ → δ ≤ 1 → 4*B/Real.sqrt δ < β →
    ∀ S : ℕ → ℝ, (∀ l ≤ gridTop n L H β, IsRemaining n β ((L : ℝ)^l) (S l)) →
      ∃ i j k : ℕ, SelectedScale n L β r B δ S i j k ∧
        k ≤ gridTop n L H β ∧ gap * Real.log (S i) ≤ (j-i : ℕ) := by
  obtain ⟨Cscale,hCscale,hscale⟩ := FieldScale.proof n hn
  obtain ⟨Mr,hMr,hround⟩ := rounded_strength Cscale L hCscale (by positivity)
  obtain ⟨Ms,hMs,hselect⟩ := select_level hn hL hgap
  let M := H+Mr+Ms
  refine ⟨M, by dsimp [M]; linarith, ?_⟩
  intro β r B δ hBM hrem hδ hδ₁ hshort S hS
  have hBH : H ≤ B := by dsimp [M] at hBM; linarith
  have hB : 1 ≤ B := by linarith
  have hr := hrem.1
  let k := fieldLevel L r B
  let m := fieldSide L r B
  obtain ⟨hkN,hmin,_,bk,hbk,_,hBbk,hbkd,hm⟩ :=
    hscale L hL H hH β r B hBH hrem
  have hSk : S k = bk := isRemaining_unique hn (hS k hkN) hbk
  have hS0 : S 0 = β := isRemaining_unique hn (by simpa using hS 0 (Nat.zero_le _))
    (isRemaining_one hrem.2.1)
  have hm1 : 1 ≤ m := (le_min hr (Real.one_le_rpow hB (by norm_num))).trans hmin
  have hkr : (L : ℝ)^k ≤ r := by
    have h : 1 ≤ r / (L : ℝ)^k := hm1
    exact (one_le_div (by positivity)).mp h
  have hbk2 := hround B bk m (by dsimp [M] at hBM; linarith) hBbk
    (by linarith) hm hbkd
  obtain ⟨i,j,hij,hjk,hi,hi',hgap',hdec⟩ := hselect (S := S) (k := k)
    (β := β) (r := r) (δ := δ) (B := B) (by dsimp [M] at hBM; linarith)
    hδ hδ₁ hS0 (hSk.symm ▸ hBbk) (hSk.symm ▸ hbk2) hkr
    (fun l hl => hS l (hl.trans hkN)) hshort
  exact ⟨i,j,k,⟨rfl,hkr,hS0,hSk.symm ▸ hBbk,hij,hjk,
    fun l hl => hS l (hl.trans hkN),hi,hi',hdec⟩,hkN,hgap'⟩

theorem SelectedScale.strength_lower {n L : ℕ} {β r B δ : ℝ} {S : ℕ → ℝ} {i j k : ℕ}
    (s : SelectedScale n L β r B δ S i j k) (hn : 3 ≤ n) (hL : 2 ≤ L)
    (l : ℕ) (hl : l ≤ k) : B ≤ S l :=
  s.strength.trans (SpinPredictionBounds.remaining_anti hn hL
    (s.remaining l hl) (s.remaining k le_rfl) hl)

end SigmaModel.FieldShortRefinementAux
