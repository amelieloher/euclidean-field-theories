module

public import SigmaModel.Proofs.Pin.Patch.Swap
public import SigmaModel.Proofs.Pin.Patch.Support

/-! PinPatchTensor, L4521–L4526: exchange of the two tensor indices via the
uncut agreement on translated coherent completions. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix
open LiftOneProof Tools

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength
local notation "A" => TorusChain.per (liftAux L D.strength) 0
local notation "B" => TorusChain.per (liftAux L D.strength) 1

/-- The range and gluing conclusions of PinUncutLocal for one step. -/
structure UncutLocal (D : LiftStepData n L) (J : ℕ) : Prop where
  alternating : ∀ S e q V, LiftCoherentPair D e q V →
    PinAlternating (D.pinUncutTensor J q V S)
  range : ∀ S x y, Real.log D.strength ^ 13 < D.pinDiameter S x.1 y.1 →
    ∀ e q V, LiftCoherentPair D e q V → D.pinUncutTensor J q V S x y = 0
  agreement : ∀ S (x y : LiftLabel (AuxFine D) n) (Z : AuxCoarse D)
    (e e' : Sph n) (q q' : Config (AuxFine D) n) (V V' : Config (AuxCoarse D) n),
    LiftCoherentPair D e q V → LiftCoherentPair D e' q' V' →
    let a := ((liftAux L D.strength).per 0).proj
      (D.grid.mat *ᵥ ((liftAux L D.strength).per 1).lift Z)
    (∀ u, ((liftAux L D.strength).per 0).dist x.1 u ≤ Real.log D.strength ^ 13 →
      q' (u + a) = q u) →
    (∀ Y, (liftAux L D.strength).liftParentDist D.grid 0 x.1 Y ≤
      Real.log D.strength ^ 13 →
      V' (Y + Z) = V Y) →
    D.pinUncutTensor J q' V' (pinSourceShift Z S) (x.1 + a, x.2) (y.1 + a, y.2) =
      D.pinUncutTensor J q V S x y

variable {x y : X.Grp i} (E : Exchange D X i x y)

def shiftedLabel : LiftLabel (AuxCoarse D) n ≃ LiftLabel (AuxCoarse D) n :=
  (Equiv.addRight ((B).proj E.shift)).prodCongr (Equiv.refl _)

theorem fold_neg (K K' : PinSource (AuxCoarse D) n → ℝ)
    (hK : ∀ S, K' (pinSourceShift ((B).proj E.shift) S) = -K S)
    (h₁ : ∀ j, K (.inl j) ≠ 0 → pull D X i y (shiftedLabel E j).1 = pull D X i x j.1)
    (h₂ : ∀ j k, K (.inr (j, k)) ≠ 0 →
      pull D X i y (shiftedLabel E j).1 = pull D X i x j.1 ∧
      pull D X i y (shiftedLabel E k).1 = pull D X i x k.1)
    (S : PinSource (X.Grp (i + 1)) n) :
    foldSource D X i y K' S = -foldSource D X i x K S := by
  classical
  let e := shiftedLabel E
  cases S with
  | inl a =>
    change (∑ j, if (pull D X i y j.1, j.2) = a then K' (.inl j) else 0) =
      -(∑ j, if (pull D X i x j.1, j.2) = a then K (.inl j) else 0)
    rw [← e.sum_comp]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hj := hK (.inl j)
    change K' (.inl (e j)) = -K (.inl j) at hj
    rw [hj]
    by_cases hz : K (.inl j) = 0
    · simp [hz]
    · have h := h₁ j hz
      change pull D X i y (e j).1 = _ at h
      simp only [h]
      change (if (pull D X i x j.1, j.2) = a then -K (.inl j) else 0) = _
      split <;> simp
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    change (∑ j, ∑ k, if (pull D X i y j.1, j.2) = a ∧
      (pull D X i y k.1, k.2) = b then K' (.inr (j,k)) else 0) =
      -(∑ j, ∑ k, if (pull D X i x j.1, j.2) = a ∧
        (pull D X i x k.1, k.2) = b then K (.inr (j,k)) else 0)
    rw [← e.sum_comp, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← e.sum_comp, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hj := hK (.inr (j,k))
    change K' (.inr (e j,e k)) = -K (.inr (j,k)) at hj
    rw [hj]
    by_cases hz : K (.inr (j,k)) = 0
    · simp [hz]
    · obtain ⟨h, h'⟩ := h₂ j k hz
      change pull D X i y (e j).1 = _ at h
      change pull D X i y (e k).1 = _ at h'
      simp only [h, h']
      change (if (pull D X i x j.1, j.2) = a ∧ (pull D X i x k.1, k.2) = b
        then -K (.inr (j,k)) else 0) = _
      split <;> simp

include E in
theorem uncut_exchange (J : ℕ) (H : UncutLocal D J)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (e e' : Sph n) (hc : LiftCoherentPair D e (completeQ D X i x y q V)
      (completeV D X i x y V))
    (hc' : LiftCoherentPair D e' (completeQ D X i y x q V)
      (completeV D X i y x V))
    (τ υ : Bg.RotPlane n) (S : PinSource (X.Grp (i + 1)) n) :
    foldSource D X i y (fun S' => D.pinUncutTensor J (completeQ D X i y x q V)
      (completeV D X i y x V) S' (auxAnchor D X i y, υ) (secondSite D X i y x, τ)) S =
    -foldSource D X i x (fun S' => D.pinUncutTensor J (completeQ D X i x y q V)
      (completeV D X i x y V) S' (auxAnchor D X i x, τ) (secondSite D X i x y, υ)) S := by
  let Q := completeQ D X i x y q V
  let W := completeV D X i x y V
  let Q' := completeQ D X i y x q V
  let W' := completeV D X i y x V
  let a := (auxAnchor D X i x, τ)
  let b := (secondSite D X i x y, υ)
  let a' := (secondSite D X i y x, τ)
  let b' := (auxAnchor D X i y, υ)
  let K := fun S' => D.pinUncutTensor J Q W S' a b
  let K' := fun S' => D.pinUncutTensor J Q' W' S' b' a'
  have hshift : (B).lift ((B).proj E.shift) = E.shift := by
    have hn := shift_short_coarse E 0 (by
      simp [euclNorm, pow_nonneg (show 0 ≤ s by linarith [E.geom.log]) 13])
    rw [zero_add] at hn
    exact short_coarse_lift E.geom hn
  have hK : ∀ S', K' (pinSourceShift ((B).proj E.shift) S') = -K S' := by
    intro S'
    have h := H.agreement S' a b ((B).proj E.shift) e e' Q Q' W W' hc hc'
    dsimp only at h
    rw [hshift] at h
    have he := h (completeQ_exchange E q V) (completeV_exchange E V)
    have ha : (a.1 + (A).proj (D.grid.mat *ᵥ E.shift), a.2) = a' :=
      Prod.ext (exchange_labels E).1 rfl
    have hb : (b.1 + (A).proj (D.grid.mat *ᵥ E.shift), b.2) = b' :=
      Prod.ext (exchange_labels E).2 rfl
    rw [ha, hb] at he
    change D.pinUncutTensor J Q' W' (pinSourceShift ((B).proj E.shift) S') a' b' = K S' at he
    rw [show K' (pinSourceShift ((B).proj E.shift) S') =
      D.pinUncutTensor J Q' W' (pinSourceShift ((B).proj E.shift) S') b' a' from rfl,
      H.alternating _ e' Q' W' hc' b' a', he]
  have hdiam (S' : PinSource (AuxCoarse D) n) (hn : K S' ≠ 0) :
      D.pinDiameter S' a.1 b.1 ≤ s ^ 13 := by
    by_contra! h
    exact hn (H.range S' a b h e Q W hc)
  apply fold_neg E K K' hK
  · intro j hj
    apply pull_exchange E j.1
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (hdiam _ hj))
  · intro j k h
    have hn := hdiam _ h
    exact ⟨pull_exchange E j.1 ((le_max_left _ _).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))),
      pull_exchange E k.1 ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))))⟩

end

end SigmaModel.PinPatch
