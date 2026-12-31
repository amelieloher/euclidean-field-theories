module

public import SigmaModel.Proofs.Compact.LocalCentres.PatchDomain

/-!
# Oriented patches (P2:L1078–1082)

The eight signed permutations are represented by two reflection bits and
one interchange bit. Right composition is a permutation of these marks.
-/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactLocalCentres

abbrev Orientation := Bool × Bool × Bool

@[expose] def reflectAxis (R : ℕ) (b : Bool) : ZMod R ≃ ZMod R :=
  if b then Equiv.neg _ else Equiv.refl _

@[expose] def orientSite (R : ℕ) (a : Orientation) : Site R R ≃ Site R R :=
  (if a.2.2 then Equiv.prodComm _ _ else Equiv.refl _).trans
    (Equiv.prodCongr (reflectAxis R a.1) (reflectAxis R a.2.1))

@[expose] def offsetReflect (L k : ℕ) (b : Bool) : ℕ :=
  if b then L - 1 - k else k

@[expose] def orientOffset (L : ℕ) (a : Orientation) (k : ℕ × ℕ) : ℕ × ℕ :=
  let k' := if a.2.2 then (k.2, k.1) else k
  (offsetReflect L k'.1 a.1, offsetReflect L k'.2 a.2.1)

@[expose] def flipFirst (a : Orientation) : Orientation :=
  if a.2.2 then (a.1, !a.2.1, a.2.2) else (!a.1, a.2.1, a.2.2)

@[expose] def flipSecond (a : Orientation) : Orientation :=
  if a.2.2 then (!a.1, a.2.1, a.2.2) else (a.1, !a.2.1, a.2.2)

@[expose] def flipSwap (a : Orientation) : Orientation :=
  (a.1, a.2.1, !a.2.2)

theorem flipFirst_involution : Function.Involutive flipFirst := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem flipSecond_involution : Function.Involutive flipSecond := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem flipSwap_involution : Function.Involutive flipSwap := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

@[expose] def flipFirstEquiv : Orientation ≃ Orientation :=
  ⟨flipFirst, flipFirst, flipFirst_involution, flipFirst_involution⟩

@[expose] def flipSecondEquiv : Orientation ≃ Orientation :=
  ⟨flipSecond, flipSecond, flipSecond_involution, flipSecond_involution⟩

@[expose] def flipSwapEquiv : Orientation ≃ Orientation :=
  ⟨flipSwap, flipSwap, flipSwap_involution, flipSwap_involution⟩

theorem orientSite_flipFirst (R : ℕ) (a : Orientation) :
    orientSite R (flipFirst a) = (orientSite R (true, false, false)).trans
      (orientSite R a) := by
  rcases a with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> ext <;> simp [orientSite, reflectAxis, flipFirst]

theorem orientSite_flipSecond (R : ℕ) (a : Orientation) :
    orientSite R (flipSecond a) = (orientSite R (false, true, false)).trans
      (orientSite R a) := by
  rcases a with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> ext <;> simp [orientSite, reflectAxis, flipSecond]

theorem orientSite_flipSwap (R : ℕ) (a : Orientation) :
    orientSite R (flipSwap a) = (orientSite R (false, false, true)).trans
      (orientSite R a) := by
  rcases a with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem orientOffset_flipFirst (L : ℕ) (a : Orientation) (k : ℕ × ℕ)
    (hk : k.1 < L) :
    orientOffset L (flipFirst a) k = orientOffset L a (L - 1 - k.1, k.2) := by
  rcases a with ⟨a, b, c⟩
  rcases k with ⟨k₁, k₂⟩
  cases a <;> cases b <;> cases c <;> simp [orientOffset, offsetReflect, flipFirst] <;> omega

theorem orientOffset_flipSecond (L : ℕ) (a : Orientation) (k : ℕ × ℕ)
    (hk : k.2 < L) :
    orientOffset L (flipSecond a) k = orientOffset L a (k.1, L - 1 - k.2) := by
  rcases a with ⟨a, b, c⟩
  rcases k with ⟨k₁, k₂⟩
  cases a <;> cases b <;> cases c <;> simp [orientOffset, offsetReflect, flipSecond] <;> omega

theorem orientOffset_flipSwap (L : ℕ) (a : Orientation) (k : ℕ × ℕ) :
    orientOffset L (flipSwap a) k = orientOffset L a (k.2, k.1) := by
  rcases a with ⟨a, b, c⟩
  cases c <;> rfl

theorem orientOffset_lt (L : ℕ) (a : Orientation) (k : ℕ × ℕ)
    (hk₁ : k.1 < L) (hk₂ : k.2 < L) :
    (orientOffset L a k).1 < L ∧ (orientOffset L a k).2 < L := by
  rcases a with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [orientOffset, offsetReflect] <;> omega

theorem orientSite_dist (R : ℕ) (a : Orientation) (x y : Site R R) :
    siteDist (orientSite R a x) (orientSite R a y) = siteDist x y := by
  rcases a with ⟨a, b, c⟩
  have e₁ : -x.1 - -y.1 = -(x.1 - y.1) := by abel
  have e₂ : -x.2 - -y.2 = -(x.2 - y.2) := by abel
  cases a <;> cases b <;> cases c <;>
    simp [orientSite, reflectAxis, siteDist, e₁, e₂, Nat.add_comm]
  all_goals
    try rw [show y.1 - x.1 = -(x.1 - y.1) by abel,
      ZMod.natAbs_valMinAbs_neg]
    try rw [show y.2 - x.2 = -(x.2 - y.2) by abel, ZMod.natAbs_valMinAbs_neg]

theorem orientSite_zero (R : ℕ) (a : Orientation) : orientSite R a 0 = 0 := by
  rcases a with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> apply Prod.ext <;> simp [orientSite, reflectAxis, Prod.map]

/-- The centred lift of a reflection of a patch coordinate is its negative,
since the patch side is odd. -/
private theorem patch_valMinAbs_neg {j : ℕ} (x : ZMod (2 * j + 1)) :
    (-x).valMinAbs = -x.valMinAbs := by
  have h := ZMod.natAbs_valMinAbs_le x
  have h' : 2 * x.valMinAbs.natAbs < 2 * j + 1 := by omega
  have hcast : ((-x.valMinAbs : ℤ) : ZMod (2 * j + 1)) = -x := by simp
  rw [← hcast]
  exact centered_cast _ (.inr (by constructor <;> omega))

theorem orientPatch_stepNorm (j : ℕ) (a : Orientation) (p p' : Patch j) :
    stepNorm (centeredSite (orientSite (2 * j + 1) a p') -
      centeredSite (orientSite (2 * j + 1) a p)) =
      stepNorm (centeredSite p' - centeredSite p) := by
  rcases a with ⟨a, b, c⟩
  have e₁ : -p'.1.valMinAbs - -p.1.valMinAbs = -(p'.1.valMinAbs - p.1.valMinAbs) := by abel
  have e₂ : -p'.2.valMinAbs - -p.2.valMinAbs = -(p'.2.valMinAbs - p.2.valMinAbs) := by abel
  cases a <;> cases b <;> cases c <;>
    simp [orientSite, reflectAxis, centeredSite, stepNorm, patch_valMinAbs_neg, e₁, e₂,
      Nat.add_comm]
  all_goals
    try rw [show p.1.valMinAbs - p'.1.valMinAbs = -(p'.1.valMinAbs - p.1.valMinAbs) by abel,
      Int.natAbs_neg]
    try rw [show p.2.valMinAbs - p'.2.valMinAbs = -(p'.2.valMinAbs - p.2.valMinAbs) by abel,
      Int.natAbs_neg]

theorem orientPatch_chart {j n : ℕ} {τ : ℝ} (a : Orientation)
    (q : Config (Patch j) n) (hq : q ∈ patchChart τ) :
    q ∘ orientSite (2 * j + 1) a ∈ patchChart τ := by
  intro p p' hp
  apply hq
  rw [orientPatch_stepNorm]
  exact hp

theorem centered_orient_noswap {j : ℕ} (a b : Bool) (p : Patch j) :
    centeredSite (orientSite (2 * j + 1) (a, b, false) p) =
      fun i => if (if i = 0 then a else b) then -centeredSite p i else centeredSite p i := by
  funext i
  cases a <;> cases b <;> fin_cases i <;>
    simp [orientSite, reflectAxis, centeredSite, patch_valMinAbs_neg]

theorem orientSite_add (R : ℕ) (a : Orientation) (x y : Site R R) :
    orientSite R a (x + y) = orientSite R a x + orientSite R a y := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext <;> simp [orientSite, reflectAxis, add_comm]

theorem orientSite_reducePatch (R j : ℕ) (a : Orientation) (p : Patch j) :
    orientSite R a (reduceSite R R (centeredSite p)) =
      reduceSite R R (centeredSite (orientSite (2 * j + 1) a p)) := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext <;>
    simp [orientSite, reflectAxis, centeredSite, reduceSite, patch_valMinAbs_neg]

end SigmaModel.CompactLocalCentres
