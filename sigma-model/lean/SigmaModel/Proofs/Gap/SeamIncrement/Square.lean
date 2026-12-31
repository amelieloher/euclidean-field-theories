module

public import SigmaModel.Proofs.Gap.SeamIncrement.Patch
public import SigmaModel.Statements.Gap.SeamParts

/-! # Reading a mesh patch from the common cyclic square, P2:L5819–5823. -/

public section

namespace SigmaModel.GapSeamIncrement

open Cal Compact Gap

variable {K R R' n : ℕ}

/-- A common square coordinate for a nearby source vertex. -/
private theorem axis_square {w w' h d : ℕ} [NeZero w] [NeZero w']
    (hw : w ≤ w') (o : ZMod w) (o' : ZMod w') (i : Fin h)
    (hd : d ≤ i.val) (hd' : i.val+d < h)
    {j : ℕ} (hj : (o + (i.val : ZMod w)).val - d ≤ j)
    (hj' : j ≤ (o + (i.val : ZMod w)).val + d) :
    ∃ k : Fin h, o + (k.val : ZMod w) = (j : ZMod w) ∧
      o' + (k.val : ZMod w') =
        ((j + (w' + (o' + (i.val : ZMod w')).val - (o + (i.val : ZMod w)).val) : ℕ)
          : ZMod w') := by
  let a := (o + (i.val : ZMod w)).val
  let a' := (o' + (i.val : ZMod w')).val
  let k : Fin h := ⟨i.val+j-a, by omega⟩
  have hk : k.val + a = i.val + j := by dsimp [k]; omega
  have ha : (a : ZMod w) = o + (i.val : ZMod w) := ZMod.natCast_zmod_val _
  have ha' : (a' : ZMod w') = o' + (i.val : ZMod w') := ZMod.natCast_zmod_val _
  have hlt : a < w := ZMod.val_lt _
  have hb : (w' + a' - a) + a = w' + a' := by omega
  have h1 := congrArg (fun x : ℕ => (x : ZMod w)) hk
  have h2 := congrArg (fun x : ℕ => (x : ZMod w')) hk
  have h3 := congrArg (fun x : ℕ => (x : ZMod w')) hb
  push_cast at h1 h2 h3
  rw [ha] at h1
  rw [ha', ZMod.natCast_self, zero_add] at h3
  refine ⟨k, ?_, ?_⟩
  · linear_combination h1
  · change o' + (k.val : ZMod w') = ((j + (w' + a' - a) : ℕ) : ZMod w')
    push_cast
    linear_combination h2 - h3

theorem meshPatch_of_square [NeZero (R/K)] [NeZero (R'/K)]
    (hK : 2 ≤ K) (hR' : R' = K*(R'/K)) (hside : R ≤ R')
    {h d : ℕ} (o : Site (R/K) (R/K)) (o' : Site (R'/K) (R'/K)) (i : Fin h × Fin h)
    (hd : 4 ≤ d) (hd' : d ≤ seamDepth o i)
    (z : Vertices R K n) (z' : Vertices R' K n)
    (hz : squareRead (h := h) o z = squareRead (h := h) o' z') :
    ∃ P : MeshPatch K R R', P.depth = d ∧ P.agrees z z' ∧
      P.center = o + gridPoint _ i.1.val i.2.val ∧ P.target = o' + gridPoint _ i.1.val i.2.val := by
  let x := o + gridPoint (R/K) i.1.val i.2.val
  let x' := o' + gridPoint (R'/K) i.1.val i.2.val
  let b := (R'/K + x'.1.val - x.1.val, R'/K + x'.2.val - x.2.val)
  change d ≤ min (min (min i.1.val (h-1-i.1.val)) (min i.2.val (h-1-i.2.val)))
    (min (min x.1.val (R/K-1-x.1.val)) (min x.2.val (R/K-1-x.2.val))) at hd'
  simp only [le_min_iff] at hd'
  obtain ⟨⟨⟨hi₁,hih₁⟩,hi₂,hih₂⟩,⟨hx₁,hxw₁⟩,hx₂,hxw₂⟩ := hd'
  have hi₁' : i.1.val + d < h := by omega
  have hi₂' : i.2.val + d < h := by omega
  let P : MeshPatch K R R' :=
    ⟨x.1.val, x.2.val, b, d, hK, hR', hside, hd, hx₁, by omega, hx₂, by omega⟩
  refine ⟨P, rfl, ?_, ?_, ?_⟩
  · intro a c ha ha' hc hc'
    obtain ⟨k₁, h₁, h₁'⟩ := axis_square P.width o.1 o'.1 i.1 hi₁ hi₁' (j := a) ha ha'
    obtain ⟨k₂, h₂, h₂'⟩ := axis_square P.width o.2 o'.2 i.2 hi₂ hi₂' (j := c) hc hc'
    have hz' := congrFun hz (k₁, k₂)
    change z (o + gridPoint _ k₁.val k₂.val) = z' (o' + gridPoint _ k₁.val k₂.val) at hz'
    rw [show o + gridPoint _ k₁.val k₂.val = gridPoint _ a c from Prod.ext h₁ h₂,
      show o' + gridPoint _ k₁.val k₂.val = gridPoint _ (a+b.1) (c+b.2) from Prod.ext h₁' h₂']
      at hz'
    exact hz'
  · exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
  · have wle := P.width
    have hx₁' := ZMod.val_lt x.1
    have hx₂' := ZMod.val_lt x.2
    have h₁ : x.1.val+b.1 = R'/K + x'.1.val := by dsimp [b]; omega
    have h₂ : x.2.val+b.2 = R'/K + x'.2.val := by dsimp [b]; omega
    change gridPoint (R'/K) (x.1.val+b.1) (x.2.val+b.2) = x'
    rw [h₁, h₂, gridPoint_add]
    simp [gridPoint]

end SigmaModel.GapSeamIncrement
