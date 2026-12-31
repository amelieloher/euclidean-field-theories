module

public import SigmaModel.Proofs.Compact.LocalCentres.Offsets
public import SigmaModel.Proofs.Compact.LocalCentres.Orientation

/-!
# Common positions for local centres (P2:L1076–1080)

Near a cut the coordinate is retained. On a free axis it is moved to the
central block and the fine offset may be reversed.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

variable (g : Grid)

@[expose] def FreeAxis (s₀ : ℕ) (Y : g.Y) (i : Fin 2) : Prop :=
  s₀ / 200 + 1 ≤ (axis Y i).val ∧ (axis Y i).val + s₀ / 200 + 2 ≤ g.coarse

instance freeAxisDecidable (s₀ : ℕ) (Y : g.Y) (i : Fin 2) :
    Decidable (FreeAxis g s₀ Y i) := by unfold FreeAxis; infer_instance

@[expose] def centralBlock : g.Y :=
  ((g.coarse / 2 : ℕ), (g.coarse / 2 : ℕ))

theorem centralBlock_val (i : Fin 2) : (axis (centralBlock g) i).val = g.coarse / 2 := by
  have h := NeZero.pos g.coarse
  fin_cases i <;> exact ZMod.val_natCast_of_lt (by omega)

theorem centralBlock_free (s₀ : ℕ) (hs : 100 * s₀ ≤ g.coarse) (h₀ : 1000 ≤ s₀)
    (i : Fin 2) : FreeAxis g s₀ (centralBlock g) i := by
  unfold FreeAxis
  rw [centralBlock_val]
  omega

theorem freeAxis_width (hg : g.Legal) {s₀ : ℕ} (hL : 1000 * g.L ≤ s₀)
    {Y : g.Y} {i : Fin 2} (h : FreeAxis g s₀ Y i) :
    g.width (axis Y i).val = g.L := by
  unfold FreeAxis at h
  have hr := hg.2.2.2.1
  unfold Grid.width
  rw [ite_eq_right (by omega), add_zero]

/-- The coarse location used for one-grid comparisons. -/
@[expose] def localBase (s₀ : ℕ) (Y : g.Y) : g.Y :=
  (if FreeAxis g s₀ Y 0 then (centralBlock g).1 else Y.1,
   if FreeAxis g s₀ Y 1 then (centralBlock g).2 else Y.2)

theorem localBase_axis (s₀ : ℕ) (Y : g.Y) (i : Fin 2) :
    axis (localBase g s₀ Y) i =
      if FreeAxis g s₀ Y i then axis (centralBlock g) i else axis Y i := by
  fin_cases i <;> rfl

@[expose] def effectiveOrientation (s₀ : ℕ) (Y : g.Y) (a : Bool × Bool) : Orientation :=
  (a.1 && decide (FreeAxis g s₀ Y 0), a.2 && decide (FreeAxis g s₀ Y 1), false)

@[expose] def localSign (s₀ : ℕ) (Y : g.Y) (a : Bool × Bool) (i : Fin 2) : ℤ :=
  if (if i = 0 then (effectiveOrientation g s₀ Y a).1
      else (effectiveOrientation g s₀ Y a).2.1) then -1 else 1

theorem localSign_ok (s₀ : ℕ) (Y : g.Y) (a : Bool × Bool) (i : Fin 2) :
    localSign g s₀ Y a i = 1 ∨ localSign g s₀ Y a i = -1 := by
  unfold localSign
  split <;> simp

theorem localSign_fixed (s₀ : ℕ) (Y : g.Y) (a : Bool × Bool) (i : Fin 2)
    (h : ¬ FreeAxis g s₀ Y i) : localSign g s₀ Y a i = 1 := by
  fin_cases i <;> simp [localSign, effectiveOrientation] <;> exact fun _ => h

@[expose] def localOffset (s₀ : ℕ) (x : g.X) (a : Bool × Bool) (i : Fin 2) : ℕ :=
  if localSign g s₀ (g.index x) a i = 1 then axisFineOffset g x i
  else g.width (axis (g.index x) i).val - 1 - axisFineOffset g x i

@[expose] def localRepresentative (s₀ : ℕ) (x : g.X) (a : Bool × Bool) : g.X :=
  fineOfBlock g (localBase g s₀ (g.index x)) (localOffset g s₀ x a)

theorem localBase_width (hg : g.Legal) {s₀ : ℕ} (hL : 1000 * g.L ≤ s₀)
    (hs : 100 * s₀ ≤ g.coarse) (h₀ : 1000 ≤ s₀) (Y : g.Y) (i : Fin 2) :
    g.width (axis (localBase g s₀ Y) i).val = g.width (axis Y i).val := by
  rw [localBase_axis]
  split
  · rename_i h
    rw [freeAxis_width g hg hL (centralBlock_free g s₀ hs h₀ i),
      freeAxis_width g hg hL h]
  · rfl

theorem localOffset_lt (hg : g.Legal) {s₀ : ℕ} (hL : 1000 * g.L ≤ s₀)
    (hs : 100 * s₀ ≤ g.coarse) (h₀ : 1000 ≤ s₀) (x : g.X) (a : Bool × Bool)
    (i : Fin 2) :
    localOffset g s₀ x a i < g.width (axis (localBase g s₀ (g.index x)) i).val := by
  rw [localBase_width g hg hL hs h₀]
  unfold localOffset
  have h := axisFineOffset_lt g hg x i
  split <;> omega

theorem localRepresentative_index (hg : g.Legal) {s₀ : ℕ} (hL : 1000 * g.L ≤ s₀)
    (hs : 100 * s₀ ≤ g.coarse) (h₀ : 1000 ≤ s₀) (x : g.X) (a : Bool × Bool) :
    g.index (localRepresentative g s₀ x a) = localBase g s₀ (g.index x) :=
  fineOfBlock_index g hg _ _ (localOffset_lt g hg hL hs h₀ x a)

theorem localRepresentative_offset (hg : g.Legal) {s₀ : ℕ} (hL : 1000 * g.L ≤ s₀)
    (hs : 100 * s₀ ≤ g.coarse) (h₀ : 1000 ≤ s₀) (x : g.X) (a : Bool × Bool) (i : Fin 2) :
    axisFineOffset g (localRepresentative g s₀ x a) i = localOffset g s₀ x a i :=
  fineOfBlock_offset g hg _ _ (localOffset_lt g hg hL hs h₀ x a) i

/-- The signed representative satisfies the neighbourhood margins for the
radius used to compare two minima. -/
theorem localRepresentative_margin {s₀ s : ℕ}
    (hs : 100 * s₀ ≤ g.coarse) (h₀ : 1000 ≤ s₀) (hs' : s ≤ s₀ / 200)
    (x : g.X) (a : Bool × Bool) (i : Fin 2)
    (h : localSign g s₀ (g.index x) a i ≠ 1 ∨
      axis (g.index x) i ≠ axis (localBase g s₀ (g.index x)) i) :
    s + 1 ≤ (axis (g.index x) i).val ∧
      (axis (g.index x) i).val + s + 2 ≤ g.coarse ∧
      s + 1 ≤ (axis (localBase g s₀ (g.index x)) i).val ∧
      (axis (localBase g s₀ (g.index x)) i).val + s + 2 ≤ g.coarse := by
  have hfree : FreeAxis g s₀ (g.index x) i := by
    by_contra hn
    rw [localBase_axis, ite_eq_right hn, localSign_fixed g _ _ _ _ hn] at h
    exact h.elim (fun h => h rfl) (fun h => h rfl)
  have hcentral := centralBlock_free g s₀ hs h₀ i
  unfold FreeAxis at hfree hcentral
  rw [localBase_axis, ite_eq_left (show FreeAxis g s₀ (g.index x) i from hfree)]
  omega

end SigmaModel.CompactLocalCentres
