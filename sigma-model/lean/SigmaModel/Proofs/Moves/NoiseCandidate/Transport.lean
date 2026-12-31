module

public import SigmaModel.Proofs.Moves.NoiseCandidate.Rule
public import SigmaModel.Proofs.Moves.NoiseCandidate.MeanTransfer
public import SigmaModel.Proofs.Compact.LocalCentres.RefOrientation

/-!
# CompactNoiseCandidate: matches and symmetries (P2:L973–978, L1726, L1769)

A correspondence of the fine sites of two blocks which keeps the unnormalised weights and the
spins keeps the block mean. Fine offsets under a match, and the generators of the symmetries of a
regular grid, give such correspondences. The noise candidates then agree.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CompactNoiseCandidate

variable {n : ℕ} {φ : ℝ → ℝ}

/-! ### Matches -/

/-- One coordinate of the unnormalised weight under equal or reflected offsets. -/
theorem bump_coord (hφ : IsBump φ) {g g' : Grid} {y y' z z' : ℕ}
    (hw : g.width y = g'.width y') (hz : axisStart g.L g.remainder y ≤ z)
    (hz' : axisStart g'.L g'.remainder y' ≤ z')
    (h : z - axisStart g.L g.remainder y = z' - axisStart g'.L g'.remainder y' ∨
      (z - axisStart g.L g.remainder y) + (z' - axisStart g'.L g'.remainder y') + 1 =
        g.width y) :
    φ (g'.coord y' z') = φ (g.coord y z) := by
  have hc : ∀ (g : Grid) (y z : ℕ), axisStart g.L g.remainder y ≤ z →
      g.coord y z = (((z - axisStart g.L g.remainder y : ℕ) : ℝ) -
        ((g.width y : ℝ) - 1) / 2) / g.width y := by
    intro g y z hz
    rw [Grid.coord, Nat.cast_sub hz]
  rw [hc g y z hz, hc g' y' z' hz', ← hw]
  rcases h with h | h
  · rw [h]
  · have h1 : (((z' - axisStart g'.L g'.remainder y' : ℕ)) : ℝ) =
        (g.width y : ℝ) - 1 - ((z - axisStart g.L g.remainder y : ℕ) : ℝ) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) h
      push_cast at this
      linarith
    rw [h1, ← hφ.even]
    congr 1
    ring

theorem mean_match (hφ : IsBump φ) {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {A : Finset g.Y} {A' : Finset g'.Y} {S : ℕ} {m : Match A A' S}
    (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets)
    (Y : neighbourhood A S) {q : Config g.X n} {q' : Config g'.X n}
    (hq : ∀ x : {x : g.X // g.index x ∈ neighbourhood A S}, q x.1 = q' (P.fine x).1) :
    g.mean φ q Y.1 = g'.mean φ q' (m.equiv Y).1 := by
  have hmem : ∀ x : {x : g.X // g.index x = Y.1}, g.index x.1 ∈ neighbourhood A S :=
    fun x => by rw [x.2]; exact Y.2
  have hfwd : ∀ x : {x : g.X // g.index x = Y.1},
      g'.index (P.fine ⟨x.1, hmem x⟩).1 = (m.equiv Y).1 := fun x => by
    rw [P.fine_block]
    congr 2
    exact Subtype.ext x.2
  have hmem' : ∀ x : {x : g'.X // g'.index x = (m.equiv Y).1},
      g'.index x.1 ∈ neighbourhood A' S := fun x => by rw [x.2]; exact (m.equiv Y).2
  have hbwd : ∀ x : {x : g'.X // g'.index x = (m.equiv Y).1},
      g.index (P.fine.symm ⟨x.1, hmem' x⟩).1 = Y.1 := fun x => by
    have h := P.fine_block (P.fine.symm ⟨x.1, hmem' x⟩)
    rw [Equiv.apply_symm_apply] at h
    have h' := m.equiv.injective (Subtype.ext (x.2.symm.trans h)).symm
    exact congrArg Subtype.val h'
  let e : {x : g.X // g.index x = Y.1} ≃ {x : g'.X // g'.index x = (m.equiv Y).1} :=
    { toFun := fun x => ⟨(P.fine ⟨x.1, hmem x⟩).1, hfwd x⟩
      invFun := fun x => ⟨(P.fine.symm ⟨x.1, hmem' x⟩).1, hbwd x⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine mean_transfer e (fun x => ?_) fun x => (hq ⟨x.1, hmem x⟩).symm
  have hx : g.index x.1 = Y.1 := x.2
  have hx' : g'.index (e x).1 = (m.equiv Y).1 := (e x).2
  have hb := CompactMargins.block_bounds g hg x.1
  have hb' := CompactMargins.block_bounds g' hg' (e x).1
  have h0 : g.width (g.index x.1).1.val = g'.width (g'.index (e x).1).1.val ∧
      if m.sign 0 = 1 then
        x.1.1.val - axisStart g.L g.remainder (g.index x.1).1.val =
          (e x).1.1.val - axisStart g'.L g'.remainder (g'.index (e x).1).1.val
      else (x.1.1.val - axisStart g.L g.remainder (g.index x.1).1.val) +
        ((e x).1.1.val - axisStart g'.L g'.remainder (g'.index (e x).1).1.val) + 1 =
          g.width (g.index x.1).1.val := hP ⟨x.1, hmem x⟩ 0
  have h1 : g.width (g.index x.1).2.val = g'.width (g'.index (e x).1).2.val ∧
      if m.sign 1 = 1 then
        x.1.2.val - axisStart g.L g.remainder (g.index x.1).2.val =
          (e x).1.2.val - axisStart g'.L g'.remainder (g'.index (e x).1).2.val
      else (x.1.2.val - axisStart g.L g.remainder (g.index x.1).2.val) +
        ((e x).1.2.val - axisStart g'.L g'.remainder (g'.index (e x).1).2.val) + 1 =
          g.width (g.index x.1).2.val := hP ⟨x.1, hmem x⟩ 1
  have key : ∀ (s : ℤ) (a b w : ℕ), (if s = 1 then a = b else a + b + 1 = w) →
      a = b ∨ a + b + 1 = w := fun s a b w h => by
    split_ifs at h
    exacts [Or.inl h, Or.inr h]
  have e0 := bump_coord hφ h0.1 hb.1.1 hb'.1.1 (key _ _ _ _ h0.2)
  have e1 := bump_coord hφ h1.1 hb.2.1 hb'.2.1 (key _ _ _ _ h1.2)
  rw [hx, hx'] at e0 e1
  rw [Grid.raw, Grid.raw, ite_eq_left hx', ite_eq_left hx, e0, e1]

/-! ### Symmetries of a regular grid -/

theorem index_symmetry {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) {σ : g.Y ≃ g.Y}
    {f : g.X ≃ g.X} (h : g.Symmetry σ f) (x : g.X) : g.index (f x) = σ (g.index x) := by
  rcases h with ⟨a, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, ← CompactLocalCentres.fineTranslate_index g hg hr a x, h2]
    congr 1
    simp [CompactLocalCentres.fineTranslate]
  · have h := CompactLocalCentres.fineOrient_index g hg hr (true, false, false) x
    rw [h1, h2]
    simpa [CompactLocalCentres.fineOrient, CompactLocalCentres.reflectFineAxis,
      CompactLocalCentres.orientSite, CompactLocalCentres.reflectAxis, Prod.map, Prod.swap] using h
  · have h := CompactLocalCentres.fineOrient_index g hg hr (false, false, true) x
    rw [h1, h2]
    simpa [CompactLocalCentres.fineOrient, CompactLocalCentres.reflectFineAxis,
      CompactLocalCentres.orientSite, CompactLocalCentres.reflectAxis, Prod.map, Prod.swap] using h

/-- The bump at the offset of a fine coordinate inside its interval of a regular grid. -/
noncomputable def offsetBump (φ : ℝ → ℝ) (g : Grid) (a : ZMod g.fine) : ℝ :=
  φ ((((a.val % g.L : ℕ) : ℝ) - ((g.L : ℝ) - 1) / 2) / g.L)

theorem raw_regular {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) (x : g.X) :
    g.raw φ (g.index x) x = offsetBump φ g x.1 * offsetBump φ g x.2 := by
  have h : ∀ a : ZMod g.fine,
      g.coord ((axisIndex g.L g.remainder a.val : ZMod g.coarse)).val a.val =
        (((a.val % g.L : ℕ) : ℝ) - ((g.L : ℝ) - 1) / 2) / g.L := by
    intro a
    rw [ZMod.val_natCast_of_lt (CompactMargins.axis_lt hg (ZMod.val_lt a))]
    have hi : axisIndex g.L g.remainder a.val = a.val / g.L := by simp [axisIndex, hr]
    have hs : axisStart g.L g.remainder (a.val / g.L) = g.L * (a.val / g.L) := by
      simp [axisStart, hr]
    have hw : g.width (a.val / g.L) = g.L := by simp [Grid.width, hr]
    have hm : (a.val : ℝ) - ((g.L * (a.val / g.L) : ℕ) : ℝ) = ((a.val % g.L : ℕ) : ℝ) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) (Nat.div_add_mod a.val g.L)
      push_cast at this ⊢
      linarith
    rw [Grid.coord, hi, hs, hw, hm]
  rw [Grid.raw, ite_eq_left rfl]
  exact congrArg₂ (fun a b => φ a * φ b) (h x.1) (h x.2)

theorem offsetBump_translate {g : Grid} (hdvd : g.L ∣ g.fine) (a : ZMod g.fine) (k : ℕ) :
    offsetBump φ g (a + ((g.L * k : ℕ) : ZMod g.fine)) = offsetBump φ g a := by
  have h : (a + ((g.L * k : ℕ) : ZMod g.fine)).val % g.L = a.val % g.L := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod,
      Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  unfold offsetBump
  rw [h]

theorem offsetBump_reflect (hφ : IsBump φ) {g : Grid} (hL : 0 < g.L) (hdvd : g.L ∣ g.fine)
    (a : ZMod g.fine) :
    offsetBump φ g ((g.L : ZMod g.fine) - 1 - a) = offsetBump φ g a := by
  have : NeZero g.L := ⟨hL.ne'⟩
  have hv : ∀ z : ZMod g.fine, z.val % g.L = (ZMod.castHom hdvd (ZMod g.L) z).val := by
    intro z
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hu : a.val % g.L < g.L := Nat.mod_lt _ hL
  have h : ((g.L : ZMod g.fine) - 1 - a).val % g.L = g.L - 1 - a.val % g.L := by
    rw [hv, map_sub, map_sub, map_natCast, map_one, ZMod.natCast_self, hv a]
    set u := ZMod.castHom hdvd (ZMod g.L) a
    have hu' : u.val < g.L := ZMod.val_lt u
    have he : (0 : ZMod g.L) - 1 - u = ((g.L - 1 - u.val : ℕ) : ZMod g.L) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_add,
        Nat.cast_one, ZMod.natCast_zmod_val]
      ring
    rw [he, ZMod.val_natCast_of_lt (by omega)]
  unfold offsetBump
  rw [h, ← hφ.even]
  congr 1
  rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

theorem raw_symmetry (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f) (x : g.X) :
    g.raw φ (g.index (f x)) (f x) = g.raw φ (g.index x) x := by
  have hL : 0 < g.L := by
    have := hg.2.1
    omega
  have hdvd : g.L ∣ g.fine := by
    refine ⟨g.coarse, ?_⟩
    have h1 := hg.2.2.1
    have h2 : g.fine - g.L * g.coarse = 0 := hr
    omega
  rw [raw_regular hg hr, raw_regular hg hr]
  rcases h with ⟨a, _, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [h2]
    have h3 : ∀ (z : ZMod g.fine) (k : ℕ),
        offsetBump φ g (z + (g.L : ZMod g.fine) * (k : ZMod g.fine)) = offsetBump φ g z := by
      intro z k
      rw [← Nat.cast_mul]
      exact offsetBump_translate hdvd z k
    change offsetBump φ g (x.1 + (g.L : ZMod g.fine) * (a.1.val : ZMod g.fine)) *
      offsetBump φ g (x.2 + (g.L : ZMod g.fine) * (a.2.val : ZMod g.fine)) = _
    rw [h3, h3]
  · rw [h2]
    change offsetBump φ g ((g.L : ZMod g.fine) - 1 - x.1) * offsetBump φ g x.2 = _
    rw [offsetBump_reflect hφ hL hdvd]
  · rw [h2]
    exact mul_comm _ _

theorem mean_symmetry (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f) (q : Config g.X n) (Y : g.Y) :
    g.mean φ q Y = g.mean φ (q ∘ f.symm) (σ Y) := by
  let e : {x : g.X // g.index x = Y} ≃ {x : g.X // g.index x = σ Y} :=
    f.subtypeEquiv fun x => by rw [index_symmetry hg hr h, σ.apply_eq_iff_eq]
  refine mean_transfer e (fun x => ?_) fun x => ?_
  · have h1 : g.index (f x.1) = σ Y := by rw [index_symmetry hg hr h, x.2]
    have h2 := raw_symmetry (φ := φ) hφ hg hr h x.1
    rw [h1, x.2] at h2
    exact h2
  · change q (f.symm (f x.1)) = q x.1
    rw [f.symm_apply_apply]

end SigmaModel.CompactNoiseCandidate
