module

public import SigmaModel.Proofs.Compact.LocalCentres.Representatives
public import SigmaModel.Proofs.Compact.LocalCentres.CopyPatch

/-!
# Independence of the local representative under a match (P2:L1078–1082)

A match preserves the blocked coordinates. Its signs just permute the
orientation marks of the common patch evaluation.
-/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactLocalCentres

variable {g g' : Grid} {x : g.X} {x' : g'.X} {s s₀ j n : ℕ}

theorem matchedSites_axis
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (h : g.MatchedSites g' x x' s m) (i : Fin 2) :
    g.width (axis (g.index x) i).val = g'.width (axis (g'.index x') i).val ∧
      (if m.sign i = 1 then axisFineOffset g x i = axisFineOffset g' x' i
        else axisFineOffset g x i + axisFineOffset g' x' i + 1 =
          g.width (axis (g.index x) i).val) := by
  have h' := h.2 i
  fin_cases i <;> exact ⟨h'.1, h'.2.1⟩

theorem match_center_axis
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (hs : m.sameGrid = true) (i : Fin 2) :
    ((axis (g'.index x') i).val : ℤ) =
      m.sign i * (axis (g.index x) i).val + m.shift i := by
  let y : neighbourhood ({g.index x} : Finset g.Y) s :=
    ⟨g.index x, (mem_neighbourhood_singleton _ _ _).2 (by simp [siteDist])⟩
  have hy : (m.equiv y : g'.Y) = g'.index x' := match_center _ _ m
  have h := m.coordinate y i
  fin_cases i <;> simpa [hs, y, hy, axis] using h

variable {y : g.X}

theorem match_unchanged_axis
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (i : Fin 2) (h₁ : m.sign i = 1) (h₂ : m.shift i = 0) :
    axis (g.index x) i = axis (g.index y) i := by
  have he := match_center_axis m hs i
  rw [h₁, h₂, one_mul, add_zero] at he
  exact ZMod.val_injective _ (by exact_mod_cast he.symm)

theorem sameMatch_free
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) (i : Fin 2)
    (h : m.sign i ≠ 1 ∨ m.shift i ≠ 0) :
    FreeAxis g s₀ (g.index x) i ∧ FreeAxis g s₀ (g.index y) i := by
  have h₁ := m.margin (g.index x) (Finset.mem_singleton_self _) i (.inr h)
  have h₂ := m.target_margin (g.index y) (Finset.mem_singleton_self _) i hs h
  unfold FreeAxis
  fin_cases i <;> simp [axis] at h₁ h₂ ⊢ <;> omega

theorem sameMatch_free_iff
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) (i : Fin 2) :
    FreeAxis g s₀ (g.index x) i ↔ FreeAxis g s₀ (g.index y) i := by
  by_cases h : m.sign i ≠ 1 ∨ m.shift i ≠ 0
  · exact iff_of_true (sameMatch_free m hs hs₀ i h).1 (sameMatch_free m hs hs₀ i h).2
  · push Not at h
    unfold FreeAxis
    rw [match_unchanged_axis m hs i h.1 h.2]

theorem crossMatch_free
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (hs : m.sameGrid = false) (hs₀ : s₀ / 100 ≤ s) (i : Fin 2) :
    FreeAxis g s₀ (g.index x) i := by
  have h := m.margin (g.index x) (Finset.mem_singleton_self _) i (.inl hs)
  unfold FreeAxis
  fin_cases i <;> simp [axis] at h ⊢ <;> omega

/-- Reindexing of the two signs under a match. -/
@[expose] def matchMark
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (a : Bool × Bool) : Bool × Bool :=
  (if m.sign 0 = -1 then !a.1 else a.1, if m.sign 1 = -1 then !a.2 else a.2)

@[expose] def matchMarkEquiv
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s) :
    (Bool × Bool) ≃ (Bool × Bool) where
  toFun := matchMark m
  invFun := matchMark m
  left_inv a := by ext <;> simp [matchMark] <;> split <;> simp_all
  right_inv a := by ext <;> simp [matchMark] <;> split <;> simp_all

theorem sameMatch_localSign
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) (a : Bool × Bool) (i : Fin 2) :
    localSign g s₀ (g.index y) (matchMark m a) i =
      m.sign i * localSign g s₀ (g.index x) a i := by
  have hfree := sameMatch_free_iff (s₀ := s₀) m hs hs₀ i
  rcases m.sign_ok i with h | h
  · fin_cases i <;> simp_all [localSign, effectiveOrientation, matchMark]
  · have h₁ := (sameMatch_free (s₀ := s₀) m hs hs₀ i (.inl (by rw [h]; norm_num)))
    fin_cases i <;> rcases a with ⟨a,b⟩ <;> cases a <;> cases b <;>
      simp_all [localSign, effectiveOrientation, matchMark]

theorem sameMatch_localBase
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) :
    localBase g s₀ (g.index x) = localBase g s₀ (g.index y) := by
  have h (i : Fin 2) : axis (localBase g s₀ (g.index x)) i =
      axis (localBase g s₀ (g.index y)) i := by
    rw [localBase_axis, localBase_axis]
    have he := sameMatch_free_iff (s₀ := s₀) m hs hs₀ i
    by_cases h : FreeAxis g s₀ (g.index x) i
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (he.mpr h'))]
      have hu : ¬(m.sign i ≠ 1 ∨ m.shift i ≠ 0) :=
        fun ht => h (sameMatch_free m hs hs₀ i ht).1
      push Not at hu
      exact match_unchanged_axis m hs i hu.1 hu.2
  exact Prod.ext (h 0) (h 1)

theorem sameMatch_localRepresentative (hg : g.Legal)
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) (hm : g.MatchedSites g x y s m)
    (a : Bool × Bool) :
    localRepresentative g s₀ x a = localRepresentative g s₀ y (matchMark m a) := by
  unfold localRepresentative
  rw [sameMatch_localBase m hs hs₀]
  congr 1
  funext i
  have hsign := sameMatch_localSign (s₀ := s₀) m hs hs₀ a i
  obtain ⟨hw, ho⟩ := matchedSites_axis m hm i
  have hx := axisFineOffset_lt g hg x i
  have hy := axisFineOffset_lt g hg y i
  unfold localOffset
  rcases m.sign_ok i with h | h
  · rw [h, ite_eq_left rfl] at ho
    rw [h, one_mul] at hsign
    rw [hsign, hw, ho]
  · rw [h, ite_eq_right (by norm_num : (-1 : ℤ) ≠ 1)] at ho
    rcases localSign_ok g s₀ (g.index x) a i with h' | h'
    · rw [h, h'] at hsign
      norm_num at hsign
      rw [h', hsign]
      simp
      omega
    · rw [h, h'] at hsign
      norm_num at hsign
      rw [h', hsign]
      simp
      omega

theorem centered_effective (x : g.X) (a : Bool × Bool) (p : Patch j) :
    centeredSite (orientSite (2 * j + 1) (effectiveOrientation g s₀ (g.index x) a) p) =
      fun i => localSign g s₀ (g.index x) a i * centeredSite p i := by
  rw [effectiveOrientation, centered_orient_noswap]
  funext i
  unfold localSign effectiveOrientation
  split <;> simp

theorem sameMatch_read (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) (hj : 2 * j ≤ s)
    (hR : 2 * j < g.coarse) (a : Bool × Bool) (V V' : Config g.Y n) (hV : m.agree V V') :
    V ∘ patchEmbed (g.index x) ∘ orientSite (2 * j + 1)
      (effectiveOrientation g s₀ (g.index x) a) =
    V' ∘ patchEmbed (g.index y) ∘ orientSite (2 * j + 1)
      (effectiveOrientation g s₀ (g.index y) (matchMark m a)) := by
  funext p
  let z := patchEmbed (g.index x) (orientSite (2 * j + 1)
    (effectiveOrientation g s₀ (g.index x) a) p)
  have hz : z ∈ neighbourhood ({g.index x} : Finset g.Y) s := by
    apply (mem_neighbourhood_singleton _ _ _).2
    exact (patchEmbed_dist _ _ hR).trans_le ((patch_radius_bound _).trans hj)
  have he := hV ⟨z, hz⟩
  rw [match_equiv_eq_transport _ _ m] at he
  change V z = V' (patchEmbed (g.index y) (orientSite (2 * j + 1)
    (effectiveOrientation g s₀ (g.index y) (matchMark m a)) p))
  rw [he]
  congr 1
  unfold z patchTransport
  rw [centered_patchEmbed _ _ hR, centered_effective, patchEmbed, centered_effective]
  congr 1
  congr 1
  funext i
  rw [sameMatch_localSign m hs hs₀ a i, mul_assoc]

theorem crossMatch_read (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (hs : m.sameGrid = false) (hj : 2 * j ≤ s) (hR : 2 * j < g.coarse)
    (V : Config g.Y n) (V' : Config g'.Y n) (hV : m.agree V V') :
    V ∘ patchEmbed (j := j) (g.index x) = V' ∘ patchEmbed (j := j) (g'.index x') := by
  funext p
  have hz : patchEmbed (g.index x) p ∈ neighbourhood ({g.index x} : Finset g.Y) s := by
    apply (mem_neighbourhood_singleton _ _ _).2
    exact (patchEmbed_dist _ _ hR).trans_le ((patch_radius_bound _).trans hj)
  have h := hV ⟨patchEmbed (g.index x) p, hz⟩
  rw [match_equiv_eq_transport _ _ m] at h
  change V (patchEmbed (g.index x) p) = V' (patchEmbed (g'.index x') p)
  rw [h]
  congr 1
  unfold patchTransport
  rw [centered_patchEmbed _ _ hR]
  simp [patchEmbed, (m.cross hs).2]

end SigmaModel.CompactLocalCentres
