module

public import SigmaModel.Proofs.Moves.ObservationSelectors.MatchWindows
public import SigmaModel.Proofs.Moves.ObservationSelectors.PowerWindow

/-!
# Geometry shared by the spin-weight comparisons
P2:L1726–1738, L1769.

The read square carries the graph distances used by the switch and the
max-distances from the centre used by the flow and square tests.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R R' : ℕ} [NeZero R] [NeZero R']

/-- The common geometry of the read windows of two candidates. -/
structure WindowIso (y : Site R R) (y' : Site R' R') (k : ℕ) where
  site : ball y k ≃ ball y' k
  dist : ∀ a b, siteDist (site a).val (site b).val = siteDist a.val b.val
  maxDist : ∀ a, siteMaxDist (site a).val y' = siteMaxDist a.val y
  centre : ∀ a : ball y k, a.val = y → (site a).val = y'

namespace WindowIso

variable {y : Site R R} {y' : Site R' R'} {k : ℕ} (T : WindowIso y y' k)

theorem square (s : ℕ) (x : ball y k) : x.val ∈ ball y s ↔ (T.site x).val ∈ ball y' s := by
  rw [CompactPass.mem_ball_iff, CompactPass.mem_ball_iff, siteMaxDist_comm' y,
    siteMaxDist_comm' y', T.maxDist]

omit [NeZero R'] in
theorem dist_centre (x : ball y k) :
    siteDist (T.site x).val y' = siteDist x.val y := by
  let a : ball y k := ⟨y, (CompactPass.mem_ball_iff _ _ _).mpr (by simp [siteMaxDist])⟩
  calc
    _ = siteDist (T.site x).val (T.site a).val := congrArg _ (T.centre a rfl).symm
    _ = _ := T.dist x a

theorem aux_nbhd (s t : ℕ) (h : s ≤ k) (x : ball y k) :
    x.val ∈ neighbourhood (ball y s) t ↔ (T.site x).val ∈ neighbourhood (ball y' s) t := by
  constructor
  · intro hx
    obtain ⟨a, ha, hxa⟩ := Compact.mem_nbhd.mp hx
    let u : ball y k := ⟨a, Replace.Compare.ball_mono h ha⟩
    exact Compact.mem_nbhd.mpr ⟨(T.site u).val, (T.square s u).mp ha, by rwa [T.dist]⟩
  · intro hx
    obtain ⟨a, ha, hxa⟩ := Compact.mem_nbhd.mp hx
    let u : ball y' k := ⟨a, Replace.Compare.ball_mono h ha⟩
    let v := T.site.symm u
    have e : T.site v = u := T.site.apply_symm_apply u
    refine Compact.mem_nbhd.mpr ⟨v.val, (T.square s v).mpr (by rw [e]; exact ha), ?_⟩
    rw [← T.dist, e]
    exact hxa

/-- A reference-grid generator, or any isometry preserving max-distance, carries read windows. -/
@[expose] def of_equiv (f : Site R R ≃ Site R R) (y : Site R R) (k : ℕ)
    (hd : ∀ a b, siteDist (f a) (f b) = siteDist a b)
    (hm : ∀ a, siteMaxDist (f a) (f y) = siteMaxDist a y) : WindowIso y (f y) k where
  site := f.subtypeEquiv fun a => by
    rw [CompactPass.mem_ball_iff, CompactPass.mem_ball_iff, siteMaxDist_comm' y,
      siteMaxDist_comm' (f y), hm a]
  dist a b := hd a.val b.val
  maxDist a := hm a.val
  centre a h := congrArg f h

/-- Restrict a singleton match to its read square. -/
theorem exists_of_match {s : ℕ}
    (m : Match ({y} : Finset (Site R R)) ({y'} : Finset (Site R' R')) s)
    (hk : 6 * k ≤ s) (hR : 4 * k < R) :
    ∃ T : WindowIso y y' k, ∀ x : ball y k, ∃ hx : x.val ∈ neighbourhood {y} s,
      (T.site x).val = (m.equiv ⟨x.val, hx⟩).val := by
  obtain ⟨h₁, h₂, h₃⟩ := ball_match_data m (by omega : 2 * k ≤ s) (by omega : 2 * k < R)
  let e : ball y k ≃ ball y' k :=
    { toFun := fun x => ⟨(m.equiv ⟨x.val, h₁ x.2⟩).val, (h₃ _).mp x.2⟩
      invFun := fun x =>
        ⟨(m.equiv.symm ⟨x.val, h₂ x.2⟩).val, (h₃ _).mpr (by
          simpa only [m.equiv.apply_symm_apply] using x.2)⟩
      left_inv := fun x => by simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun x => by simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨⟨e, fun a b => ball_match_dist m hk hR b.2 a.2, ?_, ?_⟩,
    fun x => ⟨h₁ x.2, rfl⟩⟩
  · intro a
    let y₀ : neighbourhood ({y} : Finset (Site R R)) s := ⟨y, singleton_mem y s⟩
    have h : siteMaxDist a.val y ≤ k := by
      rw [siteMaxDist_comm']
      exact (CompactPass.mem_ball_iff _ _ _).mp a.2
    have hye : (m.equiv y₀).val = y' := singleton_match_centre m
    have hD := match_siteMaxDist m y₀ ⟨a.val, h₁ a.2⟩ (r := 0)
      (singleton_mem y 0) h (by omega) (by omega)
    rwa [hye] at hD
  · intro a ha
    have h := singleton_match_centre m
    change (m.equiv ⟨a.val, h₁ a.2⟩).val = y'
    rw [show (⟨a.val, h₁ a.2⟩ : neighbourhood {y} s) = ⟨y, singleton_mem y s⟩ from
      Subtype.ext ha]
    exact h

end WindowIso

end
end SigmaModel.CompactObservationSelectors
