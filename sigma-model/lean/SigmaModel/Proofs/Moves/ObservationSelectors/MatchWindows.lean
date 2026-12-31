module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Families
public import SigmaModel.Proofs.Ends.SquareReplacement.Geometry
public import SigmaModel.Proofs.Hist.PatchMatch.Proof

/-!
# Windows of a fine-site match for CompactObservationSelectors
P2:L1726–1729, L1769.

A fine-site match about a single centre induces an isometry of a smaller
read square and a match about each smaller moving square.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R R' : ℕ} [NeZero R] [NeZero R']

theorem siteDist_mem_ball {c x : Site R R} {k : ℕ} (h : x ∈ ball c k) :
    siteDist x c ≤ 2 * k := by
  have h₀ := (CompactPass.mem_ball_iff c x k).mp h
  rw [siteMaxDist_comm'] at h₀
  exact (siteDist_le_two_mul x c).trans (by omega)

theorem singleton_mem (y : Site R R) (s : ℕ) :
    y ∈ neighbourhood ({y} : Finset (Site R R)) s :=
  Compact.mem_nbhd.mpr ⟨y, Finset.mem_singleton_self y, by simp [siteDist]⟩

variable {y : Site R R} {y' : Site R' R'} {s : ℕ}
  (m : Match ({y} : Finset (Site R R)) ({y'} : Finset (Site R' R')) s)

theorem singleton_match_centre : (m.equiv ⟨y, singleton_mem y s⟩).val = y' :=
  Finset.mem_singleton.mp ((m.changed _).mp (Finset.mem_singleton_self y))

/-- The image of a small square under a larger match of singleton neighbourhoods. -/
theorem ball_match_data {k : ℕ} (hk : 2 * k ≤ s) (hR : 2 * k < R) :
    ball y k ⊆ neighbourhood ({y} : Finset (Site R R)) s ∧
      ball y' k ⊆ neighbourhood ({y'} : Finset (Site R' R')) s ∧
      ∀ x : neighbourhood ({y} : Finset (Site R R)) s,
        x.val ∈ ball y k ↔ (m.equiv x).val ∈ ball y' k := by
  have h := CompactSquareReplacement.match_ball_data m ⟨y, singleton_mem y s⟩
    (singleton_mem y 0) (by simpa using hk) hR
  rw [singleton_match_centre m] at h
  exact h

/-- Distances between any two sites of a small read square are preserved. -/
theorem ball_match_dist {k : ℕ} (hk : 6 * k ≤ s) (hR : 4 * k < R)
    {x z : neighbourhood ({y} : Finset (Site R R)) s}
    (hx : x.val ∈ ball y k) (hz : z.val ∈ ball y k) :
    siteDist (m.equiv z).val (m.equiv x).val = siteDist z.val x.val := by
  have hx₀ := (CompactPass.mem_ball_iff _ _ _).mp hx
  have hz₀ := (CompactPass.mem_ball_iff _ _ _).mp hz
  have hh := siteMaxDist_triangle z.val y x.val
  rw [siteMaxDist_comm' z.val y] at hh
  have hz₁ : siteMaxDist z.val x.val ≤ 2 * k := by omega
  have hx₁ : x.val ∈ neighbourhood ({y} : Finset (Site R R)) (2 * k) :=
    Compact.mem_nbhd.mpr ⟨y, Finset.mem_singleton_self y, siteDist_mem_ball hx⟩
  obtain ⟨e1, e2⟩ := match_sub m x z hx₁ hz₁ (by omega)
  have hh₁ := match_sides m
  have hz₂ : (z.val.1 - x.val.1).valMinAbs.natAbs ≤ 2 * k ∧
      (z.val.2 - x.val.2).valMinAbs.natAbs ≤ 2 * k := by
    unfold siteMaxDist at hz₁
    omega
  unfold siteDist
  rw [e1, e2, valMinAbs_cast_of_small (by rw [natAbs_sign_mul (m.sign_ok 0)]; omega),
    valMinAbs_cast_of_small (by rw [natAbs_sign_mul (m.sign_ok 1)]; omega),
    natAbs_sign_mul (m.sign_ok 0), natAbs_sign_mul (m.sign_ok 1)]

/-- Restrict the fine match to a moving square with its own retraction margin. -/
theorem exists_ball_rebase {k r : ℕ} (hk : 4 * k ≤ s) (hr : s / 2 + r ≤ s)
    (hR : 2 * k < R) :
    ∃ m' : Match (ball y k) (ball y' k) r, m'.sameGrid = m.sameGrid ∧
      ∀ x : neighbourhood (ball y k) r, ∃ hx : x.val ∈ neighbourhood {y} s,
        (m'.equiv x).val = (m.equiv ⟨x.val, hx⟩).val := by
  have hsmall : ball y k ⊆ neighbourhood ({y} : Finset (Site R R)) (s / 2) := by
    intro x hx
    exact Compact.mem_nbhd.mpr ⟨y, Finset.mem_singleton_self y,
      (siteDist_mem_ball hx).trans (by omega)⟩
  obtain ⟨F, m', hF, hsame, _, _, hsub, _, he⟩ :=
    HistoryPatchMatch.proof R R' _ _ s m (ball y k) r hsmall hr
  have hmatch := ball_match_data m (by omega : 2 * k ≤ s) hR
  have hF' : F = ball y' k := by
    ext z
    constructor
    · intro hz
      let z' : neighbourhood F r := ⟨z, Compact.mem_nbhd.mpr ⟨z, hz, by simp [siteDist]⟩⟩
      let x := m'.equiv.symm z'
      have hx : x.val ∈ ball y k := (m'.changed x).mpr (by simpa [x, z'] using hz)
      have h := he x (hsub x.2)
      have hzval : (m'.equiv x).val = z := by simp [x, z']
      rw [hzval] at h
      rw [h]
      exact (hmatch.2.2 _).mp hx
    · intro hz
      let z' : neighbourhood {y'} s := ⟨z, hmatch.2.1 hz⟩
      let x := m.equiv.symm z'
      have hx : x.val ∈ ball y k := (hmatch.2.2 x).mpr (by simpa [x, z'] using hz)
      let u : neighbourhood (ball y k) r :=
        ⟨x.val, Compact.mem_nbhd.mpr ⟨x.val, hx, by simp [siteDist]⟩⟩
      have h := he u x.2
      have he' : (⟨x.val, x.2⟩ : neighbourhood {y} s) = m.equiv.symm z' := rfl
      rw [he', m.equiv.apply_symm_apply] at h
      have hu : (m'.equiv u).val = z := h
      have hm := (m'.changed u).mp hx
      rwa [hu] at hm
  subst F
  exact ⟨m', hsame, fun x => ⟨hsub x.2, he x (hsub x.2)⟩⟩

end
end SigmaModel.CompactObservationSelectors
