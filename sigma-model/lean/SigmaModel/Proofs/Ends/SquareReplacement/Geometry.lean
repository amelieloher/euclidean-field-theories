module

public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry

/-! Squares carried by a patch match or a torus symmetry (P2:L1769). -/

public section

open SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactSquareReplacement

variable {R R' : ℕ} [NeZero R] [NeZero R']
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {S : ℕ}

/-- A square with enough margin about its centre is contained in the matched neighbourhood. -/
theorem match_ball_subset {y : Site R R} {s k : ℕ} (hy : y ∈ neighbourhood A s)
    (hs : s + 2 * k ≤ S) : ball y k ⊆ neighbourhood A S := by
  intro x hx
  obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hy
  have hmax := (CompactPass.mem_ball_iff y x k).mp hx
  rw [siteMaxDist_comm'] at hmax
  have hdxy := siteDist_le_two_mul x y
  have htri := Bg.PathGeometry.dist_triangle x y a
  exact mem_nbhd.mpr ⟨a, ha, by omega⟩

/-- The matched neighbourhood equivalence restricts to a bijection of small squares. -/
theorem match_ball_data (m : Match A A' S) (y : neighbourhood A S)
    {s k : ℕ} (hy : y.val ∈ neighbourhood A s) (hs : s + 2 * k ≤ S)
    (hk : 2 * k < R) :
    (ball y.val k ⊆ neighbourhood A S) ∧
    (ball (m.equiv y).val k ⊆ neighbourhood A' S) ∧
    ∀ x : neighbourhood A S, x.val ∈ ball y.val k ↔ (m.equiv x).val ∈ ball (m.equiv y).val k := by
  refine ⟨match_ball_subset hy hs, ?_, fun x => ?_⟩
  · intro x hx
    have hmax := (CompactPass.mem_ball_iff _ _ _).mp hx
    rw [siteMaxDist_comm'] at hmax
    obtain ⟨z, _, rfl⟩ := match_exists m y hy hs hk hmax
    exact (m.equiv z).property
  · simp only [CompactPass.mem_ball_iff, siteMaxDist_comm' y.val x.val,
      siteMaxDist_comm' (m.equiv y).val (m.equiv x).val]
    exact match_siteMaxDist_le_iff m y x hy hs hk

/-- A torus symmetry maps a square onto the square about the new centre. -/
theorem symmetry_ball {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ) (y : Site R R)
    (k : ℕ) : ball (σ y) k = (ball y k).map σ.toEmbedding := by
  ext z
  obtain ⟨x, rfl⟩ := σ.surjective z
  rw [CompactPass.mem_ball_iff, torusSymmetry_siteMaxDist hσ]
  change siteMaxDist y x ≤ k ↔ σ.toEmbedding x ∈ _
  rw [Finset.mem_map', CompactPass.mem_ball_iff]

end SigmaModel.CompactSquareReplacement
