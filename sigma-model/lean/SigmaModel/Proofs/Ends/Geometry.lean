module

public import SigmaModel.Statements.Ends.Construction
public import SigmaModel.Statements.Moves.Candidates
public import SigmaModel.Proofs.Moves.Mixture
public import SigmaModel.Proofs.Compact.LocalCentres.Permutation
public import SigmaModel.Proofs.Replace.Compare.Geometry

/-!
# p.cpt.moves (P2:L1769)
Neighbourhoods under matches and symmetries of the torus.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.Compact

noncomputable section

open Bg Bg.PathGeometry

theorem mem_nbhd {R : ℕ} [NeZero R] {A : Finset (Site R R)} {s : ℕ} {x : Site R R} :
    x ∈ neighbourhood A s ↔ ∃ y ∈ A, siteDist x y ≤ s := by simp [neighbourhood]

theorem nbhd_mono {R : ℕ} [NeZero R] {A : Finset (Site R R)} {s t : ℕ} (h : s ≤ t) :
    neighbourhood A s ⊆ neighbourhood A t := fun _ hx => by
  obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
  exact mem_nbhd.mpr ⟨y, hy, hd.trans h⟩

theorem nbhd_of_dist {R : ℕ} [NeZero R] {A : Finset (Site R R)} {s t : ℕ} {x z : Site R R}
    (hx : x ∈ neighbourhood A s) (hz : siteDist z x ≤ t) : z ∈ neighbourhood A (s + t) := by
  obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
  exact mem_nbhd.mpr ⟨y, hy, by have := dist_triangle z x y; omega⟩

/-- One step towards the set. -/
theorem nbhd_succ {R : ℕ} [NeZero R] {A : Finset (Site R R)} {s : ℕ} {x : Site R R}
    (hx : x ∈ neighbourhood A (s + 1)) (hn : x ∉ neighbourhood A s) :
    ∃ z ∈ neighbourhood A s, siteDist x z = 1 := by
  obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
  have hne : siteDist x y = s + 1 := by
    by_contra h
    exact hn (mem_nbhd.mpr ⟨y, hy, by omega⟩)
  have hdist : siteDist y x = s + 1 := by rw [dist_comm]; exact hne
  have hlen := path_length y x
  have hj : s < (coordinatePath (centeredSite (x - y))).length := by omega
  have hb := bond_vertices y x ⟨s, hj⟩
  have hend : pathVertex y x (s + 1) = x := by
    have := vertex_end y x
    rwa [hlen, hdist] at this
  have hz := dist_vertex y x hj.le
  refine ⟨pathVertex y x s, mem_nbhd.mpr ⟨y, hy, by rw [dist_comm]; exact hz.le⟩, ?_⟩
  have hle : siteDist x (pathVertex y x s) ≤ 1 := by
    have h1 := dist_step_le (pathBond y x ⟨s, hj⟩)
    dsimp only at hb
    split at hb
    · rw [hb.2, hb.1, hend] at h1
      rwa [dist_comm]
    · rwa [hb.2, hb.1, hend] at h1
  have := dist_triangle y (pathVertex y x s) x
  rw [dist_comm (pathVertex y x s) x] at this
  omega

/-- A match keeps the distance to the matched set. -/
theorem match_nbhd {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {S : ℕ} (m : Match A A' S) {t : ℕ} (ht : t ≤ S)
    (x : neighbourhood A S) (hx : x.val ∈ neighbourhood A t) :
    (m.equiv x).val ∈ neighbourhood A' t := by
  induction t generalizing x with
  | zero =>
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
    have : x.val = y := (dist_zero_iff _ _).mp (Nat.le_zero.mp hd)
    exact mem_nbhd.mpr ⟨_, (m.changed x).mp (this ▸ hy), by
      rw [(dist_zero_iff _ _).mpr rfl]⟩
  | succ t ih =>
    by_cases h : x.val ∈ neighbourhood A t
    · exact nbhd_mono (Nat.le_succ t) (ih (by omega) x h)
    · obtain ⟨z, hz, h1⟩ := nbhd_succ hx h
      have hzS : z ∈ neighbourhood A S := nbhd_mono (by omega) hz
      have h2 := (m.adjacency x ⟨z, hzS⟩).mpr h1
      exact nbhd_of_dist (ih (by omega) ⟨z, hzS⟩ hz) h2.le

theorem match_nbhd_symm {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {S : ℕ} (m : Match A A' S) {t : ℕ} (ht : t ≤ S)
    (x : neighbourhood A' S) (hx : x.val ∈ neighbourhood A' t) :
    (m.equiv.symm x).val ∈ neighbourhood A t := by
  induction t generalizing x with
  | zero =>
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
    have : x.val = y := (dist_zero_iff _ _).mp (Nat.le_zero.mp hd)
    exact mem_nbhd.mpr ⟨_, (m.changed (m.equiv.symm x)).mpr (by simpa [this] using hy), by
      rw [(dist_zero_iff _ _).mpr rfl]⟩
  | succ t ih =>
    by_cases h : x.val ∈ neighbourhood A' t
    · exact nbhd_mono (Nat.le_succ t) (ih (by omega) x h)
    · obtain ⟨z, hz, h1⟩ := nbhd_succ hx h
      have hzS : z ∈ neighbourhood A' S := nbhd_mono (by omega) hz
      have h2 := (m.adjacency (m.equiv.symm x) (m.equiv.symm ⟨z, hzS⟩)).mp (by simpa using h1)
      exact nbhd_of_dist (ih (by omega) ⟨z, hzS⟩ hz) h2.le

theorem match_nbhd_iff {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {S : ℕ} (m : Match A A' S) {t : ℕ} (ht : t ≤ S)
    (x : neighbourhood A S) :
    x.val ∈ neighbourhood A t ↔ (m.equiv x).val ∈ neighbourhood A' t :=
  ⟨match_nbhd m ht x, fun h => by simpa using match_nbhd_symm m ht _ h⟩

/-- The candidates' sites near the two sets correspond. -/
noncomputable def matchSites {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {S : ℕ} (m : Match A A' S) {t : ℕ} (ht : t ≤ S) :
    neighbourhood A t ≃ neighbourhood A' t where
  toFun x := ⟨(m.equiv ⟨x.val, nbhd_mono ht x.2⟩).val, match_nbhd m ht _ x.2⟩
  invFun x := ⟨(m.equiv.symm ⟨x.val, nbhd_mono ht x.2⟩).val, match_nbhd_symm m ht _ x.2⟩
  left_inv x := by simp
  right_inv x := by simp

theorem symmetry_dist {R : ℕ} {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ) (x y : Site R R) :
    siteDist (σ x) (σ y) = siteDist x y := by
  rcases hσ with ⟨a, h⟩ | h | h
  · simp [siteDist, h]
  · simp only [siteDist, h]
    rw [show -x.1 - -y.1 = -(x.1 - y.1) by ring, ZMod.natAbs_valMinAbs_neg]
  · simp only [siteDist, h]
    omega

theorem symmetry_nbhd {R : ℕ} [NeZero R] {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ)
    {A : Finset (Site R R)} {t : ℕ} {x : Site R R} :
    σ x ∈ neighbourhood (A.map σ.toEmbedding) t ↔ x ∈ neighbourhood A t := by
  simp only [mem_nbhd, Finset.mem_map_equiv]
  constructor
  · rintro ⟨y, hy, hd⟩
    exact ⟨σ.symm y, hy, by rw [← symmetry_dist hσ, Equiv.apply_symm_apply]; exact hd⟩
  · rintro ⟨y, hy, hd⟩
    exact ⟨σ y, by simpa using hy, by rw [symmetry_dist hσ]; exact hd⟩

theorem symmetry_nbhd_map {R : ℕ} [NeZero R] {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ)
    (A : Finset (Site R R)) (t : ℕ) :
    neighbourhood (A.map σ.toEmbedding) t = (neighbourhood A t).map σ.toEmbedding := by
  ext x
  obtain ⟨x, rfl⟩ := σ.surjective x
  rw [symmetry_nbhd hσ, Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- Symmetries of the candidates over a bijection give the symmetry of the mixtures. -/
theorem ruleCarried_mixture {X Y : Type*} {R n : ℕ} [NeZero R] {block : X → Site R R}
    {obs : Y → Site R R} {σ : Site R R ≃ Site R R} {f : X ≃ X} {h : Y ≃ Y} {paths : Bool}
    {I I' : Type} [Fintype I] [Fintype I'] {s : I → MoveRule X Y (Site R R) block obs n}
    {s' : I' → MoveRule X Y (Site R R) block obs n} {c c' : Site R R} {pt pt' : Finset (Site R R)}
    (hpt : pt' = pt.map σ.toEmbedding) (π : I ≃ I')
    (hs : ∀ i, RuleCarried σ f h paths (s i) (s' (π i))) :
    RuleCarried σ f h paths (MoveRule.mixture c pt s) (MoveRule.mixture c' pt' s') := by
  choose h1 h2 e he h3 h4 using hs
  refine ⟨hpt, ?_, sigmaHomeo π e, sigmaHomeo_preserving π e he, fun m => h3 m.1 m.2, fun r => ?_⟩
  · ext x
    simp only [MoveRule.mixture, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map_equiv]
    rw [← π.exists_congr_right]
    simp only [h2, Finset.mem_map_equiv]
  · exact ⟨rfl, fun m => (h4 m.1 r).2 m.2⟩

end
end SigmaModel.Compact
