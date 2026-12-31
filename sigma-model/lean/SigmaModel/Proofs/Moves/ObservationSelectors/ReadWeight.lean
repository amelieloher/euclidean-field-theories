module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Indicator
public import SigmaModel.Proofs.Moves.ObservationSelectors.CapSupport
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry

/-!
# The read set of a spin-flow weight for CompactObservationSelectors
P2:L1726–1738.

The same square contains the increment buffer, the square-mass test and every
bond read by the truncated-energy switch.
-/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors.WeightData

noncomputable section

variable {R n : ℕ} [NeZero R] (P : WeightData R n)

/-- One read radius for both candidate types. -/
@[expose] def readRadius : ℕ :=
  P.radius + P.margin + P.switchRadius + P.tests.rcut + 4 * P.side + 2

@[expose] def readSet := ball P.centre P.readRadius

theorem buffer_subset : neighbourhood P.supportSites (P.margin + 1) ⊆ P.readSet := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Compact.mem_nbhd.mp hx
  have hy' := (CompactPass.mem_ball_iff P.centre y P.radius).mp hy
  refine (CompactPass.mem_ball_iff _ _ _).mpr ?_
  have ht := siteMaxDist_triangle P.centre y x
  rw [siteMaxDist_comm' y x] at ht
  have hd := siteMaxDist_le_siteDist x y
  unfold readRadius
  omega

theorem massSquare_subset {r : ℕ} (hr : r ≤ 4 * P.side) : ball P.centre r ⊆ P.readSet :=
  Replace.Compare.ball_mono (by unfold readRadius; omega)

theorem ends_subset (e : Bond R) (he : e.1 ∈ P.supportSites ∨ e.tip ∈ P.supportSites) :
    e.1 ∈ P.readSet ∧ e.tip ∈ P.readSet := by
  have hd : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  have hd' : siteDist e.tip e.1 ≤ 1 := by rwa [Bg.PathGeometry.dist_comm]
  have hs (x : Site R R) : siteDist x x ≤ P.margin + 1 := by simp [siteDist]
  rcases he with he | he
  · exact ⟨P.buffer_subset (Compact.mem_nbhd.mpr ⟨_, he, hs _⟩),
      P.buffer_subset (Compact.mem_nbhd.mpr ⟨_, he, hd'.trans (by omega)⟩)⟩
  · exact ⟨P.buffer_subset (Compact.mem_nbhd.mpr ⟨_, he, hd.trans (by omega)⟩),
      P.buffer_subset (Compact.mem_nbhd.mpr ⟨_, he, hs _⟩)⟩

theorem switch_bond_subset {x : Site R R} (hx : siteDist x P.centre ≤ P.switchRadius)
    (e : Bond R) (he : bondDistance x e ≤ P.tests.rcut) :
    e.1 ∈ P.readSet ∧ e.tip ∈ P.readSet := by
  have hd : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  have hd' : siteDist e.tip e.1 ≤ 1 := by rwa [Bg.PathGeometry.dist_comm]
  have hb₁ := Bg.PathGeometry.dist_triangle x e.tip e.1
  have hb₂ := Bg.PathGeometry.dist_triangle x e.1 e.tip
  have he₁ : siteDist x e.1 ≤ P.tests.rcut + 1 := by unfold bondDistance at he; omega
  have he₂ : siteDist x e.tip ≤ P.tests.rcut + 1 := by unfold bondDistance at he; omega
  have hmem (a : Site R R) (ha : siteDist x a ≤ P.tests.rcut + 1) : a ∈ P.readSet := by
    refine (CompactPass.mem_ball_iff _ _ _).mpr ?_
    have h := Bg.PathGeometry.dist_triangle P.centre x a
    rw [Bg.PathGeometry.dist_comm P.centre x] at h
    have h' := siteMaxDist_le_siteDist P.centre a
    unfold readRadius
    omega
  exact ⟨hmem _ he₁, hmem _ he₂⟩

theorem chord_eq_of_read {q v : Config (Site R R) n}
    (h : ∀ x ∈ P.readSet, q x = v x) (e : Bond R)
    (ha : e.1 ∈ P.readSet) (hb : e.tip ∈ P.readSet) : chord q e = chord v e := by
  simp only [chord, h e.1 ha, h e.tip hb]

theorem squarePower_congr {q v : Config (Site R R) n}
    (h : ∀ x ∈ P.readSet, q x = v x) {r : ℕ} (hr : r ≤ 4 * P.side) :
    squarePower q P.centre r = squarePower v P.centre r := by
  classical
  unfold squarePower
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with he
  · rw [P.chord_eq_of_read h e (P.massSquare_subset hr he.1) (P.massSquare_subset hr he.2)]
  · rfl

theorem Ezero_congr {q v : Config (Site R R) n}
    (h : ∀ x ∈ P.readSet, q x = v x) {x : Site R R} (hx : siteDist x P.centre ≤ P.switchRadius) :
    P.tests.Ezero q x = P.tests.Ezero v x := by
  classical
  unfold Tests.Ezero
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with he
  · obtain ⟨ha, hb⟩ := P.switch_bond_subset hx e he
    rw [P.chord_eq_of_read h e ha hb]
  · rfl

/-- The raw indicator reads only its stated square. -/
theorem accept_congr (hn : 3 ≤ n) (hR : 3 ≤ R)
    {C agr : ℝ} {s l : ℕ} (hr : 1 ≤ P.margin) {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement P.tests.τ C agr s l P.margin U Δ)
    (hA : P.supportSites ⊆ ball P.centre l) (hinc : P.increment = Δ P.supportSites)
    (hoff : ∀ x ∉ P.supportSites, P.cutoff x = 0)
    {q v : Config (Site R R) n} (h : ∀ x ∈ P.readSet, q x = v x) (z : Sph n) :
    P.Accept hn q z ↔ P.Accept hn v z := by
  have hf (t : ℝ) (x : Site R R) (hx : x ∈ P.readSet) :
      fineFlow hn P.cutoff z t q x = fineFlow hn P.cutoff z t v x := by
    rw [fineFlow_apply, fineFlow_apply, h _ hx]
  have hfix (t : ℝ) (q : Config (Site R R) n) (x : Site R R) (hx : x ∉ P.supportSites) :
      q x = fineFlow hn P.cutoff z t q x := (fineFlow_fixed hn z t q (hoff x hx)).symm
  have he : P.energy hn q z = P.energy hn v z := by
    funext t
    unfold energy
    rw [hinc, computedSpinIncrement_congr hΔ hA hR hr (hfix t q) (hfix t v)]
    intro x hx
    have hm := P.buffer_subset (Compact.nbhd_mono (Nat.le_succ _) hx)
    exact ⟨h _ hm, hf t _ hm⟩
  have hguard : P.BufferGuard q ↔ P.BufferGuard v := by
    unfold BufferGuard
    refine forall_congr' fun e => imp_congr_right fun h₁ => imp_congr_right fun h₂ => ?_
    rw [P.chord_eq_of_read h e (P.buffer_subset h₁) (P.buffer_subset h₂)]
  have hends (e : Incident P.supportSites) := P.ends_subset e.val e.2
  have hmargin (e : Incident P.supportSites) :
      chord q e.val ≤ P.tests.τ / 20 ∧
        chord (fineFlow hn P.cutoff z P.time q) e.val ≤ 5 * P.tests.τ / 64 ↔
      chord v e.val ≤ P.tests.τ / 20 ∧
        chord (fineFlow hn P.cutoff z P.time v) e.val ≤ 5 * P.tests.τ / 64 := by
    rw [P.chord_eq_of_read h e.val (hends e).1 (hends e).2,
      P.chord_eq_of_read (hf P.time) e.val (hends e).1 (hends e).2]
  unfold Accept curvature
  simp only [he, P.squarePower_congr h (r := P.side) (by omega), P.squarePower_congr h le_rfl]
  refine and_congr hguard (and_congr (forall_congr' hmargin) (and_congr ?_ Iff.rfl))
  split_ifs
  · rfl
  · exact forall_congr' fun x => imp_congr_right fun hx => by rw [P.Ezero_congr h hx]

end
end SigmaModel.CompactObservationSelectors.WeightData
