module

public import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# Folding the torus onto a square (for `HistoryObservationSymmetry.Stmt`, P2:L1864, L2993)

A map of the torus into a coordinate square which is the identity there and sends the two
ends of every bond to equal or adjacent sites. Composed with a coarse configuration whose
chords are small near a square it gives a configuration on the chart with the same values
on the square.
-/

public section

namespace SigmaModel.HistoryObservationSymmetry

open Compact

/-- The folding of the integers onto `[-m, m]`: the identity there, reflected outside and
zero beyond `2 m`. -/
private def foldInt (m : ℕ) (v : ℤ) : ℤ :=
  max (min v (max 0 (2 * m - v))) (min 0 (-(2 * m) - v))

private theorem foldInt_self {m : ℕ} {v : ℤ} (h : v.natAbs ≤ m) : foldInt m v = v := by
  unfold foldInt
  omega

private theorem foldInt_natAbs (m : ℕ) (v : ℤ) : (foldInt m v).natAbs ≤ m := by
  unfold foldInt
  omega

private theorem foldInt_step (m : ℕ) (v : ℤ) :
    (foldInt m (v + 1) - foldInt m v).natAbs ≤ 1 := by
  unfold foldInt
  omega

private theorem foldInt_far {m : ℕ} {v : ℤ} (h : 2 * m ≤ v.natAbs) : foldInt m v = 0 := by
  unfold foldInt
  omega

variable {R : ℕ} [NeZero R]

private theorem valMinAbs_intCast {u : ℤ} (h : 2 * u.natAbs < R) :
    (u : ZMod R).valMinAbs = u := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, by omega, by omega⟩

private def axisFold (m : ℕ) (c k : ZMod R) : ZMod R :=
  c + (foldInt m (k - c).valMinAbs : ZMod R)

omit [NeZero R] in
private theorem axisFold_self {m : ℕ} {c k : ZMod R} (h : (k - c).valMinAbs.natAbs ≤ m) :
    axisFold m c k = k := by
  unfold axisFold
  rw [foldInt_self h, ZMod.coe_valMinAbs, add_sub_cancel]

private theorem axisFold_near {m : ℕ} (hm : 4 * m + 2 ≤ R) (c k : ZMod R) :
    (c - axisFold m c k).valMinAbs.natAbs ≤ m := by
  have h := foldInt_natAbs m (k - c).valMinAbs
  unfold axisFold
  rw [sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg, valMinAbs_intCast (by omega)]
  exact h

private theorem axisFold_step {m : ℕ} (hm : 4 * m + 2 ≤ R) (c k : ZMod R) :
    ∃ d : ℤ, d.natAbs ≤ 1 ∧ axisFold m c (k + 1) = axisFold m c k + d := by
  have hv := ZMod.valMinAbs_mem_Ioc (k - c)
  obtain ⟨hv1, hv2⟩ := hv
  set v := (k - c).valMinAbs with hvdef
  have hcast : (v : ZMod R) = k - c := ZMod.coe_valMinAbs _
  refine ⟨foldInt m (k + 1 - c).valMinAbs - foldInt m v, ?_, ?_⟩
  · by_cases h : (v + 1) * 2 ≤ R
    · have hw : (k + 1 - c).valMinAbs = v + 1 := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨?_, by omega, h⟩
        push_cast
        rw [hcast]
        ring
      rw [hw]
      exact foldInt_step m v
    · have hw : (k + 1 - c).valMinAbs = v + 1 - R := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨?_, by omega, by omega⟩
        push_cast
        rw [hcast, ZMod.natCast_self]
        ring
      rw [hw, foldInt_far (v := v + 1 - R) (by omega), foldInt_far (v := v) (by omega)]
      simp
  · unfold axisFold
    rw [← hvdef]
    push_cast
    ring

private theorem siteDist_shift_fst (hR : 3 ≤ R) (a b : ZMod R) {d : ℤ} (hd : d.natAbs = 1) :
    siteDist ((a, b) : Site R R) (a + d, b) = 1 := by
  unfold siteDist
  simp only [sub_add_cancel_left, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero,
    ZMod.natAbs_valMinAbs_neg]
  rw [valMinAbs_intCast (by omega), hd]

private theorem siteDist_shift_snd (hR : 3 ≤ R) (a b : ZMod R) {d : ℤ} (hd : d.natAbs = 1) :
    siteDist ((a, b) : Site R R) (a, b + d) = 1 := by
  unfold siteDist
  simp only [sub_add_cancel_left, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, zero_add,
    ZMod.natAbs_valMinAbs_neg]
  rw [valMinAbs_intCast (by omega), hd]

/-- On a torus of side at least `4 m + 2` there is a map into the square of radius `m` about
`c` which fixes that square and does not tear bonds. -/
theorem exists_square_folding (c : Site R R) (m : ℕ) (hR : 3 ≤ R) (hm : 4 * m + 2 ≤ R) :
    ∃ ρ : Site R R → Site R R, (∀ y ∈ ball c m, ρ y = y) ∧ (∀ y, ρ y ∈ ball c m) ∧
      ∀ e : Bond R, ρ e.1 = ρ e.tip ∨ siteDist (ρ e.1) (ρ e.tip) = 1 := by
  refine ⟨fun y => (axisFold m c.1 y.1, axisFold m c.2 y.2), ?_, ?_, ?_⟩
  · intro y hy
    rw [CompactPass.mem_ball_iff, siteMaxDist, max_le_iff] at hy
    have h1 : (y.1 - c.1).valMinAbs.natAbs ≤ m := by
      rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]; exact hy.1
    have h2 : (y.2 - c.2).valMinAbs.natAbs ≤ m := by
      rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]; exact hy.2
    exact Prod.ext (axisFold_self h1) (axisFold_self h2)
  · intro y
    rw [CompactPass.mem_ball_iff, siteMaxDist, max_le_iff]
    exact ⟨axisFold_near hm _ _, axisFold_near hm _ _⟩
  · rintro ⟨x, μ⟩
    have key (h : ℤ) (hh : h.natAbs ≤ 1) : h = 0 ∨ h.natAbs = 1 := by omega
    fin_cases μ
    · obtain ⟨d, hd, he⟩ := axisFold_step hm c.1 x.1
      have htip : Bond.tip ((x, 0) : Bond R) = (x.1 + 1, x.2) := by
        simp [Bond.tip, step, Prod.ext_iff]
      simp only [Fin.zero_eta, htip, he]
      rcases key d hd with rfl | h1
      · simp
      · exact Or.inr (siteDist_shift_fst hR _ _ h1)
    · obtain ⟨d, hd, he⟩ := axisFold_step hm c.2 x.2
      have htip : Bond.tip ((x, 1) : Bond R) = (x.1, x.2 + 1) := by
        simp [Bond.tip, step, Prod.ext_iff]
      simp only [Fin.mk_one, htip, he]
      rcases key d hd with rfl | h1
      · simp
      · exact Or.inr (siteDist_shift_snd hR _ _ h1)

end SigmaModel.HistoryObservationSymmetry
