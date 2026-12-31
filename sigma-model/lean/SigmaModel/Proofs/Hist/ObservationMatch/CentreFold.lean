module

public import SigmaModel.Proofs.Moves.FineMatch.Squares
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Moves.PenaltyJets.Bonds

/-!
# Folding the local coarse configurations for centre matches

P2:L1166 and P2:L1769. The coordinate fold and its elementary properties
are adapted from this repository's `Hist/ObservationSymmetry/Folding.lean`.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.HistoryObservationMatch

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


/-- The canonical coordinate fold into the square of radius `r` around `c`. -/
def squareFold (r : ℕ) (c y : Site R R) : Site R R :=
  (axisFold r c.1 y.1, axisFold r c.2 y.2)

theorem squareFold_spec (c : Site R R) (m : ℕ) (hR : 3 ≤ R) (hm : 4 * m + 2 ≤ R) :
    (∀ y ∈ ball c m, squareFold m c y = y) ∧
      (∀ y, squareFold m c y ∈ ball c m) ∧
      ∀ e : Bond R, squareFold m c e.1 = squareFold m c e.tip ∨
        siteDist (squareFold m c e.1) (squareFold m c e.tip) = 1 := by
  unfold squareFold
  refine ⟨?_, ?_, ?_⟩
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

private theorem foldInt_signed (r : ℕ) {σ : ℤ} (h : σ = 1 ∨ σ = -1) (v : ℤ) :
    foldInt r (σ * v) = σ * foldInt r v := by
  rcases h with rfl | rfl
  · simp
  · simp only [neg_mul, one_mul]
    unfold foldInt
    omega

private def folded (r : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := (foldInt r v.1, foldInt r v.2)

private theorem squareFold_offset (r : ℕ) (c : Site R R) (v : ℤ × ℤ)
    (h₁ : 2 * v.1.natAbs < R) (h₂ : 2 * v.2.natAbs < R) :
    squareFold r c (c + offs R v) = c + offs R (folded r v) := by
  simp only [squareFold, axisFold, offs, folded, Prod.fst_add, Prod.snd_add,
    add_sub_cancel_left, valMinAbs_intCast h₁, valMinAbs_intCast h₂]
  rfl

/-- A fold on a matched square gives the same folded sites on the two grids. -/
theorem squareFold_match {R' : ℕ} [NeZero R'] {c : Site R R} {c' : Site R' R'} {s r : ℕ}
    (m : Match ({c} : Finset _) ({c'} : Finset _) s) (hr : 2 * r ≤ s)
    (hR : 2 * s < R) (hR' : 2 * s < R') (x : neighbourhood ({c} : Finset _) s) :
    ∃ hx : squareFold r c x.val ∈ neighbourhood ({c} : Finset _) s,
      (m.equiv ⟨squareFold r c x.val, hx⟩).val = squareFold r c' (m.equiv x).val := by
  let z : neighbourhood ({c} : Finset _) s :=
    ⟨c, mem_nbhd.mpr ⟨c, Finset.mem_singleton_self _, by simp [siteDist]⟩⟩
  have hz : z.val ∈ neighbourhood ({c} : Finset _) 0 :=
    mem_nbhd.mpr ⟨c, Finset.mem_singleton_self _, by simp [siteDist, z]⟩
  have hz' : (m.equiv z).val = c' := Finset.mem_singleton.mp
    ((m.changed z).mp (Finset.mem_singleton_self _))
  obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.property
  have hey := Finset.mem_singleton.mp hy
  subst y
  obtain ⟨v, hv, -, -, hx⟩ := exists_offs x.val c
  have hlen : v.1.natAbs + v.2.natAbs ≤ s := by omega
  have hx' := match_apply_add m z x hz v (by omega) hx
  rw [hz'] at hx'
  have hf₁ := foldInt_natAbs r v.1
  have hf₂ := foldInt_natAbs r v.2
  have hfold : squareFold r c x.val = c + offs R (folded r v) := by
    rw [hx, squareFold_offset _ _ _ (by omega) (by omega)]
  have hfold' : squareFold r c' (m.equiv x).val = c' + offs R' (folded r (turn m.sign v)) := by
    rw [hx', squareFold_offset]
    · rw [natAbs_turn_fst m.sign_ok]
      omega
    · rw [natAbs_turn_snd m.sign_ok]
      omega
  have hw : 0 + (folded r v).1.natAbs + (folded r v).2.natAbs ≤ s := by
    dsimp only [folded]
    omega
  have hmem : squareFold r c x.val ∈ neighbourhood ({c} : Finset _) s := by
    rw [hfold]
    exact mem_nbhd_add_offs hz _ hw
  refine ⟨hmem, ?_⟩
  rw [match_apply_add m z _ hz (folded r v) hw hfold, hz', hfold']
  have hh : turn m.sign (folded r v) = folded r (turn m.sign v) := by
    exact Prod.ext (foldInt_signed r (m.sign_ok 0) v.1).symm
      (foldInt_signed r (m.sign_ok 1) v.2).symm
  rw [hh]

/-- Folding a square with short internal chords places the state on the chart. -/
theorem squareFold_chart {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (c : Site R R) (r : ℕ)
    (hR : 3 ≤ R) (hr : 4 * r + 2 ≤ R) (V : Config (Site R R) n)
    (hV : ∀ e : Bond R, e.1 ∈ ball c r → e.tip ∈ ball c r → chord V e < τ / 2) :
    V ∘ squareFold r c ∈ chart (4 * τ) := by
  intro e
  obtain ⟨-, hmem, hadj⟩ := squareFold_spec c r hR hr
  change ‖(V (squareFold r c e.1) : Amb n) - V (squareFold r c e.tip)‖ < 4 * τ
  rcases hadj e with he | he
  · rw [he, sub_self, norm_zero]
    positivity
  · obtain ⟨f, hf⟩ := exists_joins he
    have hf₁ : f.1 ∈ ball c r := by
      rcases hf with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact hmem _
    have hf₂ : f.tip ∈ ball c r := by
      rcases hf with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact hmem _
    have hh := hV f hf₁ hf₂
    unfold chord at hh
    rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂] at hh
      linarith
    · rw [h₁, h₂, norm_sub_rev] at hh
      linarith

end SigmaModel.HistoryObservationMatch
