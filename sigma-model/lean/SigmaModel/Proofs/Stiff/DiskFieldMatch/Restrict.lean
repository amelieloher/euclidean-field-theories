module

public import SigmaModel.Proofs.Moves.FineMatch.Squares
public import SigmaModel.Proofs.Compact.MinimumMatch.MatchGeometry

/-!
# Restriction of a match to a ball about one block
Used by `DiskFieldMatch` (P2:L2800–2817, L2829–2832). A match of margin `S` restricts to a match
of margin `s` about one block at distance `t` from the changed set, `t + s ≤ S`.
`HistoryObservationMatch.singleton_match` is the case `t = S/2`.
-/

public section

namespace SigmaModel.DiskFieldMatch

open SigmaModel.Compact SigmaModel.FineMatch

/-- A block within `t` of a block which is `S` away from the cut keeps a margin `s` from it. -/
private theorem coord_margin {R S t s : ℕ} [NeZero R] {y a : Site R R} (hts : t + s ≤ S)
    (hd : siteDist y a ≤ t) (j : Fin 2)
    (h : S + 1 ≤ (![a.1.val, a.2.val] : Fin 2 → ℕ) j ∧
      (![a.1.val, a.2.val] : Fin 2 → ℕ) j + S + 2 ≤ R) :
    s + 1 ≤ (![y.1.val, y.2.val] : Fin 2 → ℕ) j ∧
      (![y.1.val, y.2.val] : Fin 2 → ℕ) j + s + 2 ≤ R := by
  unfold siteDist at hd
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
    obtain ⟨h₁, h₂⟩ := CompactMinimumComparison.val_close_of_margin a.1 y.1 t
      (by omega) (by omega) (by omega)
    omega
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    obtain ⟨h₁, h₂⟩ := CompactMinimumComparison.val_close_of_margin a.2 y.2 t
      (by omega) (by omega) (by omega)
    omega

variable {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)} {A' : Finset (Site R' R')}
  {S : ℕ}

private theorem mem_nbhd_singleton {x y : Site R R} {s : ℕ} :
    x ∈ neighbourhood ({y} : Finset (Site R R)) s ↔ siteDist x y ≤ s := by
  simp [mem_nbhd]

/-- A match restricts to a ball about a block at distance `t` from the changed set. -/
theorem exists_singleton_match {t s : ℕ} (m : Match A A' S) (Y : neighbourhood A S)
    (hY : Y.val ∈ neighbourhood A t) (hts : t + s ≤ S) (Y' : Site R' R')
    (hY' : (m.equiv Y).val = Y') :
    ∃ m₁ : Match ({Y.val} : Finset (Site R R)) ({Y'} : Finset (Site R' R')) s,
      m₁.sameGrid = m.sameGrid ∧ m₁.sign = m.sign ∧ m₁.shift = m.shift ∧
      ∀ Z : neighbourhood ({Y.val} : Finset (Site R R)) s,
        ∃ hZ : Z.val ∈ neighbourhood A S, (m₁.equiv Z).val = (m.equiv ⟨Z.val, hZ⟩).val := by
  subst hY'
  have htS : t ≤ S := by omega
  have hin : ∀ Z ∈ neighbourhood ({Y.val} : Finset (Site R R)) s, Z ∈ neighbourhood A S :=
    fun Z hZ => nbhd_mono hts (nbhd_of_dist hY (mem_nbhd_singleton.mp hZ))
  have hY₁ : (m.equiv Y).val ∈ neighbourhood A' t := match_nbhd m htS Y hY
  have hin' : ∀ W ∈ neighbourhood ({(m.equiv Y).val} : Finset (Site R' R')) s,
      W ∈ neighbourhood A' S :=
    fun W hW => nbhd_mono hts (nbhd_of_dist hY₁ (mem_nbhd_singleton.mp hW))
  have fwd : ∀ (Z : Site R R) (hZ : Z ∈ neighbourhood ({Y.val} : Finset (Site R R)) s),
      (m.equiv ⟨Z, hin Z hZ⟩).val ∈
        neighbourhood ({(m.equiv Y).val} : Finset (Site R' R')) s := by
    intro Z hZ
    have hd := mem_nbhd_singleton.mp hZ
    rw [mem_nbhd_singleton, match_siteDist m Y ⟨Z, hin Z hZ⟩ hY (by dsimp only; omega)]
    exact hd
  have bwd : ∀ (W : Site R' R')
      (hW : W ∈ neighbourhood ({(m.equiv Y).val} : Finset (Site R' R')) s),
      (m.equiv.symm ⟨W, hin' W hW⟩).val ∈ neighbourhood ({Y.val} : Finset (Site R R)) s := by
    intro W hW
    obtain ⟨v, hv, -, -, he⟩ := exists_offs W (m.equiv Y).val
    have hd := mem_nbhd_singleton.mp hW
    have h1 := natAbs_turn_fst m.sign_ok v
    have h2 := natAbs_turn_snd m.sign_ok v
    let u : neighbourhood A S :=
      ⟨Y.val + offs R (turn m.sign v), mem_nbhd_add_offs hY _ (by omega)⟩
    have hu := match_apply_add m Y u hY (turn m.sign v) (by omega) rfl
    rw [turn_turn m.sign_ok, ← he] at hu
    have hsymm : m.equiv.symm ⟨W, hin' W hW⟩ = u := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hu.symm
    rw [mem_nbhd_singleton, hsymm]
    exact (siteDist_add_offs_le _ _).trans (by omega)
  let e : neighbourhood ({Y.val} : Finset (Site R R)) s ≃
      neighbourhood ({(m.equiv Y).val} : Finset (Site R' R')) s :=
    { toFun := fun Z => ⟨(m.equiv ⟨Z.val, hin _ Z.2⟩).val, fwd _ Z.2⟩
      invFun := fun W => ⟨(m.equiv.symm ⟨W.val, hin' _ W.2⟩).val, bwd _ W.2⟩
      left_inv := fun Z => by simp
      right_inv := fun W => by simp }
  refine ⟨⟨e, fun Z => ?_, fun Z W => m.adjacency _ _, m.sign, m.shift, m.sign_ok, m.sameGrid,
    m.same_side, m.cross, fun Z => m.coordinate ⟨Z.val, hin _ Z.2⟩, fun x hx j hj => ?_,
    fun y hy j h1 h2 => ?_⟩, rfl, rfl, rfl, fun Z => ⟨hin _ Z.2, rfl⟩⟩
  · simp only [Finset.mem_singleton]
    constructor
    · intro h
      exact congrArg (fun z => (m.equiv z).val)
        (show (⟨Z.val, hin _ Z.2⟩ : neighbourhood A S) = Y from Subtype.ext h)
    · intro h
      exact congrArg Subtype.val (m.equiv.injective (Subtype.ext h))
  · rw [Finset.mem_singleton.mp hx]
    obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hY
    exact coord_margin hts hd j (m.margin a ha j hj)
  · rw [Finset.mem_singleton.mp hy]
    obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hY₁
    exact coord_margin hts hd j (m.target_margin a ha j h1 h2)

end SigmaModel.DiskFieldMatch
