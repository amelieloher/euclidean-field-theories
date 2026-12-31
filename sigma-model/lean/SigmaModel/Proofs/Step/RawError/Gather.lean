module

public import SigmaModel.Proofs.Count.TransferSmooth.Gather
public import SigmaModel.Proofs.Step.RawAway.Bounds
public import SigmaModel.Statements.Step.JetAssembly

/-! Locality and anchored bounds under gathering, L1804, L2092–L2114. -/

public section

namespace SigmaModel.RawError

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
  {T : Periods G} {u s A B : ℝ} {F H : TermFamily 𝕜 n G}

/-- Subtracting local term families preserves all their structural properties. -/
theorem local_sub (hf : F.IsLocal T r u) (hh : H.IsLocal T r u) :
    (F - H).IsLocal T r u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o P E h
    by_cases hz : F o P E = 0
    · apply hh.supp o P E
      intro he
      exact h (by simp [Pi.sub_apply, hz, he])
    · exact hf.supp o P E hz
  · intro o P E q q' hq
    exact congrArg₂ (· - ·) (hf.isLocal o P E hq) (hh.isLocal o P E hq)
  · intro o P E g q
    exact congrArg₂ (· - ·) (hf.invariant o P E g q) (hh.invariant o P E g q)
  · intro o P E q hq m Z
    exact (hf.smooth o P E q hq m Z).sub (hh.smooth o P E q hq m Z)

/-- Reducing the order of a local family preserves locality. -/
theorem local_order (hf : F.IsLocal T r u) {r' : ℕ} (hr : r' ≤ r) :
    F.IsLocal T r' u :=
  ⟨hf.supp, hf.isLocal, hf.invariant, fun o P E q hq m Z =>
    (hf.smooth o P E q hq m Z).of_le (by exact_mod_cast hr)⟩

/-- Gathering terms on a ball of positive radius preserves locality. -/
theorem gather_local (hM : 0 < M) (hf : F.IsLocal T r u) :
    (F.gather T M).IsLocal T r u := by
  classical
  refine ⟨?_, ?_, ?_, CountTransfer.gather_smooth hf.smooth⟩
  · intro o P E h
    by_cases hi : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o)
    · by_cases he : P = T.ball M o ∧ E = T.bondsIn (T.ball M o)
      · obtain ⟨rfl, rfl⟩ := he
        exact Tools.ball_key_support T hM o
      · exact (h (by funext V; simp [TermFamily.gather, hi, he])).elim
    · exact hf.supp o P E (fun he => h (by funext V; simp [TermFamily.gather, hi, he]))
  · intro o P E q q' hq
    unfold TermFamily.gather
    split_ifs with hi he
    · apply Finset.sum_congr rfl
      intro Q hQ
      apply Finset.sum_congr rfl
      intro Z hZ
      apply hf.isLocal o Q Z
      intro x hx
      apply hq
      have hz : Z ⊆ E := he.2 ▸ Finset.mem_powerset.mp hZ
      exact Finset.union_subset_union
        (Finset.image_subset_image hz) (Finset.image_subset_image hz) hx
    · rfl
    · exact hf.isLocal o P E hq
  · intro o P E g q
    simp only [TermFamily.gather, hf.invariant]

/-- The full gathered budget consists of the single ball key and the original away keys. -/
theorem normLe_gather_of_ball (hs : 0 ≤ s)
    (ha : (F.away T M).NormLe T r M u s A)
    (hb : ∀ o, T.JetLe r u o (T.bondsIn (T.ball M o))
      (F.gather T M o (T.ball M o) (T.bondsIn (T.ball M o))) B)
    (hB : 0 ≤ B) :
    (F.gather T M).NormLe T r M u s (A + Real.exp (2 * s) * B) := by
  classical
  obtain ⟨N, hN, hA⟩ := ha
  let key (o : G) : Finset G × Finset (EdgeOf G) :=
    (T.ball M o, T.bondsIn (T.ball M o))
  refine ⟨fun o P E => if (P, E) = key o then B else N o P E, ?_, ?_⟩
  · intro o P E
    by_cases hk : (P, E) = key o
    · have hp := congrArg Prod.fst hk
      have he := congrArg Prod.snd hk
      dsimp [key] at hp he
      subst P
      subst E
      simpa [key] using hb o
    · simp only [ite_eq_right hk]
      have he : F.gather T M o P E = F.away T M o P E := by
        funext V
        have hn : ¬ (P = T.ball M o ∧ E = T.bondsIn (T.ball M o)) := by
          simpa [key, Prod.ext_iff] using hk
        simp [TermFamily.gather, TermFamily.away, hn]
      rw [he]
      exact hN o P E
  · intro o S
    let w (p : Finset G × Finset (EdgeOf G)) := Real.exp (s * T.load M p.1)
    have hw : w (key o) ≤ Real.exp (2 * s) := by
      apply Real.exp_le_exp.mpr
      have h := Tools.ball_load_le_two T M o
      have hc : (T.load M (T.ball M o) : ℝ) ≤ 2 := by exact_mod_cast h
      dsimp [w, key]
      nlinarith
    calc
      _ = (∑ p ∈ S.erase (key o), w p * N o p.1 p.2) +
          if key o ∈ S then w (key o) * B else 0 := by
        by_cases hk : key o ∈ S
        · rw [ite_eq_left hk, ← Finset.sum_erase_add _ _ hk]
          simp only [w]
          congr 1
          · apply Finset.sum_congr rfl
            intro p hp
            simp [Finset.ne_of_mem_erase hp]
        · rw [ite_eq_right hk, add_zero, Finset.erase_eq_of_notMem hk]
          apply Finset.sum_congr rfl
          intro p hp
          have hn : p ≠ key o := fun h => hk (h ▸ hp)
          simp [w, hn]
      _ ≤ A + Real.exp (2 * s) * B := by
        apply add_le_add (hA o _)
        split_ifs
        · exact mul_le_mul_of_nonneg_right hw hB
        · positivity

end SigmaModel.RawError
