module

public import SigmaModel.Proofs.Del.SampleJoin.ChainTransfer
public import SigmaModel.Proofs.Del.SampleJoin.SamplingLevel

/-!
# Common path tests for DelSampleJoin

The endpoint bridges, transferred continuum arcs, and profile jumps all use
the same exterior and height in the final concatenation, P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

variable {L : ℕ} {rules : Rules 3 L} {J : SamplingLevel rules}
  {o : Site J.side J.side} {r h δ : ℝ}

@[expose] def SampleChain (W : PatchWindow rules.t o r h δ)
    (ψ : ℝ → ℝ) (D s : ℝ) (frame : Sph 3 → Sph 3) (M eps : ℝ)
    (n : ℕ) (len : ℝ) (a b : Spins J.side 3) : Prop :=
  let P := pathBall o r h
  let faces := Finset.univ.filter (fun x => testSquare D s x ⊆ P)
  let E := J.energy
  ChainWithin (fun x => agreesOff P W.base x ∧ marginAt rules.t P δ x ∧ E x ≤ M + 4 * eps)
    (fun l x y => compactArc rules.t P E (M + 4 * eps) δ l x y ∨
      profileJump ψ D s frame faces E M eps δ x y)
    n len a b

theorem SampleChain.of_arc {W : PatchWindow rules.t o r h δ}
    {ψ : ℝ → ℝ} {D s M eps len : ℝ} {frame : Sph 3 → Sph 3}
    {a b : Spins J.side 3} (hoff : agreesOff (pathBall o r h) W.base a)
    (h : compactArc rules.t (pathBall o r h) J.energy (M + 4 * eps) δ len a b) :
    SampleChain (J := J) W ψ D s frame M eps 1 len a b := by
  obtain ⟨ha, hoff', hb⟩ := compactArc_endpoints h
  unfold SampleChain
  exact ChainWithin.single h.1 ⟨hoff, ha⟩
    ⟨fun x hx => (hoff x hx).trans (hoff' x hx), hb⟩ (Or.inl h)

theorem SampleChain.reverse {W : PatchWindow rules.t o r h δ}
    {ψ : ℝ → ℝ} {D s M eps len : ℝ} {frame : Sph 3 → Sph 3}
    {n : ℕ} {a b : Spins J.side 3} (h : SampleChain (J := J) W ψ D s frame M eps n len a b) :
    SampleChain (J := J) W ψ D s frame M eps n len b a := by
  unfold SampleChain at h ⊢
  apply ChainWithin.reverse h
  intro l x y he
  rcases he with he | he
  · exact Or.inl (compactArc_reverse he)
  · obtain ⟨p, hp, phase, sign, q, q', he, hc, hm, hE⟩ := he
    exact Or.inr ⟨p, hp, phase, sign, q, q', he.symm, hc, hm, hE⟩

theorem SampleChain.of_sequence {W : PatchWindow rules.t o r h δ}
    {ψ : ℝ → ℝ} {D s M eps len : ℝ} {frame : Sph 3 → Sph 3}
    {m n : ℕ} (f : Fin (m + 1) → Spins J.side 3)
    (hv : ∀ i, agreesOff (pathBall o r h) W.base (f i) ∧
      marginAt rules.t (pathBall o r h) δ (f i) ∧ J.energy (f i) ≤ M + 4 * eps)
    (he : ∀ i : Fin m, ∃ n' ≤ n,
      SampleChain (J := J) W ψ D s frame M eps n' len (f i.castSucc) (f i.succ)) :
    ∃ m' ≤ m * n, SampleChain (J := J) W ψ D s frame M eps m' ((m : ℝ) * len)
      (f 0) (f (Fin.last m)) := by
  let Adj (_ : ℝ) (a b : Fin (m + 1)) := ∃ i : Fin m, a = i.castSucc ∧ b = i.succ
  have h : ChainWithin (fun _ => True) Adj m 0 0 (Fin.last m) :=
    ⟨id, fun _ => 0, rfl, rfl, fun _ => le_rfl, by simp, fun _ => trivial,
      fun i => ⟨i, rfl, rfl⟩⟩
  simp only [SampleChain] at he ⊢
  exact h.transfer f (fun i _ => hv i) (fun _ _ _ _ _ ⟨i, ha, hb⟩ => ha ▸ hb ▸ he i)

end SigmaModel.DelSampleJoin
