module

public import SigmaModel.Statements.Step.RawErrorAssembly
public import SigmaModel.Proofs.Step.RawError.Gather
public import SigmaModel.Proofs.Step.RawError.Singletons

/-! The high orders and the contracted smooth singleton terms, L2008–L2010, L2092–L2095. -/

public section

namespace SigmaModel.RawError

/-- The high-order budget survives gathering with a fixed support cost. -/
theorem highBounds (hE : ExpLogDisk.Stmt) (hS : LargeStep.Stmt) (n : ℕ)
    (Cl : StepClass) (s : ℝ) (hn : 3 ≤ n) (hc : Cl.IsValid) (hs : 0 ≤ s) :
    ForBulk (disk := true) n Cl fun m K r _ _ _ X₀ _ X =>
      (∀ o P E V, X.smoothOut o P E V = X.lowOut o P E V + X.highOut o P E V) ∧
      (X.highOut.gather X.T' X.M').IsLocal X.T' r X₀.u' ∧
      (X.highOut.gather X.T' X.M').NormLe X.T' r X₀.M' X₀.u' s
        (K * X₀.eps ^ 6 * X₀.big ^ m / 2) := by
  let c := 2 * (1 + Real.exp (2 * s))
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Real.exp_pos (2 * s)]
  refine Uniformly.step hS hn ((hE n Cl s hn hc hs).forBulk (by omega)) id id (fun _ _ => 1)
    (fun _ K => c * K) (fun _ K hK =>
      hK.trans (le_mul_of_one_le_left (by linarith) hc1)) ?_
  intro m K X₀ hK hLg hE 𝕜 _ G G' _ _ D X r δ κ w hO
  have hKK : K ≤ c * K := le_mul_of_one_le_left (by linarith) hc1
  have h := hE 𝕜 G G' D X r δ κ w (hO.mono hKK)
  let : Nonempty (Sph n) :=
    ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp⟩⟩
  have hData := hO.data
  subst X₀
  obtain ⟨hM, hl, hb⟩ := (TermFamily.isRegular_iff _).mp h.2.1
  have hu : 0 < X.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  refine ⟨h.2.2.1, gather_local hM hl, (CountTransfer.gather_normLe hu hs hb hl.smooth).mono ?_⟩
  dsimp [c]
  ring_nf
  exact le_rfl

/-- The singleton transfer is local on its gathered graph and has the contraction budget. -/
theorem transferBounds (hC : Contract.At true) (hS : LargeStep.Stmt)
    (n : ℕ) (Cl : StepClass) (s : ℝ) (hn : 3 ≤ n) (hc : Cl.IsValid) (hs : 0 ≤ s) :
    ∃ Cs : ℝ, 0 < Cs ∧ ForBulk (disk := true) n Cl fun _ _ r δ _ _ X₀ _ X =>
      X.transfer.IsLocal X.T' r X₀.u' ∧
      X.transfer.NormLe X.T' r X₀.M' X₀.u' s (Cs / (X₀.g.side : ℝ) ^ 2 * δ) := by
  obtain ⟨Cs, hCs, hC⟩ := hC n Cl s hn hc hs
  refine ⟨Cs, hCs, ?_⟩
  have hBg := (singletonLocal hS n Cl hn hc).forBulk (by omega)
  have h := ForBulk.and (by omega) hC hBg ?_ ?_
  rotate_left
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h
    exact h
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h
    exact h
  refine Uniformly.step hS hn h id id (fun _ _ => 1) (fun _ K => K) (fun _ _ h => h) ?_
  intro m K X₀ hK hLg h 𝕜 _ G G' _ _ D X r δ κ w hO
  obtain ⟨hC, hBg⟩ := h 𝕜 G G' D X r δ κ w hO
  have hData := hO.data
  subst X₀
  have hM : 0 < X.M' := by
    have h1 : (1 : ℝ) ≤ X.M' := (le_max_left 1 1).trans hLg.range.2
    have h1' : 1 ≤ X.M' := by exact_mod_cast h1
    omega
  exact ⟨gather_local hM hBg, hC⟩

end SigmaModel.RawError
