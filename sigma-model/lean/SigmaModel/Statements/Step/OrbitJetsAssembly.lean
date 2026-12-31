module

public import SigmaModel.Defs.Step.OrbitAtZero
public import SigmaModel.Statements.Step.Contract

/-! Low derivatives of the orbit (l.step.contract/short, L1842–L1869). -/

@[expose] public section

open scoped Matrix

namespace SigmaModel


/-- The Gaussian removal estimate and the relative-coordinate cancellation estimate.
Each supplies the differentiability needed when the two contributions are added. -/
def MovedOrbitLowParts.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → ∃ C : ℝ, 0 < C ∧
    ForShortOrbit n Cl fun {𝕜} _ X₀ r x Q E f N =>
      let X : StepOn 𝕜 n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
      let Y := X₀.g.index x
      let B := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
      let H := X.orbitAtZero x Q E f
      let F := fun V => X.movedOrbit x Q E f V - H V
      ∀ j ≤ r, j ≤ 3 →
        Periods.plane.SmoothLe j X₀.u' Y B F (C / (X₀.g.side : ℝ) ^ 4 * N / 2) ∧
        Periods.plane.SmoothLe j X₀.u' Y B H (C / (X₀.g.side : ℝ) ^ 4 * N / 2)

/-- The low-jet assembly uses an aligned configuration to show that the other
majorant entries are nonnegative. -/
theorem movedOrbitLow (h : MovedOrbitLowParts.Stmt) :
    MovedOrbitJets.At true := by
  intro n Cl hn hCl
  obtain ⟨C, hC, H⟩ := h n Cl hn hCl
  refine ⟨C, hC, Uniformly.mono (by omega) H ?_⟩
  intro _ _ X₀ _ _ H hu 𝕜 _ r hr x Q E f N hT hQ hA
  dsimp only
  intro j hj hj₃
  obtain ⟨ha, hb⟩ := H hu 𝕜 r hr x Q E f N hT hQ hA j hj hj₃
  intro V hV A hA
  obtain ⟨sa, a, ha, ja⟩ := ha
  obtain ⟨sb, b, hb, jb⟩ := hb
  let X : StepOn 𝕜 n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
  let F := fun q => X.movedOrbit x Q E f q - X.orbitAtZero x Q E f q
  let G := X.orbitAtZero x Q E f
  have na : ∀ k ≤ j, 0 ≤ a k := by
    intro k hk
    exact (norm_nonneg _).trans
      (ja k hk V hV (fun i => A (Fin.castLE hk i)) fun i => hA (Fin.castLE hk i))
  have nb : ∀ k ≤ j, 0 ≤ b k := by
    intro k hk
    exact (norm_nonneg _).trans
      (jb k hk V hV (fun i => A (Fin.castLE hk i)) fun i => hA (Fin.castLE hk i))
  have hjm : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  have hsa := (Finset.single_le_sum (fun k hk => na k
    (by simpa [Nat.lt_succ_iff] using hk)) hjm).trans ha
  have hsb := (Finset.single_le_sum (fun k hk => nb k
    (by simpa [Nat.lt_succ_iff] using hk)) hjm).trans hb
  have heq : X.movedOrbit x Q E f = F + G := by
    funext q
    exact (sub_add_cancel _ _).symm
  rw [heq]
  change ‖iteratedFDeriv ℝ j ((fun z => F (rotateSpins A z V)) +
    fun z => G (rotateSpins A z V)) 0 _‖ ≤ _
  rw [iteratedFDeriv_add_apply (sa V hV j A) (sb V hV j A)]
  have h := (norm_add_le _ _).trans (add_le_add (ja j le_rfl V hV A hA)
    (jb j le_rfl V hV A hA))
  exact h.trans ((add_le_add hsa hsb).trans_eq (add_halves _))

end SigmaModel

