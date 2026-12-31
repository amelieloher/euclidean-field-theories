module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.Torus.Torus15
import YMFlow.Lib.Misc.XU1

/-!
# GraphsTorus: `Γ` and `J` are invariant under the coarse translations; the data `PerData`

Copied from the proof of M1 (`YMFlow/M1/Proofs/Fluctuation/Shift.lean`, `TorA.lean`,
`Tb.lean`, `Paths.lean`): the Legendre supremum `gammaSup` is invariant under the shift of `ℓ²_𝒯` by `b v`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

/-- **The data of the periodisation** for `Γ = Γ[K]`, `J = J[K]` of a kernel of the class. -/
theorem perData_of {N : ℕ} {ε : ℝ} (K : Construction N ε) {Kq : Kern} (hK : Kq.TransInv) {c₁ C₁ : ℝ} (hc : 0 < c₁)
    (hI : Fluctuation.PartI K.params c₁ C₁ Kq) (hVI : Fluctuation.PartVI K.params c₁ C₁ Kq)
    {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) :
    PerData K.b Lc Lf c₁ C₁ (Kq.gamma K.params) (Kq.jmap K.params) (gammaT K.params Lc Lf Kq)
      (jmapT K.params Lc Lf Kq) := by
  obtain ⟨-, -, -, hG, hJ, -⟩ := hI
  obtain ⟨-, -, -, -, hGT, hJT, -⟩ := hVI Lc Lf hL
  refine ⟨hL, hc, hG, hJ, fun v e e' => ⟨?_, ?_⟩, hGT, hJT⟩
  · have := Lib.Torus.gamma_shift hK K.params ((Lc : ℤ) • v) e e'
    rwa [show K.params.b = K.b from rfl, Lib.Misc.coarseZ_smul K.b hL] at this
  · have := Lib.Torus.jmap_shift hK K.params ((Lc : ℤ) • v) e e'
    rwa [show K.params.b = K.b from rfl, Lib.Misc.coarseZ_smul K.b hL] at this

end YMFlow.M2.Proofs.GraphsTorus
