module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M2.Statements.All
public import YMFlow.M3.Proofs.Ward.JS

/-!
# l.ward (Lemma B.3)

The six clauses: the tadpole vanishes on one lattice (`tadpole_zero`), the functional converges absolutely on both spaces
(`absConv_one`, `absConv_joint`), the stationary gauge identity (`stationaryGauge_all`, `stationaryGauge_zero`) and the clauses of
`WardOn` on both spaces (`ward_one`, `ward_joint`). The fields `U^{(t)}` are stationary for every local action, and
`Q(U^{(t/b²)}) = U^{(t)}`, by l.image.
-/

public section

namespace YMFlow.M3.Proofs.Ward

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Image.Stmt N ε K) →
    _root_.YMFlow.M3.Ward.Stmt N ε K := by
  intro N ε K hI q _ Fd X hX H
  obtain ⟨t₀, ht₀, h⟩ := hI
  have hst : ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalAction N c Cj) (t : ℝ), |t| ≤ t₀ → ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0 :=
    fun c Cj W t ht => (h X hX t ht).2 c Cj W
  obtain ⟨τ, hτ⟩ := Lib.Ward.cpTau_exists K X ht₀ fun t ht => (h X hX t ht).1
  have s0 := Lib.Ward.statEv_of ht₀ (hst _ _ (Fd.Winf 0))
  have s1 := Lib.Ward.statEv_of ht₀ (hst _ _ (Fd.Winf 1))
  have j0 := Lib.Ward.statEv_fine K X ht₀ (hst _ _ (Fd.Winf 0))
  have j1 := Lib.Ward.statEv_fine K X ht₀ (hst _ _ (Fd.Winf 1))
  refine ⟨fun G Nk hp i n => tadpole_zero (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X s0 ht₀ (hst _ _ (Fd.Winf 1)) hp i n,
    fun χ hχ R hR => ⟨fun G Nk hp => absConv_one _ _ H X s0 s1 hχ hR hp,
      fun G Nk hp => absConv_joint K X (Fd.Winf 0) (Fd.Winf 1) H hτ j0 j1 hχ hR hp⟩,
    fun n => Lib.Ward.stationaryGauge_all _ X ht₀ (hst _ _ (Fd.Winf 0)) n,
    Lib.Taylor.stationaryGauge_zero _ X (hst _ _ (Fd.W 0 0) 0 (by rw [abs_zero]; exact ht₀.le)),
    ward_one _ _ H X s0 s1, ward_joint K X (Fd.Winf 0) (Fd.Winf 1) H hτ j0 j1⟩

end YMFlow.M3.Proofs.Ward
