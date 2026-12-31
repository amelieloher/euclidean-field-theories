module

public import YMFlow.M3.Statements.Joint.FieldEnergyS
public import YMFlow.M3.Statements.Joint
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Proofs.Ends.Wc
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Torus.RAE2

/-!
# l.ends, Step 4 (B:614): the gapped part at `ϑ = 1` contributes `a_{∞,2}`

* the Maxwell coefficient of a local action is that of the full form `D²W(1)`: the library's `Lib.Torus.hmf_coverForm`;
* `Wcirc_fine_zero`: `[t²] b⁴W°_{∞,h}(U^{(t/b²)}) = 0` for `h ≥ 1` (l.fieldmaxwell, x.fielddensity, l.flowseries (iv));
* `gapped_two`: for the orthogonal gauge and the pair `(𝒢,𝒩)` of (e.graphs),
  `2[t²](ℱ_∞(𝒢,𝒩) - ½⟨𝔭,𝒢𝔭⟩) = a_{∞,2}` (x.graphs, l.fieldenergy). The inverse `G0` at `t = 0` in the tree gauge, which
  l.fieldenergy and x.graphs quantify, is an argument: no hypothesis of l.ends asserts that it exists.
-/

public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **`[t²] b⁴W°_{∞,h}(U^{(t/b²)}) = 0` for `h ≥ 1`** (B:614). -/
theorem Wcirc_fine_zero (hFM : M2.FieldMaxwell.Stmt N) (hFD : M2.FieldDensity.Stmt N)
    (hFS : M2.FlowSeries.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1)
    {h : Fin (q + 1)} (hh : (h : ℕ) ≠ 0) :
    taylorCoeff 2 (fun t => (K.b : ℝ) ^ 4 *
      Wcirc (Fd.Winf h).toLocalTerms (magField X (t / (K.b : ℝ) ^ 2))) = 0 := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  rw [taylorCoeff_Wcirc_fine _ hX.le hb]
  have hM : (Fd.Winf h).HasMaxwell 0 := ((hFS q hq Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit).2.2.2.1 h hh
  obtain ⟨hd, he, -, hg, -⟩ := hFD.1 _ _ (Fd.Winf h)
  have hm : (densityForm (Wcirc.form (Fd.Winf h).toLocalTerms)).HasMaxwellFull 0 := by
    rw [he]; exact YMFlow.Lib.Torus.hmf_coverForm _ hM
  have := (hFM X hX _ hd hg 0 hm).1
  linarith

/-- **The gapped part at `ϑ = 1`** (B:614): `2[t²](ℱ_∞(𝒢,𝒩) - ½⟨𝔭,𝒢𝔭⟩) = a_{∞,2}` on the fine lattice at the fixed
coarse field, for the pair of (e.graphs). -/
theorem gapped_two (hFE : FieldEnergyS.Stmt N ε K) (hGr : Graphs.Stmt N ε K) (hFM : M2.FieldMaxwell.Stmt N)
    (hFD : M2.FieldDensity.Stmt N) (hFS : M2.FlowSeries.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q)
    {X : Lie N} (hX : ‖X‖ = 1) (H : HaarChart N) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hG0 : IsTreeInv0 K (Fd.Winf 0) X G0) {G : TKer N (Link ℤ) (Link ℤ)} {Nk : TKer N (Pt ℤ) (Link ℤ)}
    (hP : IsGraphsPair K (Fd.Winf 0) X G Nk) :
    2 * ((fineLattice K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X).functional G.labFF Nk.labGF (fun _ => 1) 2 -
      (1 / 2) * (fineLattice K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X).tadpolePair G.labFF Nk.labGF 2) =
      Fd.ainf 2 := by
  obtain ⟨⟨invZ, invT, hg⟩, -, h3⟩ := hGr q hq Fd X hX H
  have h4 := ((h3 invZ invT hg G0 hG0).2 G Nk hP).2.2.2.2.2 2
  have h5 := (hFE q hq Fd _ _ _ hg X hX H G0 hG0).2
  have h2 : ((2 : Fin (q + 1)) : ℕ) ≠ 0 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
    norm_num
  have h6 := Wcirc_fine_zero hFM hFD hFS (by omega) Fd hX h2
  have h7 : graphsRHS K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms (Fd.Winf 2).toLocalTerms H X G Nk 2 =
      taylorCoeff 2 (fun t => (K.b : ℝ) ^ 4 *
        Wcirc (Fd.Winf 2).toLocalTerms (magField X (t / (K.b : ℝ) ^ 2))) +
      (fineLattice K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X).functional G.labFF Nk.labGF (fun _ => 1) 2 -
      (1 / 2) * (fineLattice K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X).tadpolePair G.labFF Nk.labGF 2 := rfl
  rw [h7, h6] at h4
  have h8 : frakF2 K (Fd.Winf 0) (Fd.Winf 1) (Fd.Winf 2) H X (orthoGauge K.b invZ invT).tgZ
      (orthoGauge K.b invZ invT).onZ G0 ((2 : Fin 3) : ℕ) = frakF2 K (Fd.Winf 0) (Fd.Winf 1) (Fd.Winf 2) H X
      (orthoGauge K.b invZ invT).tgZ (orthoGauge K.b invZ invT).onZ G0 2 := rfl
  rw [h5, ← h8, h4]
  ring

end YMFlow.M3.Proofs.Ends
