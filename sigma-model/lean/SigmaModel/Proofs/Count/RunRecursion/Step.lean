module

public import SigmaModel.Proofs.Count.RunRecursion.RealLists
public import SigmaModel.Proofs.Count.RuleDisk.ListLine
public import SigmaModel.Proofs.Count.RawTail.InputRegular
public import SigmaModel.Proofs.Drift.Schur.AliasGeometry
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! # One real restored observation for CountRunRecursion (L6944, L7060, L7094–L7099). -/

@[expose] public section

open MeasureTheory
open Filter
open scoped Topology

namespace SigmaModel.CountRunRecursionAux

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem lower_admitted [Nonempty (Sph n)] {a : CountRemainder n G} {U : Periods G}
    {sym : Finset (Bool × Bool × Bool)} {s : StepScales n} {i : ℕ} {w : ℝ}
    (hu : 0 < s.u i) (hδ : 0 ≤ s.δ i) (hω : 0 ≤ s.ω i)
    (h : a.Admitted U sym s i 8 64 2 w) : a.Admitted U sym s i 7 32 4 w := by
  have hs {J : Type} [AddCommGroup J] {V : Periods J} {F : TermFamily ℂ n J}
      (hf : F.IsRegular V 8 (s.M i) (s.u i) 64 (2 * s.δ i)) :
      F.IsRegular V 7 (s.M i) (s.u i) 32 (4 * s.δ i) :=
    (CountRuleDiskAux.smooth_regular_lower hf hu (by decide) (by norm_num)).mono (by linarith)
  have hc {J : Type} [AddCommGroup J] {V : Periods J} {F : WeightFamily ℂ n J}
      (hf : F.IsRegular V (s.M i) (s.u i) 64 (2 * s.ω i)) :
      F.IsRegular V (s.M i) (s.u i) 32 (4 * s.ω i) :=
    (hf.mono_exp (by norm_num)).mono (by linarith)
  obtain ⟨hb, hf, hp, hfc, hpc, ha⟩ := h
  exact ⟨⟨hs hb.smooth, hc hb.cover, hb.translate, hb.square, hb.affine⟩,
    hs hf, hs hp, hc hfc, hc hpc, ha⟩

theorem enlarge_admitted {a : CountRemainder n G} {U : Periods G}
    {sym : Finset (Bool × Bool × Bool)} {s : StepScales n} {i : ℕ} {w : ℝ}
    (hδ : 0 ≤ s.δ i) (hω : 0 ≤ s.ω i)
    (h : a.Admitted U sym s i 8 64 1 w) : a.Admitted U sym s i 8 64 2 w := by
  obtain ⟨hb, hf, hp, hfc, hpc, ha⟩ := h
  have hd : 1 * s.δ i ≤ 2 * s.δ i := by linarith
  have hw : 1 * s.ω i ≤ 2 * s.ω i := by linarith
  exact ⟨hb.mono hd hw, hf.mono hd, hp.mono hd, hfc.mono hw, hpc.mono hw, ha⟩

theorem total_real_regular {a : CountRemainder n G} {U : Periods G}
    {sym : Finset (Bool × Bool × Bool)} {s : StepScales n} {i : ℕ} {w v : ℝ}
    (hδ : 0 ≤ s.δ i) (hω : 0 ≤ s.ω i)
    (ha : a.Admitted U sym s i 8 64 2 w) (hr : a.IsReal) :
    let D := { reBulk a.bulk with vol := v }
    D.IsRegular sym 8 (s.M i) (s.u i) 64 (4 * s.δ i) (4 * s.ω i) ∧
    (reTerms a.smooth).IsRegular U 8 (s.M i) (s.u i) 64 (4 * s.δ i) ∧
    (reWeights a.cover).IsRegular U (s.M i) (s.u i) 64 (4 * s.ω i) ∧
    D.Agrees U w (reTerms a.smooth) (reWeights a.cover) := by
  obtain ⟨hb, hf, hp, hfc, hpc, hag⟩ := ha
  have hb' := reBulk_regular hb hr.1
  have hs := reTerms_regular (CountRawTail.termFamily_isRegular_add hf hp)
  have hc := reWeights_regular (CountRawTail.weightFamily_isRegular_add hfc hpc)
  refine ⟨?_, hs.mono (by linarith), hc.mono (by linarith), reBulk_agrees hag⟩
  have h := hb'.mono (show 2 * s.δ i ≤ 4 * s.δ i by linarith)
    (show 2 * s.ω i ≤ 4 * s.ω i by linarith)
  exact ⟨h.smooth, h.cover, h.translate, h.square, h.affine⟩

theorem observe_real_cast [Fintype G] [Fintype G'] (g : StepGrid)
    (U : Periods G) (U' : Periods G') (b : ℝ) (f : Config G n → ℝ)
    (q : Config G' n) :
    ((g.observe U U' b f q : ℝ) : ℂ) = g.observe U U' b (fun x => (f x : ℂ)) q := by
  unfold StepGrid.observe
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  push_cast
  rfl

theorem observe_const_mul [Fintype G] [Fintype G'] (g : StepGrid)
    (U : Periods G) (U' : Periods G') (b : ℝ) (f : Config G n → ℂ)
    (v : ℂ) (q : Config G' n) :
    g.observe U U' b (fun x => v * f x) q = v * g.observe U U' b f q := by
  unfold StepGrid.observe
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

theorem card_coarse [Fintype G] [Fintype G'] {φ : ℝ → ℝ} {L : ℕ}
    (U : Periods G) (U' : Periods G') (hg : (ordinaryGrid φ L).IsLawful)
    (hc : U.IsCoarse (ordinaryGrid φ L) U') :
    Fintype.card G = L ^ 2 * Fintype.card G' := by
  rw [← Fintype.card_congr (ObsEnergy.blockSiteEquiv hg hc), Fintype.card_prod,
    Fintype.card_coe, DriftSchur.ordinaryBlock_card hg, mul_comm]

end SigmaModel.CountRunRecursionAux
