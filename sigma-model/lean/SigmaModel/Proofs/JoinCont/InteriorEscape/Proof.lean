module

public import SigmaModel.Proofs.JoinCont.InteriorEscape.Path

/-! # `JoinContInteriorEscape`
Escape, inside the disk of radius `r`, to a Möbius image of the field centred at a point of a
compact set of regular values, with energy at most `α` above the start on the way and at most
`α / 2` above it at the end (P2:L4094–4127, C3).

The assembly uses `JoinContSard` (the critical values are closed and null),
`JoinContMobiusEnergy` (the energy of the Möbius images) and `JoinContHalfSpaceEscape` (the
parameter path), taken as hypotheses. The path of fields is `mobiusHomotopy`.
-/

public section

open MeasureTheory Set

namespace SigmaModel.JoinContInteriorEscape

/-- Interior escape from Sard, the Möbius energy equation and the half-space escape. -/
theorem proof_of (hsard : JoinContSard.Stmt) (henergy : JoinContMobiusEnergy.Stmt)
    (hescape : JoinContHalfSpaceEscape.Stmt) : JoinContInteriorEscape.Stmt := by
  intro R r α hr hrR hα v hv hcol
  obtain ⟨-, hclosed, hnull⟩ := hsard R r hr hrR v hv hcol
  obtain ⟨hharm, hzero, hmob⟩ := henergy R r hr hrR v hv hcol
  obtain ⟨K, η₁, hK, hKZ, hη₁, hη₁1, hpath⟩ :=
    hescape (joinMobiusEnergy v r) _ hharm (fun p hp => (hmob p hp).2.1) hclosed hnull α hα
  refine ⟨K, η₁, hK, fun y hy => not_not.1 (hKZ hy), hη₁, hη₁1, fun η hη hηle => ?_⟩
  obtain ⟨y, q, L, hyK, hL, h0, h1, hq, hlip, hend⟩ := hpath η hη hηle
  have hhom := mobiusHomotopy (H := joinContEnergy v (joinContDisk R) + α) hv hcol hL h0
    (fun t ht => (hq t ht).1) hlip (fun t ht => (hmob _ (hq t ht).1).1) (fun t ht => by
      rw [(hmob _ (hq t ht).1).2.2]
      linarith [(hq t ht).2])
  rw [h1] at hhom
  refine ⟨y, hyK, _, hhom, ?_⟩
  rw [(hmob (y, η) hη).2.2]
  linarith

end SigmaModel.JoinContInteriorEscape
