module

public import SigmaModel.Statements.Compact.Centres
public import SigmaModel.Proofs.Bg.Lattice.Paths.PatchTransfer

/-!
# Signed patch transport (P2:L1055–1058, L1076–1082)

Common centred lattice coordinates give an equivalence between small diamond
neighbourhoods, including the axes across a periodic seam.
-/

public section

open SigmaModel.Compact
open SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactLocalCentres

variable {R R' : ℕ} [NeZero R] [NeZero R']

theorem mem_neighbourhood_singleton (o y : Site R R) (r : ℕ) :
    y ∈ neighbourhood ({o} : Finset (Site R R)) r ↔ siteDist o y ≤ r := by
  simp [neighbourhood, dist_comm y o]

/-- Transfer a point to the signed patch with centre o'. -/
@[expose] def patchTransport (o : Site R R) (o' : Site R' R')
    (sgn : Fin 2 → ℤ) (y : Site R R) : Site R' R' :=
  o' + reduceSite R' R' (fun j => sgn j * centeredSite (y - o) j)

private theorem signed_natAbs (sgn : Fin 2 → ℤ)
    (hs : ∀ j, sgn j = 1 ∨ sgn j = -1) (z : Lattice) (j : Fin 2) :
    (sgn j * z j).natAbs = (z j).natAbs := by
  rcases hs j with h | h <;> simp [h]

omit [NeZero R] [NeZero R'] in
theorem centered_patchTransport (o : Site R R) (o' : Site R' R')
    (sgn : Fin 2 → ℤ) (hs : ∀ j, sgn j = 1 ∨ sgn j = -1)
    {r : ℕ} (hr : 2 * r < R') {y : Site R R} (hy : siteDist o y ≤ r) :
    centeredSite (patchTransport o o' sgn y - o') =
      fun j => sgn j * centeredSite (y - o) j := by
  unfold patchTransport
  rw [add_sub_cancel_left]
  apply centered_reduce_small
  all_goals
    right
    rw [signed_natAbs sgn hs]
    have := centered_coord_small o y r hy
    have h0 := this 0
    have h1 := this 1
    omega

omit [NeZero R] [NeZero R'] in
theorem patchTransport_dist (o : Site R R) (o' : Site R' R')
    (sgn : Fin 2 → ℤ) (hs : ∀ j, sgn j = 1 ∨ sgn j = -1)
    {r : ℕ} (hr : 2 * r < R') {y : Site R R} (hy : siteDist o y ≤ r) :
    siteDist o' (patchTransport o o' sgn y) = siteDist o y := by
  rw [dist_centered o', dist_centered o, centered_patchTransport o o' sgn hs hr hy]
  simp only [signed_natAbs sgn hs]

omit [NeZero R] [NeZero R'] in
theorem patchTransport_inv (o : Site R R) (o' : Site R' R')
    (sgn : Fin 2 → ℤ) (hs : ∀ j, sgn j = 1 ∨ sgn j = -1)
    {r : ℕ} (hr : 2 * r < R') {y : Site R R} (hy : siteDist o y ≤ r) :
    patchTransport o' o sgn (patchTransport o o' sgn y) = y := by
  unfold patchTransport at *
  change o + reduceSite R R
    (fun j => sgn j * centeredSite (patchTransport o o' sgn y - o') j) = y
  rw [centered_patchTransport o o' sgn hs hr hy]
  have he : (fun j => sgn j * (sgn j * centeredSite (y - o) j)) =
      centeredSite (y - o) := by
    funext j
    rcases hs j with h | h <;> simp [h]
  rw [he, reduce_centered]
  abel

omit [NeZero R] [NeZero R'] in
theorem patchTransport_pair_dist (o : Site R R) (o' : Site R' R')
    (sgn : Fin 2 → ℤ) (hs : ∀ j, sgn j = 1 ∨ sgn j = -1)
    {r : ℕ} (hr : 4 * r < R) (hr' : 4 * r < R')
    {y z : Site R R} (hy : siteDist o y ≤ r) (hz : siteDist o z ≤ r) :
    siteDist (patchTransport o o' sgn y) (patchTransport o o' sgn z) =
      siteDist y z := by
  have h₁ := (Bg.TorusPatchTransfer.proof R R R R r o o
    (.inr hr) (.inr hr) (.inr hr) (.inr hr)).2 y z hy hz |>.1
  have hy' := patchTransport_dist o o' sgn hs (r := r) (by omega) hy
  have hz' := patchTransport_dist o o' sgn hs (r := r) (by omega) hz
  have h₂ := (Bg.TorusPatchTransfer.proof R' R' R' R' r o' o'
    (.inr hr') (.inr hr') (.inr hr') (.inr hr')).2
      (patchTransport o o' sgn y) (patchTransport o o' sgn z)
      (hy' ▸ hy) (hz' ▸ hz) |>.1
  rw [dist_centered, dist_centered, h₁, h₂,
    centered_patchTransport o o' sgn hs (r := r) (by omega) hy,
    centered_patchTransport o o' sgn hs (r := r) (by omega) hz]
  have he (j : Fin 2) : (sgn j * centeredSite (z - o) j -
      sgn j * centeredSite (y - o) j).natAbs =
      (centeredSite (z - o) j - centeredSite (y - o) j).natAbs := by
    rcases hs j with h | h
    · simp [h]
    · rw [h]
      have hneg : -(1 : ℤ) * centeredSite (z - o) j -
          -(1 : ℤ) * centeredSite (y - o) j =
          -(centeredSite (z - o) j - centeredSite (y - o) j) := by ring
      rw [hneg, Int.natAbs_neg]
  exact congrArg₂ (· + ·) (he 0) (he 1)

/-- The canonical signed transport is a neighbourhood equivalence. -/
@[expose] def patchEquiv (o : Site R R) (o' : Site R' R')
    (sgn : Fin 2 → ℤ) (hs : ∀ j, sgn j = 1 ∨ sgn j = -1)
    (r : ℕ) (hr : 2 * r < R) (hr' : 2 * r < R') :
    neighbourhood ({o} : Finset (Site R R)) r ≃
      neighbourhood ({o'} : Finset (Site R' R')) r where
  toFun y := ⟨patchTransport o o' sgn y, (mem_neighbourhood_singleton _ _ _).2
    ((patchTransport_dist o o' sgn hs hr' ((mem_neighbourhood_singleton _ _ _).1
      y.property)).trans_le ((mem_neighbourhood_singleton _ _ _).1 y.property))⟩
  invFun y := ⟨patchTransport o' o sgn y, (mem_neighbourhood_singleton _ _ _).2
    ((patchTransport_dist o' o sgn hs hr ((mem_neighbourhood_singleton _ _ _).1
      y.property)).trans_le ((mem_neighbourhood_singleton _ _ _).1 y.property))⟩
  left_inv y := Subtype.ext (patchTransport_inv o o' sgn hs hr'
    ((mem_neighbourhood_singleton _ _ _).1 y.property))
  right_inv y := Subtype.ext (patchTransport_inv o' o sgn hs hr
    ((mem_neighbourhood_singleton _ _ _).1 y.property))

end SigmaModel.CompactLocalCentres
