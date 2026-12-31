module

public import Phi44.Proofs.Foundations.GPPS.Support.ComplementLaw
public import Phi44.Proofs.Foundations.GPPS.Support.CompactComparison
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The normalized estimate on one good cut in GPPS Lemma 4.6 -/

open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem blockMass_empty_pos (g lam : ℝ) (N : ℕ) :
    0 < blockMass g lam N ∅ := by
  classical
  have hw : isingWeight Finset.univ ∅ (blockCoupling g lam N) 0 = 1 := by
    simp [isingWeight, IsingSources, degree, bondWeight]
  have h := ENNReal.le_tsum
    (f := isingWeight Finset.univ ∅ (blockCoupling g lam N)) (0 : Current (Fin N))
  rw [hw] at h
  exact zero_lt_one.trans_le h

public theorem component_normalized_lower {g lam : ℝ} (hg : 0 < g) {N : ℕ}
    (A S P : Finset (Fin N)) {x : Fin N} (hx : x ∈ A) (hP : S ∩ A = P)
    (F : CurrentPair (Fin (Fintype.card (Fin N) - A.card)) → ℝ≥0∞)
    (a b : ℝ≥0∞)
    (hm : 0 < Fintype.card (Fin N) - A.card)
    (hZ : blockMass g (restrictedMass g lam N (Fintype.card (Fin N) - A.card))
      (Fintype.card (Fin N) - A.card) ∅ ≠ ⊤)
    (hQ : let m := Fintype.card (Fin N) - A.card
          let l := restrictedMass g lam N m
          b * (blockMass g lam N S * blockMass g l m ∅) ≤
            blockMass g lam N P * blockMass g l m (complementMarkSet A S))
    (hF : let m := Fintype.card (Fin N) - A.card
          let l := restrictedMass g lam N m
          a * (blockMass g l m (complementMarkSet A S) * blockMass g l m ∅) ≤
            testedPairMass (complementMarkSet A S) ∅ (blockCoupling g l m) F) :
    (a * b * blockMass g lam N S) *
      componentEventMass A x P ∅ (blockCoupling g lam N) (fun _ => 1) ≤
      blockMass g lam N P * componentEventMass A x S ∅ (blockCoupling g lam N) F := by
  let m := Fintype.card (Fin N) - A.card
  let l := restrictedMass g lam N m
  let Z := blockMass g l m ∅
  let R := blockMass g l m (complementMarkSet A S)
  let W := blockMass g lam N S
  let U := blockMass g lam N P
  let K := blockCoupling g lam N
  let L := componentEventMass A x P ∅ K (fun _ => 1)
  let M := componentEventMass A x S ∅ K F
  let T := testedPairMass (complementMarkSet A S) ∅ (blockCoupling g l m) F
  have hfactor := component_complement_mul A S hx K F
  dsimp only at hfactor
  rw [hP] at hfactor
  have hfactor' : M * (Z * Z) = L * T := by
    have hc : (fun b => K (b.map (complementEmbedding A))) = blockCoupling g l m :=
      complementCoupling_eq hg lam A hm
    rw [hc, testedPairMass_one] at hfactor
    exact hfactor
  change (a * b * W) * L ≤ U * M
  apply (ENNReal.mul_le_mul_iff_right (mul_ne_zero (blockMass_empty_pos g l m).ne'
    (blockMass_empty_pos g l m).ne') (ENNReal.mul_ne_top hZ hZ)).mp
  change (Z * Z) * ((a * b * W) * L) ≤ (Z * Z) * (U * M)
  calc
    _ = (b * (W * Z)) * (a * (L * Z)) := by ac_rfl
    _ ≤ (U * R) * (a * (L * Z)) := mul_le_mul_left hQ _
    _ = U * (L * (a * (R * Z))) := by ac_rfl
    _ ≤ U * (L * T) := mul_le_mul_right (mul_le_mul_right hF _) _
    _ = (Z * Z) * (U * M) := by rw [← hfactor']; ac_rfl

end Phi44.Proofs.GPPSSupport
