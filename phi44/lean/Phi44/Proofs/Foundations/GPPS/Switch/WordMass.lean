module

public import Phi44.Proofs.Foundations.GPPS.Switch.LiftEvaluation
public import Phi44.Proofs.Foundations.GPPS.Switch.MicroscopicMass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import all Phi44.Proofs.Foundations.GPPS.Switch.PlacedGraph

/-! # Good lift weights and tested exterior assignments -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} [Encodable V] {U : Finset V} {ghost : Bool}
    {N : ℕ} {n m : Current (Option V)} {A B : Moment V}

/-- The factor common to all exterior assignments at fixed projection. -/
@[expose] public noncomputable def liftCoefficient (g lam : ℝ) (N : ℕ) (U : Finset V)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) (n : Current (Option V)) : ℝ≥0∞ :=
  normFactor g lam N U A *
    ∏ e : n.support, extIntensity g N K e.val ^ n e.val / ((n e.val).factorial : ℝ≥0∞)

/-- Product of the unnormalized complete-block weights at the shifted marks. -/
@[expose] public noncomputable def wordBlockWeight (hn : Supported U ghost n)
    (O D : Moment V) (w : Words N n) (r : U → Current (Fin N)) (g lam : ℝ) : ℝ≥0∞ := by
  classical
  exact if HasOffsetSources U O D (packWord hn r w) then
    ∏ x : U, bondWeight (blockCoupling g lam N) (r x) else 0

/-- All assignments that individually avoid their own source marks. -/
@[expose] public def goodWord (hn : Supported U ghost n) (O D : Moment V) (w : Words N n) : Prop :=
  ∀ x : U, GoodAssignment (blockMarks N (O x) (D x)) (wordEquiv hn w x)

/-- A single good lift sum can be evaluated over exterior words, with the
test retained inside the sum of internal block currents. -/
public theorem tested_goodLift_words (hn : Supported U ghost n)
    (O D : Moment V) (hN : ∀ x ∈ U, O x + D x ≤ N)
    (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (F : Current (Option (V × Fin N)) → ℝ≥0∞) :
    by
      classical
      exact
        (∑' a : Current (Option (V × Fin N)),
          selectedLiftWeight g lam U ghost K O D n true a * F a) =
        liftCoefficient g lam N U K D n * ∑' w : Words N n,
          if goodWord hn O D w then
            ∑' r : U → Current (Fin N), wordBlockWeight hn O D w r g lam * F (packWord hn r w)
          else 0 := by
  classical
  let G (a : Current (Option (V × Fin N))) :=
    if HasOffsetSources U O D a ∧ IsGoodLift a then F a else 0
  have he (a : Current (Option (V × Fin N))) :
      selectedLiftWeight g lam U ghost K O D n true a * F a =
        normFactor g lam N U D *
          if ProjectsTo a n then
            bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) a * G a
          else 0 := by
    by_cases h₁ : HasOffsetSources U O D a <;> by_cases h₂ : IsGoodLift a <;>
      by_cases h₃ : ProjectsTo a n <;> simp [selectedLiftWeight, scaledLiftWeight, G, h₁, h₂, h₃, mul_assoc]
  simp only [he, ENNReal.tsum_mul_left]
  rw [tested_lift_words hn g lam K G, ← mul_assoc]
  change liftCoefficient g lam N U K D n * _ = _
  congr 1
  apply tsum_congr
  intro w
  have hgood (r : U → Current (Fin N)) (hr : HasOffsetSources U O D (packWord hn r w)) :
      IsGoodLift (packWord hn r w) ↔ goodWord hn O D w :=
    (packWord_good_iff_placement hn O D hN w r hr).trans
      (forall_congr' fun x => (good_assignment_iff_placed hn O D hN w x).symm)
  by_cases hw : goodWord hn O D w
  · rw [ite_eq_left hw]
    apply tsum_congr
    intro r
    by_cases hr : HasOffsetSources U O D (packWord hn r w)
    · rw [show G (packWord hn r w) = _ from ite_eq_left ⟨hr, (hgood r hr).mpr hw⟩,
        wordBlockWeight, ite_eq_left hr]
    · simp [G, wordBlockWeight, hr]
  · rw [ite_eq_right hw]
    apply ENNReal.tsum_eq_zero.mpr
    intro r
    by_cases hr : HasOffsetSources U O D (packWord hn r w)
    · simp [G, hr, mt (hgood r hr).mp hw]
    · simp [G, hr]

/-- The good marginal mass equals a constant weight per good word times the
number of good words. -/
public theorem goodLift_word_mass (hn : Supported U ghost n)
    (O D : Moment V) (hN : ∀ x ∈ U, O x + D x ≤ N)
    (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) :
    liftMass g lam U ghost K D n true N =
      liftCoefficient g lam N U K D n *
        (∏ x : U, blockMass g lam N (blockMarks N 0 (degree n (some x.val) + D x))) *
        (Nat.card {w : Words N n // goodWord hn O D w} : ℝ≥0∞) := by
  classical
  rw [← tsum_selectedLiftWeight g lam U ghost K O D hN]
  have hw := tested_goodLift_words hn O D hN g lam K (fun _ => 1)
  simp only [mul_one] at hw
  rw [hw]
  rw [mul_assoc]
  congr 1
  let S : Set (Words N n) := {w | goodWord hn O D w}
  let c := ∏ x : U, blockMass g lam N (blockMarks N 0 (degree n (some x.val) + D x))
  have he (w : Words N n) : (if goodWord hn O D w then
        ∑' r : U → Current (Fin N), wordBlockWeight hn O D w r g lam else 0) =
      S.indicator (fun _ => c) w := by
    by_cases hw : goodWord hn O D w
    · rw [ite_eq_left hw, Set.indicator_of_mem (show w ∈ S from hw)]
      exact good_word_block_sum hn O hN w hw g lam
    · rw [ite_eq_right hw, Set.indicator_of_notMem (show w ∉ S from hw)]
  simp only [he]
  rw [← _root_.tsum_subtype S (fun _ => c)]
  have : Finite (Words N n) := Finite.of_equiv _ (wordEquiv hn).symm
  let : Fintype S := Fintype.ofFinite _
  change (∑' _ : S, c) = c * (Nat.card S : ℝ≥0∞)
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Finset.card_univ, mul_comm]

/-- A tested product of two independently restricted good lift sums. -/
public theorem tested_goodLift_pair_words (hn : Supported U ghost n) (hm : Supported U ghost m)
    (hN : ∀ x ∈ U, A x + B x ≤ N) (g lam : ℝ) (K K' : Edge (Option V) → ℝ≥0)
    (F : Current (Option (V × Fin N)) → Current (Option (V × Fin N)) → ℝ≥0∞) :
    by
      classical
      exact
        (∑' a : Current (Option (V × Fin N)), ∑' b : Current (Option (V × Fin N)),
          selectedLiftWeight g lam U ghost K 0 A n true a *
          selectedLiftWeight g lam U ghost K' A B m true b * F a b) =
        (liftCoefficient g lam N U K A n * liftCoefficient g lam N U K' B m) *
          ∑' (w : Words N n) (z : Words N m),
            if goodWord hn 0 A w ∧ goodWord hm A B z then
              ∑' (r : U → Current (Fin N)) (s : U → Current (Fin N)),
                wordBlockWeight hn 0 A w r g lam * wordBlockWeight hm A B z s g lam *
                  F (packWord hn r w) (packWord hm s z)
            else 0 := by
  classical
  have hA (x : V) (hx : x ∈ U) : (0 : Moment V) x + A x ≤ N := by
    have := hN x hx
    simp
    omega
  let c₁ := liftCoefficient g lam N U K A n
  let c₂ := liftCoefficient g lam N U K' B m
  let b₁ (w : Words N n) (r : U → Current (Fin N)) := wordBlockWeight hn 0 A w r g lam
  let b₂ (z : Words N m) (s : U → Current (Fin N)) := wordBlockWeight hm A B z s g lam
  let F' (w : Words N n) (z : Words N m) (r s : U → Current (Fin N)) := F (packWord hn r w) (packWord hm s z)
  have he (a : Current (Option (V × Fin N))) :
      (∑' b, selectedLiftWeight g lam U ghost K 0 A n true a *
          selectedLiftWeight g lam U ghost K' A B m true b * F a b) =
        selectedLiftWeight g lam U ghost K 0 A n true a *
          (c₂ * ∑' z : Words N m, if goodWord hm A B z then
            ∑' s, b₂ z s * F a (packWord hm s z) else 0) := by
    simp only [mul_assoc, ENNReal.tsum_mul_left]
    rw [tested_goodLift_words hm A B hN]
  simp only [he]
  have hf (a : Current (Option (V × Fin N))) :
      selectedLiftWeight g lam U ghost K 0 A n true a *
          (c₂ * ∑' z : Words N m, if goodWord hm A B z then
            ∑' s, b₂ z s * F a (packWord hm s z) else 0) =
        c₂ * (selectedLiftWeight g lam U ghost K 0 A n true a *
          ∑' z : Words N m, if goodWord hm A B z then
            ∑' s, b₂ z s * F a (packWord hm s z) else 0) := by
    ac_rfl
  simp only [hf, ENNReal.tsum_mul_left]
  rw [tested_goodLift_words hn 0 A hA]
  rw [← mul_assoc, mul_comm c₂ c₁]
  congr 1
  apply tsum_congr
  intro w
  by_cases hw : goodWord hn 0 A w
  · rw [ite_eq_left hw]
    simp only [hw, true_and, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm (f := fun r z => b₁ w r *
      (if goodWord hm A B z then ∑' s, b₂ z s * F' w z r s else 0))]
    apply tsum_congr
    intro z
    by_cases hz : goodWord hm A B z
    · simp only [hz, ite_true, ← ENNReal.tsum_mul_left, mul_assoc]
      rfl
    · simp [hz]
  · simp [hw]

end Phi44.Proofs.GPPS.Switch
