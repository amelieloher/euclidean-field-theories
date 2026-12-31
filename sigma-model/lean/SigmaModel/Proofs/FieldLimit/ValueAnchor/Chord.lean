module

public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Axis
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Transfer
public import SigmaModel.Proofs.Spin.Accumulation.Array

/-! Compare cell directions by subtracting the common ancestor (L7954). -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueAnchor

/-- Both coordinates in one grid cell have ancestor zero. -/
theorem ancestor_zero {L k d J : ℕ} {φ : ℝ → ℝ} {X : TorusChain}
    (hL : 0 < L) (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) J)
    (hd : k + d ≤ J) (z : Lattice)
    (hz : ∀ i, 0 ≤ z i ∧ z i < (L : ℤ)^d) :
    X.liftAncestor (fun _ => ordinaryGrid φ L) k d ((X.per k).proj z) = 0 := by
  rw [LiftBandFine.ancestor_project hL hX k d hd, LiftBandFine.ancestor_pow φ hL,
    SpinAccumulation.index_ordinary φ (pow_pos hL _)]
  have he : (fun i => z i / (↑(L ^ d) : ℤ)) = (0 : Lattice) := by
    funext i
    rw [Nat.cast_pow, Int.ediv_eq_zero_of_lt (hz i).1 (hz i).2]
    rfl
  rw [he, map_zero]

/-- A pair of smooth directions can be compared in one observation history.
The bounds are for microscopic tests, by the marginal identity. -/
theorem dyadic_pair {n L k d : ℕ} [NeZero L] {φ : ℝ → ℝ} {K : StepRules}
    {β c : ℝ} {b S : ℕ → ℝ} {ρ : ℝ → ℝ} {p : ℝ≥0}
    {A D G : ℝ} (hp : 1 ≤ p) (hn : 3 ≤ n)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hG : 0 ≤ G)
    {t : ℕ} [NeZero t] {Ag : ℕ → ℝ}
    (hs : Continuous (mobDirection (L := L) (n := n) ρ c S k))
    (hL : 0 < L) (hgrid : K.grid = fun _ => ordinaryGrid φ L)
    (hcompat : (rectChain (towerSide L t (k+d)) (towerSide L t (k+d))).IsCompatible
      K.grid (k+d))
    (hreg : ∀ i < k+d, (K.grid i).IsRegular Ag ∧ 0 < b i)
    (hclose : ∀ z, eLpNorm (fun q =>
      fieldDirection (L := L) ρ c S k z q -
        meanDir q (square (fieldCorner (towerSide L t (k+d) 0) (towerSide L t (k+d) 0)
          (L ^ k) z) (L ^ k))) (p : ℝ≥0∞)
      (torusLaw β (towerSide L t (k+d) 0) (towerSide L t (k+d) 0) n) ≤ ENNReal.ofReal A)
    (haxis : let X := rectChain (towerSide L t (k+d)) (towerSide L t (k+d))
      let μ := X.locHistoryLaw (n := n) K.grid b β (k+d)
      ∀ z, SpinLpLe μ p (fun q => meanDir (q 0)
        (square ((X.per 0).proj (fun i => (L ^ k : ℕ) * z i)) (L ^ k)) -
        (q ⟨k, by omega⟩ ((X.per k).proj z) : Amb n)) D)
    (hcost : let X := rectChain (towerSide L t (k+d)) (towerSide L t (k+d))
      let μ := X.locHistoryLaw (n := n) K.grid b β (k+d)
      ∀ x : X.Grp k, eLpNorm (fun q : X.LocHistory (k+d) n =>
        (q ⟨k, by omega⟩ x : Amb n) -
          q (Fin.last (k+d)) (X.liftAncestor K.grid k d x))
        (p : ℝ≥0∞) μ ≤ ENNReal.ofReal G)
    (z z' : Lattice)
    (hz : ∀ i, 0 ≤ z i ∧ z i < (L : ℤ)^d)
    (hz' : ∀ i, 0 ≤ z' i ∧ z' i < (L : ℤ)^d) :
    eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
      fieldDirection (L := L) ρ c S k z' q) (p : ℝ≥0∞)
      (torusLaw β (towerSide L t (k+d) 0) (towerSide L t (k+d) 0) n) ≤
      ENNReal.ofReal (2*(A+D+G)) := by
  let X := rectChain (towerSide L t (k+d)) (towerSide L t (k+d))
  let g := K.grid
  let μ := X.locHistoryLaw (n := n) g b β (k+d)
  let R := towerSide L t (k+d) 0
  let y := fieldDirection (t := R) (w := R) (n := n) (L := L) ρ c S k
  let v (z : Lattice) (q : X.LocHistory (k+d) n) := y z (q 0)
  let u (q : X.LocHistory (k+d) n) : Amb n := q (Fin.last (k+d)) 0
  have hy (z : Lattice) : StronglyMeasurable (y z) := (direction_continuous hs z).stronglyMeasurable
  have hmarg := Tools.history_level_measurePreserving (β := β) (n := n) hn hcompat hreg 0
  change MeasurePreserving (fun q : X.LocHistory (k+d) n => q 0) μ
    (X.locMarginal g b β 0) at hmarg
  rw [show X.locMarginal (n := n) g b β 0 = torusLaw β R R n from
    MobMeanProof.locMarginal_zero_rect (by omega : 0 < n) g b β] at hmarg
  have hu : StronglyMeasurable u := (measurable_subtype_coe.comp
    ((measurable_pi_apply _).comp (measurable_pi_apply _))).stronglyMeasurable
  have hbridge (z : Lattice) (hz : ∀ i, 0 ≤ z i ∧ z i < (L : ℤ)^d) :
      SpinLpLe μ p (v z - u) (A+D+G) := by
    let e (q : Config (Site R R) n) := meanDir q (square (fieldCorner R R (L ^ k) z) (L ^ k))
    let w (q : X.LocHistory (k+d) n) : Amb n := q ⟨k, by omega⟩ ((X.per k).proj z)
    have hw : StronglyMeasurable w := (measurable_subtype_coe.comp
      ((measurable_pi_apply _).comp (measurable_pi_apply _))).stronglyMeasurable
    have he : StronglyMeasurable e := (measurable_meanDir _).stronglyMeasurable
    have h₁ : SpinLpLe (torusLaw β R R n) p (y z - e) A :=
      ⟨(hy z).sub he, hclose z⟩
    have h₁' := h₁.pullback hmarg
    have h₂ := haxis z
    change SpinLpLe μ p ((fun q => e (q 0)) - w) D at h₂
    have h₃ : SpinLpLe μ p (w - u) G := by
      refine ⟨hw.sub hu, ?_⟩
      have h := hcost ((X.per k).proj z)
      have ha : X.liftAncestor K.grid k d ((X.per k).proj z) = 0 := by
        rw [hgrid]
        exact ancestor_zero hL (by simpa only [hgrid] using hcompat) le_rfl z hz
      rw [ha] at h
      exact h
    have h := (h₁'.add hp h₂ hA hD).add hp h₃ (add_nonneg hA hD) hG
    convert h using 1
    funext q
    change y z (q 0) - u q = (y z (q 0) - e (q 0)) + (e (q 0) - w q) + (w q - u q)
    abel
  have h := (hbridge z hz).sub hp (hbridge z' hz') (by positivity) (by positivity)
  have he : (v z - u) - (v z' - u) = (y z - y z') ∘ (fun q : X.LocHistory (k+d) n => q 0) := by
    funext q
    change y z (q 0) - u q - (y z' (q 0) - u q) = y z (q 0) - y z' (q 0)
    abel
  rw [he] at h
  have hmap := Tools.history_level_eLpNorm (β := β) hn hcompat hreg 0 (p : ℝ≥0∞)
    (y z - y z') ((hy z).sub (hy z')).aestronglyMeasurable
  change eLpNorm (fun q : X.LocHistory (k+d) n => (y z - y z') (q 0)) _ μ =
    eLpNorm (y z - y z') _ (X.locMarginal g b β 0) at hmap
  rw [show X.locMarginal (n := n) g b β 0 = torusLaw β R R n from
    MobMeanProof.locMarginal_zero_rect (by omega : 0 < n) g b β] at hmap
  change eLpNorm (y z - y z') _ _ ≤ _
  rw [← hmap]
  exact h.2.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))

end SigmaModel.FieldValueAnchor

