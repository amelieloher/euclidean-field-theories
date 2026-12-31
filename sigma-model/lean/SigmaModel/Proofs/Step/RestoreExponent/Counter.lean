module

public import SigmaModel.Proofs.Step.RestoreExponent.Tests
public import SigmaModel.Proofs.Step.FoldSums.Counter

/-! Cancellation of the two affine counterterms (RestoreExponent, L2116–L2137). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem short_norm_le (u : ℝ) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    ‖Periods.plane.short (𝕜 := 𝕜) u E V‖ ≤ 1 := by
  unfold Periods.short
  split <;> simp

private theorem summable_masked {V : Config Lattice n}
    (f : Key → 𝕜) (hf : Summable fun k => ‖f k‖) :
    Summable fun k => Periods.plane.short R.u k.2 V * f k := by
  apply hf.of_norm_bounded
  intro k
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (short_norm_le (𝕜 := 𝕜) R.u k.2 V)

private theorem slopeRest_sum
    (hc : (⟨0, R.raw, 0⟩ : BulkPart 𝕜 n).IsCovariant R.sym)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) (ht : R.RawTestsSummable)
    (Y : Lattice) (μ : Fin 2)
    (he : HasSum (fun p : Key => R.testSlope μ Y (R.energyRaw Y p.1 p.2)) 1) :
    (∑' p : Key, R.slopeRest μ Y p.1 p.2) = 0 := by
  unfold Restoration.slopeRest
  rw [((ht Y).2 μ).of_norm.tsum_sub (he.summable.mul_left R.shift), tsum_mul_left,
    shift_at R hc hs, he.tsum_eq, mul_one, sub_self]

private noncomputable def affinePart (Y : Lattice) (V : Config Lattice n) (p : Key) : 𝕜 :=
  R.testValue (R.raw Y p.1 p.2) * (1 - Periods.plane.short R.u p.2 V) +
    ∑ μ, R.slopeRest μ Y p.1 p.2 * (axisSquare μ Y V : 𝕜) *
      (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u p.2 V)

private theorem affine_abs (Y : Lattice) (V : Config Lattice n) (ht : R.RawTestsSummable)
    (hsl : ∀ μ, Summable fun p : Key => ‖R.slopeRest μ Y p.1 p.2‖) :
    Summable fun p : Key => ‖affinePart R Y V p‖ := by
  have hc (p : Key) : ‖(1 : 𝕜) - Periods.plane.short R.u p.2 V‖ ≤ 1 := by
    unfold Periods.short
    split <;> simp
  have hd (p : Key) : ‖Periods.plane.short (𝕜 := 𝕜) R.u (R.star Y) V -
      Periods.plane.short R.u p.2 V‖ ≤ 1 := by
    unfold Periods.short
    split <;> split <;> simp
  unfold affinePart
  apply summable_norm_add_family
  · apply (ht Y).1.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hc p)
  · apply summable_norm_finset_family
    intro μ _
    apply ((hsl μ).mul_right ‖(axisSquare μ Y V : 𝕜)‖).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro p
    simp only [norm_mul]
    exact mul_le_of_le_one_right (by positivity) (hd p)

private theorem restChange_sum (Y : Lattice) (V : Config Lattice n)
    (ha : Summable fun p : Key => ‖affinePart R Y V p‖)
    (he : Summable fun P => ‖R.energyChange Y P V‖) :
    (∑' P, R.restChange Y P V) =
      (∑' p : Key, affinePart R Y V p) +
        R.shift * ∑' P, R.energyChange Y P V := by
  unfold Restoration.restChange
  change (∑' P, ((∑' E, affinePart R Y V (P,E)) +
    R.shift * R.energyChange Y P V)) = _
  rw [(summable_norm_tsum_right _ ha).of_norm.tsum_add (he.of_norm.mul_left R.shift),
    ha.of_norm.tsum_prod, tsum_mul_left]

/-- The sum of masked counterterms and the restoration changes is exactly
the scalar, the masked polynomial family and the masked energy with its mask transfer. -/
theorem counter_rest_sum (Y : Lattice) (V : Config Lattice n)
    (hc : (⟨0, R.raw, 0⟩ : BulkPart 𝕜 n).IsCovariant R.sym)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) (ht : R.RawTestsSummable)
    (he : ∀ μ, HasSum (fun p : Key => R.testSlope μ Y (R.energyRaw Y p.1 p.2)) 1)
    (hE : Summable fun p : Key => ‖R.energyRaw Y p.1 p.2 V‖)
    (hP : Summable fun p : Key => ‖R.polyRaw R.strength Y p.1 p.2 V‖)
    (hD : Summable fun P => ‖R.energyChange Y P V‖) :
    (∑' p : Key, Periods.plane.short R.u p.2 V * R.counter Y p.1 p.2 V) +
      (∑' P, R.restChange Y P V) =
      R.scalar + R.shift * ((∑' p : Key,
        Periods.plane.short R.u p.2 V * R.energyRaw Y p.1 p.2 V) +
        ∑' P, R.energyChange Y P V) +
      ∑' p : Key, Periods.plane.short R.u p.2 V * R.polyRaw R.strength Y p.1 p.2 V := by
  let m := fun p : Key => Periods.plane.short (𝕜 := 𝕜) R.u p.2 V
  let c := fun p : Key => R.testValue (R.raw Y p.1 p.2)
  let a := fun p : Key => ∑ μ, R.slopeRest μ Y p.1 p.2 *
    ((axisSquare μ Y V : 𝕜) * Periods.plane.short R.u (R.star Y) V)
  let e := fun p : Key => m p * R.energyRaw Y p.1 p.2 V
  let f := fun p : Key => m p * R.polyRaw R.strength Y p.1 p.2 V
  have hsl := FoldSums.slopeRest_summable R Y ht (fun μ => (he μ).summable.norm)
  have ha : Summable a := summable_sum fun μ _ => (hsl μ).of_norm.mul_right _
  have hA : (∑' p, a p) = 0 := by
    unfold a
    rw [Summable.tsum_finsetSum (fun μ _ => (hsl μ).of_norm.mul_right _)]
    apply Finset.sum_eq_zero
    intro μ _
    rw [tsum_mul_right, slopeRest_sum R hc hs ht Y μ (he μ), zero_mul]
  have hE' : Summable e := summable_masked R (V := V) _ hE
  have hF' : Summable f := summable_masked R (V := V) _ hP
  have hC := summable_masked R (V := V) _ (FoldSums.counter_summable R Y V ht hsl hE hP)
  have hA' := affine_abs R Y V ht hsl
  rw [restChange_sum R Y V hA' hD, ← add_assoc, ← hC.tsum_add hA'.of_norm]
  have hpoint (p : Key) :
      m p * R.counter Y p.1 p.2 V + affinePart R Y V p =
        c p + a p + R.shift * e p + f p := by
    let b := fun μ => R.slopeRest μ Y p.1 p.2 * (axisSquare μ Y V : 𝕜)
    let s := Periods.plane.short (𝕜 := 𝕜) R.u (R.star Y) V
    have hsum : m p * (∑ μ, b μ) + (∑ μ, b μ * (s - m p)) = a p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro μ _
      dsimp [b, s, a]
      ring
    unfold Restoration.counter affinePart
    change m p * (c p + (∑ μ, b μ) + R.shift * R.energyRaw Y p.1 p.2 V +
      R.polyRaw R.strength Y p.1 p.2 V) +
        (c p * (1 - m p) + ∑ μ, b μ * (s - m p)) = _
    calc
      _ = c p + (m p * (∑ μ, b μ) + ∑ μ, b μ * (s - m p)) +
          R.shift * e p + f p := by dsimp [e, f]; ring
      _ = _ := by rw [hsum]
  change (∑' p : Key, (m p * R.counter Y p.1 p.2 V +
      affinePart R Y V p)) + _ = _
  rw [tsum_congr hpoint]
  rw [(((ht Y).1.of_norm.add ha).add (hE'.mul_left R.shift)).tsum_add hF',
    ((ht Y).1.of_norm.add ha).tsum_add (hE'.mul_left R.shift),
    (ht Y).1.of_norm.tsum_add ha, hA, tsum_mul_left, add_zero, scalar_at R hc Y]
  ring

end SigmaModel.RestoreExponentProof


