module

public import SigmaModel.Proofs.Count.TransferCover.AffineJet
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! The aligned value and affine derivative row budgets from the raw
smooth norm (L7005–L7009, L7071). -/

public section

namespace SigmaModel.CountTransferCover

private theorem coordinate_le_weight (μ : Fin 2) (x Y : Lattice) :
    |((x μ - Y μ : ℤ) : ℝ)| ≤ (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 := by
  obtain ⟨z, hz, he⟩ := ObsLoads.graphDist_witness Periods.plane Y x
  change z = x - Y at hz
  subst z
  have hcoord : (x μ - Y μ).natAbs ≤ stepNorm (x - Y) := by
    fin_cases μ <;> simp [stepNorm]
  have hreal : |((x μ - Y μ : ℤ) : ℝ)| ≤ (stepNorm (x - Y) : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hcoord
  rw [ObsLoads.graphDist_symm Periods.plane x Y, ← he]
  exact hreal.trans ((le_add_of_nonneg_left zero_le_one).trans
    (by simpa only [pow_one] using (pow_le_pow_right₀
      (le_add_of_nonneg_right (Nat.cast_nonneg (stepNorm (x - Y)))) (show 1 ≤ 8 by decide))))

/-- The sum of the aligned values is bounded by the unnormalised smooth
row norm. -/
theorem raw_aligned_sum_le {n r M : ℕ} {u p B : ℝ} {e v : Amb n} (h : IsFrame e v)
    (F : TermFamily ℂ n Lattice) (Y : Lattice) (hu : 0 < u) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (hF : CountRemainder.smoothNorm Periods.plane r M u p F ≤ ENNReal.ofReal B) :
    (Summable fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖F Y k.1 k.2 (fun _ => tilt h 0)‖) ∧
      (∑' k : Finset Lattice × Finset (EdgeOf Lattice),
        ‖F Y k.1 k.2 (fun _ => tilt h 0)‖) ≤ B := by
  exact CountRemainder.value_sum_le_smoothNorm Y F hu hp hB
    (fun _ _ => tilt h 0) (fun _ _ _ => by simp [Periods.diff]; positivity) hF

/-- The slope row sum has the two inverse powers of the generator scale. -/
theorem raw_affine_sum_le {n r M : ℕ} {u p B : ℝ} {e v : Amb n} (h : IsFrame e v)
    (F : TermFamily ℂ n Lattice) (Y : Lattice) (μ : Fin 2) (hr : 2 ≤ r)
    (hu : 0 < u) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (hs : ∀ P E (A : Fin 1 → Lattice → Skew n), ContDiffAt ℝ 2
      (fun z => F Y P E (rotateSpins A z (fun _ => tilt h 0))) 0)
    (hF : CountRemainder.smoothNorm Periods.plane r M u p F ≤ ENNReal.ofReal B) :
    let f := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖iteratedDeriv 2 (fun t : ℝ => F Y k.1 k.2
        (fun x => tilt h (t * (x μ - Y μ : ℤ)))) 0‖
    (Summable f) ∧ (∑' k, f k) ≤ B / u ^ 2 := by
  intro f
  let d : Lattice → ℝ := fun x => (x μ - Y μ : ℤ)
  have hline (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
      ContDiffAt ℝ 2 (fun t : ℝ => F Y P E (fun x => tilt h (t * d x))) 0 :=
    RawBulkTests.angleLine_contDiffAt h d (hs P E)
  obtain ⟨hsum, hsumB⟩ := CountRemainder.affine_sum_le_smoothNorm h hr hu hp hB d
    (coordinate_le_weight μ · Y) F hline hF
  have hsf : Summable f := (summable_mul_right_iff (pow_ne_zero 2 hu.ne')).mp hsum
  refine ⟨hsf, (le_div_iff₀ (sq_pos_of_pos hu)).mpr ?_⟩
  rw [← hsf.tsum_mul_right]
  exact hsumB

end SigmaModel.CountTransferCover


