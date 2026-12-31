module

public import SigmaModel.Proofs.Geom.Sampling.Moment

/-!
# Signed kernel Taylor rows, P2:L3982–3990
-/

@[expose] public section

namespace SigmaModel.Sampling

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The two endpoints of a chord, in displacement-major order. -/
def chordEnergy (q : E2 → F) (a : E2) (K : Bg.Lattice → ℝ)
    (pz : Bg.Lattice × Bg.Lattice) : ℝ :=
  K pz.1 * ‖q (latticeVector (pz.2 + pz.1) - a) - q (latticeVector pz.2 - a)‖ ^ 2

/-- The linearized chord energy. -/
def linearEnergy (q : E2 → F) (a : E2) (K : Bg.Lattice → ℝ)
    (pz : Bg.Lattice × Bg.Lattice) : ℝ :=
  K pz.1 * ‖fderiv ℝ q (latticeVector pz.2 - a) (latticeVector pz.1)‖ ^ 2

private theorem displacement_eq (a : E2) (p z : Bg.Lattice) :
    latticeVector (z + p) - a - (latticeVector z - a) = latticeVector p := by
  rw [latticeVector_add]
  abel

private theorem outside_box {a : E2} {R : ℝ} {z : Bg.Lattice} (hz : z ∉ gridBox a R) :
    R < ‖latticeVector z - a‖ :=
  lt_of_not_ge (fun h => hz (mem_gridBox h))

/-- Both the chord and its linearization vanish outside the union of endpoint boxes. -/
private theorem energies_zero {q : E2 → F} {R : ℝ} {c : F}
    (hc : ∀ x, R < ‖x‖ → q x = c) (a : E2) (K : Bg.Lattice → ℝ)
    (p z : Bg.Lattice) (hz : z ∉ gridBox a R ∪ gridBox (a - latticeVector p) R) :
    chordEnergy q a K (p, z) = 0 ∧ linearEnergy q a K (p, z) = 0 := by
  classical
  have hz₁ := outside_box (fun h => hz (Finset.mem_union_left _ h))
  have hz₂ := outside_box (fun h => hz (Finset.mem_union_right _ h))
  have hz₃ : R < ‖latticeVector (z + p) - a‖ := by
    rw [latticeVector_add]
    convert hz₂ using 2
    abel
  simp [chordEnergy, linearEnergy, hc _ hz₁, hc _ hz₃, fderiv_zero_of_exterior hc hz₁]

private theorem union_card (a : E2) {R : ℝ} (hR : 0 ≤ R) (p : Bg.Lattice) :
    (((gridBox a R ∪ gridBox (a - latticeVector p) R).card : ℕ) : ℝ) ≤
      2 * (2 * R + 3) ^ 2 := by
  classical
  have h := Finset.card_union_le (gridBox a R) (gridBox (a - latticeVector p) R)
  have h' : (((gridBox a R ∪ gridBox (a - latticeVector p) R).card : ℕ) : ℝ) ≤
      (gridBox a R).card + (gridBox (a - latticeVector p) R).card := by exact_mod_cast h
  linarith [gridBox_card a hR, gridBox_card (a - latticeVector p) hR]

/-- Global absolute convergence and summed squared-chord error. The support union
has a bound independent of the displacement. -/
theorem kernel_row_error {q : E2 → F} (hq : ContDiff ℝ 2 q) {R A B : ℝ}
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) {c : F}
    (hc : ∀ x, R < ‖x‖ → q x = c)
    (h₁ : ∀ x, ‖fderiv ℝ q x‖ ≤ A)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 q x‖ ≤ B)
    (a : E2) {K : Bg.Lattice → ℝ} (hs : Summable (momentWeight K)) :
    Summable (fun pz => |chordEnergy q a K pz|) ∧
      Summable (fun pz => |linearEnergy q a K pz|) ∧
      |(∑' pz, chordEnergy q a K pz) - ∑' pz, linearEnergy q a K pz| ≤
        2 * (2 * R + 3) ^ 2 * (2 * A * B) * ∑' p, momentWeight K p := by
  classical
  let S := fun p => gridBox a R ∪ gridBox (a - latticeVector p) R
  have hzero (p z : Bg.Lattice) (hz : z ∉ S p) := energies_zero hc a K p z hz
  have hb (p z : Bg.Lattice) := squared_chord_error hq hA hB h₁ h₂
    (latticeVector z - a) (latticeVector (z + p) - a)
  have hE (p z : Bg.Lattice) : |chordEnergy q a K (p, z)| ≤ A ^ 2 * momentWeight K p := by
    have h := (hb p z).1
    rw [displacement_eq] at h
    simp only [chordEnergy, abs_mul, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    calc
      _ ≤ |K p| * (A * ‖latticeVector p‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (abs_nonneg _)
      _ = A ^ 2 * (|K p| * ‖latticeVector p‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (momentWeight_le K p).1 (sq_nonneg _)
  have hL (p z : Bg.Lattice) : |linearEnergy q a K (p, z)| ≤ A ^ 2 * momentWeight K p := by
    have h := ((fderiv ℝ q (latticeVector z - a)).le_opNorm (latticeVector p)).trans
      (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _))
    simp only [linearEnergy, abs_mul, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    calc
      _ ≤ |K p| * (A * ‖latticeVector p‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (abs_nonneg _)
      _ = A ^ 2 * (|K p| * ‖latticeVector p‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (momentWeight_le K p).1 (sq_nonneg _)
  have hDiff (p z : Bg.Lattice) :
      |chordEnergy q a K (p, z) - linearEnergy q a K (p, z)| ≤
        (2 * A * B) * momentWeight K p := by
    have h := (hb p z).2
    rw [displacement_eq] at h
    simp only [chordEnergy, linearEnergy, ← mul_sub, abs_mul]
    calc
      _ ≤ |K p| * (2 * A * B * ‖latticeVector p‖ ^ 3) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = (2 * A * B) * (|K p| * ‖latticeVector p‖ ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (momentWeight_le K p).2 (by positivity)
  obtain ⟨he, _⟩ := abs_sum_of_rows (chordEnergy q a K) S (sq_nonneg A)
    (momentWeight_nonneg K) hs (union_card a hR)
    (fun p z hz => (hzero p z hz).1) (fun p z _ => hE p z)
  obtain ⟨hl, _⟩ := abs_sum_of_rows (linearEnergy q a K) S (sq_nonneg A)
    (momentWeight_nonneg K) hs (union_card a hR)
    (fun p z hz => (hzero p z hz).2) (fun p z _ => hL p z)
  obtain ⟨hd, hds⟩ := abs_sum_of_rows (fun pz => chordEnergy q a K pz - linearEnergy q a K pz)
    S (by positivity : 0 ≤ 2 * A * B) (momentWeight_nonneg K) hs (union_card a hR)
    (fun p z hz => by rw [(hzero p z hz).1, (hzero p z hz).2, sub_zero])
    (fun p z _ => hDiff p z)
  have he' : Summable (chordEnergy q a K) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using he)
  have hl' : Summable (linearEnergy q a K) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hl)
  refine ⟨he, hl, ?_⟩
  rw [← he'.tsum_sub hl']
  have hd' : Summable (fun pz => ‖chordEnergy q a K pz - linearEnergy q a K pz‖) := by
    simpa only [Real.norm_eq_abs] using hd
  calc
    _ ≤ ∑' pz, |chordEnergy q a K pz - linearEnergy q a K pz| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hd'
    _ ≤ _ := hds

end
end SigmaModel.Sampling
