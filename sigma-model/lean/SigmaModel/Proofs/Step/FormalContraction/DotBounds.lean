module

public import SigmaModel.Proofs.Step.FormalContraction.FamilyBounds
public import SigmaModel.Proofs.Step.FormalContraction.DiagonalSeries

/-!
# Weighted bilinear substitution
L1972–L1984. The sum over the two external labels is bounded by the product
of the two weighted prediction row sums.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

abbrev RowSummable (w f : Lattice → ℝ) : Prop := Summable fun y => |f y| * w y

noncomputable def rowNorm (w f : Lattice → ℝ) : ℝ := ∑' y, |f y| * w y

noncomputable def dotSeries (f g : Lattice → ℝ) : Gram Lattice Lattice :=
  gramSum fun p : Lattice × Lattice => (f p.1 * g p.2) • letter (.out p.1) (.out p.2)

theorem rowSummable_add {w f g : Lattice → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hf : RowSummable w f) (hg : RowSummable w g) : RowSummable w (f+g) := by
  apply Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hw y))
    (g := fun y => |(f+g) y| * w y) _ (hf.add hg)
  intro y
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw y)

theorem rowSummable_smul {w f : Lattice → ℝ} (hf : RowSummable w f) (a : ℝ) :
    RowSummable w (a • f) := by
  unfold RowSummable
  simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc] using hf.mul_left |a|

theorem rowSummable_sub {w f g : Lattice → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hf : RowSummable w f) (hg : RowSummable w g) : RowSummable w (f-g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
  exact rowSummable_add hw hf (rowSummable_smul hg (-1))

theorem rowNorm_add {w f g : Lattice → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hf : RowSummable w f) (hg : RowSummable w g) :
    rowNorm w (f+g) ≤ rowNorm w f + rowNorm w g := by
  unfold rowNorm
  rw [← hf.tsum_add hg]
  exact (rowSummable_add hw hf hg).tsum_le_tsum
    (fun y => by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw y))
    (hf.add hg)

theorem rowNorm_smul {w f : Lattice → ℝ} (a : ℝ) :
    rowNorm w (a • f) = |a| * rowNorm w f := by
  simp only [rowNorm, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc, tsum_mul_left]

theorem rowNorm_nonneg {w f : Lattice → ℝ} (hw : ∀ y, 0 ≤ w y) :
    0 ≤ rowNorm w f := tsum_nonneg fun y => mul_nonneg (abs_nonneg _) (hw y)

private theorem dot_summable_bound (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    (f g : Lattice → ℝ) (hf : RowSummable (fun y => ω (.out y)) f)
    (hg : RowSummable (fun y => ω (.out y)) g) :
    let F := fun p : Lattice × Lattice => (f p.1 * g p.2) • letter (.out p.1) (.out p.2)
    let M := fun p : Lattice × Lattice =>
      (|f p.1| * ω (.out p.1)) * (|g p.2| * ω (.out p.2))
    (∀ p, (F p).NormLe ω (M p)) ∧ Summable M ∧
      ∑' p, M p = rowNorm (fun y => ω (.out y)) f * rowNorm (fun y => ω (.out y)) g := by
  dsimp only
  have hu : ∀ y, 0 ≤ |f y| * ω (.out y) := fun _ => mul_nonneg (abs_nonneg _) (hω _).le
  have hv : ∀ y, 0 ≤ |g y| * ω (.out y) := fun _ => mul_nonneg (abs_nonneg _) (hω _).le
  have hs := hf.mul_of_nonneg hg hu hv
  refine ⟨fun p => ?_, hs, ?_⟩
  · have hn := norm_smul (norm_out_letter (fun a => (hω a).le) p.1 p.2) (f p.1 * g p.2)
    rwa [abs_mul, mul_mul_mul_comm] at hn
  · rw [hs.tsum_prod]
    simp only [tsum_mul_left, rowNorm, tsum_mul_right]

theorem norm_dot (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {f g : Lattice → ℝ} (hf : RowSummable (fun y => ω (.out y)) f)
    (hg : RowSummable (fun y => ω (.out y)) g) :
    (dotSeries f g).NormLe ω
      (rowNorm (fun y => ω (.out y)) f * rowNorm (fun y => ω (.out y)) g) := by
  obtain ⟨hF,hM,hEq⟩ := dot_summable_bound ω hω f g hf hg
  exact norm_gramSum hω hF hM hEq.le

theorem dot_family_summable (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {f g : Lattice → ℝ} (hf : RowSummable (fun y => ω (.out y)) f)
    (hg : RowSummable (fun y => ω (.out y)) g) :
    Gram.SummableFamily fun p : Lattice × Lattice =>
      (f p.1 * g p.2) • (letter (.out p.1) (.out p.2) : Gram Lattice Lattice) := by
  obtain ⟨hF,hM,_⟩ := dot_summable_bound ω hω f g hf hg
  exact norm_family_abs hω hF hM

theorem dot_comm (f g : Lattice → ℝ) : dotSeries f g = dotSeries g f := by
  ext m
  simp only [dotSeries, coeff_gramSum]
  rw [← (Equiv.prodComm Lattice Lattice).tsum_eq]
  apply tsum_congr
  intro p
  simp only [Equiv.prodComm_apply]
  rw [mul_comm]
  congr 2
  simp [letter, letterPoly, Sym2.eq_swap]

theorem dot_smul_left (a : ℝ) (f g : Lattice → ℝ) :
    dotSeries (a • f) g = a • dotSeries f g := by
  ext m
  simp only [dotSeries, coeff_gramSum, MvPowerSeries.coeff_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, tsum_mul_left]

theorem dot_add_left (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {f f' g : Lattice → ℝ} (hf : RowSummable (fun y => ω (.out y)) f)
    (hf' : RowSummable (fun y => ω (.out y)) f')
    (hg : RowSummable (fun y => ω (.out y)) g) :
    dotSeries (f+f') g = dotSeries f g + dotSeries f' g := by
  ext m
  have h1 := (dot_family_summable ω hω hf hg m).of_abs
  have h2 := (dot_family_summable ω hω hf' hg m).of_abs
  simp only [dotSeries, coeff_gramSum, map_add, Pi.add_apply, add_mul, add_smul,
    h1.tsum_add h2]

theorem dot_add_right (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {f g g' : Lattice → ℝ} (hf : RowSummable (fun y => ω (.out y)) f)
    (hg : RowSummable (fun y => ω (.out y)) g)
    (hg' : RowSummable (fun y => ω (.out y)) g') :
    dotSeries f (g+g') = dotSeries f g + dotSeries f g' := by
  rw [dot_comm f (g+g'), dot_add_left ω hω hg hg' hf, dot_comm g f, dot_comm g' f]

theorem gramSum_smul {ι : Type*} (b : ℝ) (F : ι → Gram Lattice Lattice) :
    b • gramSum F = gramSum (fun i => b • F i) := by
  ext m
  simp only [MvPowerSeries.coeff_smul, coeff_gramSum, tsum_mul_left]

theorem gramSum_sum {ι J : Type*} (S : Finset ι) (F : ι → J → Gram Lattice Lattice)
    (hF : ∀ i ∈ S, Gram.SummableFamily (F i)) :
    ∑ i ∈ S, gramSum (F i) = gramSum (fun j => ∑ i ∈ S, F i j) := by
  ext m
  simp only [map_sum, coeff_gramSum]
  rw [Summable.tsum_finsetSum]
  exact fun i hi => (hF i hi m).of_abs

theorem dot_sym_expression (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {f g : Lattice → ℝ} (hf : RowSummable (fun y => ω (.out y)) f)
    (hg : RowSummable (fun y => ω (.out y)) g) :
    dotSeries f g = gramSum fun p : Lattice × Lattice =>
      ((f p.1 * g p.2 + g p.1 * f p.2) / 2) • letter (.out p.1) (.out p.2) := by
  have h : dotSeries f g = (1/2 : ℝ) • (dotSeries f g + dotSeries g f) := by
    rw [dot_comm g f, ← two_smul ℝ, smul_smul]
    norm_num
  calc
    _ = _ := h
    _ = _ := by
      unfold dotSeries
      have h₁ := dot_family_summable ω hω hf hg
      have h₂ := dot_family_summable ω hω hg hf
      ext m
      have hsum := (h₁ m).of_abs.tsum_add (h₂ m).of_abs
      rw [MvPowerSeries.coeff_smul, map_add, coeff_gramSum, coeff_gramSum, ← hsum,
        ← tsum_mul_left, coeff_gramSum]
      apply tsum_congr
      intro p
      simp only [MvPowerSeries.coeff_smul]
      ring

end SigmaModel.FormalContraction
