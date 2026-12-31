module

public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.Size.LatticeHeat
import Phi44Eps.Proofs.S9.Size.Observation
import Phi44Eps.Proofs.S9.Size.Window

/-!
# The size of the observation on `ℤ³`

Lemma 9.9 (`paper/phi44eps.tex`, `l.src.size`, line 3033) with the remark at line 3076, on `ℤ³`: `observationSizeLattice`. The general statement is `size_top` and `size_cut`; the law of the field is the free state in the source `h`, which
exists since `χ_R < ∞` for `λ ≥ λ_c`. That the amplitude in `[0,∞]` is almost surely finite shows that the observation is almost surely a source.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace ObsSize

variable {ε lam : ℝ} {g : ℝ≥0∞}

private theorem lattice_even (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (x y : Site) : pairMoment (cutLawTop ε g lam R 0) x y = twoPoint (cutLawTop ε g lam R 0) (x - y) := by
  have h := Sources.pairMoment_freeState_eq hgb (((interactionIncreases ε hε lam).1 R hR).1) y x
  refine Eq.trans ?_ h
  simp only [pairMoment, mul_comm]
  rfl

private theorem lattice_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (x : Site) : 0 ≤ twoPoint (cutLawTop ε g lam R 0) x :=
  Sources.pairMoment_freeState_nonneg hgb (((interactionIncreases ε hε lam).1 R hR).1) 0 x

/-- `G_R ≤ G`. -/
private theorem lattice_pair_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (x y : Site) :
    pairMoment (cutLawTop ε g lam R 0) x y ≤ twoPoint (cutLawTop ε g lam ⊤ 0) (x - y) := by
  have hJ := interactionIncreases ε hε lam
  have hle (x : Site) : cutInteraction ε lam R x ≤ cutInteraction ε lam ⊤ x := by
    rcases eq_or_ne R ⊤ with h | h
    · rw [h]
    · exact (hJ.2.1 R ⊤ hR (lt_top_iff_ne_top.2 h) x).le
  have h := ((freeStateComparison g (-lam) _ _ hgb (hJ.1 ⊤ ENNReal.zero_lt_top).1 (hJ.1 R hR).1 hle).2.2 x y).1
  rw [← lattice_even hε hgb ENNReal.zero_lt_top]
  exact sub_nonneg.1 h

/-- A chain on `ℤ³` at the length `r`. -/
private theorem lattice_observation (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) {h : Field} (hh : AdmissibleSource ε g lam R h) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field} (hC : IsLatticeChain ε g lam R h φ H P) {r : ℝ} (hr : r ∈ chainLengths R) :
    ∃ (κ : Measure ℝ) (ζ : Ω → Field), (R ≠ ⊤ → ∀ᵐ t ∂κ, t ≤ R.toReal ^ 2) ∧
      IsObservationAt heatKernel ε r κ (twoPoint (cutLawTop ε g lam ⊤ 0)) (cutLawTop ε g lam R h) (cutLawTop ε g lam R 0) h P φ ζ (H r) := by
  obtain ⟨κ, h1, h2, h3, h4, h5⟩ := exists_window latticeFamily hε.1 hε.2 hr
  obtain ⟨-, m1, -, -, -, -, m2, -⟩ := arbitraryFieldLattice ε hε g lam R h hgb hR hh
  refine ⟨κ, _, h3, isObservationAt_of hC hr h1 h2 h4 (fun x y => ?_) (lattice_nonneg hε hgb ENNReal.zero_lt_top) m1 m2 (lattice_pair_le hε hgb hR)⟩
  rw [h5, windowKernel, cutKernelTop]
  split_ifs <;> rfl

private theorem admissible_zero (R : ℝ≥0∞) : AdmissibleSource ε g lam R 0 := .inl (by simp)

private theorem lattice_mean_zero (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (y : Site) : fieldMean (cutLawTop ε g lam R 0) y = 0 :=
  fieldMean_eq_zero (spinFlip.2 g (-lam) _ hgb ((interactionIncreases ε hε lam).1 R hR).1) y

/-- `|m_R(h)| ≤ G_R |h|` (line 2820). -/
private theorem lattice_mean (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) {h : Field} (hh : AdmissibleSource ε g lam R h) (y : Site) :
    ENNReal.ofReal |fieldMean (cutLawTop ε g lam R h) y| ≤ ∑' z, ENNReal.ofReal |twoPoint (cutLawTop ε g lam R 0) (y - z) * h z| := by
  have h2 := (sourceInfluence.2 ε hε g lam R h 0 hgb hR hh (admissible_zero R) {y} (fun φ => φ y) (fun _ => 1) fun φ φ' => by simp).2.2
  have h0 : ∫ φ : Field, φ y ∂cutLawTop ε g lam R 0 = 0 := lattice_mean_zero hε hgb hR y
  rw [h0, sub_zero, Finset.sum_singleton] at h2
  refine h2.trans_eq (tsum_congr fun z => ?_)
  rw [ENNReal.ofReal_one, one_mul, Pi.zero_apply, sub_zero, lattice_even hε hgb hR, abs_mul, abs_of_nonneg (lattice_nonneg hε hgb hR _), ENNReal.ofReal_mul (lattice_nonneg hε hgb hR _)]

/-- The differences of a source are sources. -/
private theorem isSource_gdiffs {h : Field} (hh : IsSource h) (dirs : List (Fin 3)) : IsSource (gdiffs (fun k => Pi.single k 1) dirs h) := by
  induction dirs with
  | nil => exact hh
  | cons k dirs ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨3 * |a|, fun x => ?_⟩
    have h0 : 0 ≤ siteNorm x := norm_nonneg _
    have h1 : siteNorm (Pi.single k 1) = 1 := by
      rw [siteNorm_eq, Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
      simp
    have h2 := Sources.siteNorm_add_le x (Pi.single k 1)
    rw [h1] at h2
    have h3 := ha (x + Pi.single k 1)
    have h4 := ha x
    rw [pow_one] at h3 h4 ⊢
    have h5 : a * (1 + siteNorm (x + Pi.single k 1)) ≤ |a| * (2 + siteNorm x) := by
      have h6 : 0 ≤ siteNorm (x + Pi.single k 1) := norm_nonneg _
      exact mul_le_mul (le_abs_self a) (by linarith) (by linarith) (abs_nonneg a)
    have h7 : a * (1 + siteNorm x) ≤ |a| * (1 + siteNorm x) := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
    rw [gdiffs_cons]
    have h8 := abs_sub (gdiffs (fun k => Pi.single k 1) dirs h (x + Pi.single k 1)) (gdiffs (fun k => Pi.single k 1) dirs h x)
    have h9 := mul_nonneg (abs_nonneg a) h0
    linarith

/-- A function with a finite amplitude is a source. -/
private theorem isSource_of_amp {r : ℝ} (hr : 1 ≤ r) {h : Field} (hh : amp ε r (fun z => ‖siteToSpace z - 0‖) h < ⊤) : IsSource h := by
  have hr0 : 0 < r := by linarith
  have hT : 0 < r ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hr0 _
  refine ⟨(r ^ ((3 + alphaExp ε) / 2))⁻¹ * (amp ε r (fun z => ‖siteToSpace z - 0‖) h).toReal, fun z => ?_⟩
  have h1 := (ENNReal.ofReal_le_iff_le_toReal hh.ne).1 (le_iSup (fun z => ENNReal.ofReal (r ^ ((3 + alphaExp ε) / 2) * |h z| / (1 + ‖siteToSpace z - 0‖ / r))) z)
  have h0 : 0 ≤ siteNorm z := norm_nonneg _
  have e : ‖siteToSpace z - 0‖ = siteNorm z := by rw [sub_zero, siteNorm]
  rw [e, div_le_iff₀ (by positivity)] at h1
  have h2 : siteNorm z / r ≤ siteNorm z := div_le_self h0 hr
  rw [pow_one, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hT, mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg)

end ObsSize

open ObsSize in
/-- **Lemma 9.9, The size of the observation, on `ℤ³`** (`Phi44Eps.ObservationSize.partLattice.Stmt`, `l.src.size`, line 3033). -/
theorem observationSizeLattice : Phi44Eps.ObservationSize.partLattice.Stmt := by
  obtain ⟨c, W, D, hb⟩ := exists_latticeBounds
  obtain ⟨K, hK, hball⟩ := exists_ball_le
  have hB : (46656 : ℝ) ≤ 46656 + 8 * D 0 := by linarith [hb.const_nonneg 0]
  intro C₁
  refine ⟨fluctConst K D C₁, sizeConst K c W D C₁, fun ε g lam hε hε1 hgb hlam hG => ?_⟩
  rw [← cutLawTop_top] at hG
  refine ⟨fun r R h hr hrR hh hw Ω _ P φ H hC => ?_, fun r hr Ω _ P φ H hC => ?_⟩
  · have hR0 : 0 < R := by linarith
    have hR : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR0
    have hadm : AdmissibleSource ε g lam (ENNReal.ofReal R) h := by
      obtain ⟨a, ha⟩ := hh
      refine .inr ⟨ENNReal.ofReal_lt_top, ?_, a, 1, ha⟩
      rw [chiTop_ofReal ε g lam hR0]
      exact LatticeChain.cutSusceptibility_lt_top ⟨hε, hε1⟩ hgb hlam hR0
    obtain ⟨κ, ζ, hκ, hO⟩ := lattice_observation ⟨hε, hε1⟩ hgb hR hadm hC ((mem_chainLengths_ofReal hR0).2 ⟨by linarith, hrR.le⟩)
    have hκR := hκ ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hR0.le] at hκR
    rw [← cutLawTop_ofReal ε g lam hR0] at hw
    have hbd (x : Space) (dirs : List (Fin 3)) : BddAbove (Set.range fun z : Site => R ^ ((3 + alphaExp ε) / 2) * |R ^ dirs.length * gdiffs (fun k => Pi.single k 1) dirs h z| / (1 + ‖siteToSpace z - x‖ / R)) := by
      refine IsSource.bddAbove ?_ ε hR0 x
      obtain ⟨a, ha⟩ := isSource_gdiffs hh dirs
      refine ⟨R ^ dirs.length * a, fun z => ?_⟩
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ dirs.length), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha z) (by positivity)
    have hS (x : Space) := size_cut (ρ' := fun z : Site => ‖siteToSpace z - x‖) hb hε hr trivial hK.le (hball hb hε hε1 hG hr trivial) hO hrR.le hκR (lattice_nonneg ⟨hε, hε1⟩ hgb hR) hw
      (lattice_mean ⟨hε, hε1⟩ hgb hR hadm) (latticeView x hr hB) fun dirs _ => hbd x dirs
    have hF := (hS 0).1
    rw [show r ^ 2 / 4 = (r / 2) ^ 2 by ring] at hF
    exact ⟨(hS 0).2.1.mono fun ω hω => isSource_of_amp hr hω, hF, fun x m _ => (hS x).2.2 m⟩
  · obtain ⟨κ, ζ, -, hO⟩ := lattice_observation ⟨hε, hε1⟩ hgb ENNReal.zero_lt_top (admissible_zero ⊤) hC (mem_chainLengths_top.2 (by linarith))
    obtain ⟨hF, hS⟩ := size_top hb hr trivial hK.le (hball hb hε hε1 hG hr trivial) hO (lattice_mean_zero ⟨hε, hε1⟩ hgb ENNReal.zero_lt_top)
    rw [show r ^ 2 / 4 = (r / 2) ^ 2 by ring] at hF
    exact ⟨(hS _ (latticeView 0 hr hB)).1.mono fun ω hω => isSource_of_amp hr hω, hF, fun x m _ => (hS _ (latticeView x hr hB)).2 m⟩

end Phi44Eps.Proofs
