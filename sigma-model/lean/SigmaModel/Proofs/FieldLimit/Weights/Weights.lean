module

public import SigmaModel.Proofs.FieldLimit.Weights.Localization
public import SigmaModel.Proofs.FieldLimit.Weights.Cells
public import SigmaModel.Proofs.Bg.Lattice.Cell.Jensen
public import SigmaModel.Proofs.Bg.Lattice.Cell.SmoothTranslationVariation

/-! FieldWeights at L7942–L7946, using cell Jensen and translation variation. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
namespace FieldWeights

private theorem step_norm {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    ‖s • (WithLp.toLp 2 (fun k => (Bg.latticeStep i k : ℝ)) : E2)‖ = s := by
  have he : (WithLp.toLp 2 (fun k => (Bg.latticeStep i k : ℝ)) : E2) =
      EuclideanSpace.single i 1 := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [Bg.latticeStep]
    · simp [Bg.latticeStep, hk]
  rw [he, norm_smul, PiLp.norm_single, norm_one, Real.norm_eq_abs, abs_of_nonneg hs, mul_one]

private theorem root_mass_bound {f : E2 → ℝ} (hf : MemLp f 2 volume)
    {s : ℝ} (hs : 0 < s) {D : ℝ} (hD : 0 ≤ D) (hb : (∫ x, |f x| ^ 2) ≤ D ^ 2) :
    Real.sqrt (∑' z, Bg.cellMass f 0 s z ^ 2) ≤ s * D := by
  have hj := (Bg.CellJensen.proof f hf 0 s hs).2.2
  apply (Real.sqrt_le_left (mul_nonneg hs.le hD)).2
  calc
    _ ≤ s ^ 2 * ∫ x, |f x| ^ 2 := hj
    _ ≤ s ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hb (sq_nonneg s)
    _ = _ := by ring

private theorem moment_bounds {g : E2 → ℝ} (hg : ContDiff ℝ 1 g)
    (hj : fieldJet 1 g < ⊤) :
    let D := (fieldJet 1 g).toReal
    let I : ℝ := ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹
    Integrable g ∧ MemLp g 2 volume ∧ Integrable (fderiv ℝ g) ∧
      MemLp (fderiv ℝ g) 2 volume ∧
      (∫ x, |g x|) ≤ D * I ∧ (∫ x, ‖fderiv ℝ g x‖) ≤ D * I ∧
      (∫ x, |g x| ^ 2) ≤ D ^ 2 * I ∧ (∫ x, ‖fderiv ℝ g x‖ ^ 2) ≤ D ^ 2 * I := by
  have hv (x : E2) : (1 + ‖x‖) ^ 8 * ‖g x‖ ≤ (fieldJet 1 g).toReal := by
    simpa only [norm_iteratedFDeriv_zero] using fieldJet_pointwise (Nat.zero_le 1) hj x
  have hd (x : E2) : (1 + ‖x‖) ^ 8 * ‖fderiv ℝ g x‖ ≤ (fieldJet 1 g).toReal := by
    simpa only [norm_iteratedFDeriv_one] using fieldJet_pointwise (le_refl 1) hj x
  obtain ⟨hi, hi'⟩ := fieldDecay_integral_bound hg.continuous hv
  obtain ⟨hm, hm'⟩ := fieldDecay_square_bound hg.continuous hv
  have hc := hg.continuous_fderiv one_ne_zero
  obtain ⟨hdi, hdi'⟩ := fieldDecay_integral_bound hc hd
  obtain ⟨hdm, hdm'⟩ := fieldDecay_square_bound hc hd
  exact ⟨hi, hm, hdi, hdm, hi', hdi', hm', hdm'⟩

private theorem difference_bounds {g : E2 → ℝ} (hg : ContDiff ℝ 1 g)
    (hi : Integrable g) (hm : MemLp g 2 volume)
    (hdi : Integrable (fderiv ℝ g)) (hdm : MemLp (fderiv ℝ g) 2 volume)
    {I D : ℝ} (hI : 0 ≤ I) (hD : 0 ≤ D)
    (h1 : (∫ x, ‖fderiv ℝ g x‖) ≤ D * I)
    (h2 : (∫ x, ‖fderiv ℝ g x‖ ^ 2) ≤ D ^ 2 * I)
    {s : ℝ} (hs : 0 < s) (i : Fin 2) :
    let w := Bg.cellMass g 0 s
    (∑' z, |w (z + Bg.latticeStep i) - w z|) ≤ s * D * I ∧
      Real.sqrt (∑' z, (w (z + Bg.latticeStep i) - w z) ^ 2) ≤ s ^ 2 * D * Real.sqrt I := by
  let v : E2 := s • WithLp.toLp 2 (fun k => (Bg.latticeStep i k : ℝ))
  let d : E2 → ℝ := fun x => g (x + v) - g x
  have hv : ‖v‖ = s := step_norm hs.le i
  have hdi' : Integrable d := (hi.comp_add_right v).sub hi
  have hdm' : MemLp d 2 volume :=
    (hm.comp_measurePreserving (measurePreserving_add_right volume v)).sub hm
  have he (z : Lattice) : Bg.cellMass g 0 s (z + Bg.latticeStep i) - Bg.cellMass g 0 s z =
      Bg.cellMass d 0 s z := Bg.Cell.cellMass_difference hi 0 s z _
  have ht := Bg.SmoothTranslationVariation.proof g hg
  have hL1 : (∫ x, |d x|) ≤ s * D * I := by
    calc
      _ ≤ (∫ x, ‖fderiv ℝ g x‖) * s := by simpa only [← hv] using ht.1 hdi v
      _ ≤ _ := by
        rw [mul_comm _ s, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hs.le
  have hL2 : (∫ x, |d x| ^ 2) ≤ (s * D * Real.sqrt I) ^ 2 := by
    calc
      _ ≤ s ^ 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 := by
        simpa only [← hv] using ht.2 hdm v
      _ ≤ s ^ 2 * (D ^ 2 * I) := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hI]; ring
  dsimp only
  simp_rw [he]
  refine ⟨(Bg.Cell.cellMass_tsum_abs_le hdi' 0 hs).trans hL1, ?_⟩
  calc
    _ ≤ s * (s * D * Real.sqrt I) := root_mass_bound hdm' hs (by positivity) hL2
    _ = _ := by ring

end FieldWeights

open FieldWeights in
theorem FieldWeights.proof : FieldWeights.Stmt := by
  intro ζ h hζ hh
  obtain ⟨C, hC, hloc⟩ := FieldLocalization.proof ζ h hζ hh 1
  let I : ℝ := ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  let K := 1 + I + Real.sqrt I
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨8 * K * C, by positivity, fun m hm f hf hj => ?_⟩
  let g := fieldLocalize ζ h m f
  let D := (fieldJet 1 g).toReal
  let s := m⁻¹
  let w := Bg.cellMass g 0 s
  have hm' : 0 < m := by linarith
  have hs : 0 < s := inv_pos.mpr hm'
  have hms : m * s = 1 := mul_inv_cancel₀ hm'.ne'
  obtain ⟨_, hi, hg, hsupport, hmass, _, hjg, _⟩ := hloc m hm f hf hj
  have hjg' : fieldJet 1 g < ⊤ := hjg.trans_lt
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.ne).lt_top
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hDb : D ≤ C * (fieldJet 1 f).toReal := by
    dsimp [D]
    calc
      _ ≤ (ENNReal.ofReal C * fieldJet 1 f).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.ne) hjg
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]
  obtain ⟨_, hl2, hdi, hdm, h1, hd1, h2, hd2⟩ := moment_bounds hg hjg'
  have hf1 : (∑' z, |w z|) ≤ D * I :=
    (Bg.Cell.cellMass_tsum_abs_le hi 0 hs).trans h1
  have hf2 : Real.sqrt (∑' z, w z ^ 2) ≤ s * (D * Real.sqrt I) := by
    apply root_mass_bound hl2 hs (by positivity)
    rw [mul_pow, Real.sq_sqrt hI]
    exact h2
  change (Function.support w).Finite ∧ (∑' z, w z) = ∫ x, f x ∧ _
  refine ⟨Bg.Cell.cellMass_finite_support hsupport 0 hs,
    (Bg.Cell.hasSum_gridIntegral 0 hs hi).tsum_eq.trans hmass, ?_⟩
  change (∑ i : Fin 2, ((∑' z, |w z|) + m * Real.sqrt (∑' z, w z ^ 2) +
    m * (∑' z, |w (z + Bg.latticeStep i) - w z|) +
    m ^ 2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep i) - w z) ^ 2))) ≤ _
  have hsum (i : Fin 2) :
      (∑' z, |w z|) + m * Real.sqrt (∑' z, w z ^ 2) +
      m * (∑' z, |w (z + Bg.latticeStep i) - w z|) +
      m ^ 2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep i) - w z) ^ 2) ≤
      4 * K * D := by
    obtain ⟨hd1', hd2'⟩ := difference_bounds hg hi hl2 hdi hdm hI hD hd1 hd2 hs i
    calc
      _ ≤ D * I + m * (s * (D * Real.sqrt I)) + m * (s * D * I) +
          m ^ 2 * (s ^ 2 * D * Real.sqrt I) := by
        exact add_le_add
          (add_le_add (add_le_add hf1 (mul_le_mul_of_nonneg_left hf2 hm'.le))
            (mul_le_mul_of_nonneg_left hd1' hm'.le))
          (mul_le_mul_of_nonneg_left hd2' (sq_nonneg m))
      _ = 2 * D * I + 2 * D * Real.sqrt I := by
        calc
          _ = D * I + (m * s) * (D * Real.sqrt I) + (m * s) * (D * I) +
              (m * s) ^ 2 * (D * Real.sqrt I) := by ring
          _ = _ := by rw [hms]; ring
      _ ≤ _ := by dsimp [K]; nlinarith [mul_nonneg hD hI,
        mul_nonneg hD (Real.sqrt_nonneg I)]
  calc
    _ ≤ ∑ _i : Fin 2, 4 * K * D := Finset.sum_le_sum fun i _ => hsum i
    _ = 8 * K * D := by simp; ring
    _ ≤ _ := by
      calc
        _ ≤ 8 * K * (C * (fieldJet 1 f).toReal) :=
          mul_le_mul_of_nonneg_left hDb (by positivity)
        _ = _ := by ring

end SigmaModel
