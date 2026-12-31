module

public import SigmaModel.Defs.Lift.Square
public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm

/-! The weighted offset contraction estimate in L4125–L4128. -/

public section

open MeasureTheory
open scoped ENNReal NNReal
namespace SigmaModel.LiftMomentDerivativeAux

open Bg
open Classical
noncomputable section

variable {Ω G I : Type} [MeasurableSpace Ω] [Fintype G] [Fintype I]

private theorem maxNorm_le {μ : Measure Ω} {p : ℝ} (f : G → Ω → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ x, lpNorm (f x) (ENNReal.ofReal p) μ ≤ b) :
    MixedNorm.maxNorm μ p f ≤ b := by
  unfold MixedNorm.maxNorm
  have he : (Finset.univ.sup fun x => (lpNorm (f x) (ENNReal.ofReal p) μ).toNNReal) ≤
      b.toNNReal := Finset.sup_le fun x _ => Real.toNNReal_le_toNNReal (h x)
  exact (NNReal.coe_le_coe.mpr he).trans_eq (Real.coe_toNNReal b hb)

/-- A bounded measurable multiplier preserves the moment budget of a scalar coefficient. -/
theorem bounded_multiplier {μ : Measure Ω} {q : ℝ≥0∞} {f c : Ω → ℝ}
    (hf : MemLp f q μ) (hc : Measurable c) (hb : ∀ ω, |c ω| ≤ 1) :
    MemLp (fun ω => f ω * c ω) q μ ∧
      lpNorm (fun ω => f ω * c ω) q μ ≤ lpNorm f q μ := by
  have hm := hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hle (ω : Ω) : ‖f ω * c ω‖ ≤ ‖f ω‖ := by
    rw [norm_mul, Real.norm_eq_abs (c ω)]
    simpa using mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg (f ω))
  have hnorm := eLpNorm_mono hm hle (p := q) (μ := μ)
  refine ⟨?_, ENNReal.toReal_mono hf.eLpNorm_ne_top hnorm⟩
  exact hnorm.trans_lt hf.eLpNorm_lt_top

private theorem contraction_at_offset (μ : Measure Ω) (p r D B : ℝ)
    (hp : 1 ≤ p) (hr : 0 ≤ r) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (M c g h : G → Ω → ℝ)
    (hM : ∀ y, MemLp (M y) (ENNReal.ofReal (2 * p)) μ)
    (hMb : ∀ y, lpNorm (M y) (ENNReal.ofReal (2 * p)) μ ≤ B)
    (hc : ∀ y, Measurable (c y)) (hcb : ∀ y ω, |c y ω| ≤ 1)
    (hg : ∀ y, MemLp (g y) (ENNReal.ofReal (4 * p)) μ)
    (hh : ∀ y, MemLp (h y) (ENNReal.ofReal (4 * p)) μ)
    (hgb : MixedNorm.squareNorm μ (4 * p) g ≤ 2 * r * D)
    (hhb : MixedNorm.squareNorm μ (4 * p) h ≤ 2 * r * D) :
    MemLp (fun ω => ∑ y, (M y ω * c y ω) * g y ω * h y ω)
      (ENNReal.ofReal p) μ ∧
      lpNorm (fun ω => ∑ y, (M y ω * c y ω) * g y ω * h y ω)
        (ENNReal.ofReal p) μ ≤ 4 * ((1 + r)^2 * B) * D^2 := by
  let f := fun y ω => M y ω * c y ω
  have hf (y : G) := bounded_multiplier (hM y) (hc y) (hcb y)
  have hmax : MixedNorm.maxNorm μ (2 * p) f ≤ B :=
    maxNorm_le f B hB fun y => (hf y).2.trans (hMb y)
  have hs := MixedNorm.proof.2.2.2.2.2.1 Ω G μ p f g h hp (fun y => (hf y).1) hg hh
  refine ⟨hs.1, hs.2.trans ?_⟩
  calc
    _ ≤ B * (2 * r * D) * (2 * r * D) := by
      gcongr <;> exact Real.sqrt_nonneg _
    _ ≤ _ := by
      have hh : r^2 ≤ (1 + r)^2 := by nlinarith
      calc
        _ = 4 * (r^2 * B) * D^2 := by ring
        _ ≤ _ := by gcongr

/-- Sum over offsets with the same weighted tensor budget as in L4098. -/
theorem weighted_contraction (μ : Measure Ω) (p T D : ℝ)
    (hp : 1 ≤ p) (hT : 0 ≤ T) (hD : 0 ≤ D) (r : I → ℝ) (hr : ∀ z, 0 ≤ r z)
    (M c g h : I → G → Ω → ℝ)
    (hM : ∀ z y, MemLp (M z y) (ENNReal.ofReal (2 * p)) μ)
    (hc : ∀ z y, Measurable (c z y)) (hcb : ∀ z y ω, |c z y ω| ≤ 1)
    (hg : ∀ z y, MemLp (g z y) (ENNReal.ofReal (4 * p)) μ)
    (hh : ∀ z y, MemLp (h z y) (ENNReal.ofReal (4 * p)) μ)
    (hgb : ∀ z, MixedNorm.squareNorm μ (4 * p) (g z) ≤ 2 * r z * D)
    (hhb : ∀ z, MixedNorm.squareNorm μ (4 * p) (h z) ≤ 2 * r z * D)
    (hoff : (∑ z, ENNReal.ofReal ((1 + r z)^2) *
      ⨆ y, eLpNorm (M z y) (ENNReal.ofReal (2 * p)) μ) ≤ ENNReal.ofReal T) :
    let F := fun ω => ∑ z, ∑ y, M z y ω * c z y ω * g z y ω * h z y ω
    MemLp F (ENNReal.ofReal p) μ ∧
      eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (4 * T * D^2) := by
  let B (z : I) := ⨆ y, eLpNorm (M z y) (ENNReal.ofReal (2 * p)) μ
  have hBtop (z : I) : B z ≠ ∞ := by
    have hw : 1 ≤ ENNReal.ofReal ((1 + r z)^2) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      nlinarith [hr z]
    have hz : ENNReal.ofReal ((1 + r z)^2) * B z ≤ ENNReal.ofReal T :=
      (Finset.single_le_sum (f := fun z => ENNReal.ofReal ((1 + r z)^2) * B z)
        (fun _ _ => bot_le) (Finset.mem_univ z)).trans hoff
    have hb : B z ≤ ENNReal.ofReal ((1 + r z)^2) * B z := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (zero_le : 0 ≤ B z)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb.trans hz)
  have hMb (z : I) (y : G) : lpNorm (M z y) (ENNReal.ofReal (2 * p)) μ ≤ (B z).toReal :=
    ENNReal.toReal_mono (hBtop z) (le_iSup (fun y => eLpNorm (M z y) _ μ) y)
  have hsum : ∑ z, (1 + r z)^2 * (B z).toReal ≤ T := by
    have he : ENNReal.ofReal (∑ z, (1 + r z)^2 * (B z).toReal) =
        ∑ z, ENNReal.ofReal ((1 + r z)^2) * B z := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply Finset.sum_congr rfl
      intro z _
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (hBtop z)]
    exact (ENNReal.ofReal_le_ofReal_iff hT).mp (he.trans_le hoff)
  let f := fun z ω => ∑ y, M z y ω * c z y ω * g z y ω * h z y ω
  have hf (z : I) := contraction_at_offset μ p (r z) D (B z).toReal hp (hr z) hD
    ENNReal.toReal_nonneg (M z) (c z) (g z) (h z)
    (hM z) (hMb z) (hc z) (hcb z) (hg z) (hh z) (hgb z) (hhb z)
  have he : (fun ω => ∑ z, f z ω) = ∑ z, f z := by
    funext ω
    rw [Finset.sum_apply]
  have hF : MemLp (∑ z, f z) (ENNReal.ofReal p) μ := by
    rw [← he]
    exact memLp_finsetSum Finset.univ fun z _ => (hf z).1
  dsimp only
  change MemLp (fun ω => ∑ z, f z ω) _ μ ∧ eLpNorm (fun ω => ∑ z, f z ω) _ μ ≤ _
  rw [he]
  refine ⟨hF, ?_⟩
  rw [← ofReal_lpNorm hF]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ z, lpNorm (f z) (ENNReal.ofReal p) μ :=
      lpNorm_sum_le (fun z _ => (hf z).1) (by simpa using hp)
    _ ≤ ∑ z, 4 * ((1 + r z)^2 * (B z).toReal) * D^2 :=
      Finset.sum_le_sum fun z _ => (hf z).2
    _ = 4 * (∑ z, (1 + r z)^2 * (B z).toReal) * D^2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by gcongr

end
end SigmaModel.LiftMomentDerivativeAux
