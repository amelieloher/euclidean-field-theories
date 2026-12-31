module

public import SigmaModel.Proofs.Del.DiskChange.Microscopic
public import SigmaModel.Proofs.Del.DiskChange.Deep
import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum

/-!
# Assembly of p.del.disk
p.del.disk for the levels i < k: the geometry and the test at level zero.
P2:L4400-4411, L4529-4532.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

/-- The mean under the reverse law of the initial histories is the initial test. -/
theorem reverse_initial (hN : HistoryNormalisation.Stmt) {R : ℕ} [NeZero R]
    [LinearOrder (InitialLabel R)] (hR : 3 ≤ R) (d : NoNoise R 3 (InitialLabel R)) {t : Tests}
    {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath)
    (hRP : RuleProperties d C P c₀ cPath) (hRS : RuleSmooth d C P) (hIS : InitialStep d t)
    {f : Spins R 3 → ℂ} (hf1 : Measurable f)
    (hf2 : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) (q : Spins R 3) :
    ((∫ x, (f x).re ∂(d.weights ∅).reverse (spinState q) : ℝ) : ℂ) +
      Complex.I*((∫ x, (f x).im ∂(d.weights ∅).reverse (spinState q) : ℝ) : ℂ) =
        initialTest d f q := by
  obtain ⟨K₀,hK₀s,hK₀,hund,hprob⟩ := history_kernel hN hR d hC hc hcP hRP hRS
  obtain ⟨M,hM0,hM⟩ := bounded_smooth hf2
  have h1 : spinState q ∈ d.chart := by rw [hIS.2.2.1]; trivial
  have hp := hprob _ h1
  have hu : Measurable fun γ : d.Collection => (Collection.undo γ (spinState q)).1 :=
    hund.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun γ => f (Collection.undo γ (spinState q)).1)
      (d.π ∅ (spinState q)) :=
    Integrable.of_bound (hf1.comp hu).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun γ => hM _)
  have hre : ∫ x, (f x).re ∂(d.weights ∅).reverse (spinState q) =
      ∫ γ, (f (Collection.undo γ (spinState q)).1).re ∂d.π ∅ (spinState q) :=
    integral_map hu.aemeasurable (Complex.measurable_re.comp hf1).aestronglyMeasurable
  have him : ∫ x, (f x).im ∂(d.weights ∅).reverse (spinState q) =
      ∫ γ, (f (Collection.undo γ (spinState q)).1).im ∂d.π ∅ (spinState q) :=
    integral_map hu.aemeasurable (Complex.measurable_im.comp hf1).aestronglyMeasurable
  rw [hre,him,mul_comm]
  exact integral_re_add_im hi

/-- A pair cost depends on the test only almost everywhere. -/
theorem pairCost_congr {R : ℕ} [NeZero R] {t : Tests} {b : ℝ} {U : Spins R 3 → ℝ}
    {F G : Spins R 3 → ℂ} (h : ∀ q ∈ chart t.τ, F q = G q) {E E' : Finset (Site R R)}
    {ν : Measure (Spins R 3 × Spins R 3)} (h1 : ν.map Prod.fst ≤ omittedLaw t b U E)
    (h2 : ν.map Prod.snd ≤ omittedLaw t b U E') : pairCost F ν = pairCost G ν := by
  unfold pairCost
  refine lintegral_congr_ae ?_
  have a1 := ae_of_ae_map measurable_fst.aemeasurable (ae_mono h1 (omitted_support b U E))
  have a2 := ae_of_ae_map measurable_snd.aemeasurable (ae_mono h2 (omitted_support b U E'))
  filter_upwards [a1,a2] with z hz1 hz2
  rw [h _ hz1.1,h _ hz2.1]

/-- Exponential weights about distinct centres have a bounded sum. -/
theorem weight_overlap {R : ℕ} [NeZero R] {Y : Type*} [Fintype Y] (o : Y → Site R R)
    (ho : Function.Injective o) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (E : Site R R → ℝ≥0∞) :
    ∑ y, ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist (o y) x))*E x ≤
      ENNReal.ofReal ((4/v)^2)*∑ x, E x := by
  classical
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ y, Real.exp (-v*siteDist (o y) x)
      = ∑ z ∈ Finset.univ.image o, Real.exp (-v*siteDist x z) := by
        rw [Finset.sum_image fun a _ b _ h => ho h]
        exact Finset.sum_congr rfl fun y _ => by rw [siteDist_comm']
    _ ≤ ∑ z, Real.exp (-v*siteDist x z) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
    _ ≤ _ := CompactBondWeightSum.sum_exp_siteDist_le hv hv1 x

theorem reverseWidth_le {X : Type*} {C₀ e a : ℝ} (hC : 0 < C₀) (he : 0 < e) (ha : 0 < a)
    (A : Finset X) {n : ℕ} (h : A.card ≤ n) :
    reverseWidth C₀ e a A ≤ Nat.ceil (C₀*(1+Real.log ((2+(n:ℝ))/(e*a)))) := by
  unfold reverseWidth
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ hC.le)
  have h1 : (A.card:ℝ) ≤ n := by exact_mod_cast h
  have h2 : 0 < e*a := mul_pos he ha
  refine add_le_add le_rfl (Real.log_le_log (by positivity) ?_)
  gcongr

end SigmaModel.DelDiskChange
