module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Proofs.S9.PathPosed.Volterra
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.Influence
import Phi44Eps.Proofs.S5.GrowingSource.Lattice
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Interaction.Pointwise
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S9.PathPosed.FreeMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The mean of the spins as a function of the length and of the source

`IsMeanFamily` collects what the backward path needs of `m_u(h) = E_{u,h}[φ]` and `G_u(h)` for `u` in a compact interval and sources of at most linear growth: `m_u(0) = 0`; the bounds of Lemma 5.5(ii) by one kernel `G` with a first
moment, which is the two-point function at the largest length, since it increases with the length; the derivative of `m_u` in the source; and measurability in `u` along a path. The last one holds because the means are limits of means in
boxes, which are continuous in `u`. (`paper/phi44eps.tex`, lines 915–921, 1058–1060, 3188.)
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PathPosed

/-- The weight `1 + |x|` on `ℤ³`. -/
@[expose] noncomputable def siteWeight (x : Site) : ℝ := 1 + siteNorm x

theorem siteWeight_pos (x : Site) : 0 < siteWeight x := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)

/-- The properties of the means `m` and the covariances `c` on the interval `[a,b]`, with the majorant `G`. -/
structure IsMeanFamily (a b : ℝ) (G : Site → ℝ≥0∞) (m : ℝ → Field → Site → ℝ) (c : ℝ → Field → Site → Site → ℝ) : Prop where
  mass : ∃ K : ℝ, 0 < K ∧ ∑' y, G y * ENNReal.ofReal (siteWeight y) ≤ ENNReal.ofReal K
  zero : ∀ u ∈ Set.Icc a b, ∀ z, m u 0 z = 0
  lip : ∀ u ∈ Set.Icc a b, ∀ h h', Grows siteWeight h → Grows siteWeight h' → ∀ z,
    ENNReal.ofReal |m u h z - m u h' z| ≤ ∑' y, G (y - z) * ENNReal.ofReal |h y - h' y|
  cov : ∀ u ∈ Set.Icc a b, ∀ h, Grows siteWeight h → ∀ z y, ENNReal.ofReal |c u h z y| ≤ G (y - z)
  deriv : ∀ u ∈ Set.Icc a b, ∀ h v, Grows siteWeight h → Grows siteWeight v → ∀ z, HasDerivAt (fun t : ℝ => m u (h + t • v) z) (∑' y, c u h z y * v y) 0
  meas_mean : ∀ U, Regular siteWeight a b U → ∀ z, AEStronglyMeasurable (fun u => m u (U u) z) (volume.restrict (Set.Icc a b))
  meas_cov : ∀ U, Regular siteWeight a b U → ∀ z y, AEStronglyMeasurable (fun u => c u (U u) z y) (volume.restrict (Set.Icc a b))

open GrowingSource

/-! ### The laws of the paper -/

private theorem cutKernelTop_ofReal (ε : ℝ) {R : ℝ} (hR : 0 < R) : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by
  simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]

/-- **The means of the laws `E_{Nu,h}`, `u ∈ [a,b]`.** -/
theorem exists_isMeanFamily {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam : ℝ} (hgb : IsFerroParam g (-lam)) {N a b : ℝ} (hN : 0 < N) (ha : 0 < a) (hab : a ≤ b)
    (hχ : ∀ u ∈ Set.Icc a b, cutSusceptibility ε g lam (N * u) < ⊤) :
    ∃ G, IsMeanFamily a b G (fun u h => fieldMean (cutLaw ε g lam (N * u) h)) fun u h => fieldCov (cutLaw ε g lam (N * u) h) := by
  let J : ℝ → Site → ℝ := fun u => interactionKernel ε lam (cutKernel ε (N * u))
  have hNu {u : ℝ} (hu : u ∈ Set.Icc a b) : 0 < N * u := mul_pos hN (ha.trans_le hu.1)
  have hJ {u : ℝ} (hu : u ∈ Set.Icc a b) : IsInteractionKernel (J u) := by
    have h := Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 (hNu hu))
    rwa [cutKernelTop_ofReal ε (hNu hu)] at h
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hJb {u : ℝ} (hu : u ∈ Set.Icc a b) (x : Site) : J u x ≤ J b x := by
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]
    · have h1 := (interactionIncreases ε hε lam).2.1 (ENNReal.ofReal (N * u)) (ENNReal.ofReal (N * b)) (ENNReal.ofReal_pos.2 (hNu hu))
        ((ENNReal.ofReal_lt_ofReal_iff (hNu hb)).2 (mul_lt_mul_of_pos_left h hN)) x
      rw [cutInteraction, cutInteraction, cutKernelTop_ofReal ε (hNu hu), cutKernelTop_ofReal ε (hNu hb)] at h1
      exact h1.le
  have hExists {u : ℝ} (hu : u ∈ Set.Icc a b) {h : Field} (hh : Grows siteWeight h) : FreeStateExists g (-lam) (J u) h := by
    obtain ⟨A, hA⟩ := hh
    exact (freeStateGrowingSource ε g lam (N * u) hε.1 hε.2 hgb.1 (fun hg => by linarith [hgb.2 hg]) (hNu hu) (hχ u hu) h ⟨A, 1, fun x => by simpa [siteWeight] using hA x⟩).2.1
  have hG0 {u : ℝ} (hu : u ∈ Set.Icc a b) (z y : Site) : 0 ≤ pairMoment (freeState g (-lam) (J u) 0) z y := Sources.pairMoment_freeState_nonneg hgb (hJ hu) z y
  have hGb {u : ℝ} (hu : u ∈ Set.Icc a b) (z y : Site) : pairMoment (freeState g (-lam) (J u) 0) z y ≤ twoPoint (freeState g (-lam) (J b) 0) (y - z) := by
    have h := ((freeLawsIncrease g (-lam) (-lam) (J u) (J b) hgb (hJ hu) (hJ hb) le_rfl (hJb hu)).1 2 ![z, y]).2.2
    rw [spinMoment_pair, spinMoment_pair] at h
    exact h.trans_eq (Sources.pairMoment_freeState_eq hgb (hJ hb) z y)
  have hmass : Summable fun x => twoPoint (freeState g (-lam) (J b) 0) x * siteWeight x := by
    have h := Sources.summable_twoPoint_mul_pow hgb (hJ hb) (hχ b hb) (Sources.summable_interactionKernel_mul_pow hε lam (hNu hb) 1)
    simpa only [pow_one, siteWeight] using h
  have hG0' (x : Site) : 0 ≤ twoPoint (freeState g (-lam) (J b) 0) x := hG0 hb 0 x
  have hmassz {v : Field} (hv : Grows siteWeight v) {u : ℝ} (hu : u ∈ Set.Icc a b) (z : Site) : Summable fun y => pairMoment (freeState g (-lam) (J u) 0) z y * |v y| := by
    obtain ⟨A, hA⟩ := hv
    refine Summable.of_nonneg_of_le (fun y => mul_nonneg (hG0 hu z y) (abs_nonneg _)) (fun y => ?_) (((Equiv.subRight z).summable_iff.2 hmass).mul_left (|A| * siteWeight z))
    have h1 : siteWeight y ≤ siteWeight z * siteWeight (y - z) := by
      have h := Sources.pow_weight_add_le zero_le_one 1 z (y - z)
      rw [add_sub_cancel] at h
      simpa only [siteWeight, pow_one, one_mul] using h
    calc _ ≤ twoPoint (freeState g (-lam) (J b) 0) (y - z) * (|A| * (siteWeight z * siteWeight (y - z))) := by
          refine mul_le_mul (hGb hu z y) ((hA y).trans (mul_le_mul (le_abs_self A) h1 (siteWeight_pos y).le (abs_nonneg A))) (abs_nonneg _) (hG0' _)
      _ = _ := by
          simp only [Function.comp_apply, Equiv.subRight_apply]
          ring
  have hadd {h v : Field} (hh : Grows siteWeight h) (hv : Grows siteWeight v) (t : ℝ) : Grows siteWeight (h + t • v) := by
    obtain ⟨A, hA⟩ := hh
    obtain ⟨B, hB⟩ := hv
    refine ⟨A + |t| * B, fun x => ?_⟩
    rw [add_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add (hA x) ?_)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)
  have hbox (F : Field → ℝ) (hF : IsLocal F) (U : ℝ → Field) (hU : Regular siteWeight a b U) :
      AEStronglyMeasurable (fun u => ∫ φ, F φ ∂freeState g (-lam) (J u) (U u)) (volume.restrict (Set.Icc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) u => ∫ φ, F φ ∂boxLaw g (-lam) (J u) (box n) (U u)) (fun n => ?_)
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => hF.tendsto_integral (hExists hu (hU.grows hu)).2))
    refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Icc
    refine tendsto_integral_boxLaw hgb (fun x => ?_) (fun x => hU.continuousOn x u hu) (box n) hF
    have h1 : ContinuousOn (fun u => cutKernelTop ε (ENNReal.ofReal (N * u)) x) (Set.Icc a b) :=
      (Interaction.continuousOn_cutKernelTop x).comp (f := fun u : ℝ => (ε, ENNReal.ofReal (N * u)))
        (continuousOn_const.prodMk (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn)
        fun u hu => ⟨hε, ENNReal.ofReal_pos.2 (hNu hu)⟩
    have h2 : ContinuousOn (fun u => J u x) (Set.Icc a b) :=
      (continuousOn_const.add (h1.congr fun u hu => (congrFun (cutKernelTop_ofReal ε (hNu hu)) x).symm)).neg
    exact h2 u hu
  refine ⟨fun x => ENNReal.ofReal (twoPoint (freeState g (-lam) (J b) 0) x), ⟨?_, fun u hu z => fieldMean_zero hgb (hJ hu) z, fun u hu h h' hh hh' z => ?_,
    fun u hu h hh z y => ?_, fun u hu h v hh hv z => ?_, fun U hU z => hbox _ (isLocal_apply z) U hU, fun U hU z y => ?_⟩⟩
  · refine ⟨∑' x, twoPoint (freeState g (-lam) (J b) 0) x * siteWeight x + 1, ?_, ?_⟩
    · have : 0 ≤ ∑' x, twoPoint (freeState g (-lam) (J b) 0) x * siteWeight x := tsum_nonneg fun x => mul_nonneg (hG0' x) (siteWeight_pos x).le
      linarith
    · simp only [← ENNReal.ofReal_mul (hG0' _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hG0' x) (siteWeight_pos x).le) hmass]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h1 := ofReal_abs_integral_sub_le hgb (hJ hu) (hExists hu hh) (hExists hu hh') (s := {z}) (F := fun φ => φ z) (l := 1) fun φ φ' => by simp
    rw [sum_singleton] at h1
    refine h1.trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [Pi.one_apply, ENNReal.ofReal_one, one_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hGb hu z y)) _
  · have h1 := freeState_covarianceDominated hgb (hJ hu) (hExists hu hh) z y
    refine ENNReal.ofReal_le_ofReal ?_
    change |fieldCov (freeState g (-lam) (J u) h) z y| ≤ _
    rw [abs_of_nonneg h1.1]
    exact h1.2.trans (hGb hu z y)
  · refine hasDerivAt_freeMean hgb (hJ hu) (fun t => hExists hu (hadd hh hv t)) z (hmassz hv hu z) fun y => continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨A, hA⟩ := hh
    obtain ⟨B, hB⟩ := hv
    have hgr (s : ℝ) (hs : |s| ≤ |t| + 1) : HasGrowth (A + (|t| + 1) * |B|) 1 (h + s • v) := fun x => by
      rw [pow_one, add_mul, mul_assoc]
      refine (abs_add_le _ _).trans (add_le_add (hA x) ?_)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul hs ((hB x).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (siteWeight_pos x).le)) (abs_nonneg _) (by positivity)
    have hev : ∀ᶠ s in 𝓝 t, |s| ≤ |t| + 1 := (continuous_abs.tendsto t).eventually (Iic_mem_nhds (by linarith))
    have hR := ENNReal.ofReal_pos.2 (hNu hu)
    have key := (sourceContinuous ε hε g lam (ENNReal.ofReal (N * u)) hgb hR ENNReal.ofReal_lt_top (by rw [chiTop_ofReal ε g lam (hNu hu)]; exact hχ u hu) ℝ (𝓝 t)
      (fun s => h + s • v) (h + t • v) _ 1 (hev.mono hgr) (hgr t (by linarith)) fun x => by
        exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto t : Tendsto (fun s : ℝ => h x + s * v x) (𝓝 t) (𝓝 (h x + t * v x)))).2
    simp only [cutLawTop_ofReal ε g lam (hNu hu)] at key
    have hE (s : ℝ) := Sources.hasExpMoments_freeState (hExists hu (hadd ⟨A, hA⟩ ⟨B, hB⟩ s))
    exact (isLocal_apply z).tendsto_covariance (isLocal_apply y) hE (hE t) key
  · refine AEStronglyMeasurable.congr (f := fun u => ∫ φ, φ z * φ y ∂freeState g (-lam) (J u) (U u) -
      (∫ φ, φ z ∂freeState g (-lam) (J u) (U u)) * ∫ φ, φ y ∂freeState g (-lam) (J u) (U u))
      ((hbox _ ((isLocal_apply z).mul (isLocal_apply y)) U hU).sub ((hbox _ (isLocal_apply z) U hU).mul (hbox _ (isLocal_apply y) U hU)))
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => ?_))
    exact (fieldCov_eq (Sources.hasExpMoments_freeState (hExists hu (hU.grows hu))) z y).symm

end Phi44Eps.Proofs.PathPosed
