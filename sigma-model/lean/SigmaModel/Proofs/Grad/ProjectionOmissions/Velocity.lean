module

public import SigmaModel.Proofs.Grad.ProjectionOmissions.Site
public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# The site derivative of the projected test (P2:L3581–3585)

A unit coarse velocity at one site has a lifted velocity which decays exponentially from that
site. So the site derivative of the projected test is at most the history block gradients, with
exponential weights in the distance of the block to the site.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad SigmaModel.Stiff
open SigmaModel.HistoryRegularIntegral
open scoped ENNReal NNReal

namespace SigmaModel.GradProjectionOmissions

/-- The lifted velocity of a compact coupling in second norm. -/
private theorem velocity_le {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {w : g.Y → Amb (d+1)}
    {u : EuclidCoords g.X d → EuclidCoords g.X d} {a B c : ℝ}
    {ν : Measure (EuclidCoords g.X d × SpinVelocity g d)}
    (hν : GradCompactCoupling D V E w u a B c ν) (hB : 0 ≤ B) (hc : 0 ≤ c * D.b) (x : g.X) :
    Integrable (fun z => ‖z.2.2 x‖ ^ 2) ν ∧ ∫ z, ‖z.2.2 x‖ ^ 2 ∂ν ≤ (2 * B * D.H a w x) ^ 2 := by
  obtain ⟨hprob, hfst, -, -, hx, -⟩ := hν
  obtain ⟨hv, -, hdiff, hlift, -, h2, h4⟩ := hx x
  have hH : 0 ≤ D.H a w x :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have : IsProbabilityMeasure (euclidLaw D.b (D.W V E)) := by
    rw [← hfst]
    infer_instance
  set l := fun z => liftVelocity D V E w u z x with hl
  have hlm : AEStronglyMeasurable l (ν.map Prod.fst) := hfst.symm ▸ hlift.aestronglyMeasurable
  have hcomp : eLpNorm (l ∘ Prod.fst) 2 ν = eLpNorm l 2 (euclidLaw D.b (D.W V E)) := by
    rw [← hfst, eLpNorm_map_measure hlm measurable_fst.aemeasurable]
  have h24 : eLpNorm l 2 (euclidLaw D.b (D.W V E)) ≤
      eLpNorm l 4 (euclidLaw D.b (D.W V E)) :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have h4' : eLpNorm l 4 (euclidLaw D.b (D.W V E)) ≤ ENNReal.ofReal (B * D.H a w x) := by
    refine (ENNReal.le_ofReal_iff_toReal_le hlift.eLpNorm_ne_top (mul_nonneg hB hH)).mpr ?_
    exact_mod_cast h4
  have h2' : eLpNorm (fun z => z.2.2 x - liftVelocity D V E w u z.1 x) 2 ν ≤
      ENNReal.ofReal (B * D.H a w x) := by
    refine (ENNReal.le_ofReal_iff_toReal_le hdiff.eLpNorm_ne_top (mul_nonneg hB hH)).mpr ?_
    have he : Real.exp (-c * D.b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine (show _ ≤ B * Real.exp (-c * D.b) * D.H a w x by exact_mod_cast h2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB he) hH
  have hsum : eLpNorm (fun z => z.2.2 x) 2 ν ≤ ENNReal.ofReal (2 * B * D.H a w x) := by
    have he : (fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x) =
        (fun z => z.2.2 x - liftVelocity D V E w u z.1 x) + l ∘ Prod.fst := by
      funext z
      simp only [Pi.add_apply, Function.comp_apply, hl, sub_add_cancel]
    rw [he]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [hcomp, show 2 * B * D.H a w x = B * D.H a w x + B * D.H a w x by ring,
      ENNReal.ofReal_add (mul_nonneg hB hH) (mul_nonneg hB hH)]
    exact add_le_add h2' (h24.trans h4')
  refine ⟨hv.integrable_norm_pow two_ne_zero, ?_⟩
  have h := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg two_pos.le hB) hH) hsum
  rw [hv.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have h0 : 0 ≤ ∫ z, ‖z.2.2 x‖ ^ 2 ∂ν := integral_nonneg fun z => sq_nonneg _
  have h3 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h 2
  rwa [← Real.rpow_two, ← Real.rpow_mul h0, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num,
    Real.rpow_one] at h3

/-- The variables of the pair at a coupling whose coarse velocity lives at one site. -/
private theorem pair_velocity_le {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {w : g.Y → Amb (d+1)}
    {u : EuclidCoords g.X d → EuclidCoords g.X d} {a B c : ℝ}
    {ν : Measure (EuclidCoords g.X d × SpinVelocity g d)}
    (hν : GradCompactCoupling D V E w u a B c ν) (hB : 0 ≤ B) (hc : 0 ≤ c * D.b) (o : g.Y)
    (hw : ∀ y, ‖w y‖ ≤ if y = o then 1 else 0) (z : g.X ⊕ g.Y) :
    Integrable (fun p => ‖(Sum.elim p.2.2 w : g.X ⊕ g.Y → Amb (d+1)) z‖ ^ 2) ν ∧
      ∫ p, ‖(Sum.elim p.2.2 w : g.X ⊕ g.Y → Amb (d+1)) z‖ ^ 2 ∂ν ≤
        (4 * B ^ 2 + 1) * Real.exp (-a * siteDist o (blockLabel g z)) ^ 2 := by
  have := hν.1
  cases z with
  | inl x =>
    obtain ⟨hi, hle⟩ := velocity_le hν hB hc x
    refine ⟨hi, hle.trans ?_⟩
    have hH : D.H a w x ≤ Real.exp (-a * siteDist o (g.index x)) := by
      have h : D.H a w x ≤ ∑ y, if y = o then
          Real.exp (-a * siteDist (g.index x) y) else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine (mul_le_mul_of_nonneg_left (hw y) (Real.exp_pos _).le).trans_eq ?_
        rw [mul_ite, mul_one, mul_zero]
      rwa [Finset.sum_ite_eq' Finset.univ o, ite_eq_left (Finset.mem_univ o),
        Bg.PathGeometry.dist_comm] at h
    have hH0 : 0 ≤ D.H a w x :=
      Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    change (2 * B * D.H a w x) ^ 2 ≤
      (4 * B ^ 2 + 1) * Real.exp (-a * siteDist o (g.index x)) ^ 2
    have h := pow_le_pow_left₀ hH0 hH 2
    calc (2 * B * D.H a w x) ^ 2 = 4 * B ^ 2 * D.H a w x ^ 2 := by ring
      _ ≤ 4 * B ^ 2 * Real.exp (-a * siteDist o (g.index x)) ^ 2 :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  | inr y =>
    refine ⟨integrable_const (‖w y‖ ^ 2), ?_⟩
    change ∫ _, ‖w y‖ ^ 2 ∂ν ≤ (4 * B ^ 2 + 1) * Real.exp (-a * siteDist o y) ^ 2
    rw [integral_const, probReal_univ, one_smul]
    have h1 : ‖w y‖ ^ 2 ≤ Real.exp (-a * siteDist o y) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((hw y).trans ?_) 2
      split
      · rename_i h
        rw [h, (Bg.PathGeometry.dist_zero_iff o o).mpr rfl]
        simp
      · exact (Real.exp_pos _).le
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [sq_nonneg B]))

/-- A sum over the variables of the pair is at most the block size times the sum over blocks. -/
private theorem sum_block_le {Z Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq Y]
    (blk : Z → Y) {C : ℝ} (hC : ∀ y, ((Finset.univ.filter fun z => blk z = y).card : ℝ) ≤ C)
    (κ : Y → ℝ) (hκ : ∀ y, 0 ≤ κ y) : ∑ z, κ (blk z) ≤ C * ∑ y, κ y := by
  rw [← Finset.sum_fiberwise Finset.univ blk fun z => κ (blk z), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => κ y) fun z hz => by rw [(Finset.mem_filter.mp hz).2],
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hC y) (hκ y)

/-- The weighted site gradients are the weighted block gradients. -/
private theorem sum_gradBlockSq {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    (h : StepData g.X g.Y g.Y g.TestLabel n) (G : State g.X g.Y n → ℂ)
    (r : State g.X g.Y n) (κ : g.Y → ℝ) :
    ∑ z, κ (h.blockOf z) * complexSiteSq (G ∘ splitState) (joinState r) z =
      ∑ y, κ y * gradBlockSq h G r y := by
  unfold gradBlockSq
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem gradBlockSq_nonneg' {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    (h : StepData g.X g.Y g.Y g.TestLabel n) (G : State g.X g.Y n → ℂ)
    (r : State g.X g.Y n) (y : g.Y) : 0 ≤ gradBlockSq h G r y :=
  Finset.sum_nonneg fun z _ => by
    split
    · exact gradSiteSq_nonneg ..
    · exact le_rfl

theorem measurable_gradBlockSq {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    (h : StepData g.X g.Y g.Y g.TestLabel n) (G : State g.X g.Y n → ℂ) (y : g.Y) :
    Measurable fun r => gradBlockSq h G r y := by
  have hj : Measurable (joinState : State g.X g.Y n → Config (g.X ⊕ g.Y) n) := by
    refine Measurable.of_eval fun z => ?_
    cases z with
    | inl x => exact (measurable_pi_apply x).comp measurable_fst
    | inr y => exact (measurable_pi_apply y).comp measurable_snd
  unfold gradBlockSq
  refine Finset.measurable_sum _ fun z _ => ?_
  split
  · exact (measurable_complexSiteSq (G ∘ splitState) z).comp hj
  · exact measurable_const

/-- **The site derivative of the projected test** (P2:L3581–3585): the history block gradients
with exponential weights. -/
theorem complexSiteSq_average_le {g : Grid} [LinearOrder g.TestLabel] {d : ℕ}
    {D : ConditionalData g d} (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    {R : RegularData g (d+1)} (hR : Guards R) (hρ : R.ρ = D.tests.τ) (hτ : R.t.τ = D.tests.τ)
    (hresid : ∀ V, compactResidual D V = g.conditionalFine R.φ R.t R.b R.U R.S R.Z V)
    {G : State g.X g.Y (d+1) → ℂ}
    (hGs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart R))
    {W : Matrix (Site g.fine g.fine) (Site g.fine g.fine) ℝ} {W' : Matrix g.Y g.Y ℝ}
    {Kvel a B c A : ℝ} (hlift : GradObservationLift D W W' Kvel a B c A) (hB : 0 ≤ B)
    (hcb : 0 ≤ c * D.b) {C Sa : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ y, ((Finset.univ.filter fun z => h.blockOf z = y).card : ℝ) ≤ C)
    (hblk : h.blockOf = blockLabel g)
    (hcol : ∀ o : g.Y, ∑ y, Real.exp (-a * siteDist o y) ≤ Sa)
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ)
    (hprob : IsProbabilityMeasure (g.conditionalFine R.φ R.t R.b R.U R.S R.Z V)) (o : g.Y) :
    complexSiteSq (average R G) V o ≤ ((d+1 : ℕ) : ℝ) * ((4 * B ^ 2 + 1) * C * Sa) *
      ∑ y, Real.exp (-a * siteDist o y) *
        ∫ q, gradBlockSq h G (q, V) y ∂g.conditionalFine R.φ R.t R.b R.U R.S R.Z V := by
  have hVρ : V ∈ chart R.ρ := by rwa [hρ]
  set π := g.conditionalFine R.φ R.t R.b R.U R.S R.Z V with hπ
  set M := 4 * B ^ 2 + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  set κ : g.Y → ℝ := fun y => Real.exp (-a * siteDist o y) with hκ
  have hgi : ∀ y, Integrable (fun q => gradBlockSq h G (q, V) y) π := by
    intro y
    have hc : ContinuousOn (fun q => gradBlockSq h G (q, V) y) (chart R.t.τ) := by
      unfold gradBlockSq
      refine continuousOn_finsetSum _ fun z _ => ?_
      split
      · exact continuousOn_siteSq (A := R) hGs V z
      · exact continuousOn_const
    obtain ⟨Kg, -, hKg⟩ := ae_norm_le R hVρ hc
    exact Integrable.of_bound ((measurable_gradBlockSq h G y).comp
      measurable_prodMk_right).aestronglyMeasurable Kg (hKg.mono fun q hq => hq.2)
  have hdiff : DifferentiableAt ℝ (normalizedExtension (average R G)) (Bg.ambientConfig V) :=
    ((contDiffOn_average hR hGs).contDiffAt ((CompactMinimumTools.isOpen_ambientChart
      (CompactMinimumTools.isOpen_chart _)).mem_nhds
        (CompactMinimumTools.chart_ambient_coe _ hVρ))).differentiableAt (by simp)
  set I := ∑ y, κ y * ∫ q, gradBlockSq h G (q, V) y ∂π with hI
  have hI0 : 0 ≤ I := Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun q => gradBlockSq_nonneg' ..)
  have hdir : ∀ j : Fin (d+1),
      ‖fderiv ℝ (normalizedExtension (average R G)) (Bg.ambientConfig V) (siteDir V o j)‖ ^ 2 ≤
        M * C * Sa * I := by
    intro j
    set w := siteDir V o j with hwdef
    have hwt : Tangent V w := by
      intro y
      rcases eq_or_ne y o with rfl | hy
      · simp only [hwdef, siteDir, Pi.single_eq_same, Bg.spinProj, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        simp
      · simp only [hwdef, siteDir, Pi.single_eq_of_ne hy, inner_zero_right]
    have hwn : ∀ y, ‖w y‖ ≤ if y = o then 1 else 0 := by
      intro y
      rcases eq_or_ne y o with rfl | hy
      · simp only [hwdef, siteDir, Pi.single_eq_same, ite_true]
        exact (norm_spinProj_le _ _).trans_eq (by simp)
      · simp only [hwdef, siteDir, Pi.single_eq_of_ne hy, norm_zero, ite_eq_right hy, le_refl]
    obtain ⟨E, -, u, -, -, ν, hν, -, -⟩ := hlift V hV w hwt
    have hν' := hν
    obtain ⟨hνp, -, hmarg, htan, -, hder⟩ := hν'
    have hmain := norm_fderiv_average_sq_le (A := R) (G := G) hR hGs hVρ w hwt ν
      (hmarg.trans (hresid V)) htan (fun F₀ hF₀ => by
        rw [hτ] at hF₀
        obtain ⟨h1, h2⟩ := hder F₀ hF₀
        refine ⟨h1, Eq.trans ?_ h2⟩
        simp only [hresid]) (blockLabel g) κ (fun y => Real.exp_pos _) M
      (pair_velocity_le hν hB hcb o hwn)
    have h1 : ∫ q, ∑ z, κ (blockLabel g z) *
        complexSiteSq (G ∘ splitState) (joinState (q, V)) z ∂π = I := by
      simp only [← hblk, sum_gradBlockSq]
      rw [integral_finsetSum _ fun y _ => (hgi y).const_mul _]
      exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
    have h2 : ∑ z, M * κ (blockLabel g z) ≤ M * C * Sa := by
      rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      refine (sum_block_le (blockLabel g) (C := C) (fun y => ?_) κ
        fun y => (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (hcol o) hC)
      have h := hblock y
      rw [hblk] at h
      exact h
    change _ ≤ (∫ q, ∑ z, κ (blockLabel g z) *
      complexSiteSq (G ∘ splitState) (joinState (q, V)) z ∂π) * _ at hmain
    rw [h1] at hmain
    exact hmain.trans ((mul_le_mul_of_nonneg_left h2 hI0).trans_eq (mul_comm _ _))
  rw [complexSiteSq_eq (average R G) V o hdiff]
  refine (Finset.sum_le_sum fun j _ => hdir j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SigmaModel.GradProjectionOmissions
