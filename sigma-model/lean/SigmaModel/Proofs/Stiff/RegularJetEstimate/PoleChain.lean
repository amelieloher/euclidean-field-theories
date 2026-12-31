module

public import SigmaModel.Defs.Stiff.Expansion
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `RegularJetEstimate`: the pole chart of the coarse field

P2:L2591, L2596–2599. The chart `v ↦ (σ_e(v Y))_Y` acts site by site, so by the formula of
Faà di Bruno the jets at alignment are bounded by the ambient jets at the constant field, with
the same diameter decay; and the second derivative of a normalized extension in this chart is
its ambient second derivative in tangent directions, since the radial derivative vanishes.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.RegularJetEstimate

variable {d : ℕ}

/-- The tangent embedding at the pole. -/
@[expose] noncomputable def poleEmbed (d : ℕ) : Amb d →ₗᵢ[ℝ] Amb (d+1) where
  toFun u := WithLp.toLp 2 (Fin.cons 0 fun k => u k)
  map_add' u v := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  map_smul' c u := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  norm_map' u := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ]

@[simp] theorem poleEmbed_zero_apply (u : Amb d) : poleEmbed d u 0 = 0 := rfl

@[simp] theorem poleEmbed_succ_apply (u : Amb d) (k : Fin d) : poleEmbed d u k.succ = u k := rfl

theorem driftChart_eq (u : Amb d) :
    driftChart u =
      Real.sqrt (1 - ‖u‖^2) • (poleSpin d : Amb (d+1)) + poleEmbed d u := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [driftChart, poleSpin]

theorem driftChart_zero : driftChart (0 : Amb d) = (poleSpin d : Amb (d+1)) := by
  rw [driftChart_eq]
  simp

theorem driftChart_ne_zero (u : Amb d) : driftChart u ≠ 0 := by
  intro h
  have h0 : Real.sqrt (1 - ‖u‖^2) = 0 := by
    have h0 := congrArg (fun w : Amb (d+1) => w 0) h
    simpa [driftChart] using h0
  have hu : u = 0 := by
    ext k
    have hk := congrArg (fun w : Amb (d+1) => w k.succ) h
    simpa [driftChart] using hk
  simp [hu] at h0

theorem contDiffAt_driftChart {u : Amb d} (hu : ‖u‖ < 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (driftChart (d := d)) u := by
  have h1 : 1 - ‖u‖^2 ≠ 0 := by
    have : ‖u‖^2 < 1 := by nlinarith [norm_nonneg u]
    linarith
  rw [show driftChart (d := d) = fun u =>
      Real.sqrt (1 - ‖u‖^2) • (poleSpin d : Amb (d+1)) + poleEmbed d u from funext driftChart_eq]
  exact (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h1).smul
    contDiffAt_const).add (poleEmbed d).toContinuousLinearMap.contDiff.contDiffAt

theorem contDiffOn_driftChart :
    ContDiffOn ℝ (⊤ : ℕ∞) (driftChart (d := d)) (Metric.ball 0 1) := fun u hu =>
  (contDiffAt_driftChart (by simpa using hu)).contDiffWithinAt

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The pole chart at every site. -/
@[expose] noncomputable def chartField (u : Y → Amb d) : Y → Amb (d+1) := fun y => driftChart (u y)

omit [Fintype Y] [DecidableEq Y] in
theorem chartField_zero :
    chartField (0 : Y → Amb d) = fun _ => (poleSpin d : Amb (d+1)) :=
  funext fun _ => driftChart_zero

omit [DecidableEq Y] in
theorem contDiffAt_chartField :
    ContDiffAt ℝ (⊤ : ℕ∞) (chartField (Y := Y) (d := d)) 0 := by
  refine contDiffAt_pi.mpr fun y => ?_
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (driftChart (d := d))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) y) 0) :=
    contDiffAt_driftChart (by simp)
  exact h.comp (0 : Y → Amb d)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) y).contDiff.contDiffAt

/-- Derivatives of the chart act site by site. -/
theorem iteratedFDeriv_chartField_apply (k : ℕ) (s : Fin k → Y) (w : Fin k → Amb d) (y : Y) :
    iteratedFDeriv ℝ k (chartField (Y := Y) (d := d)) 0 (fun i => Pi.single (s i) (w i)) y =
      iteratedFDeriv ℝ k (driftChart (d := d)) 0 (fun i => if s i = y then w i else 0) := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) y
  let pr' := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb (d+1)) y
  have hL : iteratedFDeriv ℝ k (pr' ∘ chartField) 0 =
      pr'.compContinuousMultilinearMap (iteratedFDeriv ℝ k (chartField (Y := Y) (d := d)) 0) :=
    pr'.iteratedFDeriv_comp_left contDiffAt_chartField (WithTop.coe_le_coe.mpr le_top)
  have he : (pr' ∘ chartField : (Y → Amb d) → Amb (d+1)) = driftChart ∘ pr := rfl
  have ho : IsOpen (pr ⁻¹' Metric.ball 0 1) := Metric.isOpen_ball.preimage pr.continuous
  have h0 : (0 : Y → Amb d) ∈ pr ⁻¹' Metric.ball 0 1 := by simp [pr]
  have hR : iteratedFDeriv ℝ k (driftChart ∘ pr) 0 =
      (iteratedFDeriv ℝ k (driftChart (d := d)) (pr 0)).compContinuousLinearMap fun _ => pr := by
    rw [← iteratedFDerivWithin_of_isOpen k ho h0,
      ← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (show pr 0 ∈ Metric.ball 0 1 from h0)]
    exact pr.iteratedFDerivWithin_comp_right contDiffOn_driftChart
      Metric.isOpen_ball.uniqueDiffOn ho.uniqueDiffOn h0 (WithTop.coe_le_coe.mpr le_top)
  have h := congrArg (fun M => M (fun i => (Pi.single (s i) (w i) : Y → Amb d))) (hL.symm.trans
    (he ▸ hR))
  have hw : (fun i => pr (Pi.single (s i) (w i))) = fun i => if s i = y then w i else 0 := by
    funext i
    change (Pi.single (s i) (w i) : Y → Amb d) y = _
    rw [Pi.single_apply]
    simp only [eq_comm]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, map_zero] at h
  rw [hw] at h
  exact h

/-- Directions at one site give a direction at that site. -/
theorem iteratedFDeriv_chartField_single (k : ℕ) (y0 : Y) (s : Fin k → Y) (w : Fin k → Amb d)
    (hs : ∀ i, s i = y0) (hk : 0 < k) :
    iteratedFDeriv ℝ k (chartField (Y := Y) (d := d)) 0 (fun i => Pi.single (s i) (w i)) =
      Pi.single y0 (iteratedFDeriv ℝ k (driftChart (d := d)) 0 w) := by
  funext y
  rw [iteratedFDeriv_chartField_apply]
  by_cases hy : y = y0
  · subst hy
    simp [hs]
  · rw [Pi.single_eq_of_ne hy]
    exact (iteratedFDeriv ℝ k (driftChart (d := d)) 0).map_coord_zero ⟨0, hk⟩
      (by simp [hs, Ne.symm hy])

/-- Directions at two different sites give zero. -/
theorem iteratedFDeriv_chartField_mixed (k : ℕ) (s : Fin k → Y) (w : Fin k → Amb d)
    (i j : Fin k) (hij : s i ≠ s j) :
    iteratedFDeriv ℝ k (chartField (Y := Y) (d := d)) 0 (fun i => Pi.single (s i) (w i)) = 0 := by
  funext y
  rw [iteratedFDeriv_chartField_apply]
  by_cases hy : s i = y
  · refine (iteratedFDeriv ℝ k (driftChart (d := d)) 0).map_coord_zero j ?_
    rw [ite_eq_right]
    exact fun h => hij (hy.trans h.symm)
  · exact (iteratedFDeriv ℝ k (driftChart (d := d)) 0).map_coord_zero i (by simp [hy])

theorem siteDist_le_diameter' {R m : ℕ} (J : Fin m → Site R R) (i j : Fin m) :
    siteDist (J i) (J j) ≤ diameter J := by
  unfold diameter
  refine le_trans ?_ (le_ciSup (f := fun i => ⨆ k, siteDist (J i) (J k))
    (Set.finite_range _).bddAbove i)
  exact le_ciSup (f := fun k => siteDist (J i) (J k)) (Set.finite_range _).bddAbove j

theorem diameter_le_of_range {R m k : ℕ} (I : Fin m → Site R R) (J : Fin k → Site R R)
    (h : ∀ i, ∃ j, I i = J j) : diameter I ≤ diameter J := by
  refine ciSup_le' fun a => ciSup_le' fun b => ?_
  obtain ⟨a', ha⟩ := h a
  obtain ⟨b', hb⟩ := h b
  rw [ha, hb]
  exact siteDist_le_diameter' J a' b'

/-- A jet bound for unit directions, scaled to arbitrary directions. -/
theorem abs_jet_le_scaled {R k : ℕ} [NeZero R] (Φ : Config (Site R R) (d+1) → ℝ)
    (q : Config (Site R R) (d+1)) (J : Fin k → Site R R) {B : ℝ}
    (h : ∀ u : Fin k → Amb (d+1), (∀ j, ‖u j‖ ≤ 1) → |jet Φ q J u| ≤ B)
    (u : Fin k → Amb (d+1)) :
    |iteratedFDeriv ℝ k (normalizedExtension Φ) (fun x => (q x : Amb (d+1)))
        (fun j => Pi.single (J j) (u j))| ≤ (∏ j, ‖u j‖) * B := by
  set T := iteratedFDeriv ℝ k (normalizedExtension Φ) (fun x => (q x : Amb (d+1)))
  let e : Fin k → Amb (d+1) := fun j => ‖u j‖⁻¹ • u j
  have he : ∀ j, ‖e j‖ ≤ 1 := fun j => by
    change ‖‖u j‖⁻¹ • u j‖ ≤ 1
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hu : (fun j => (Pi.single (J j) (u j) : Site R R → Amb (d+1))) =
      fun j => ‖u j‖ • Pi.single (J j) (e j) := by
    funext j
    rw [← Pi.single_smul']
    congr 1
    change u j = ‖u j‖ • (‖u j‖⁻¹ • u j)
    rcases eq_or_ne (u j) 0 with h0 | h0
    · simp [h0]
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h0)]
  have hp : (0 : ℝ) ≤ ∏ j, ‖u j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [hu, T.map_smul_univ (fun j => ‖u j‖), smul_eq_mul, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h e he) hp

/-- The jets at alignment are bounded by the ambient jets at the constant field, with the same
diameter decay. The constant depends on the dimension and the order only. -/
theorem poleJet_le_of_jet (d m : ℕ) (hm : 1 ≤ m) : ∃ K : ℝ, 0 < K ∧
    ∀ (R : ℕ) [NeZero R] (Φ : Config (Site R R) (d+1) → ℝ),
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension Φ) (fun _ => (poleSpin d : Amb (d+1))) →
    ∀ B r : ℝ, 0 ≤ B → 0 ≤ r →
    (∀ k, 1 ≤ k → k ≤ m → ∀ (J : Fin k → Site R R) (u : Fin k → Amb (d+1)),
      (∀ j, ‖u j‖ ≤ 1) → |jet Φ (fun _ => poleSpin d) J u| ≤ B * Real.exp (-r * diameter J)) →
    ∀ (I : Fin m → Site R R) (w : Fin m → Amb d), (∀ i, ‖w i‖ ≤ 1) →
      |poleJet Φ I w| ≤ K * (B * Real.exp (-r * diameter I)) := by
  classical
  let N (k : ℕ) : ℝ := ‖iteratedFDeriv ℝ k (driftChart (d := d)) 0‖
  let K : ℝ := ∑ p : OrderedFinpartition m, ∏ j, N (p.partSize j)
  have hK : 0 ≤ K := Finset.sum_nonneg fun p _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨K + 1, by positivity, ?_⟩
  intro R _ Φ hΦ B r hB hr h I w hw
  set E := B * Real.exp (-r * diameter I) with hE
  have hE0 : 0 ≤ E := mul_nonneg hB (Real.exp_nonneg _)
  have hΦ' : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension Φ)
      (chartField (0 : Site R R → Amb d)) := by
    rw [chartField_zero]
    exact hΦ
  have hfdb := iteratedFDeriv_comp (i := m) hΦ' contDiffAt_chartField
    (WithTop.coe_le_coe.mpr le_top)
  have hval : poleJet Φ I w =
      iteratedFDeriv ℝ m (normalizedExtension Φ ∘ chartField) 0
        (fun i => Pi.single (I i) (w i)) := rfl
  rw [hval, hfdb, FormalMultilinearSeries.taylorComp, sum_apply,
    ← Real.norm_eq_abs]
  have hsum : ∀ p : OrderedFinpartition m,
      ‖p.compAlongOrderedFinpartition
          (ftaylorSeries ℝ (normalizedExtension Φ) (chartField 0) p.length)
          (fun j => ftaylorSeries ℝ (chartField (Y := Site R R) (d := d)) 0 (p.partSize j))
          (fun i => Pi.single (I i) (w i))‖ ≤ (∏ j, N (p.partSize j)) * E := by
    intro p
    have hN : 0 ≤ ∏ j, N (p.partSize j) := Finset.prod_nonneg fun _ _ => norm_nonneg _
    change ‖iteratedFDeriv ℝ p.length (normalizedExtension Φ) (chartField 0)
      (fun j => iteratedFDeriv ℝ (p.partSize j) (chartField (Y := Site R R) (d := d)) 0
        (fun i => Pi.single (I (p.emb j i)) (w (p.emb j i))))‖ ≤ _
    by_cases hmono : ∀ j i, I (p.emb j i) = I (p.emb j ⟨0, p.partSize_pos j⟩)
    · let J : Fin p.length → Site R R := fun j => I (p.emb j ⟨0, p.partSize_pos j⟩)
      let u : Fin p.length → Amb (d+1) := fun j =>
        iteratedFDeriv ℝ (p.partSize j) (driftChart (d := d)) 0 (fun i => w (p.emb j i))
      have hdir : (fun j => iteratedFDeriv ℝ (p.partSize j)
            (chartField (Y := Site R R) (d := d)) 0
            (fun i => Pi.single (I (p.emb j i)) (w (p.emb j i)))) =
          fun j => Pi.single (J j) (u j) := by
        funext j
        exact iteratedFDeriv_chartField_single (p.partSize j) (J j)
          (fun i => I (p.emb j i)) (fun i => w (p.emb j i)) (hmono j) (p.partSize_pos j)
      have hlen : 1 ≤ p.length := p.length_pos (by omega)
      have huN : ∀ j, ‖u j‖ ≤ N (p.partSize j) := fun j => by
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hw _)
      have hdiam : diameter I ≤ diameter J := by
        refine diameter_le_of_range I J fun i => ⟨p.index i, ?_⟩
        have hi := hmono (p.index i) (p.invEmbedding i)
        rwa [p.emb_invEmbedding] at hi
      have hJ := abs_jet_le_scaled Φ (fun _ => poleSpin d) J
        (h p.length hlen p.length_le J) u
      rw [hdir, chartField_zero, Real.norm_eq_abs]
      refine hJ.trans (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun j _ => huN j) ?_ (mul_nonneg hB (Real.exp_nonneg _)) hN)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hdiam) (neg_nonpos.mpr hr)
    · push Not at hmono
      obtain ⟨j, i, hi⟩ := hmono
      rw [ContinuousMultilinearMap.map_coord_zero _ j, norm_zero]
      · exact mul_nonneg hN hE0
      · exact iteratedFDeriv_chartField_mixed (p.partSize j) (fun i => I (p.emb j i))
          (fun i => w (p.emb j i)) i ⟨0, p.partSize_pos j⟩ hi
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => hsum p).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by change K ≤ K + 1; linarith) hE0

end SigmaModel.RegularJetEstimate
