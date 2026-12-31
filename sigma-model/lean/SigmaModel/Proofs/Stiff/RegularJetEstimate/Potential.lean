module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Charts
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain
import SigmaModel.Proofs.Compact.Minimum.Chart

/-!
# `RegularJetEstimate`: the potential in the pole chart

P2:L2708–2713. The energy of the regular integral in the pole chart at every site: it is smooth
and even at zero, its term of degree two is a completed square, and its terms of degree four and
six are those of the action of the finite map.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred Filter Set
open scoped Topology Matrix

namespace SigmaModel.RegularJetEstimate

/-- The term of degree two of an even function, read along a curve through zero. -/
theorem tendsto_taylorTerm_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} (hH : ContDiffAt ℝ (⊤ : ℕ∞) H 0) (heven : ∀ᶠ p in 𝓝 (0 : E), H (-p) = H p)
    {c : ℝ → E} {c' : E} (hc : HasDerivAt c c' 0) (h0 : c 0 = 0) :
    Tendsto (fun r => (H (c r) - H 0) / r^2) (𝓝[>] 0) (𝓝 (taylorTerm H 2 c')) := by
  obtain ⟨C, ρ, hC, hρ, h⟩ := even_taylor hH heven
  obtain ⟨q, hq⟩ : ∃ q : ℝ → E, ∀ r, q r = r⁻¹ • c r := ⟨_, fun _ => rfl⟩
  have hql : Tendsto q (𝓝[>] 0) (𝓝 c') := by
    have h1 := hc.tendsto_slope_zero_right
    simp only [zero_add, h0, sub_zero] at h1
    exact h1.congr fun r => (hq r).symm
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖c r‖ ≤ ρ := by
    have h1 : Tendsto c (𝓝 0) (𝓝 0) := by
      have := hc.continuousAt.tendsto
      rwa [h0] at this
    have h2 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) h1).norm
    rw [norm_zero] at h2
    exact (h2.eventually_lt_const hρ).mono fun _ h => h.le
  have ht (j : ℕ) : Tendsto (fun r => taylorTerm H j (q r)) (𝓝[>] 0) (𝓝 (taylorTerm H j c')) :=
    ((continuous_taylorTerm H j).tendsto _).comp hql
  have hmain : Tendsto (fun r => taylorTerm H 2 (q r) + r^2 * taylorTerm H 4 (q r) +
      r^4 * taylorTerm H 6 (q r)) (𝓝[>] 0)
      (𝓝 (taylorTerm H 2 c' + 0^2 * taylorTerm H 4 c' + 0^4 * taylorTerm H 6 c')) :=
    ((ht 2).add ((hr.pow 2).mul (ht 4))).add ((hr.pow 4).mul (ht 6))
  have hrem : Tendsto (fun r => (H (c r) - H 0) / r^2 - (taylorTerm H 2 (q r) +
      r^2 * taylorTerm H 4 (q r) + r^4 * taylorTerm H 6 (q r))) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun r => C * r^5 * ‖q r‖^7) (𝓝[>] 0) (𝓝 (C * 0^5 * ‖c'‖^7)) :=
      (tendsto_const_nhds.mul (hr.pow 5)).mul (hql.norm.pow 7)
    rw [zero_pow (by norm_num), mul_zero, zero_mul] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hsmall, self_mem_nhdsWithin] with r hcr (hr0 : 0 < r)
    have hcq : c r = r • q r := by rw [hq, smul_inv_smul₀ hr0.ne']
    have h1 := h (c r) hcr
    rw [hcq] at h1 ⊢
    rw [taylorTerm_smul, taylorTerm_smul, taylorTerm_smul, norm_smul,
      Real.norm_of_nonneg hr0.le] at h1
    have h2 : (H (r • q r) - H 0) / r^2 - (taylorTerm H 2 (q r) + r^2 * taylorTerm H 4 (q r) +
        r^4 * taylorTerm H 6 (q r)) = (H (r • q r) - H 0 - r^2 * taylorTerm H 2 (q r) -
        r^4 * taylorTerm H 4 (q r) - r^6 * taylorTerm H 6 (q r)) / r^2 := by
      field_simp
      ring
    rw [h2, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr0 2), div_le_iff₀ (pow_pos hr0 2)]
    exact h1.trans_eq (by ring)
  have h := hrem.add hmain
  rw [zero_add, zero_pow two_ne_zero, zero_mul, add_zero, zero_pow (by norm_num), zero_mul,
    add_zero] at h
  exact h.congr fun r => sub_add_cancel _ _

/-- The second derivative of the pole energy is the diagonal of the pole jet. -/
theorem diag_poleJet {X : Type} [Fintype X] [DecidableEq X] {d m : ℕ}
    (U : Config X (d+1) → ℝ) (u : X → Amb d) :
    (poleJet U : DriftTensor d X m).diag u =
      iteratedFDeriv ℝ m (fun w : X → Amb d => normalizedExtension U (chartField w)) 0
        (fun _ => u) := by
  have h : (fun _ : Fin m => u) = fun _ : Fin m => ∑ x, Pi.single x (u x) := by
    funext _
    exact (Finset.univ_sum_single u).symm
  rw [h, ContinuousMultilinearMap.map_sum]
  rfl

variable {g : Grid} {d : ℕ}

/-- The energy of the incoming potential in the pole chart. -/
@[expose] noncomputable def poleEnergyAt (D : ConditionalData g d) (u : g.X → Amb d) : ℝ :=
  normalizedExtension D.incoming.U (chartField u)

/-- The energy of the regular integral in the pole chart. -/
@[expose] noncomputable def chartPot (D : ConditionalData g d)
    (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) : ℝ :=
  poleEnergyAt D (fieldEquiv g.X d p.2) +
    driftChartDiscrepancy (g.Q D.φ) (fieldEquiv g.X d p.2) p.1

theorem pole_const_mem {X : Type*} {C : Set (Config X (d+1))}
    (h : (fun _ => poleSpin d : Config X (d+1)) ∈ C) :
    (fun _ : X => pole d) ∈ ambientChart C := by
  refine ⟨fun _ => pole_ne_zero, ?_⟩
  have h2 : (fun _ : X => unitSpin (pole d) pole_ne_zero) = fun _ => poleSpin d := by
    funext _
    apply Subtype.ext
    change hat (pole d) = pole d
    rw [hat, norm_pole, inv_one, one_smul]
  rw [h2]
  exact h

theorem chartField_zero_pole {X : Type*} :
    (fun x : X => driftChart ((0 : X → Amb d) x)) = fun _ => pole d :=
  funext fun _ => driftChart_zero

/-- Near zero the chart of the fine field lies in the chart of the incoming energy. -/
theorem eventually_chartField_mem (D : ConditionalData g d) (hτ : 0 < D.tests.τ) :
    ∀ᶠ u in 𝓝 (0 : g.X → Amb d),
      chartField u ∈ ambientChart (chart (R := g.fine) (n := d+1) D.tests.τ) := by
  have hopen : IsOpen (ambientChart (chart (R := g.fine) (n := d+1) D.tests.τ)) :=
    CompactMinimumTools.isOpen_ambientChart (CompactMinimumTools.isOpen_chart _)
  have h0 : chartField (0 : g.X → Amb d) ∈
      ambientChart (chart (R := g.fine) (n := d+1) D.tests.τ) := by
    rw [chartField_zero]
    exact pole_const_mem (pole_mem_chart hτ)
  exact contDiffAt_chartField.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)

theorem contDiffAt_poleEnergyAt (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (poleEnergyAt D) 0 := by
  have hopen : IsOpen (ambientChart (chart (R := g.fine) (n := d+1) D.tests.τ)) :=
    CompactMinimumTools.isOpen_ambientChart (CompactMinimumTools.isOpen_chart _)
  have h := (eventually_chartField_mem D hτ).self_of_nhds
  exact (hU.contDiffAt (hopen.mem_nhds h)).comp 0 contDiffAt_chartField

/-- The pole energy is even, by the invariance under the reflection through the pole. -/
theorem poleEnergyAt_neg (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hrot : ∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig a q) = D.incoming.U q) :
    ∀ᶠ u in 𝓝 (0 : g.X → Amb d), poleEnergyAt D (-u) = poleEnergyAt D u := by
  filter_upwards [eventually_chartField_mem D hτ] with u hu
  obtain ⟨h1, h2⟩ := hu
  have h3 : ∀ x, chartField (-u) x = flip d (chartField u x) := fun x =>
    (flip_driftChart (u x)).symm
  have h4 : ∀ x, chartField (-u) x ≠ 0 := fun x => driftChart_ne_zero _
  have h5 : (fun x => unitSpin (chartField (-u) x) (h4 x)) =
      rotConfig (flip d) (fun x => unitSpin (chartField u x) (h1 x)) := by
    funext x
    apply Subtype.ext
    change hat (chartField (-u) x) = flip d (hat (chartField u x))
    rw [h3, hat_flip]
  unfold poleEnergyAt normalizedExtension
  rw [dite_eq_left h4, dite_eq_left h1, h5]
  exact hrot _ _ h2

theorem discrepancy_neg (Q : Matrix g.Y g.X ℝ) (u : g.X → Amb d) (v : g.Y → Amb d) :
    driftChartDiscrepancy Q (-u) (-v) = driftChartDiscrepancy Q u v := by
  unfold driftChartDiscrepancy
  refine congrArg (· / 2) (Finset.sum_congr rfl fun y _ => ?_)
  have h : ∑ x, Q y x • driftChart ((-u) x) = flip d (∑ x, Q y x • driftChart (u x)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, flip_driftChart]
    rfl
  dsimp only
  rw [h, (flip d).norm_map, ← map_smul]
  have h2 : driftChart ((-v) y) = flip d (driftChart (v y)) := (flip_driftChart (v y)).symm
  rw [h2, ← map_sub, (flip d).norm_map]

theorem chartPot_neg (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hrot : ∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig a q) = D.incoming.U q) :
    ∀ᶠ p in 𝓝 (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)), chartPot D (-p) = chartPot D p := by
  have h1 : Tendsto (fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => fieldEquiv g.X d p.2)
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => fieldEquiv g.X d p.2 :=
      (fieldEquiv g.X d).continuous.comp continuous_snd
    have h := hc.tendsto 0
    rwa [Prod.snd_zero, map_zero] at h
  filter_upwards [h1.eventually (poleEnergyAt_neg D hτ hrot)] with p hp
  unfold chartPot
  have h2 : fieldEquiv g.X d (-p).2 = -fieldEquiv g.X d p.2 := map_neg _ _
  rw [h2, hp]
  exact congrArg _ (discrepancy_neg _ _ _)

/-- The difference between the observed spin and the normalized average, at one block. -/
@[expose] noncomputable def blockDiff (Q : Matrix g.Y g.X ℝ) (y : g.Y)
    (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) : Amb (d+1) :=
  driftChart (p.1 y) - hat (∑ x, Q y x • driftChart (fieldEquiv g.X d p.2 x))

theorem discrepancy_eq_sum (Q : Matrix g.Y g.X ℝ) (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) :
    driftChartDiscrepancy Q (fieldEquiv g.X d p.2) p.1 = (∑ y, ‖blockDiff Q y p‖^2) / 2 := rfl

theorem blockDiff_zero (Q : Matrix g.Y g.X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (y : g.Y) :
    blockDiff (d := d) Q y 0 = 0 := by
  have h := sum_driftChart_zero (d := d) (Q y) (hQ y) (fun _ => 0)
  simp only [smul_zero] at h
  unfold blockDiff
  have h1 : ∀ x, fieldEquiv g.X d (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)).2 x = 0 := fun x => by
    rw [Prod.snd_zero, map_zero]
    rfl
  simp only [h1, Prod.fst_zero, Pi.zero_apply, driftChart_zero]
  change pole d - hat (∑ x, Q y x • pole d) = 0
  rw [← Finset.sum_smul, hQ y, one_smul, hat, norm_pole, inv_one, one_smul, sub_self]

theorem contDiffAt_blockDiff (Q : Matrix g.Y g.X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (y : g.Y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (blockDiff (d := d) Q y) 0 := by
  unfold blockDiff
  refine ContDiffAt.sub ?_ ?_
  · set L : (g.Y → Amb d) × (g.X × Fin d → ℝ) →L[ℝ] Amb d :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb d) y).comp
        (ContinuousLinearMap.fst ℝ _ _) with hL
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (driftChart (d := d)) (L 0) :=
      contDiffAt_driftChart (by simp)
    exact h.comp 0 L.contDiff.contDiffAt
  · exact contDiffAt_hat_average (Q y) (hQ y) fun x =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.X => Amb d) x).comp
        ((fieldEquiv g.X d : (g.X × Fin d → ℝ) →L[ℝ] (g.X → Amb d)).comp
          (ContinuousLinearMap.snd ℝ (g.Y → Amb d) (g.X × Fin d → ℝ)))

theorem contDiffAt_chartPot (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hQ : ∀ y, ∑ x, g.Q D.φ y x = 1) : ContDiffAt ℝ (⊤ : ℕ∞) (chartPot D) 0 := by
  unfold chartPot
  refine ContDiffAt.add ?_ ?_
  · set L : (g.Y → Amb d) × (g.X × Fin d → ℝ) →L[ℝ] (g.X → Amb d) :=
      (fieldEquiv g.X d : (g.X × Fin d → ℝ) →L[ℝ] (g.X → Amb d)).comp
        (ContinuousLinearMap.snd ℝ (g.Y → Amb d) (g.X × Fin d → ℝ)) with hL
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (poleEnergyAt D) (L 0) := by
      rw [map_zero]
      exact contDiffAt_poleEnergyAt D hτ hU
    exact h.comp 0 L.contDiff.contDiffAt
  · simp only [discrepancy_eq_sum]
    exact (ContDiffAt.sum fun y _ =>
      (contDiffAt_blockDiff (g.Q D.φ) hQ y).norm_sq ℝ).div_const _

theorem hasDerivAt_blockDiff (Q : Matrix g.Y g.X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (y : g.Y)
    (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) :
    HasDerivAt (fun r : ℝ => blockDiff Q y (r • p))
      (poleEmbed d (p.1 y - ∑ x, Q y x • fieldEquiv g.X d p.2 x)) 0 := by
  have h1 := hasDerivAt_driftChart_line (p.1 y)
  have h2 := hasDerivAt_hat_average (Q y) (hQ y) (fun x => fieldEquiv g.X d p.2 x)
  have h := h1.sub h2
  rw [← map_sub] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  have h3 : ∀ x, fieldEquiv g.X d (r • p).2 x = r • fieldEquiv g.X d p.2 x := fun x => by
    rw [Prod.smul_snd, map_smul]
    rfl
  unfold blockDiff
  simp only [h3]
  rfl

/-- The term of degree two, as a sum of squares. -/
theorem taylorTerm_two_chartPot (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hrot : ∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig a q) = D.incoming.U q)
    (hQ : ∀ y, ∑ x, g.Q D.φ y x = 1) (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) :
    taylorTerm (chartPot D) 2 p = taylorTerm (poleEnergyAt D) 2 (fieldEquiv g.X d p.2) +
      (∑ y, ‖p.1 y - ∑ x, g.Q D.φ y x • fieldEquiv g.X d p.2 x‖^2) / 2 := by
  have hline : HasDerivAt (fun r : ℝ => r • p) p 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const p
  have h1 := tendsto_taylorTerm_curve (contDiffAt_chartPot D hτ hU hQ) (chartPot_neg D hτ hrot)
    hline (zero_smul ℝ p)
  have hline' : HasDerivAt (fun r : ℝ => r • fieldEquiv g.X d p.2) (fieldEquiv g.X d p.2) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const (fieldEquiv g.X d p.2)
  have h2 := tendsto_taylorTerm_curve (contDiffAt_poleEnergyAt D hτ hU)
    (poleEnergyAt_neg D hτ hrot) hline' (zero_smul ℝ _)
  have h3 (y : g.Y) : Tendsto (fun r : ℝ => ‖r⁻¹ • blockDiff (g.Q D.φ) y (r • p)‖^2)
      (𝓝[>] 0) (𝓝 (‖p.1 y - ∑ x, g.Q D.φ y x • fieldEquiv g.X d p.2 x‖^2)) := by
    have h := (hasDerivAt_blockDiff (g.Q D.φ) hQ y p).tendsto_slope_zero_right
    simp only [zero_add, zero_smul, blockDiff_zero (g.Q D.φ) hQ, sub_zero] at h
    have h4 := h.norm.pow 2
    rwa [(poleEmbed d).norm_map] at h4
  have h4 := h2.add ((tendsto_finsetSum Finset.univ fun y _ => h3 y).div_const 2)
  refine tendsto_nhds_unique h1 (h4.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have h5 : chartPot D (r • p) = poleEnergyAt D (r • fieldEquiv g.X d p.2) +
      (∑ y, ‖blockDiff (g.Q D.φ) y (r • p)‖^2) / 2 := by
    unfold chartPot
    rw [discrepancy_eq_sum, Prod.smul_snd, map_smul]
  have h6 : chartPot D 0 = poleEnergyAt D 0 := by
    unfold chartPot
    rw [discrepancy_eq_sum]
    simp [blockDiff_zero (g.Q D.φ) hQ]
  have h7 : (∑ y, ‖r⁻¹ • blockDiff (g.Q D.φ) y (r • p)‖^2) =
      (∑ y, ‖blockDiff (g.Q D.φ) y (r • p)‖^2) / r^2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hr.le, inv_pow, inv_mul_eq_div]
  rw [h5, h6, h7]
  ring

/-- The terms of higher degree are those of the incoming jets and of the observation. -/
theorem taylorTerm_chartPot (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hQ : ∀ y, ∑ x, g.Q D.φ y x = 1) (m : ℕ) (hm : m ≤ 7)
    (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) :
    taylorTerm (chartPot D) m p =
      (poleJet D.incoming.U : DriftTensor d g.X m).diag (fieldEquiv g.X d p.2) / m.factorial +
        driftChartTerm m (g.Q D.φ) (fieldEquiv g.X d p.2) p.1 := by
  set u := fieldEquiv g.X d p.2 with hu
  have hH := contDiffAt_chartPot D hτ hU hQ
  have hf := contDiffAt_poleEnergyAt D hτ hU
  have h7 : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  set k1 := fun r : ℝ => poleEnergyAt D (r • u) with hk1
  set k2 := fun r : ℝ => driftChartDiscrepancy (g.Q D.φ) (r • u) (r • p.1) with hk2
  have hk : (fun r : ℝ => chartPot D (r • p)) = fun r => k1 r + k2 r := by
    funext r
    simp only [chartPot, hk1, hk2, Prod.smul_snd, Prod.smul_fst, map_smul, ← hu]
  have c1 : ContDiffAt ℝ (⊤ : ℕ∞) k1 0 := by
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (poleEnergyAt D) ((0:ℝ) • u) := by rwa [zero_smul]
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => r • u) 0 :=
      contDiffAt_id.smul contDiffAt_const
    exact ContDiffAt.comp (f := fun r : ℝ => r • u) 0 h hs
  have c2 : ContDiffAt ℝ (⊤ : ℕ∞) k2 0 := by
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => chartPot D (r • p)) 0 := by
      have h' : ContDiffAt ℝ (⊤ : ℕ∞) (chartPot D) ((0:ℝ) • p) := by rwa [zero_smul]
      have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => r • p) 0 :=
        contDiffAt_id.smul contDiffAt_const
      exact ContDiffAt.comp (f := fun r : ℝ => r • p) 0 h' hs
    rw [hk] at h
    exact (h.sub c1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => (add_sub_cancel_left _ _).symm)
  rw [← iteratedDeriv_line_zero hH hm p, hk, iteratedDeriv_fun_add (c1.of_le h7) (c2.of_le h7),
    add_div]
  congr 1
  rw [diag_poleJet]
  have h := iteratedDeriv_line_zero hf hm u
  unfold taylorTerm at h
  have h2 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  exact h

end SigmaModel.RegularJetEstimate
