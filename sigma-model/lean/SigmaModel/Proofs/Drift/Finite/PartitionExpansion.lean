module

public import SigmaModel.Proofs.Drift.Finite.PartitionPhase
public import SigmaModel.Proofs.Drift.Finite.PartitionGaussian

/-!
# Expansion of the cutoff partition integral for DriftPartitionCoeffBounds, L2458–L2470

The localization uses the pinned chart and cutoff estimates in
`SigmaModel/Proofs/Drift/TorusIntegrals/TorusIntegrals.lean`. The Laplace coefficients
are retained as Gaussian expectations for the uniform estimates.
-/

public section

open MeasureTheory Filter Asymptotics Set Finset
open scoped Topology Matrix Kronecker

namespace SigmaModel.DriftFinite

open DriftTorus

noncomputable section

private theorem scaled_phase_supported {s : ℕ} [NeZero s] {n : ℕ}
    (o : Site s s) (e : Sph n) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {χ : Config (Site s s) n → ℝ} {f : (Site s s → Amb n) → ℝ}
    (hfχ : ∀ q, χ q = f (fun x => (q x : Amb n)))
    {δ c B t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hc : 0 < c)
    (ht : 0 < t) (ht' : t ≤ 1/16)
    (htc : t * (B + (Fintype.card (FreeSites o) : ℝ)) ≤ c / 2)
    (hU₀ : let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
      ∀ q, χ q ≠ 0 → c * pinnedSq o (fun x => (q x : Amb n)) ≤ U q 0)
    (hUt : let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
      ∀ q, |U q t - U q 0| ≤ B * t * pinnedSq o (fun x => (q x : Amb n)))
    (u : PinnedField o e) (hu : scaledCutoff o e f δ t u ≠ 0) :
    t * laplaceScale u ^ 2 ≤ 1/4 ∧
      scaledExponent (phase o e κ a) t u ≤ -((c / 2) * ‖u‖^2) := by
  have hsmall := scaledCutoff_small o e f u hδ ht hu
  have htiny : t * laplaceScale u ^ 2 ≤ 1/4 := by
    unfold laplaceScale
    nlinarith only [hsmall, ht', hδ', mul_nonneg ht.le (sq_nonneg (‖u‖ - 1))]
  refine ⟨htiny, ?_⟩
  obtain ⟨hz, hval, _, hjac⟩ := scaled_phase_value o e κ hκ a ha u ht htiny
  let z := √t • u
  let q := pinnedGraphSpin o e z hz
  let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
  let D := pinnedSq o (pinnedGraph o e z)
  have hD : 0 ≤ D := pinnedSq_nonneg o _
  have hDz : t * ‖u‖^2 ≤ D := by
    have h := graph_pinnedSq_lower o e z
    change ‖√t • u‖ ^ 2 ≤ D at h
    rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le] at h
  have hχq : χ q ≠ 0 := by
    intro h
    apply hu
    have hh := hfχ q
    change χ q = f (pinnedGraph o e z) at hh
    change f (pinnedGraph o e z) * localCutoff o δ (pinnedGraph o e z) = 0
    rw [← hh, h, zero_mul]
  have hh : c * D ≤ U q 0 := hU₀ q hχq
  have hd : -(B * t * D) ≤ U q t - U q 0 := (abs_le.mp (hUt q)).1
  have hjac' : _ ≤ (Fintype.card (FreeSites o) : ℝ) * D :=
    hjac.trans (mul_le_mul_of_nonneg_left hDz (Nat.cast_nonneg _))
  rw [hval]
  have hcoef := mul_le_mul_of_nonneg_right htc hD
  have hg : (-U q t + (Fintype.card (FreeSites o) : ℝ) * D * t) ≤ -(c / 2) * D := by
    nlinarith only [hh, hd, hcoef]
  refine (add_le_add (le_refl (-U q t / t)) hjac').trans ?_
  calc
    _ = (-U q t + (Fintype.card (FreeSites o) : ℝ) * D * t) / t := by field_simp
    _ ≤ (-(c / 2) * D) / t := div_le_div_of_nonneg_right hg ht.le
    _ ≤ _ := (div_le_iff₀ ht).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hDz (half_pos hc).le])

theorem cutoff_gaussian_expansion {n s : ℕ} [NeZero s] (hn : 2 ≤ n) (hs : 3 ≤ s)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (e : Sph n) {χ : Config (Site s s) n → ℝ}
    (hχ : IsDriftCutoff (driftFormalEnergy (Periods.square s s) univ κ a) χ) :
    let A := Bg.pinnedMatrix (kinetic s κ) 0
    let P := A ⊗ₖ (1 : Matrix (Fin (n-1)) (Fin (n-1)) ℝ)
    let ν := Bg.gaussianCoords 0 P⁻¹
    let X := fun z => phaseFirst κ a (frameEquiv e z : PinnedField (0 : Site s s) e)
    let Y := fun z => phaseSecond κ a (frameEquiv e z : PinnedField (0 : Site s s) e)
    ∃ c : ℝ, DriftExpansion
      (fun t => Real.log (driftPartition (driftFormalEnergy (Periods.square s s)
        univ κ a) χ t)) (((n : ℝ) - 1) * ((s : ℝ)^2 - 1) / 2) c
      (∫ z, X z ∂ν) ((∫ z, Y z + X z ^ 2 / 2 ∂ν) - (∫ z, X z ∂ν) ^ 2 / 2) := by
  intro A P ν X Y
  classical
  let o : Site s s := 0
  let δ : ℝ := 1/16
  have hδ : 0 < δ := by norm_num [δ]
  let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
  obtain ⟨f, hf, hfχ⟩ := hχ.1
  obtain ⟨c, hc, hU₀⟩ := cutoff_pinned_energy hχ o
  obtain ⟨B, hB, hUt⟩ := energy_time_bound κ a ha o (n := n)
  obtain ⟨cH, hcH, hH⟩ := scaled_phase_coercive o e hκ a
  obtain ⟨r, hr, hinner⟩ := scaledCutoff_inner o e hχ hfχ hδ (le_refl δ)
  let c' := min cH (c/2)
  have hc' : 0 < c' := lt_min hcH (half_pos hc)
  let N := Fintype.card (FreeSites o)
  let t₀ := min δ (c / (2 * (B + N + 1)))
  have hden : 0 < 2 * (B + (N : ℝ) + 1) := by positivity
  have ht₀ : 0 < t₀ := lt_min hδ (div_pos hc hden)
  have htδ (t : ℝ) (ht : t < t₀) : t ≤ δ := ht.le.trans (min_le_left _ _)
  have htc (t : ℝ) (ht : 0 < t) (htt : t < t₀) : t * (B + (N : ℝ)) ≤ c/2 := by
    have hb := (le_div_iff₀ hden).mp (htt.le.trans (min_le_right _ _))
    nlinarith only [hb, ht.le]
  have htime (t : ℝ) (ht : 0 < t) (htt : t < t₀) :
      ∀ q, |U q t - U q 0| ≤ B * t * pinnedSq o (fun x => (q x : Amb n)) :=
    fun q => hUt q t ⟨ht.le, (htδ t htt).trans (by norm_num [δ])⟩
  let φ := scaledCutoff o e f δ
  let μ : Measure (PinnedField o e) := volume
  let Φ := scaledExponent (phase o e κ a)
  let H := fun u => -Φ 0 u
  let z := ∫ u, Real.exp (-H u) ∂μ
  let α := ∫ u, phaseFirst κ a u * Real.exp (-H u) ∂μ
  let β := ∫ u, (phaseSecond κ a u + (phaseFirst κ a u)^2/2) * Real.exp (-H u) ∂μ
  have hμ : μ ≠ 0 := by
    intro hz
    exact (Measure.IsOpenPosMeasure.open_pos (μ := μ) Set.univ isOpen_univ
      ⟨0, Set.mem_univ 0⟩) (by simp [hz])
  have hL := scaled_coefficients_exact μ hμ
    (phase o e κ a) (phase_smooth o e κ a) φ hr ht₀ (by norm_num : (0 : ℝ) < 1/4) hc'
    (gaussian_moment μ hc' _)
    (fun u => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hH u))
    (fun t _ _ => (scaledCutoff_continuous o e f hf.continuous δ t).measurable)
    (fun t u ht htt => by
      obtain ⟨hl, hh⟩ := scaledCutoff_range o e hχ hfχ hδ (le_refl δ) ht u
      exact ⟨hl, hh, hinner t u ht⟩)
    (fun t u ht htt hu => by
      obtain ⟨hsmall, hdec⟩ := scaled_phase_supported o e hκ a ha hfχ hδ (le_refl δ)
        hc ht (htδ t htt) (htc t ht htt) hU₀ (htime t ht htt) u hu
      exact ⟨hsmall, hdec.trans (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))⟩)
  change 0 < z ∧ (fun t => (∫ u, φ t u * Real.exp (Φ t u) ∂μ) -
    (z + t * α + t ^ 2 * β)) =O[𝓝[>] 0] (fun t => t ^ 3) at hL
  obtain ⟨hz, hL⟩ := hL
  let l := (Module.finrank ℝ (PinnedField o e) : ℝ) / 2
  let M := chartMass (FreeSites o) n
  let Z (t : ℝ) := driftPartition U χ t
  let g (t : ℝ) := M * ∫ u : PinnedField o e, φ t u * Real.exp (Φ t u)
  have hM : 0 < M := chartMass_pos _ (by omega)
  have hG : (fun t => g t - (M*z + t*(M*α) + t^2*(M*β))) =O[𝓝[>] 0] fun t => t^3 :=
    (hL.const_mul_left M).congr_left (fun t => by unfold g μ; ring)
  have htail : ∀ᶠ t in 𝓝[>] (0 : ℝ), |Z t - t^l * g t| ≤ Real.exp (-(c*δ/4)/t) := by
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    have he := localized_partition o e hκ a ha (by omega : 0 < n) hχ f hf.continuous hfχ
      hδ (le_refl δ) ht.1 (htδ t ht.2)
    have hb : t * B ≤ c / 2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg N)) ht.1.le).trans
        (htc t ht.1 ht.2)
    have h := partition_cutoff_tail (by omega : 0 < n) o hδ hc ht.1 hb
      (continuous_energy (Periods.square s s) Finset.univ κ a ha t) hχ hU₀ (htime t ht.1 ht.2)
    exact he ▸ h
  have hl : l = (((n : ℝ) - 1) * ((s : ℝ)^2 - 1) / 2) := by
    have hs' : 0 < s := by omega
    have hss : 1 ≤ s * s := Nat.mul_pos hs' hs'
    unfold l
    simp only [pinned_field_dim, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hss, Nat.cast_one]
    ring
  have hA : A.PosDef := kinetic_pinned_posDef hκ 0
  have hE (u : PinnedField o e) :
      H u = (∑ x, ∑ y, A x y * inner ℝ (u x) (u y)) / 2 :=
    scaled_phase_zero_eq_quadratic e hκ a u
  have he := pinned_log_of_scaled_laplace e A hA (phaseFirst κ a) (phaseSecond κ a)
    Z g (l := l) (K := 1) hM (show 0 < c * δ / 4 by positivity)
    (by simpa only [one_mul] using htail)
  dsimp only at he
  change 0 < z at hz
  dsimp only [z, α, β, μ] at hz hG
  simp only [hE] at hz hG
  exact ⟨_, hl ▸ he hz hG⟩

end
end SigmaModel.DriftFinite