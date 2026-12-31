module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Integral

/-!
# `DriftTorusIntegrals`

Cutoff construction at L2193–L2199 and the pinned log-partition expansion
at L2458–L2467. The Laplace estimate is the repository port of
the second-order estimate.
-/

public section

open MeasureTheory Filter Asymptotics Set
open scoped Topology

namespace SigmaModel

open DriftTorus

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

private theorem torus_expansion {n s : ℕ} [NeZero s] (hn : 2 ≤ n) (hs : 3 ≤ s)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (e : Sph n) {χ : Config (Site s s) n → ℝ}
    (hχ : IsDriftCutoff (driftFormalEnergy (Periods.square s s) Finset.univ κ a) χ) :
    ∃ c A B : ℝ, DriftExpansion
      (fun t => Real.log (driftPartition (driftFormalEnergy (Periods.square s s)
        Finset.univ κ a) χ t)) (((n : ℝ) - 1) * ((s : ℝ)^2 - 1) / 2) c A B := by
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
  obtain ⟨z, A, D, hz, hL⟩ := scaled_integral_expansion
    (volume : Measure (PinnedField o e)) (phase o e κ a) (phase_smooth o e κ a)
    φ hr ht₀ hc' (by norm_num : (0 : ℝ) < 1/4)
    (fun u => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hH u))
    (fun t u ht htt => by
      obtain ⟨hl, hh⟩ := scaledCutoff_range o e hχ hfχ hδ (le_refl δ) ht u
      exact ⟨hl, hh, hinner t u ht⟩)
    (fun t _ _ => (scaledCutoff_continuous o e f hf.continuous δ t).measurable)
    (fun t u ht htt hu => by
      obtain ⟨hsmall, hdec⟩ := scaled_phase_supported o e hκ a ha hfχ hδ (le_refl δ)
        hc ht (htδ t htt) (htc t ht htt) hU₀ (htime t ht htt) u hu
      exact ⟨hsmall, hdec.trans (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))⟩)
  let l := (Module.finrank ℝ (PinnedField o e) : ℝ) / 2
  let M := chartMass (FreeSites o) n
  let Z (t : ℝ) := driftPartition U χ t
  let g (t : ℝ) := M * ∫ u : PinnedField o e, φ t u * Real.exp (scaledExponent (phase o e κ a) t u)
  have hM : 0 < M := chartMass_pos _ (by omega)
  have hG : (fun t => g t - (M*z + t*(M*A) + t^2*(M*D))) =O[𝓝[>] 0] fun t => t^3 :=
    (hL.const_mul_left M).congr_left (fun t => by unfold g; ring)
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
  obtain ⟨c₀, A₀, B₀, h⟩ := log_of_scaled_integral (K := 1) (mul_pos hM hz)
    (show 0 < c*δ/4 by positivity) hG (by simpa only [one_mul] using htail)
  have hl : l = (((n : ℝ) - 1) * ((s : ℝ)^2 - 1) / 2) := by
    have hs' : 0 < s := by omega
    have hss : 1 ≤ s * s := Nat.mul_pos hs' hs'
    unfold l
    simp only [pinned_field_dim, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hss, Nat.cast_one]
    ring
  exact ⟨c₀, A₀, B₀, hl ▸ h⟩

/-- The finite torus partition function and its second-order logarithmic expansion. -/
theorem DriftTorusIntegrals.proof : DriftTorusIntegrals.Stmt := by
  intro n hn F κ hκ a σ C ha s _ hs
  classical
  have hn₀ : 0 < n := by omega
  let e : Sph n := ⟨EuclideanSpace.single ⟨0, hn₀⟩ 1, by simp⟩
  obtain ⟨c, δ, hc, hδ, hlocal⟩ := energy_pinned_zero_coercive hκ a ha (0 : Site s s) (n := n)
  refine ⟨cutoff_exists_of_pinned 0 hc hδ hlocal, fun χ hχ => ?_⟩
  exact ⟨partition_integrable_pos hn₀ e (continuous_energy _ _ _ _ ha) hχ,
    torus_expansion hn hs hκ a ha e hχ⟩

end SigmaModel
