module

public import SigmaModel.Proofs.Moves.ObservationSelectors.LocalFlowTests
public import SigmaModel.Proofs.Compact.LocalCentres.FoldedSegment
public import SigmaModel.Proofs.Compact.LocalCentres.Average

/-!
# Sensitivity of local flow tests to smoothing
P2:L1732–1738.

A short perturbation on a finite set changes a chart energy by a constant times the
number of perturbed coordinates times their maximum displacement.
-/

public section

open Filter Set SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

noncomputable section

private theorem first_deriv_on_support {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    {F : Config X n → ℝ} (q : Config X n) (A : Finset X) {C D : ℝ}
    (hD : 0 ≤ D) (v : X → Amb n)
    (hv : ∀ x, ‖v x‖ ≤ D) (hfix : ∀ x ∉ A, v x = 0)
    (hF : ∀ (I : Fin 1 → X) (u : Fin 1 → Amb n), (∀ i, ‖u i‖ ≤ 1) → |jet F q I u| ≤ C) :
    |fderiv ℝ (normalizedExtension F) (fun x => (q x : Amb n)) v| ≤ C * A.card * D := by
  let L := fderiv ℝ (normalizedExtension F) (fun x => (q x : Amb n))
  have hsingle (x : X) (u : Amb n) (hu : ‖u‖ ≤ 1) :
      |L (Pi.single x u)| ≤ C := by
    have h := hF (fun _ => x) (fun _ => u) (fun _ => hu)
    unfold jet at h
    rw [iteratedFDeriv_one_apply] at h
    exact h
  have hsplit : v = ∑ x ∈ A, Pi.single x (v x) := by
    funext x
    rw [Finset.sum_apply, Finset.sum_pi_single]
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, hfix x hx]
  have hbound (x : X) : |L (Pi.single x (v x))| ≤ C * D := by
    by_cases h : D = 0
    · have hz : v x = 0 := norm_eq_zero.mp (((hv x).trans_eq h).antisymm (norm_nonneg _))
      simp [h, hz]
    have hp : 0 < D := lt_of_le_of_ne hD (Ne.symm h)
    have hu : ‖D⁻¹ • v x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD), inv_mul_le_iff₀ hp, mul_one]
      exact hv x
    have he : D • (D⁻¹ • v x) = v x := by simp [smul_smul, mul_inv_cancel₀ h]
    rw [← he, Pi.single_smul, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hD]
    exact (mul_le_mul_of_nonneg_left (hsingle x _ hu) hD).trans_eq (mul_comm _ _)
  change |L v| ≤ _
  rw [hsplit, map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun x _ => hbound x).trans_eq (by simp; ring))

/-- Integrate the first site-jet bound along a chart path moving a fixed finite set. -/
theorem chartEnergy_along_curve {R n : ℕ} [NeZero R] {τ C D : ℝ} (hD : 0 ≤ D)
    {F : Config (Site R R) n → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)))
    (hjet : ∀ q ∈ chart τ, ∀ (I : Fin 1 → Site R R) (v : Fin 1 → Amb n),
      (∀ i, ‖v i‖ ≤ 1) → |jet F q I v| ≤ C)
    (Q : ℝ → Config (Site R R) n) (A : Finset (Site R R))
    (hchart : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ chart τ)
    (hvel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      DifferentiableAt ℝ (fun u => (Q u x : Amb n)) t ∧
      ‖deriv (fun u => (Q u x : Amb n)) t‖ ≤ D)
    (hfixed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ A, deriv (fun u => (Q u x : Amb n)) t = 0) :
    |F (Q 1) - F (Q 0)| ≤ C * A.card * D := by
  let J := fun t => normalizedExtension F (fun x => (Q t x : Amb n))
  have hJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt J (fderiv ℝ (normalizedExtension F) (fun x => (Q t x : Amb n))
        (fun x => deriv (fun u => (Q u x : Amb n)) t)) t := by
    have hq := CompactLocalCentres.ambientChart_coe _ (Q t) (hchart t ht)
    have ho := CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart (R := R) (n := n) τ)
    have hE := (hF.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
    have hQ : HasDerivAt (fun u x => (Q u x : Amb n)) (fun x => deriv (fun u => (Q u x : Amb n)) t)
        t := hasDerivAt_pi.mpr fun x => (hvel t ht x).1.hasDerivAt
    exact hE.hasFDerivAt.comp_hasDerivAt t hQ
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ (normalizedExtension F) (fun x => (Q t x : Amb n))
        (fun x => deriv (fun u => (Q u x : Amb n)) t)‖ ≤ C * A.card * D := by
    rw [Real.norm_eq_abs]
    exact first_deriv_on_support (Q t) A hD _ (fun x => (hvel t ht x).2)
      (hfixed t ht) (hjet _ (hchart t ht))
  have h :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hJ t ht).hasDerivWithinAt) hb
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [J, CompactLocalCentres.normalizedExtension_coe, Real.norm_eq_abs, sub_zero,
    abs_one, mul_one] at h
  exact h

private def chordSegment {n : ℕ} (a b : Sph n) (t : ℝ) : Amb n :=
  (a : Amb n) + t • ((b : Amb n) - a)

private def spinSegment {n : ℕ} (a b : Sph n) (t : ℝ) : Sph n := by
  classical
  exact if h : chordSegment a b t ≠ 0 then unitSpin _ h else a

private theorem spinSegment_coe {n : ℕ} (a b : Sph n) (t : ℝ)
    (h : chordSegment a b t ≠ 0) : (spinSegment a b t : Amb n) = hat (chordSegment a b t) := by
  simp only [spinSegment, dite_eq_left h]
  rfl

private theorem chordSegment_displacement {n : ℕ} (a b : Sph n) {t ε : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (hε : ‖(b : Amb n) - a‖ ≤ ε) :
    ‖chordSegment a b t - (a : Amb n)‖ ≤ ε := by
  simp only [chordSegment, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h₀]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans hε

private theorem chordSegment_norm {n : ℕ} (a b : Sph n) {t ε : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (hε : ‖(b : Amb n) - a‖ ≤ ε) (he : ε ≤ 1 / 2) :
    1 / 2 ≤ ‖chordSegment a b t‖ ∧ ‖chordSegment a b t‖ ≤ 2 := by
  have hd := chordSegment_displacement a b h₀ h₁ hε
  have ha : ‖(a : Amb n)‖ = 1 := norm_eq_of_mem_sphere _
  have h := norm_sub_norm_le (a : Amb n) (chordSegment a b t)
  rw [norm_sub_rev] at h
  have h' := norm_sub_norm_le (chordSegment a b t) (a : Amb n)
  exact ⟨by linarith, by linarith⟩

private theorem spinSegment_displacement {n : ℕ} (a b : Sph n) {t ε : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (hε : ‖(b : Amb n) - a‖ ≤ ε) (he : ε ≤ 1 / 2) :
    ‖(spinSegment a b t : Amb n) - a‖ ≤ 2 * ε := by
  have hmin := (chordSegment_norm a b h₀ h₁ hε he).1
  have hn : chordSegment a b t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [spinSegment_coe a b t hn]
  have ha : hat (a : Amb n) = (a : Amb n) := by rw [hat, norm_eq_of_mem_sphere, inv_one, one_smul]
  rw [← ha]
  have h := CompactLocalCentres.hat_lipschitz_half (chordSegment a b t) (a : Amb n) hmin
    (by rw [norm_eq_of_mem_sphere]; norm_num)
  rw [ha] at h ⊢
  linarith [chordSegment_displacement a b h₀ h₁ hε]

/-- A uniformly short perturbation preserves a chart energy up to its maximum displacement
times the number of perturbed sites, provided the touched bonds start in a smaller chart. -/
theorem chartEnergy_local_lipschitz (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : ℕ) [NeZero R] (τ C : ℝ),
      ∀ (F : Config (Site R R) n → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)) →
      (∀ q ∈ chart τ, ∀ (I : Fin 1 → Site R R) (v : Fin 1 → Amb n),
        (∀ i, ‖v i‖ ≤ 1) → |jet F q I v| ≤ C) →
      ∀ (q q' : Config (Site R R) n) (A : Finset (Site R R)),
        q ∈ chart τ → (∀ x ∉ A, q' x = q x) →
        (∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → chord q e ≤ τ / 2) →
      ∀ ε : ℝ, 0 ≤ ε → ε < τ / 8 → ε ≤ 1 / 2 → (∀ x, ‖(q' x : Amb n) - q x‖ ≤ ε) →
      |F q' - F q| ≤ C * A.card * (K * ε) := by
  let V : Set (Amb n) := {0}ᶜ
  let S : Set (Amb n) := {v | 1 / 2 ≤ ‖v‖} ∩ Metric.closedBall 0 2
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hV : IsOpen V := isOpen_compl_singleton
  have hSV : S ⊆ V := fun v hv hv₀ => by
    have h := hv.1
    have hz : v = 0 := hv₀
    simp only [hz] at h
    norm_num at h
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (hat : Amb n → Amb n) V :=
    fun v hv => (CompactLocalCentres.hat_ambient_smooth hv).contDiffWithinAt
  obtain ⟨K, hK, hder⟩ := PenaltyJets.exists_iteratedFDeriv_bound hV hsm hS hSV 1
  refine ⟨K, hK, fun R _ τ C F hF hj q q' A hq hfix hch ε hε ht hε' hdist => ?_⟩
  let Q (t : ℝ) (x : Site R R) := spinSegment (q x) (q' x) t
  have hQc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) :
      (Q t x : Amb n) = hat (chordSegment (q x) (q' x) t) := by
    have h := (chordSegment_norm (q x) (q' x) ht.1 ht.2 (hdist x) hε').1
    exact spinSegment_coe _ _ _ (norm_ne_zero_iff.mp (by linarith))
  have hfixed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) (hx : x ∉ A) :
      Q t x = q x := by
    apply Subtype.ext
    rw [hQc t ht x, hfix x hx]
    simp [chordSegment, hat, norm_eq_of_mem_sphere]
  have hpath (t : ℝ) (hu : t ∈ Icc (0 : ℝ) 1) : Q t ∈ chart τ := by
    intro e
    by_cases h : e.1 ∈ A ∨ e.tip ∈ A
    · have h₁ := spinSegment_displacement (q e.1) (q' e.1) hu.1 hu.2 (hdist e.1) hε'
      have h₂ := spinSegment_displacement (q e.tip) (q' e.tip) hu.1 hu.2 (hdist e.tip) hε'
      change ‖(Q t e.1 : Amb n) - Q t e.tip‖ < τ
      have he : (Q t e.1 : Amb n) - Q t e.tip =
          ((Q t e.1 : Amb n) - q e.1) +
            (((q e.1 : Amb n) - q e.tip) - ((Q t e.tip : Amb n) - q e.tip)) := by abel
      rw [he]
      have hb := norm_sub_le ((q e.1 : Amb n) - q e.tip) ((Q t e.tip : Amb n) - q e.tip)
      have hn := norm_add_le ((Q t e.1 : Amb n) - q e.1)
        (((q e.1 : Amb n) - q e.tip) - ((Q t e.tip : Amb n) - q e.tip))
      change ‖(Q t e.1 : Amb n) - q e.1‖ ≤ 2 * ε at h₁
      change ‖(Q t e.tip : Amb n) - q e.tip‖ ≤ 2 * ε at h₂
      linarith [show ‖(q e.1 : Amb n) - q e.tip‖ ≤ τ / 2 from hch e h]
    · simpa only [chord, hfixed t hu e.1 (fun h₁ => h (Or.inl h₁)),
        hfixed t hu e.tip (fun h₂ => h (Or.inr h₂))] using hq e
  have hvel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) :
      HasDerivAt (fun u => (Q u x : Amb n))
        (fderiv ℝ hat (chordSegment (q x) (q' x) t) ((q' x : Amb n) - q x)) t := by
    have hp := chordSegment_norm (q x) (q' x) ht.1 ht.2 (hdist x) hε'
    have h₀ : HasDerivAt (chordSegment (q x) (q' x)) ((q' x : Amb n) - q x) t := by
      change HasDerivAt (fun u : ℝ => (q x : Amb n) + u • ((q' x : Amb n) - q x)) _ t
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const ((q' x : Amb n) - q x)).const_add (q x : Amb n))
    have hn : chordSegment (q x) (q' x) t ≠ 0 := norm_ne_zero_iff.mp (by linarith [hp.1])
    have he : (fun u => (Q u x : Amb n)) =ᶠ[nhds t]
        hat ∘ chordSegment (q x) (q' x) :=
      (h₀.continuousAt.eventually_ne hn).mono fun u hu =>
        spinSegment_coe (q x) (q' x) u hu
    have hhat := ((CompactLocalCentres.hat_ambient_smooth hn).differentiableAt
      (by simp)).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt t hhat h₀).congr_of_eventuallyEq he
  have hsize (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) :
      ‖deriv (fun u => (Q u x : Amb n)) t‖ ≤ K * ε := by
    have hp := chordSegment_norm (q x) (q' x) ht.1 ht.2 (hdist x) hε'
    have hmem : chordSegment (q x) (q' x) t ∈ S := ⟨hp.1, by simpa using hp.2⟩
    have hh : ‖fderiv ℝ hat (chordSegment (q x) (q' x) t)‖ ≤ K := by
      simpa only [norm_iteratedFDeriv_one] using hder _ hmem 1 le_rfl
    rw [(hvel t ht x).deriv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hh (hdist x) (norm_nonneg _) hK)
  have hzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) (hx : x ∉ A) :
      deriv (fun u => (Q u x : Amb n)) t = 0 := by
    rw [(hvel t ht x).deriv, hfix x hx, sub_self, map_zero]
  have h := chartEnergy_along_curve (mul_nonneg hK hε) hF hj Q A hpath
    (fun t ht x => ⟨(hvel t ht x).differentiableAt, hsize t ht x⟩) hzero
  have hQ₀ : Q 0 = q := by
    funext x
    apply Subtype.ext
    rw [hQc _ (left_mem_Icc.mpr zero_le_one)]
    simp [chordSegment, hat, norm_eq_of_mem_sphere]
  have hQ₁ : Q 1 = q' := by
    funext x
    apply Subtype.ext
    rw [hQc _ (right_mem_Icc.mpr zero_le_one)]
    simp [chordSegment, hat, norm_eq_of_mem_sphere]
  rwa [hQ₀, hQ₁] at h

end
end SigmaModel.CompactObservationSelectors
