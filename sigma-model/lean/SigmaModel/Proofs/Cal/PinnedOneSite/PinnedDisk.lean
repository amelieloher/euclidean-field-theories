module

public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Proofs.Stiff.DiskRepresentation.Proof

/-!
# The pinned law in projection coordinates (P2:L4672–4691)

The pinned weight integrates the free sites only. In the graph coordinates of the hemispheres at
the centres, its integral against any function of the free spins is a positive multiple of the
integral against the disk density of the free sites, with the fixed spins entering through their
own coordinates. The multiple depends on the fixed spins and not on the function.
-/

public section

namespace SigmaModel.CalPinnedOneSite

open Compact Stiff Cal Finset MeasureTheory Set Metric
open ConditionalWallLimit DiskRepresentation
open scoped RealInnerProductSpace ENNReal

variable {g : Grid} {d : ℕ}

/-- A unit spin close to a centre has coordinates in the closed disk. -/
theorem exists_disk_coord {T : Amb (d+1)} (hT : ‖T‖ = 1) (e : Amb d →ₗᵢ[ℝ] Amb (d+1))
    (he : ∀ a, ⟪T, e a⟫ = 0) {σ : ℝ} (hσ : σ ≤ 1/2) {q : Amb (d+1)}
    (hq : ‖q‖ = 1) (hclose : ‖q - T‖ ≤ 2 * σ) :
    ∃ u : Amb d, ‖u‖ ≤ diskRadius σ ∧ spinAt T e u = q := by
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, norm_zero] at hT
    exact zero_ne_one hT
  have hrange : LinearMap.range e.toLinearMap = (ℝ ∙ T)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro v ⟨a, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he a)
    · rw [LinearMap.finrank_range_of_inj (show Function.Injective e.toLinearMap from e.injective),
        finrank_euclideanSpace_fin]
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ T)
      rw [finrank_span_singleton hT0, finrank_euclideanSpace_fin] at h
      omega
  set c : ℝ := ⟪T, q⟫ with hc
  have hmem : q - c • T ∈ (ℝ ∙ T)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hT, hc]
    ring
  rw [← hrange] at hmem
  obtain ⟨u, hu⟩ := hmem
  change e u = q - c • T at hu
  have hsq : ‖u‖ ^ 2 = 1 - c ^ 2 := by
    rw [← e.norm_map, hu, norm_sub_sq_real, real_inner_smul_right, norm_smul, hT, hq,
      real_inner_comm, ← hc, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hdist : ‖q - T‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hT, hq, real_inner_comm, ← hc]
    ring
  have hclose2 : ‖q - T‖ ^ 2 ≤ (2 * σ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hclose 2
  have hσ0 : 0 ≤ σ := by linarith [norm_nonneg (q - T)]
  have hc1 : 1 - 2 * σ ^ 2 ≤ c := by nlinarith
  have hσ2 : 0 ≤ 1 - 2 * σ ^ 2 := by nlinarith
  have hc0 : 0 ≤ c := hσ2.trans hc1
  refine ⟨u, ?_, ?_⟩
  · unfold diskRadius
    refine Real.le_sqrt_of_sq_le ?_
    rw [hsq]
    have := pow_le_pow_left₀ hσ2 hc1 2
    linarith
  · have h1 : 1 - ‖u‖ ^ 2 = c ^ 2 := by rw [hsq]; ring
    unfold spinAt
    rw [h1, Real.sqrt_sq hc0, hu]
    abel

/-- The coordinates of all sites: those of `S` from `z`, the others from `α`. -/
@[expose] noncomputable def fullSite (S : Finset g.X) (z : EuclidCoords S d) (α : g.X → Amb d) :
    g.X → Amb d :=
  fun x => if h : x ∈ S then euclidSite z ⟨x, h⟩ else α x

/-- The free spins at the coordinates `z`. -/
@[expose] noncomputable def freeSpins (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (S : Finset g.X) (z : EuclidCoords S d) :
    S → Amb (d+1) :=
  fun x => spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (euclidSite z x)

private theorem sum_sites (B : Finset g.Y) (f : g.X → ℝ) :
    ∑ x, f x = (∑ x : freeSites g B, f x.val) + ∑ x : fixedSites g B, f x.val := by
  rw [sum_coe_sort (freeSites g B) f, sum_coe_sort (fixedSites g B) f, add_comm]
  exact (sum_sdiff (subset_univ _)).symm

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)}

private theorem sigma_bounds (H : Setting D V e) :
    0 < D.tests.σ ∧ 0 ≤ 1 - 2 * D.tests.σ ^ 2 ∧ diskRadius D.tests.σ < 1 := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have h := H.σ_le
  refine ⟨hσ, by nlinarith, ?_⟩
  exact (DiskRepresentation.diskRadius_le_two_mul hσ.le).trans_lt (by linarith)

/-- The pinned weight vanishes unless every free spin is close to its centre. -/
private theorem near_of_weight_ne_zero (H : Setting D V e) (B : Finset g.Y)
    (a : Config (fixedSites g B) (d+1)) {q : Config (freeSites g B) (d+1)}
    (h : pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V a q ≠ 0)
    (x : freeSites g B) :
    ‖(q x : Amb (d+1)) - D.centres V x.val‖ < 2 * D.tests.σ := by
  have hσ := (sigma_bounds H).1
  unfold pinnedWeight at h
  dsimp only at h
  split_ifs at h with hc
  swap
  · exact absurd rfl h
  have hξ := prod_ne_zero_iff.mp (right_ne_zero_of_mul h) x.val x.property
  unfold Tests.ξ at hξ
  split_ifs at hξ with hr
  swap
  · exact absurd rfl hξ
  have hfill : pinnedFill B q a x.val = q x := by simp [pinnedFill, x.property]
  unfold residualChord at hr
  rw [hfill] at hr
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  linarith

/-- The pinned weight is nonnegative. -/
theorem pinnedWeight_nonneg (H : Setting D V e) (B : Finset g.Y)
    (c : Config (fixedSites g B) (d+1)) (u : Config (freeSites g B) (d+1)) :
    0 ≤ pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V c u := by
  unfold pinnedWeight
  dsimp only
  split_ifs with hc
  swap
  · exact le_rfl
  have hZ : 0 < D.Z (pinnedFill B u c, V) := by
    obtain ⟨_, _, _, _, hh⟩ := H.history
    exact hh.2.2.1 (pinnedFill B u c, V) ⟨hc, H.chartV⟩
  refine mul_nonneg (mul_nonneg (Real.exp_nonneg _) hZ.le) (prod_nonneg fun x _ => ?_)
  unfold Tests.ξ
  split_ifs
  exacts [Real.exp_nonneg _, le_rfl]

/-- The pinned weight with the area factor is the disk density, times a factor of the fixed
spins. -/
private theorem weight_on_disk (H : Setting D V e) (B : Finset g.Y)
    (a : Config (fixedSites g B) (d+1)) (α : g.X → Amb d)
    (hα : ∀ x : fixedSites g B, ‖α x.val‖ ≤ diskRadius D.tests.σ ∧
      spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (α x.val) = (a x : Amb (d+1)))
    {z : EuclidCoords (freeSites g B) d} (hz : z ∈ diskDomain D.tests.σ)
    {q : Config (freeSites g B) (d+1)}
    (hq : ∀ x, (q x : Amb (d+1)) = freeSpins D V e (freeSites g B) z x) :
    pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V a q *
        ∏ x, (Real.sqrt (1 - ‖euclidSite z x‖ ^ 2))⁻¹ =
      Real.exp (∑ x : fixedSites g B, (Real.log (1 - ‖α x.val‖ ^ 2) / 2 -
          D.b * D.tests.ζ * D.tests.B (D.tests.kpen * D.tests.δ)
            ‖(a x : Amb (d+1)) - D.centres V x.val‖)) *
        Real.exp (-D.b * (core D V e (fullSite (freeSites g B) z α) +
          ∑ k, diskSite D.tests D.b (euclidSite z k))) := by
  classical
  obtain ⟨hσ, hσ2, hr1⟩ := sigma_bounds H
  set u : g.X → Amb d := fullSite (freeSites g B) z α with hu
  have hfree (x : freeSites g B) : u x.val = euclidSite z x := by
    rw [hu, fullSite, dite_eq_left x.property]
  have hfixed (x : fixedSites g B) : u x.val = α x.val := by
    rw [hu, fullSite, dite_eq_right (mem_sdiff.mp x.property).2]
  have hu2 (x : g.X) : ‖u x‖ ≤ diskRadius D.tests.σ := by
    by_cases hx : x ∈ freeSites g B
    · rw [hfree ⟨x, hx⟩]
      exact (hz _).le
    · have hx' : x ∈ fixedSites g B := by simp [fixedSites, hx]
      rw [hfixed ⟨x, hx'⟩]
      exact (hα ⟨x, hx'⟩).1
  have hu1 (x : g.X) : ‖u x‖ < 1 := (hu2 x).trans_lt hr1
  have hS (x : g.X) : ‖(D.centres V x : Amb (d+1))‖ = 1 := by simp
  set Q : Config g.X (d+1) := pinnedFill B q a with hQdef
  have hQ (x : g.X) : (Q x : Amb (d+1)) = spinAt (D.centres V x : Amb (d+1)) (e x) (u x) := by
    by_cases hx : x ∈ freeSites g B
    · have h1 : Q x = q ⟨x, hx⟩ := by simp [hQdef, pinnedFill, hx]
      rw [h1, hq, hfree ⟨x, hx⟩]
      rfl
    · have hx' : x ∈ fixedSites g B := by simp [fixedSites, hx]
      have h1 : Q x = a ⟨x, hx'⟩ := by simp [hQdef, pinnedFill, hx]
      rw [h1, hfixed ⟨x, hx'⟩]
      exact (hα ⟨x, hx'⟩).2.symm
  have hQc : Q ∈ chart D.tests.τ := by
    refine (H.near Q fun x => ?_).1
    rw [hQ]
    refine (norm_spinAt_sub_le (e x) (hS x) (H.orth x) (hu1 x).le).trans ?_
    have := (hu2 x).trans (DiskRepresentation.diskRadius_le_two_mul hσ.le)
    linarith
  have hZ : 0 < D.Z (Q, V) := by
    obtain ⟨_, _, _, _, hh⟩ := H.history
    exact hh.2.2.1 (Q, V) ⟨hQc, H.chartV⟩
  set s : g.X → ℝ := fun x => 1 - Real.sqrt (1 - ‖u x‖ ^ 2) with hs
  have hs0 (x : g.X) : 0 ≤ s x :=
    sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
  have hchord (x : g.X) : residualChord Q (D.centres V) x = Real.sqrt (2 * s x) := by
    unfold residualChord
    rw [hQ]
    exact norm_spinAt_sub (e x) (hS x) (H.orth x) (hu1 x).le
  have hxi (x : freeSites g B) : D.tests.ξ (residualChord Q (D.centres V) x.val) =
      Real.exp (-D.tests.wall (s x.val)) := by
    have hlt : s x.val < 2 * D.tests.σ ^ 2 := by
      refine (norm_lt_diskRadius_iff hσ2 _).mp ?_
      rw [hfree]
      exact hz _
    rw [hchord, xi_chord _ (hs0 _), ite_eq_left hlt]
  set Bs : g.X → ℝ := fun x =>
    D.tests.B (D.tests.kpen * D.tests.δ) (residualChord Q (D.centres V) x) with hBs
  have hBfixed (x : fixedSites g B) : D.tests.B (D.tests.kpen * D.tests.δ)
      ‖(a x : Amb (d+1)) - D.centres V x.val‖ = Bs x.val := by
    have h1 : Q x.val = a x := by
      simp [hQdef, pinnedFill, (mem_sdiff.mp x.property).2]
    simp only [hBs, residualChord, h1]
  have hdres : D.tests.Dres Q (D.centres V) =
      D.tests.ζ * ((∑ x : freeSites g B, Bs x.val) + ∑ x : fixedSites g B, Bs x.val) := by
    rw [← sum_sites B Bs]
    rfl
  have hsite : ∑ k, diskSite D.tests D.b (euclidSite z k) =
      D.tests.ζ * (∑ x : freeSites g B, Bs x.val) +
        (∑ x : freeSites g B, D.tests.wall (s x.val)) / D.b := by
    rw [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [hBs, hs, hchord, hfree]
    rfl
  have harea : ∏ x, (Real.sqrt (1 - ‖euclidSite z x‖ ^ 2))⁻¹ =
      Real.exp (-(∑ x : freeSites g B, Real.log (1 - ‖u x.val‖ ^ 2)) / 2) := by
    rw [← sum_neg_distrib, sum_div, Real.exp_sum]
    refine prod_congr rfl fun x _ => ?_
    have h1 : 0 < 1 - ‖u x.val‖ ^ 2 :=
      sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (hu1 _) two_ne_zero)
    rw [← hfree, neg_div, ← Real.log_sqrt h1.le, Real.exp_neg,
      Real.exp_log (Real.sqrt_pos.mpr h1)]
  have hcore : core D V e u = D.incoming.U Q + g.Wzero D.φ Q V - Real.log (D.Z (Q, V)) / D.b +
      ((∑ x : freeSites g B, Real.log (1 - ‖u x.val‖ ^ 2)) +
        ∑ x : fixedSites g B, Real.log (1 - ‖u x.val‖ ^ 2)) / (2 * D.b) := by
    have h1 : spins D V e u = fun x => (Q x : Amb (d+1)) := funext fun x => (hQ x).symm
    rw [← sum_sites B fun x => Real.log (1 - ‖u x‖ ^ 2)]
    unfold core
    rw [h1, CompactLocalCentres.normalizedExtension_coe]
  have hw : pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V a q =
      Real.exp (-D.b * (D.incoming.U Q + g.Wzero D.φ Q V + D.tests.Dres Q (D.centres V))) *
        D.Z (Q, V) * Real.exp (∑ x : freeSites g B, -D.tests.wall (s x.val)) := by
    unfold pinnedWeight
    dsimp only
    rw [ite_eq_left hQc, ← prod_coe_sort, Real.exp_sum]
    simp only [hxi, ← hQdef]
  have hfix : ∑ x : fixedSites g B, (Real.log (1 - ‖α x.val‖ ^ 2) / 2 -
        D.b * D.tests.ζ * D.tests.B (D.tests.kpen * D.tests.δ)
          ‖(a x : Amb (d+1)) - D.centres V x.val‖) =
      (∑ x : fixedSites g B, Real.log (1 - ‖u x.val‖ ^ 2)) / 2 -
        D.b * D.tests.ζ * ∑ x : fixedSites g B, Bs x.val := by
    rw [sum_sub_distrib, ← sum_div, ← mul_sum]
    simp only [hfixed, hBfixed]
  have hb : D.b ≠ 0 := H.b_pos.ne'
  have hZe : D.Z (Q, V) = Real.exp (Real.log (D.Z (Q, V))) := (Real.exp_log hZ).symm
  rw [hw, harea, hfix, hdres, hsite, hcore, sum_neg_distrib]
  conv_lhs => rw [hZe]
  simp only [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **The change of variables for the pinned weight**: its integral against a function of the
free spins is a positive multiple of the integral against the disk density. -/
theorem integral_mul_pinnedWeight (H : Setting D V e) (B : Finset g.Y)
    (a : Config (fixedSites g B) (d+1)) (α : g.X → Amb d)
    (hα : ∀ x : fixedSites g B, ‖α x.val‖ ≤ diskRadius D.tests.σ ∧
      spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (α x.val) = (a x : Amb (d+1)))
    (G : EuclidCoords (freeSites g B) d → ℝ)
    (hG : ∀ z ∈ diskDomain D.tests.σ, G z = core D V e (fullSite (freeSites g B) z α) +
      ∑ k, diskSite D.tests D.b (euclidSite z k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Config (freeSites g B) (d+1) → ℝ,
      ∫ q, f q * pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V a q
          ∂productUnif (freeSites g B) (d+1) =
        C * ∫ z in diskDomain D.tests.σ,
          normalizedExtension f (freeSpins D V e (freeSites g B) z) * Real.exp (-D.b * G z) := by
  classical
  obtain ⟨hσ, hσ2, hr1⟩ := sigma_bounds H
  set w := pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V a with hw
  set T : freeSites g B → Amb (d+1) := fun x => (D.centres V x.val : Amb (d+1)) with hTdef
  have hS (x : freeSites g B) : ‖T x‖ = 1 := by simp [hTdef]
  have horth (x : freeSites g B) (v : Amb d) : ⟪T x, e x.val v⟫ = 0 := H.orth x.val v
  set σs : ℝ := ((volume : Measure (Amb (d+1))).toSphere univ).toReal with hσs
  have hσs0 : 0 < σs :=
    ENNReal.toReal_pos (sphere_measure_ne_zero (Nat.succ_pos d)) (measure_ne_top _ _)
  set K : ℝ := Real.exp (∑ x : fixedSites g B, (Real.log (1 - ‖α x.val‖ ^ 2) / 2 -
      D.b * D.tests.ζ * D.tests.B (D.tests.kpen * D.tests.δ)
        ‖(a x : Amb (d+1)) - D.centres V x.val‖)) with hK
  set n := Fintype.card (freeSites g B)
  refine ⟨(σs ^ n)⁻¹ * K, mul_pos (inv_pos.mpr (pow_pos hσs0 _)) (Real.exp_pos _), fun f => ?_⟩
  set Φ : Config (freeSites g B) (d+1) → ℝ := fun q => f q * w q with hΦ
  have hinner (q : Config (freeSites g B) (d+1)) (h : Φ q ≠ 0) (x : freeSites g B) :
      0 < ⟪T x, (q x : Amb (d+1))⟫ := by
    have h1 := near_of_weight_ne_zero H B a (right_ne_zero_of_mul h) x
    have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    have h3 : ‖(q x : Amb (d+1))‖ = 1 := by simp
    change ‖(q x : Amb (d+1)) - T x‖ ^ 2 < (2 * D.tests.σ) ^ 2 at h2
    rw [norm_sub_sq_real, h3, hS, real_inner_comm] at h2
    have h4 : D.tests.σ ^ 2 ≤ (1/128) ^ 2 := pow_le_pow_left₀ hσ.le H.σ_le 2
    nlinarith
  have hcv := integral_tangent_coords T (fun x => e x.val) hS horth Φ hinner
  have hpt (z : EuclidCoords (freeSites g B) d) :
      (univ.pi fun _ : freeSites g B => ball (0 : Amb d) 1).indicator
        (fun s => normalizedExtension Φ (fun x => spinAt (T x) (e x.val) (s x)) *
          ∏ x, (Real.sqrt (1 - ‖s x‖^2))⁻¹) (fun x => euclidSite z x) =
      K * (diskDomain D.tests.σ).indicator (fun z =>
        normalizedExtension f (freeSpins D V e (freeSites g B) z) *
          Real.exp (-D.b * G z)) z := by
    -- the spins as a configuration, inside the unit disks
    have hcfg (h1 : ∀ x, ‖euclidSite z x‖ < 1) :
        ∃ q : Config (freeSites g B) (d+1),
          (fun x => (q x : Amb (d+1))) = freeSpins D V e (freeSites g B) z := by
      have hn (x : freeSites g B) : ‖freeSpins D V e (freeSites g B) z x‖ = 1 :=
        norm_spinAt_sq (e x.val) (hS x) (horth x) (h1 x).le
      exact ⟨fun x => ⟨_, mem_sphere_zero_iff_norm.mpr (hn x)⟩, rfl⟩
    have hspin : (fun x => spinAt (T x) (e x.val) (euclidSite z x)) =
        freeSpins D V e (freeSites g B) z := rfl
    by_cases hz : z ∈ diskDomain D.tests.σ
    · have h1 (x : freeSites g B) : ‖euclidSite z x‖ < 1 := (hz x).trans hr1
      obtain ⟨q, hq⟩ := hcfg h1
      rw [indicator_of_mem (show (fun x => euclidSite z x) ∈
        univ.pi fun _ : freeSites g B => ball (0 : Amb d) 1 from fun x _ => by simpa using h1 x),
        indicator_of_mem hz]
      dsimp only
      rw [hspin, ← hq, CompactLocalCentres.normalizedExtension_coe,
        CompactLocalCentres.normalizedExtension_coe, hG z hz, hΦ]
      dsimp only
      rw [mul_assoc, hw, weight_on_disk H B a α hα hz (congrFun hq), ← hK]
      ring
    rw [indicator_of_notMem hz, mul_zero]
    refine indicator_apply_eq_zero.mpr fun h1 => ?_
    have h1' (x : freeSites g B) : ‖euclidSite z x‖ < 1 := by simpa using h1 x (mem_univ x)
    obtain ⟨x, hx⟩ : ∃ x, diskRadius D.tests.σ ≤ ‖euclidSite z x‖ := by
      by_contra h
      push Not at h
      exact hz h
    obtain ⟨q, hq⟩ := hcfg h1'
    have h0 : w q = 0 := by
      by_contra h
      have h2 := near_of_weight_ne_zero H B a h x
      rw [show (q x : Amb (d+1)) = freeSpins D V e (freeSites g B) z x from congrFun hq x] at h2
      have h3 : ‖freeSpins D V e (freeSites g B) z x - T x‖ =
          Real.sqrt (2 * (1 - Real.sqrt (1 - ‖euclidSite z x‖ ^ 2))) :=
        norm_spinAt_sub (e x.val) (hS x) (horth x) (h1' x).le
      change ‖freeSpins D V e (freeSites g B) z x - T x‖ < 2 * D.tests.σ at h2
      rw [h3, Real.sqrt_lt' (by positivity)] at h2
      refine not_lt_of_ge hx ((norm_lt_diskRadius_iff hσ2 _).mpr ?_)
      nlinarith
    dsimp only
    rw [hspin, ← hq, CompactLocalCentres.normalizedExtension_coe, hΦ]
    dsimp only
    rw [h0, mul_zero, zero_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_indicator (DiskRepresentation.isOpen_diskDomain _).measurableSet] at hcv
  have h0 : σs ^ n ≠ 0 := (pow_pos hσs0 _).ne'
  rw [mul_assoc, hcv, ← hσs, inv_mul_cancel_left₀ h0]

/-! ## The pinned law of an event, and the total variation -/

/-- The free sites grow with the set of blocks. -/
theorem freeSites_mono {A B : Finset g.Y} (h : A ⊆ B) : freeSites g A ⊆ freeSites g B := by
  intro x hx
  simp only [freeSites, mem_filter_univ] at hx ⊢
  exact h hx

/-- The probability under the pinned law of an event of the free spins of `A`. -/
theorem pinnedLaw_read_real {n : ℕ} {A B : Finset g.Y} (hAB : A ⊆ B) (φ : ℝ → ℝ) (t : Tests)
    (b : ℝ) (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n)
    (a : Config (fixedSites g B) n)
    (hint : Integrable (pinnedWeight B φ t b U S Z V a) (productUnif (freeSites g B) n))
    (hnn : ∀ u, 0 ≤ pinnedWeight B φ t b U S Z V a u)
    {E : Set (Config (freeSites g A) n)} (hE : MeasurableSet E) :
    ((pinnedLaw B φ t b U S Z V a).map
        (fun q (x : freeSites g A) => q x.val)).real E =
      (∫ u, E.indicator 1 (fun x : freeSites g A => u ⟨x.val, freeSites_mono hAB x.property⟩) *
          pinnedWeight B φ t b U S Z V a u ∂productUnif (freeSites g B) n) /
        ∫ u, pinnedWeight B φ t b U S Z V a u ∂productUnif (freeSites g B) n := by
  set w := pinnedWeight B φ t b U S Z V a with hw
  set μ := productUnif (freeSites g B) n with hμ
  set rd : Config (freeSites g B) n → Config (freeSites g A) n :=
    fun u x => u ⟨x.val, freeSites_mono hAB x.property⟩ with hrd
  have hrdm : Measurable rd := by
    refine Continuous.measurable (continuous_pi fun x => ?_)
    exact continuous_apply _
  have hfill : Measurable fun u : Config (freeSites g B) n => pinnedFill B u a := by
    refine Continuous.measurable (continuous_pi fun x => ?_)
    by_cases hx : x ∈ freeSites g B
    · simp only [pinnedFill, dite_eq_left hx]
      exact continuous_apply _
    · simp only [pinnedFill, dite_eq_right hx]
      exact continuous_const
  have hread : Measurable fun (q : Config g.X n) (x : freeSites g A) => q x.val :=
    (continuous_pi fun x => continuous_apply _).measurable
  have hcomp : (fun u => (fun x : freeSites g A => pinnedFill B u a x.val)) = rd := by
    funext u x
    simp [hrd, pinnedFill, freeSites_mono hAB x.property]
  have hmass (F : Set (Config (freeSites g B) n)) (hF : MeasurableSet F) :
      (μ.withDensity fun u => ENNReal.ofReal (w u)) F = ENNReal.ofReal (∫ u in F, w u ∂μ) := by
    rw [withDensity_apply _ hF, ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall hnn)]
  have h0 : ∀ F : Set (Config (freeSites g B) n), 0 ≤ ∫ u in F, w u ∂μ := fun F =>
    integral_nonneg hnn
  have h1 : ∫ u, E.indicator 1 (rd u) * w u ∂μ = ∫ u in rd ⁻¹' E, w u ∂μ := by
    rw [← integral_indicator (hrdm hE)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : rd u ∈ E
    · simp [hu, show u ∈ rd ⁻¹' E from hu]
    · simp [hu, show u ∉ rd ⁻¹' E from hu]
  unfold pinnedLaw
  rw [Measure.map_map hread hfill, measureReal_def, Measure.map_apply (hread.comp hfill) hE]
  change (normalize (μ.withDensity fun u => ENNReal.ofReal (w u))
    ((fun u => (fun x : freeSites g A => pinnedFill B u a x.val)) ⁻¹' E)).toReal = _
  rw [hcomp, h1, normalize, Measure.smul_apply, smul_eq_mul, hmass _ MeasurableSet.univ,
    hmass _ (hrdm hE), Measure.restrict_univ, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_ofReal (h0 _), div_eq_inv_mul]

/-- The total variation of two finite measures is bounded by a bound on all events. -/
theorem tv_toReal_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ E, MeasurableSet E → |μ.real E - ν.real E| ≤ K) : (Bg.tv μ ν).toReal ≤ K := by
  refine ENNReal.toReal_le_of_le_ofReal hK (iSup₂_le fun E hE => ?_)
  have h1 := abs_le.mp (h E hE)
  rw [← ofReal_measureReal (μ := μ) (s := E), ← ofReal_measureReal (μ := ν) (s := E),
    ← ENNReal.ofReal_sub _ measureReal_nonneg, ← ENNReal.ofReal_sub _ measureReal_nonneg]
  rcases le_total (μ.real E) (ν.real E) with hle | hle
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle), zero_add]
    exact ENNReal.ofReal_le_ofReal (by linarith [h1.1])
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle), add_zero]
    exact ENNReal.ofReal_le_ofReal h1.2

end SigmaModel.CalPinnedOneSite
