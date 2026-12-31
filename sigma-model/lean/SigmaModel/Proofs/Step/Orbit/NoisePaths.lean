module

public import SigmaModel.Proofs.Step.Orbit.SampleArrays
public import SigmaModel.Proofs.Step.Orbit.RelativeGeometry
public import SigmaModel.Proofs.Step.Orbit.SegmentBudget
public import SigmaModel.Proofs.Step.Orbit.NoiseDifference
public import SigmaModel.Proofs.Step.Orbit.PositiveField

/-! Removal of a fixed small Gaussian displacement from a short old term, before
Gaussian integration (L1831–L1835, L1842–L1857). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter DensityTransferBound
open scoped Topology

theorem noise_path_bound (n r : ℕ) (hr : 4 ≤ r) :
    ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧
      ∀ {D G 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [AddCommGroup G]
        [RCLike 𝕜] (T : Periods G) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
        (f : Config G n → 𝕜) (q₁ q₀ p e : D → Config G n) (e₀ : Sph n)
        (noise : G → Amb n) (u N A J : ℝ),
      0 < u → u ≤ 1 → 0 ≤ J → A ≤ δ → R * A ^ 2 / u ≤ 1 →
      T.IsTermAt r u x Q E f N →
      let I := T.sites E
      let w := fun y => min 1 (u * (1 + (T.graphDist y x : ℝ)) ^ 8)
      (∀ y ∈ I,
        LiftFlatScore.JetAt r (fun t => (p t y : Amb n) - e₀) 0 A ∧
        LiftFlatScore.JetAt r (fun t => (e t y : Amb n) - e₀) 0 A ∧
        ‖noise y‖ ≤ A ∧ ‖noise y‖ ≤ J ∧
        (fun t => (q₁ t y : Amb n)) =ᶠ[𝓝 0] fun t =>
          (chartSpin (e t y) (tang (e t y : Amb n) ((p t y : Amb n) + noise y)) : Amb n)) →
      (∀ y ∈ I, (fun t => (q₀ t y : Amb n)) =ᶠ[𝓝 0] fun t =>
        (chartSpin (e t y) (tang (e t y : Amb n) (p t y : Amb n)) : Amb n)) →
      (∀ y ∈ I, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun t => (p t y : Amb n) - p t x) 0‖ ≤ w y) →
      (∀ y ∈ I, ‖(q₀ 0 y : Amb n) - e₀‖ ≤ 1 / 4 ∧ ‖(q₁ 0 y : Amb n) - e₀‖ ≤ 1 / 4) →
      (∀ b ∈ E, ‖T.diff (q₀ 0) b‖ ≤ u / 2 ∧ ‖T.diff (q₁ 0) b‖ ≤ u / 2) →
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun t => f (q₁ t) - f (q₀ t)) 0‖ ≤
        C * N * (R * A ^ 2 / u + J / u) := by
  classical
  obtain ⟨δ, R, hδ, hR, hsample⟩ := sample_array_expansion n r
  obtain ⟨C, hC, hseg⟩ := anchored_segment_budget n r
  let L := 1 + ∑ j ∈ Finset.range 4, (Fintype.card (OrderedFinpartition j) : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨δ, 64 * L * C, R, hδ, by positivity, hR, ?_⟩
  intro D G 𝕜 _ _ _ _ T x Q E f q₁ q₀ p e e₀ noise u N A J hu hu1 hJ hA hsmall hf
    I w hfields hzero hpred hclose hchord
  have hx : x ∈ I := hf.supp.1
  have hA0 := (hfields x hx).1.nonneg
  have hw (i : I) : u ≤ w i := le_min hu1
    (le_mul_of_one_le_right hu.le (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have hw0 (i : I) : 0 < w i := hu.trans_le (hw i)
  have hw' (y : G) (hy : y ∈ I) : 0 < w y := hw0 ⟨y, hy⟩
  have h₁ := hsample T x Q E f q₁ p e e₀ noise u N A hu hu1 hA hf
    (fun y hy => ⟨(hfields y hy).1, (hfields y hy).2.1, (hfields y hy).2.2.1,
      (hfields y hy).2.2.2.2⟩)
  have h₀ := hsample T x Q E f q₀ p e e₀ (fun _ => 0) u N A hu hu1 hA hf
    (fun y hy => ⟨(hfields y hy).1, (hfields y hy).2.1, by simpa using hA0,
      by simpa only [add_zero] using hzero y hy⟩)
  let z₁ := fun t (i : I) => (w i)⁻¹ • tang (e₀ : Amb n)
    (poleRotation (q₁ t x) e₀ (q₁ t i : Amb n))
  let z₀ := fun t (i : I) => (w i)⁻¹ • tang (e₀ : Amb n)
    (poleRotation (q₀ t x) e₀ (q₀ t i : Amb n))
  let v := fun t (i : I) => (w i)⁻¹ • tang (e₀ : Amb n) ((p t i : Amb n) - p t x)
  let g := fun i : I => (w i)⁻¹ • tang (e₀ : Amb n) (noise i - noise x)
  let ε := R * A ^ 2 / u
  let err₁ := fun t => z₁ t - v t - g
  let err₀ := fun t => z₀ t - v t
  have he₁ : LiftFlatScore.JetAt r err₁ 0 ε := h₁.1
  have he₀ : LiftFlatScore.JetAt r err₀ 0 ε := by
    have hz : (fun i : I => (w i)⁻¹ • tang (e₀ : Amb n) ((0 : Amb n) - 0)) = 0 := by
      funext i
      simp [tang]
    have hh : LiftFlatScore.JetAt r
        (fun t => z₀ t - v t - (fun i : I => (w i)⁻¹ • tang (e₀ : Amb n) (0 - 0))) 0 ε := h₀.1
    rw [hz] at hh
    simpa only [err₀, sub_zero] using hh
  have hv := pi_positive_bound (q := v) (x := 0) (B := 1) (by norm_num)
    (r := r) (fun i => by
      have h := (hfields i i.property).1.smooth.sub (hfields x hx).1.smooth
      have heq : (fun t => (p t i : Amb n) - p t x) =
          fun t => ((p t i : Amb n) - e₀) - ((p t x : Amb n) - e₀) := by funext t; abel
      have hv' : ContDiffAt ℝ r (fun t => (p t i : Amb n) - p t x) 0 := heq ▸ h
      exact (tangL (e₀ : Amb n)).contDiff.contDiffAt.comp 0 hv' |>.const_smul _) ?_
  · have hg : ‖g‖ ≤ 2 * J / u := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      change ‖(w i)⁻¹ • tang (e₀ : Amb n) (noise i - noise x)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw0 i))]
      have hnj : ‖noise i - noise x‖ ≤ 2 * J := by
        exact (norm_sub_le _ _).trans ((add_le_add (hfields i i.property).2.2.2.1
          (hfields x hx).2.2.2.1).trans_eq (by ring))
      refine (mul_le_mul_of_nonneg_left ((tang_norm_le e₀ _).trans hnj)
        (by positivity)).trans ?_
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ hu (hw i)) (by positivity)).trans_eq (by ring)
    have heq₁ : z₁ = fun t => v t + err₁ t + g := by funext t; dsimp [err₁]; abel
    have heq₀ : z₀ = fun t => v t + err₀ t := by funext t; dsimp [err₀]; abel
    have hsm₁ : ContDiffAt ℝ r z₁ 0 := heq₁ ▸
      ((hv.1.add he₁.smooth).add contDiffAt_const)
    have hsm₀ : ContDiffAt ℝ r z₀ 0 := heq₀ ▸ hv.1.add he₀.smooth
    have hpos₁ (j : ℕ) (hj : j ≤ r) (hjp : 0 < j) : ‖iteratedFDeriv ℝ j z₁ 0‖ ≤ 2 := by
      have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
      rw [heq₁]
      have hsum : ContDiffAt ℝ j (v + err₁) 0 := (hv.1.add he₁.smooth).of_le hj'
      change ‖iteratedFDeriv ℝ j (v + err₁ + fun _ => g) 0‖ ≤ _
      rw [iteratedFDeriv_add_apply hsum (show ContDiffAt ℝ j (fun _ : D => g) 0 from
        contDiffAt_const),
        iteratedFDeriv_const_of_ne hjp.ne', Pi.zero_apply, add_zero,
        iteratedFDeriv_add_apply (hv.1.of_le hj') (he₁.smooth.of_le hj')]
      exact (norm_add_le _ _).trans ((add_le_add (hv.2 j hj hjp)
        (he₁.norm_le j hj)).trans (by dsimp [ε]; linarith))
    have hpos₀ (j : ℕ) (hj : j ≤ r) (hjp : 0 < j) : ‖iteratedFDeriv ℝ j z₀ 0‖ ≤ 2 := by
      have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
      rw [heq₀]
      change ‖iteratedFDeriv ℝ j (v + err₀) 0‖ ≤ _
      rw [iteratedFDeriv_add_apply (hv.1.of_le hj') (he₀.smooth.of_le hj')]
      exact (norm_add_le _ _).trans ((add_le_add (hv.2 j hj hjp)
        (he₀.norm_le j hj)).trans (by dsimp [ε]; linarith))
    have hd : LiftFlatScore.JetAt r (fun t => z₁ t - z₀ t) 0 (2 * ε + 2 * J / u) := by
      have hh : (fun t => z₁ t - z₀ t) = fun t => err₁ t - err₀ t + g := by
        funext t
        dsimp [err₁, err₀]
        abel
      rw [hh]
      exact ((he₁.sub he₀).add (LiftFlatScore.JetAt.const _ g _)).mono (by linarith)
    have hgeo₁ := relative_geometry T E x (q₁ 0) e₀ w hx hw'
      (fun y hy => (hclose y hy).2)
    have hgeo₀ := relative_geometry T E x (q₀ 0) e₀ w hx hw'
      (fun y hy => (hclose y hy).1)
    let F := fun t => f (anchoredChart I e₀ w t)
    have hF := hseg T x Q E f e₀ u N hu hf (z₀ 0) (z₁ 0) hgeo₀.1 hgeo₁.1
      (fun k hk => (hgeo₀.2 k hk).trans (hchord k hk).1)
      (fun k hk => (hgeo₁.2 k hk).trans (hchord k hk).2)
    have hN : 0 ≤ N := (norm_nonneg _).trans
      (Tools.jetLe_value hf.bound.2 hu (fun _ => e₀) (by intro b _; simp [Periods.diff, hu]))
    have hEq : (fun t => f (q₁ t) - f (q₀ t)) =ᶠ[𝓝 0] (F ∘ z₁) - (F ∘ z₀) := by
      filter_upwards [h₁.2, h₀.2] with t h₁ h₀
      exact congrArg₂ (· - ·) h₁ h₀
    intro j hj
    rw [(hEq.iteratedFDeriv ℝ j).eq_of_nhds]
    have hF' (y : I → Amb n) (hy : y ∈ segment ℝ (z₀ 0) (z₁ 0)) :
        LiftFlatScore.JetAt (3 + 1) F y (C * N) :=
      ⟨(hF y hy).smooth.of_le (by exact_mod_cast hr), fun k hk =>
        (hF y hy).norm_le k (hk.trans hr)⟩
    have h := segment_comp_difference (r := 3) (p := z₁) (q := z₀) (f := F)
      (A := 2) (B := C * N) (δ := 2 * ε + 2 * J / u) (by norm_num) (by positivity)
      (by dsimp [ε]; positivity)
      (hsm₁.of_le (by exact_mod_cast (show 3 ≤ r by omega)))
      (hsm₀.of_le (by exact_mod_cast (show 3 ≤ r by omega)))
      (fun k hk hp => hpos₁ k (by omega) hp) (fun k hk hp => hpos₀ k (by omega) hp)
      ⟨hd.smooth.of_le (by exact_mod_cast (show 3 ≤ r by omega)), fun k hk =>
        hd.norm_le k (by omega)⟩ hF' j hj
    refine h.trans ?_
    have hLj : (Fintype.card (OrderedFinpartition j) : ℝ) ≤ L := by
      dsimp [L]
      have hh := Finset.single_le_sum (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega : j < 4))
      linarith
    have hpow : (2 : ℝ) ^ j ≤ 8 := pow_le_pow_right₀ (by norm_num) hj |>.trans_eq (by norm_num)
    have hj4 : ((j + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : j + 1 ≤ 4)
    calc
      _ ≤ L * 4 * (C * N) * (2 * ε + 2 * J / u) * 8 := by gcongr
      _ = _ := by dsimp [ε]; ring
  · intro i j hj hjp
    let m : D → Amb n := fun t => (p t i : Amb n) - p t x
    have hsm : ContDiffAt ℝ r m 0 := by
      convert (hfields i i.property).1.smooth.sub (hfields x hx).1.smooth using 1
      funext t
      dsimp [m]
      abel
    let L' : Amb n →L[ℝ] Amb n := (w i)⁻¹ • tangL (e₀ : Amb n)
    have hnorm : ‖L'‖ ≤ (w i)⁻¹ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro a
      change ‖(w i)⁻¹ • tangL (e₀ : Amb n) a‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw0 i))]
      exact mul_le_mul_of_nonneg_left (tang_norm_le e₀ a) (by positivity)
    change ‖iteratedFDeriv ℝ j (L' ∘ m) 0‖ ≤ 1
    rw [L'.iteratedFDeriv_comp_left hsm (by exact_mod_cast hj)]
    exact (L'.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul hnorm (hpred i i.property j hj hjp) (by positivity) (by positivity)).trans_eq
        (inv_mul_cancel₀ (hw0 i).ne'))

end SigmaModel.Orbit
