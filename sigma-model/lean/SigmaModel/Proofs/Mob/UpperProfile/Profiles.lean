module

public import SigmaModel.Proofs.Mob.UpperProfile.Strip

/-! Fold the profiles and identify their variance test, L5651–L5665. -/

public section

namespace SigmaModel.MobUpperProfile

open FiniteLaplacian FiniteDifferences Classical

noncomputable section

/-- The scaled potential on the lifted square. -/
@[expose] def scaledProfile {R : ℕ} [NeZero R] {ζ : ℝ → ℝ}
    (hζ : IsMobWaveCutoff ζ) (o : Lattice) (s : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (k : Site R R) : Lattice →₀ ℂ :=
  (((1 + r ^ 2 * torusSymbol k)⁻¹ * r ^ 2 : ℝ) : ℂ) • liftedProfile hζ o s hr k

theorem mapDomain_lap_proj {R : ℕ} [NeZero R] (f : Lattice →₀ ℂ) :
    Finsupp.mapDomain (Periods.square R R).proj (lap unitStep f) =
      lap (step R R) (Finsupp.mapDomain (Periods.square R R).proj f) := by
  apply mapDomain_lap
  · intro x a
    rw [map_add, map_zero, sub_zero]
  · intro i
    rw [map_zero, sub_zero, proj_unitStep]

/-- The profile and edge bounds survive the projection of an embedded box. -/
private theorem folded_profile_bound {R : ℕ} [NeZero R] (o : Lattice) (s : ℕ) (hsR : s ≤ R)
    (d : WaveData) (V : Lattice →₀ ℂ) (c : Site R R → ℂ)
    (hV : ∀ x, V x = d.c x)
    (hVS : V.support ⊆ planeBox o s ∧
      ∀ i, (shift (unitStep i) V - V).support ⊆ planeBox o s)
    (hfoldV : ∀ x, Finsupp.mapDomain (Periods.square R R).proj V x = c x) :
    MobProfileBound (square ((Periods.square R R).proj o) s) d.r
      (2 * (1 + 5 * d.K)) d.s c := by
  let p := (Periods.square R R).proj
  let S := planeBox o s
  have hp := proj_injOn_box hsR o
  constructor
  · intro x hx
    have hx' : x ∈ S.image p := by rwa [proj_box_image]
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    rw [← hfoldV, mapDomain_at p S V hVS.1 hp hy, hV]
    exact (mul_le_mul_of_nonneg_left (d.c_bound y) d.hs.le).trans_eq
      (mul_div_cancel₀ _ d.hs.ne')
  · intro x hx i _
    have hx' : x ∈ S.image p := by rwa [proj_box_image]
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have he : c (p y + step R R i) - c (p y) =
        Finsupp.mapDomain p (shift (unitStep i) V - V) (p y) := by
      rw [Finsupp.mapDomain_sub, Finsupp.sub_apply, mapDomain_shift p _ (step R R i),
        shift_apply, hfoldV, hfoldV]
      intro z
      rw [map_sub, proj_unitStep]
    rw [he, mapDomain_at p S _ (hVS.2 i) hp hy, Finsupp.sub_apply, shift_apply, hV, hV]
    exact (mul_le_mul_of_nonneg_left (d.c_diff_bound i y)
      (mul_nonneg d.hs.le d.r_pos.le)).trans_eq
      (mul_div_cancel₀ _ (mul_ne_zero d.hs.ne' d.r_pos.ne'))

private theorem scaled_energy {F : FormClass} (hF : IsForm F laplaceForm)
    (d : WaveData) (G : Lattice →₀ ℂ) (o : Lattice) (s : ℕ)
    (hG : ∀ x, G x = d.g x)
    (hGzero : ∀ x, (∃ i, (x - o) i ≤ 0 ∨ (s : ℤ) - 1 ≤ (x - o) i) → G x = 0) :
    spinMinusSq (lap unitStep (((d.α * d.r ^ 2 : ℝ) : ℂ) • G)) / d.r ^ 2 =
      ∑ x ∈ planeBox o s, d.α ^ 2 * d.r ^ 2 * ∑ i : Fin 2, ‖delta (unitStep i) d.g x‖ ^ 2 := by
  let U := ((d.α * d.r ^ 2 : ℝ) : ℂ) • G
  change spinMinusSq (lap unitStep U) / d.r ^ 2 = _
  rw [minusSq_pair hF, lap_pair]
  have hE (i : Fin 2) : (∑' x, ‖U (x + unitStep i) - U x‖ ^ 2) =
      ∑ x ∈ planeBox o s, ‖U (x + unitStep i) - U x‖ ^ 2 := by
    simpa only [Finsupp.sub_apply, shift_apply] using
      tsum_normSq_box (shift (unitStep i) U - U) (planeBox o s)
        ((support_of_boundary_zero (f := U) (o := o) (s := s)
          (fun x hx => by
            rw [show U = _ from rfl, Finsupp.smul_apply, hGzero x hx, smul_zero])).2 i)
  simp_rw [hE, U, Finsupp.smul_apply, smul_eq_mul, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg d.α_pos.le (sq_nonneg d.r)), mul_pow, hG]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  simp only [delta]
  field_simp [d.r_pos.ne']

/-- The count and energy estimates for every box and momentum. -/
theorem profiles_estimate {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : ℕ} [NeZero R] (o : Lattice) (s : ℕ),
    0 < s → s ≤ R → ∀ (r : ℝ), 1 ≤ r → ∀ (k : Site R R),
    ∀ {F : FormClass}, IsForm F laplaceForm →
    let p := (Periods.square R R).proj
    let a := p o
    let Q := square a s
    let α := (1 + r ^ 2 * torusSymbol k)⁻¹
    let g := fun x => (mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile k s x
    let b := fun x => ((α * r ^ 2 : ℝ) : ℂ) * mobWaveLaplacian g x
    let c := g - b
    ∃ W : Lattice →₀ ℂ, W.support ⊆ planeBox o s ∧ W.sum (fun _ z => z) = 0 ∧
      (∀ x, Finsupp.mapDomain p W x = b x) ∧
      W.sum (fun _ z => ‖z‖ ^ 2) ≤ C ∧
      Function.support b ⊆ Q ∧ Function.support c ⊆ Q ∧ (∑ x, b x) = 0 ∧
      MobProfileBound Q r C s c ∧
      |(∑ x, ‖c x‖ ^ 2) - α ^ 2| ≤ C * (r / s) ∧
      |spinMinusSq W / r ^ 2 - α ^ 2 * r ^ 2 * torusSymbol k| ≤ C * (r / s) := by
  obtain ⟨K, hK, hd⟩ := planeCutoff_differences hζ
  let M := 64 * K
  let C := 36 * (((2 * (1 + 5 * M)) ^ 2 + 1) + (8 * (1 + M) ^ 2 + 1)) +
    (3 + 10 * M) ^ 2 + 2 * (1 + 5 * M) + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hC1 : 1 ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (2 * (1 + 5 * M)), sq_nonneg (1 + M), sq_nonneg (3 + 10 * M)]
  refine ⟨C, hC1, ?_⟩
  intro R _ o s hs hsR r hr k F hF
  dsimp only
  let p := (Periods.square R R).proj
  let a := p o
  let S := planeBox o s
  let Q := square a s
  let A := (1 + r ^ 2 * torusSymbol k)⁻¹
  let g := fun x => (mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile k s x
  let b := fun x => ((A * r ^ 2 : ℝ) : ℂ) * mobWaveLaplacian g x
  let c := g - b
  let G := liftedProfile hζ o s hr k
  let U := scaledProfile hζ o s hr k
  let W := lap unitStep U
  let V := G - W
  let d := waveData hζ hK hd o s hs hr k
  have hdA : d.α = A := waveData_alpha hζ hK hd o s hs hr k
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hr' : 0 < r := by linarith
  have hG : ∀ x, G x = d.g x := fun x => rfl
  have hU : U = ((A * r ^ 2 : ℝ) : ℂ) • G := rfl
  have hW : ∀ x, W x = d.b x := by
    intro x
    rw [show W = lap unitStep U by rfl, hU, lap_smul, Finsupp.smul_apply, smul_eq_mul,
      lap_apply]
    simp only [hG, WaveData.b, hdA]
    rfl
  have hV : ∀ x, V x = d.c x := by
    intro x
    change G x - W x = _
    rw [hG, hW]
    rfl
  have hχ (x : Lattice) (hx : core o s r x) : d.χ x = 1 ∧
      (∀ i, d.χ (x + unitStep i) = 1) ∧ (∀ i, d.χ (x - unitStep i) = 1) := by
    refine ⟨?_, ?_, ?_⟩
    · change (planeCutoff ζ s r (x - o) : ℂ) = 1
      have hz := cutoff_core hζ hr hx 0 (by intro i; simp)
      rw [add_zero] at hz
      exact_mod_cast hz
    · intro i
      change (planeCutoff ζ s r (x + unitStep i - o) : ℂ) = 1
      exact_mod_cast cutoff_core hζ hr hx (unitStep i) (fun j => abs_le.mpr (unitStep_bound i j))
    · intro i
      change (planeCutoff ζ s r (x - unitStep i - o) : ℂ) = 1
      rw [sub_eq_add_neg (a := x)]
      exact_mod_cast cutoff_core hζ hr hx (-unitStep i) (fun j => by
        simpa only [Pi.neg_apply, abs_neg] using abs_le.mpr (unitStep_bound i j))
  have hsym : ∑ i : Fin 2, ‖d.phase (unitStep i) - 1‖ ^ 2 = (d.v / r) ^ 2 := by
    change ∑ i : Fin 2, ‖wavePhase k (p (unitStep i)) - 1‖ ^ 2 = _
    simp only [p, proj_unitStep, wavePhase_symbol]
    change torusSymbol k = (r * Real.sqrt (torusSymbol k) / r) ^ 2
    rw [mul_div_cancel_left₀ _ hr'.ne', Real.sq_sqrt (by unfold torusSymbol; positivity)]
  have hcounts := d.counting o s hs rfl hχ hsym
  have hWzero (x : Lattice) (hx : ∃ i, (x - o) i ≤ 0 ∨ (s : ℤ) - 1 ≤ (x - o) i) :
      W x = 0 := by
    rw [show W = lap unitStep U by rfl, hU, lap_smul, Finsupp.smul_apply,
      liftedLaplace_zero hζ o s hr k hx, smul_zero]
  have hGzero (x : Lattice) (hx : ∃ i, (x - o) i ≤ 0 ∨ (s : ℤ) - 1 ≤ (x - o) i) :
      G x = 0 := by
    obtain ⟨i, hi⟩ := hx
    exact planeProfile_zero hζ hr k ⟨i, by omega⟩
  have hVzero (x : Lattice) (hx : ∃ i, (x - o) i ≤ 0 ∨ (s : ℤ) - 1 ≤ (x - o) i) :
      V x = 0 := by simp [V, hGzero x hx, hWzero x hx]
  have hWS := (support_of_boundary_zero hWzero).1
  have hVS := support_of_boundary_zero hVzero
  have hp := proj_injOn_box hsR o
  have hfoldG : ∀ x, Finsupp.mapDomain p G x = g x := liftedProfile_fold hζ o hsR hr k
  have hfoldW : ∀ x, Finsupp.mapDomain p W x = b x := by
    intro x
    rw [show W = lap unitStep U by rfl, hU, lap_smul, Finsupp.mapDomain_smul,
      mapDomain_lap_proj, Finsupp.smul_apply, smul_eq_mul, lap_apply]
    change _ * (∑ i : Fin 2, (2 * Finsupp.mapDomain p G x -
      Finsupp.mapDomain p G (x + step R R i) - Finsupp.mapDomain p G (x - step R R i))) = b x
    simp only [hfoldG, b, mobWaveLaplacian]
  have hfoldV : ∀ x, Finsupp.mapDomain p V x = c x := by
    intro x
    simp only [V, Finsupp.mapDomain_sub, Finsupp.sub_apply, hfoldG, hfoldW, c, Pi.sub_apply]
  have hbC : (3 + 10 * M) ^ 2 ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (2 * (1 + 5 * M)), sq_nonneg (1 + M)]
  have hcC : 2 * (1 + 5 * M) ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (2 * (1 + 5 * M)), sq_nonneg (1 + M), sq_nonneg (3 + 10 * M)]
  have hstripC : 36 * ((2 * (1 + 5 * M)) ^ 2 + 1) ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (1 + M), sq_nonneg (3 + 10 * M)]
  have hedgeC : 36 * (8 * (1 + M) ^ 2 + 1) ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (2 * (1 + 5 * M)), sq_nonneg (3 + 10 * M)]
  refine ⟨W, hWS, lap_mass _ _, hfoldW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_normSq_box W S hWS]
    calc
      _ ≤ ∑ _x ∈ S, ((3 + 10 * M) / (s : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [hW]
        exact pow_le_pow_left₀ (norm_nonneg _) (d.b_bound x) 2
      _ = (3 + 10 * M) ^ 2 := by
        rw [Finset.sum_const, show S.card = s ^ 2 from planeBox_card o s,
          nsmul_eq_mul, Nat.cast_pow]
        field_simp
      _ ≤ C := hbC
  · intro x hx
    by_contra hn
    change b x ≠ 0 at hx
    rw [← hfoldW] at hx
    exact hx (mapDomain_outside p S W hWS (by rwa [proj_box_image]))
  · intro x hx
    by_contra hn
    change c x ≠ 0 at hx
    rw [← hfoldV] at hx
    exact hx (mapDomain_outside p S V hVS.1 (by rwa [proj_box_image]))
  · change (∑ x, b x) = 0
    simp_rw [← hfoldW]
    rw [← Finsupp.sum_fintype _ (fun _ z => z) (by simp),
      Finsupp.sum_mapDomain_index (by simp) (by simp)]
    exact lap_mass _ _
  · have hh := folded_profile_bound o s hsR d V c hV hVS hfoldV
    exact ⟨fun x hx => (hh.1 x hx).trans hcC,
      fun x hx i hi => (hh.2 x hx i hi).trans hcC⟩
  · change |(∑ x, ‖c x‖ ^ 2) - A ^ 2| ≤ C * (r / s)
    simp_rw [← hfoldV]
    rw [mapDomain_normSq p S V hVS.1 hp]
    simp_rw [hV]
    rw [← hdA]
    exact hcounts.1.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hstripC (div_nonneg hr'.le hs'.le))
  · have hU' : U = ((d.α * d.r ^ 2 : ℝ) : ℂ) • G := by rw [hU, hdA]; rfl
    have he := scaled_energy hF d G o s hG hGzero
    rw [← hU'] at he
    change |spinMinusSq (lap unitStep U) / d.r ^ 2 - A ^ 2 * r ^ 2 * torusSymbol k| ≤ _
    rw [he]
    have htarget : d.α ^ 2 * d.v ^ 2 = A ^ 2 * r ^ 2 * torusSymbol k := by
      rw [hdA]
      change A ^ 2 * (r * Real.sqrt (torusSymbol k)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by unfold torusSymbol; positivity)]
      ring
    rw [← htarget]
    exact hcounts.2.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hedgeC (div_nonneg hr'.le hs'.le))

end

end SigmaModel.MobUpperProfile






