module

public import SigmaModel.Proofs.Mob.UpperProfile.Strip
public import SigmaModel.Proofs.Mob.ConditionalLower.Profiles
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Translate cutoff geometry for the upper response, L5671–L5682. -/

public section

namespace SigmaModel.MobResponseUpperTools

open MobUpperProfile
open Filter

noncomputable section

theorem exists_wave_cutoff : ∃ ζ, IsMobWaveCutoff ζ := by
  refine ⟨fun x => Real.smoothTransition ((x - 2) / 4), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · intro x y h
    exact Real.smoothTransition.monotone (by linarith)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro x hx
    exact Real.smoothTransition.one_of_one_le (by linarith)

variable {R : ℕ} [NeZero R]

theorem cutoff_translate (ζ : ℝ → ℝ) (a x : Site R R) (s : ℕ) (r : ℝ) :
    mobWaveCutoff ζ a s r x = mobWaveCutoff ζ 0 s r (x - a) := by
  have hm : x ∈ square a s ↔ x - a ∈ square 0 s := by
    simp only [CostTuples.mem_square_coords, CostTuples.squareCorner, zero_add]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨i, hi, j, hj, by abel⟩
    · rintro ⟨i, hi, j, hj, h⟩
      exact ⟨i, hi, j, hj, by rw [← h]; abel⟩
  simp only [mobWaveCutoff, hm, sub_zero]

theorem translate_sum (ζ : ℝ → ℝ) (s : ℕ) (r : ℝ) (x : Site R R) :
    ∑ a : Site R R, mobWaveCutoff ζ a s r x ^ 2 =
      ∑ a : Site R R, mobWaveCutoff ζ 0 s r a ^ 2 := by
  simp_rw [cutoff_translate ζ _ x]
  exact (Equiv.subLeft x).sum_comp (fun a => mobWaveCutoff ζ 0 s r a ^ 2)

theorem translate_edge_sum (ζ : ℝ → ℝ) (s : ℕ) (r : ℝ) (x v : Site R R) :
    ∑ a : Site R R, (mobWaveCutoff ζ a s r (x + v) -
        mobWaveCutoff ζ a s r x) ^ 2 =
      ∑ a : Site R R, (mobWaveCutoff ζ 0 s r (a + v) -
        mobWaveCutoff ζ 0 s r a) ^ 2 := by
  simp_rw [cutoff_translate ζ _ (x + v), cutoff_translate ζ _ x,
    show ∀ a : Site R R, x + v - a = x - a + v by intro; abel]
  exact (Equiv.subLeft x).sum_comp (fun a =>
    (mobWaveCutoff ζ 0 s r (a + v) - mobWaveCutoff ζ 0 s r a) ^ 2)

open FiniteLaplacian FiniteDifferences

/-- A plane cutoff, represented by the zero-momentum profile times the side. -/
private def liftedCutoff (ζ : ℝ → ℝ) (hζ : IsMobWaveCutoff ζ) (s : ℕ) {r : ℝ}
    (hr : 1 ≤ r) : Lattice →₀ ℂ :=
  (s : ℂ) • liftedProfile (R := R) hζ 0 s hr 0

private theorem liftedCutoff_apply (ζ : ℝ → ℝ) (hζ : IsMobWaveCutoff ζ)
    {s : ℕ} (hs : 0 < s) {r : ℝ} (hr : 1 ≤ r) (x : Lattice) :
    liftedCutoff (R := R) ζ hζ s hr x = (planeCutoff ζ s r x : ℂ) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [liftedCutoff, liftedProfile_apply, planeProfile, mobWaveProfile]
  field_simp

private theorem liftedCutoff_fold (ζ : ℝ → ℝ) (hζ : IsMobWaveCutoff ζ)
    {s : ℕ} (hs : 0 < s) (hsR : s ≤ R) {r : ℝ} (hr : 1 ≤ r) (x : Site R R) :
    Finsupp.mapDomain (Periods.square R R).proj (liftedCutoff (R := R) ζ hζ s hr) x =
      (mobWaveCutoff ζ 0 s r x : ℂ) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [liftedCutoff, Finsupp.mapDomain_smul, Finsupp.smul_apply]
  rw [liftedProfile_fold hζ 0 hsR hr]
  simp [mobWaveProfile]
  field_simp

/-- The square norm of a cutoff loses at most a boundary strip of width proportional to r. -/
theorem cutoff_norm_lower {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {s : ℕ} (hs : 0 < s) (hsR : s ≤ R) {r : ℝ} (hr : 1 ≤ r) :
    (s : ℝ) ^ 2 - 56 * r * s ≤ ∑ x : Site R R, mobWaveCutoff ζ 0 s r x ^ 2 := by
  have h := MobLower.cutoff_sum hζ (0 : Site R R) hs hsR hr
  have hsq : ∑ x ∈ square (0 : Site R R) s, (2 * mobWaveCutoff ζ 0 s r x - 1) ≤
      ∑ x ∈ square (0 : Site R R) s, mobWaveCutoff ζ 0 s r x ^ 2 :=
    Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (mobWaveCutoff ζ 0 s r x - 1)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one, CostTuples.square_card _ hsR, Nat.cast_pow] at hsq
  have hle : ∑ x ∈ square (0 : Site R R) s, mobWaveCutoff ζ 0 s r x ^ 2 ≤
      ∑ x : Site R R, mobWaveCutoff ζ 0 s r x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  linarith

private theorem cutoff_edge_plane {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {C : ℝ} (_hC : 0 ≤ C) (s : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (i : Fin 2) (hLip : ∀ x, ‖planeCutoff ζ s r (x + unitStep i) -
      planeCutoff ζ s r x‖ ≤ C / r) :
    ∑ x ∈ planeBox 0 s, (planeCutoff ζ s r (x + unitStep i) -
      planeCutoff ζ s r x) ^ 2 ≤ 36 * C ^ 2 * s / r := by
  classical
  let F := fun x => (planeCutoff ζ s r (x + unitStep i) - planeCutoff ζ s r x) ^ 2
  have hzero (x : Lattice) (hx : core 0 s r x) : F x = 0 := by
    have h₀ := cutoff_core hζ hr hx 0 (by simp [unitShifts])
    have hi := cutoff_core hζ hr hx (unitStep i)
      (fun j => abs_le.mpr (unitStep_bound i j))
    simp only [add_zero, sub_zero] at h₀ hi
    simp [F, h₀, hi]
  rw [← Finset.sum_subset (Finset.filter_subset (fun x => ¬ core 0 s r x) (planeBox 0 s))
    (fun x hx hn => hzero x (by simpa [hx] using hn))]
  calc
    _ ≤ ∑ _x ∈ (planeBox 0 s).filter (fun x => ¬ core 0 s r x), (C / r) ^ 2 :=
      Finset.sum_le_sum fun x _ => by
        simpa only [F, Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (hLip x) 2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (strip_count 0 s r hr) (sq_nonneg _)).trans_eq ?_
      field_simp

/-- Finite differences of the cutoff are supported on its boundary strip. -/
theorem cutoff_edge_bound {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℕ) [NeZero R], ∀ {s : ℕ}, 0 < s → s ≤ R →
      ∀ {r : ℝ}, 1 ≤ r → ∀ i : Fin 2, ∑ x : Site R R,
        (mobWaveCutoff ζ 0 s r (x + step R R i) -
          mobWaveCutoff ζ 0 s r x) ^ 2 ≤ D * s / r := by
  obtain ⟨K, hK, hd⟩ := planeCutoff_differences hζ
  refine ⟨36 * (4 * K) ^ 2, by positivity, ?_⟩
  intro R _ s hs hsR r hr i
  let f := liftedCutoff (R := R) ζ hζ s hr
  let p := (Periods.square R R).proj
  have hf : ∀ x, f x = (planeCutoff ζ s r x : ℂ) :=
    liftedCutoff_apply ζ hζ hs hr
  have hz : ∀ x, (∃ j, (x - (0 : Lattice)) j ≤ 0 ∨
      (s : ℤ) - 1 ≤ (x - (0 : Lattice)) j) → f x = 0 := by
    intro x hx
    rw [hf, Complex.ofReal_eq_zero]
    obtain ⟨j, hj⟩ := hx
    exact planeCutoff_zero hζ hr ⟨j, by simp only [sub_zero] at hj; omega⟩
  have hfS := (support_of_boundary_zero hz).2 i
  have hfold : ∀ x, Finsupp.mapDomain p f x = (mobWaveCutoff ζ 0 s r x : ℂ) :=
    liftedCutoff_fold ζ hζ hs hsR hr
  have he (x : Site R R) :
      Finsupp.mapDomain p (shift (unitStep i) f - f) x =
        ((mobWaveCutoff ζ 0 s r (x + step R R i) - mobWaveCutoff ζ 0 s r x : ℝ) : ℂ) := by
    rw [Finsupp.mapDomain_sub, Finsupp.sub_apply, mapDomain_shift p _ (step R R i),
      shift_apply, hfold, hfold, Complex.ofReal_sub]
    intro y
    rw [map_sub, proj_unitStep]
  have hsum := mapDomain_normSq p (planeBox 0 s) _ hfS (proj_injOn_box hsR 0)
  simp only [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finsupp.sub_apply, shift_apply, hf,
    ← Complex.ofReal_sub] at hsum
  rw [hsum]
  apply cutoff_edge_plane hζ (by positivity) s hr i
  intro x
  have hh := hd s r hr [unitStep i] (by simp) (by
    simp only [List.mem_singleton]
    intro a ha
    subst a
    exact fun j => abs_le.mpr (unitStep_bound i j)) x
  simpa only [differences, List.length_cons, List.length_nil, zero_add, pow_one,
    show K * (4 / r) = (4 * K) / r by ring] using hh

end

end SigmaModel.MobResponseUpperTools



