module

public import Phi44.Statements.Foundations.Fnd.Fourier
import all Phi44.Proofs.S7.RefAlias
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.S7.Levels.AliasComparison
import Phi44.Proofs.S7.Levels.LevelZero
import Mathlib.Algebra.BigOperators.Field

/-!
# Fourier formulas for consecutive levels

The finite formulas in paper lines 601 and 650 use the same centered alias
indices at the two resolutions. We write the mean symbol at a common
spatial coordinate, measured in units of the coarse mesh.
-/

public section

open scoped Matrix ComplexConjugate
open Complex Matrix

namespace Phi44.Proofs

private theorem levels_covSymbol_eq {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ)
    {N : ℕ} [NeZero N] (j : TorusSite N) (ν t : ℝ) :
    tau b m + ∑ k : Fin 4 → Fin (b ^ m),
        aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k =
      levelsCovSymbol b m ν t (levelsCenteredMomentum j) := by
  let s := b ^ m
  let q := levelsCenteredMomentum j
  unfold levelsCovSymbol
  congr 1
  calc
    _ = ∑ k : Fin 4 → Fin s,
        levelsAliasShape s q (levelsAliasIndex s j k) ^ 2 /
          levelsAliasDenom s ν t q (levelsAliasIndex s j k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [levels_aliasShape_reindex hb.pow, levels_aliasDenom_reindex]
    _ = _ := by
      let f (k : {k : Site // k ∈ levelsCenteredAliases s}) :=
        levelsAliasShape s q k ^ 2 / levelsAliasDenom s ν t q k
      exact ((levelsAliasIndex s j).sum_comp f).trans ((levelsCenteredAliases s).sum_coe_sort
        (fun k => levelsAliasShape s q k ^ 2 / levelsAliasDenom s ν t q k))

private theorem levels_cov_wave {b : ℕ} [NeZero b] (hb₃ : 3 ≤ b) (hb : Odd b) (m : ℕ)
    {N : ℕ} [NeZero N] (hN : Even N) (j : TorusSite N)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) :
    complexMatrix (refCov b m N ν t) *ᵥ wave j =
      (levelsCovSymbol b m ν t (levelsCenteredMomentum j) : ℂ) • wave j := by
  funext x
  have h := gaussianReferenceAlias b hb₃ hb N hN m ν hν t ht j x
  rw [levels_covSymbol_eq hb] at h
  exact h

private theorem levels_precision_wave {b : ℕ} [NeZero b] (hb₃ : 3 ≤ b) (hb : Odd b) (m : ℕ)
    {N : ℕ} [NeZero N] (hN : Even N) (j : TorusSite N)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    complexMatrix (refCov b m N ν t)⁻¹ *ᵥ wave j =
      (↑((levelsCovSymbol b m ν t (levelsCenteredMomentum j))⁻¹) : ℂ) • wave j := by
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hpos := levels_covSymbol_pos hb m (levels_centeredMomentum_bound j) hν ht
  have hC := ((referenceMatricesPosDef N).2 b m ν t hνpos ht.1).2
  have h := inverse_wave (refCov b m N ν t)
    ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit) (wave j) _
    (Complex.ofReal_ne_zero.mpr hpos.ne') (levels_cov_wave hb₃ hb m hN j hν ht.1)
  simpa only [Complex.ofReal_inv] using h

private theorem levels_wave_norm {N : ℕ} (j x : TorusSite N) : ‖wave j x‖ = 1 :=
  norm_exp_ofReal_mul_I _

private theorem levels_rows_fourier (h : TorusFourier.Stmt)
    {N : ℕ} [NeZero N] {ι : Type} (A : Matrix ι (TorusSite N) ℝ) (x : ι) (y : TorusSite N) :
    (A x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ *
      ∑ j, (complexMatrix A *ᵥ wave j) x * conj (wave j y) := by
  have hrow (j : TorusSite N) : torusFourier (fun z => (A x z : ℂ)) j =
      conj ((complexMatrix A *ᵥ wave j) x) := by
    simp only [torusFourier, mulVec, dotProduct, complexMatrix, map_apply, ofRealHom_eq_coe,
      map_sum, map_mul, conj_ofReal, conj_wave]
  have he := congrArg (starRingEnd ℂ) ((h N).2.1 (fun z => (A x z : ℂ)) y)
  simpa only [conj_ofReal, map_mul, map_inv₀, map_pow, map_natCast, map_sum, hrow,
    ← conj_wave, RingHomCompTriple.comp_apply, RingHom.id_apply, wave] using he

private theorem levels_avg_norm_bound {N : ℕ} [NeZero N] (f : TorusSite N → ℂ) (D : ℝ)
    (hf : ∀ j, ‖f j‖ ≤ D) : ‖((N : ℂ) ^ 4)⁻¹ * ∑ j, f j‖ ≤ D := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ ((N : ℝ) ^ 4)⁻¹ * ∑ j, ‖f j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((N : ℝ) ^ 4)⁻¹ * ∑ _ : TorusSite N, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hf j) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity),
        one_mul]

private theorem levels_entry_diff_of_wave (h : TorusFourier.Stmt)
    {N : ℕ} [NeZero N] (A B : Matrix (TorusSite N) (TorusSite N) ℝ) (a b : TorusSite N → ℝ)
    (hA : ∀ j, complexMatrix A *ᵥ wave j = (a j : ℂ) • wave j)
    (hB : ∀ j, complexMatrix B *ᵥ wave j = (b j : ℂ) • wave j)
    {D : ℝ} (hD : ∀ j, |a j - b j| ≤ D) (x y : TorusSite N) :
    |A x y - B x y| ≤ D := by
  change ‖(A x y - B x y : ℝ)‖ ≤ D
  rw [← Complex.norm_real, Complex.ofReal_sub, levels_rows_fourier h A, levels_rows_fourier h B,
    ← mul_sub, ← Finset.sum_sub_distrib]
  apply levels_avg_norm_bound
  intro j
  rw [hA, hB]
  change ‖((a j : ℂ) * wave j x) * conj (wave j y) - ((b j : ℂ) * wave j x) * conj (wave j y)‖ ≤ D
  rw [← sub_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_conj,
    levels_wave_norm, levels_wave_norm, mul_one, mul_one, Complex.norm_real]
  exact hD j

/-- Uniform entrywise comparisons at real momenta, before using exponential decay. -/
theorem levels_cov_entries (h : TorusFourier.Stmt) :
    ∃ K > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (m : ℕ), 1 ≤ m → ∀ (N : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (x y : TorusSite N),
        |refCov b m N ν t x y - refCov b (m - 1) N ν t x y| ≤ K / ((b : ℝ) ^ (m - 1)) ^ 2 ∧
        |(refCov b m N ν t)⁻¹ x y - (refCov b (m - 1) N ν t)⁻¹ x y| ≤ K / ((b : ℝ) ^ (m - 1)) ^ 2 := by
  obtain ⟨K, hK, hsym⟩ := levels_symbol_comparison
  refine ⟨K, hK, ?_⟩
  intro b _ hb₃ hb m hm N _ hN ν hν t ht x y
  have hq (j : TorusSite N) := hsym b hb m hm _ (levels_centeredMomentum_bound j) ν hν t ht
  constructor
  · exact levels_entry_diff_of_wave h _ _ _ _
      (fun j => levels_cov_wave hb₃ hb m hN j hν ht.1)
      (fun j => levels_cov_wave hb₃ hb (m - 1) hN j hν ht.1) (fun j => (hq j).1) x y
  · exact levels_entry_diff_of_wave h _ _ _ _
      (fun j => levels_precision_wave hb₃ hb m hN j hν ht)
      (fun j => levels_precision_wave hb₃ hb (m - 1) hN j hν ht)
      (fun j => (hq j).2.1) x y

private noncomputable def levels_phase (q : Fin 4 → ℝ) (k : Site) (u : Fin 4 → ℝ) : ℂ :=
  Complex.exp ((↑(∑ i, levelsUnscaledAlias q k i * u i) : ℂ) * Complex.I)

private theorem levels_phase_norm (q : Fin 4 → ℝ) (k : Site) (u : Fin 4 → ℝ) :
    ‖levels_phase q k u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem levels_wave_phase {N : ℕ} (j x : TorusSite N) :
    wavePhase j x = ∑ i, torusMomentum j i * (x i).val := by
  unfold wavePhase torusMomentum
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem levels_fine_wave_centered {s N : ℕ} [NeZero s] [NeZero N] (j : TorusSite N)
    (k : Fin 4 → Fin s) (x : TorusSite (s * N)) :
    wave (aliasIndexEquiv s N (j, k)) x =
      levels_phase (levelsCenteredMomentum j) (levelsAliasIndex s j k) (fun i => (x i).val / (s : ℝ)) := by
  rw [wave, levels_wave_phase, aliasIndex_momentum, levels_phase]
  simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨z, hz⟩ := levels_aliasMomentum_wrap j k i
  rw [hz, levelsAliasAngle, show
    (↑((levelsUnscaledAlias (levelsCenteredMomentum j) (levelsAliasIndex s j k) i / (s : ℝ) +
      (z : ℝ) * (2 * Real.pi)) * (x i).val) : ℂ) * Complex.I =
    (↑(levelsUnscaledAlias (levelsCenteredMomentum j) (levelsAliasIndex s j k) i *
      ((x i).val / (s : ℝ))) : ℂ) * Complex.I +
        ((z * (x i).val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem levels_scaled_mean_wave (h : TorusFourier.Stmt)
    {b : ℕ} [NeZero b] (hb₃ : 3 ≤ b) (hb : Odd b) (m : ℕ)
    {N : ℕ} [NeZero N] (hN : Even N) (j : TorusSite N)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x : TorusSite (b ^ m * N)) :
    ((b ^ m : ℕ) : ℂ) * (complexMatrix (condMean b 0 m N ν t) *ᵥ wave j) x =
      ∑ k ∈ levelsCenteredAliases (b ^ m),
        (levelsMeanSymbol b m ν t (levelsCenteredMomentum j) k : ℂ) *
          levels_phase (levelsCenteredMomentum j) k (fun i => (x i).val / ((b ^ m : ℕ) : ℝ)) := by
  let s := b ^ m
  let q := levelsCenteredMomentum j
  let C := levelsCovSymbol b m ν t q
  have hs : Odd s := hb.pow
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  rw [levels_condMean_energy, complex_mul, complex_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    levels_precision_wave hb₃ hb m hN j hν ht, mulVec_smul, mulVec_smul,
    adjoint_wave h gaussianReferencePlaneWave hs j]
  simp only [mulVec_sum, mulVec_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  -- Distribute the scale and the precision eigenvalue before changing the alias index.
  simp only [Finset.mul_sum]
  let f (k : {k : Site // k ∈ levelsCenteredAliases s}) :=
    (levelsMeanSymbol b m ν t q k : ℂ) * levels_phase q k (fun i => (x i).val / (s : ℝ))
  have hreindex := ((levelsAliasIndex s j).sum_comp f).trans ((levelsCenteredAliases s).sum_coe_sort
    (fun k => (levelsMeanSymbol b m ν t q k : ℂ) * levels_phase q k (fun i => (x i).val / (s : ℝ))))
  refine Eq.trans ?_ hreindex
  apply Finset.sum_congr rfl
  intro k _
  have hk : (levelsAliasIndex s j k).val ∈ levelsCenteredAliases (b ^ m) :=
    (levelsAliasIndex s j k).property
  have hfine : (complexMatrix (refEnergy b m N ν t)⁻¹ *ᵥ wave (aliasIndexEquiv s N (j, k))) x =
      ((s : ℂ) ^ 2 / aliasA s ν t (torusMomentum j) k) * wave (aliasIndexEquiv s N (j, k)) x :=
    congrFun (fine_covariance_wave m N ν t hνpos ht.1 j k) x
  simp only [f, levelsMeanSymbol, levelsPaddedShape, ite_eq_left hk]
  rw [hfine, levels_fine_wave_centered, levels_aliasShape_reindex hs, levels_aliasDenom_reindex]
  simp only [ofReal_inv, div_eq_mul_inv, ofReal_mul]
  change (s : ℂ) * ((C : ℂ)⁻¹ * _) = _
  have hscale : (s : ℂ) * ((s : ℂ) ^ 3)⁻¹ * (s : ℂ) ^ 2 = 1 := by
    field_simp [hs₀]
  linear_combination
    ((C : ℂ)⁻¹ * (levelsAliasShape s q (levelsAliasIndex s j k) : ℂ) *
      (levelsAliasDenom s ν t q (levelsAliasIndex s j k) : ℂ)⁻¹ *
      levels_phase q (levelsAliasIndex s j k) (fun i => (x i).val * (s : ℝ)⁻¹)) * hscale

private theorem levels_scaled_mean_entry (h : TorusFourier.Stmt)
    {b : ℕ} [NeZero b] (hb₃ : 3 ≤ b) (hb : Odd b) (m : ℕ)
    {N : ℕ} [NeZero N] (hN : Even N)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
    ((b ^ m : ℕ) : ℂ) * (condMean b 0 m N ν t x y : ℂ) = ((N : ℂ) ^ 4)⁻¹ *
      ∑ j : TorusSite N, (∑ k ∈ levelsCenteredAliases (b ^ m),
        (levelsMeanSymbol b m ν t (levelsCenteredMomentum j) k : ℂ) *
          levels_phase (levelsCenteredMomentum j) k (fun i => (x i).val / ((b ^ m : ℕ) : ℝ))) *
            conj (wave j y) := by
  rw [levels_rows_fourier h, ← mul_assoc, mul_comm ((b ^ m : ℕ) : ℂ), mul_assoc, Finset.mul_sum]
  apply congrArg (((N : ℂ) ^ 4)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, levels_scaled_mean_wave h hb₃ hb m hN j hν ht]

/-- Comparison of the normalized conditional-mean entries at sites realizing
the same position in coarse coordinates. -/
theorem levels_mean_entries_at_matching_sites (h : TorusFourier.Stmt) :
    ∃ K > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (m : ℕ), 1 ≤ m → ∀ (N : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (x : TorusSite (b ^ m * N)) (x' : TorusSite (b ^ (m - 1) * N)),
      (∀ i, (x i).val = (x' i).val * b) → ∀ y : TorusSite N,
        |(b : ℝ) ^ m * condMean b 0 m N ν t x y -
          (b : ℝ) ^ (m - 1) * condMean b 0 (m - 1) N ν t x' y| ≤
          K / (b : ℝ) ^ (m - 1) := by
  obtain ⟨K, hK, hsym⟩ := levels_symbol_comparison
  refine ⟨K, hK, ?_⟩
  intro b _ hb₃ hb m hm N _ hN ν hν t ht x x' hxx' y
  let s := b ^ m
  let l := b ^ (m - 1)
  have he : s = l * b := by
    conv_lhs =>
      change b ^ m
      rw [← Nat.sub_add_cancel hm, pow_succ]
  let u : Fin 4 → ℝ := fun i => (x' i).val / (l : ℝ)
  have hu : (fun i : Fin 4 => (x i).val / (s : ℝ)) = u := by
    funext i
    dsimp [u]
    rw [hxx', he, Nat.cast_mul, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne l), Nat.cast_ne_zero.mpr (NeZero.ne b)]
  have hsubset : levelsCenteredAliases l ⊆ levelsCenteredAliases s := by
    have hl : l ≤ s := Nat.pow_le_pow_right (NeZero.pos b) (Nat.sub_le m 1)
    intro k hk
    simp only [levelsCenteredAliases, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
    intro i
    have hl' : (l : ℤ) ≤ s := by exact_mod_cast hl
    have hi := hk i
    omega
  have hpad (j : TorusSite N) :
      ∑ k ∈ levelsCenteredAliases l,
        (levelsMeanSymbol b (m - 1) ν t (levelsCenteredMomentum j) k : ℂ) *
          levels_phase (levelsCenteredMomentum j) k u =
      ∑ k ∈ levelsCenteredAliases s,
        (levelsMeanSymbol b (m - 1) ν t (levelsCenteredMomentum j) k : ℂ) *
          levels_phase (levelsCenteredMomentum j) k u := by
    apply Finset.sum_subset hsubset
    intro k _ hk
    have hk' : k ∉ levelsCenteredAliases (b ^ (m - 1)) := hk
    simp only [levelsMeanSymbol, levelsPaddedShape, ite_eq_right hk', zero_div, ofReal_zero, zero_mul]
  change ‖((b : ℝ) ^ m * condMean b 0 m N ν t x y -
    (b : ℝ) ^ (m - 1) * condMean b 0 (m - 1) N ν t x' y : ℝ)‖ ≤ _
  rw [← Complex.norm_real, ofReal_sub, ofReal_mul, ofReal_mul,
    ← Nat.cast_pow b m, ← Nat.cast_pow b (m - 1), ofReal_natCast, ofReal_natCast,
    levels_scaled_mean_entry h hb₃ hb m hN hν ht,
    levels_scaled_mean_entry h hb₃ hb (m - 1) hN hν ht, hu, ← mul_sub, ← Finset.sum_sub_distrib]
  apply levels_avg_norm_bound
  intro j
  rw [hpad, ← sub_mul, norm_mul, Complex.norm_conj, levels_wave_norm, mul_one, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (by simpa only [Nat.cast_pow] using (hsym b hb m hm _ (levels_centeredMomentum_bound j) ν hν t ht).2.2)
  rw [← sub_mul, ← ofReal_sub, norm_mul, levels_phase_norm, mul_one, Complex.norm_real]
  rfl

end Phi44.Proofs
