module

public import Phi44.Proofs.S1011.Cov.AliasWeights
import Phi44.Proofs.S1011.Cov.ContinuousAliasMass
import Mathlib.Analysis.Real.Pi.Bounds

/-! The uniform contraction on the noncentral aliases and strong induction
over the momentum levels, as in paper lines 3101–3120. -/

namespace Phi44.Proofs

open Filter MeasureTheory Finset

private theorem dispersion_pos {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone)
    (hn : 0 < euclidNorm p) : 0 < omegaSymbol p :=
  (mul_pos (by positivity) (sq_pos_of_pos hn)).trans_le (covariance_dispersion_lower hp)

private theorem annulus_dispersion {b : ℕ} [NeZero b] {q : Fin 4 → ℝ} (hq : q ∈ brillouinZone)
    (hn : (b : ℝ)⁻¹ ≤ euclidNorm q) : (b : ℝ)⁻¹ ^ 2 / 8 < omegaSymbol q := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hc : (1 / 8 : ℝ) < 4 / Real.pi ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    have hh := pow_lt_pow_left₀ Real.pi_lt_four Real.pi_nonneg two_ne_zero
    linarith only [hh]
  calc
    _ = (1 / 8 : ℝ) * (b : ℝ)⁻¹ ^ 2 := by ring
    _ < (4 / Real.pi ^ 2) * (b : ℝ)⁻¹ ^ 2 := mul_lt_mul_of_pos_right hc (sq_pos_of_pos (inv_pos.mpr hb))
    _ ≤ (4 / Real.pi ^ 2) * euclidNorm q ^ 2 :=
       mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hb.le) hn 2) (by positivity)
    _ ≤ _ := covariance_dispersion_lower hq

private theorem contraction_arithmetic {R d a C K : ℝ} (hR : 5 < R) (hd₀ : 0 ≤ d)
    (hd : d ≤ R) (ha : 0 ≤ a) (ha' : a ≤ 1 / 25) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    8 * (C * (1 + a * d) ^ 2 + K * (1 + d) ^ 2) ≤ (C / 2 + 12 * K) * R ^ 2 := by
  have h₁ : 1 + a * d ≤ (6 / 25 : ℝ) * R := by
    have hmul := (mul_le_mul_of_nonneg_left hd ha).trans (mul_le_mul_of_nonneg_right ha' (by linarith))
    linarith only [hmul, hR]
  have h₂ : 1 + d ≤ (6 / 5 : ℝ) * R := by linarith only [hd, hR]
  have h₁' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) hC
  have h₂' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) hK
  have hR₀ := mul_nonneg hC (sq_nonneg R)
  have hR₁ := mul_nonneg hK (sq_nonneg R)
  nlinarith only [h₁', h₂', hR₀, hR₁]

private theorem weighted_contraction
    (hpw : GaussianReference.planeWave.Stmt)
    {b m : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (hm : 0 < m)
    {q : Fin 4 → ℝ} (hq : q ∈ brillouinZone) (hqn : euclidNorm q ≤ 1)
    {C A K g : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hsmall : K * g ≤ 1 / 25) (hconst : 32 * A + 12 * K ≤ C / 2)
    {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hflow : ∀ i, u i ≤ (1 + K * g * |(i : ℝ) - m|) * u m ∧
      |(v i)⁻¹ - (v m)⁻¹| ≤ K * (1 + |(i : ℝ) - m|) ^ 2 * u m ^ 2)
    {G : (Fin 4 → ℝ) → ℝ} :
    let s := b ^ m
    let p (k : Fin 4 → ZMod s) := covariance_centeredAlias s q k
    (∀ k, 0 < omegaSymbol (p k)) →
    (∀ k, k ≠ 0 → let i := momentumLevel b (euclidNorm (p k))
      |omegaSymbol (p k) * G (p k) - (v i)⁻¹| ≤ C * u i ^ 2) →
    |∑ k : Fin 4 → ZMod s, covariance_sigma s q k * (omegaSymbol (p k) * G (p k) - (v m)⁻¹)| ≤ A * u m ^ 2 →
    |omegaSymbol (p 0) * G (p 0) - (v m)⁻¹| ≤ C * u m ^ 2 := by
  classical
  intro s p hω hih hsum
  let σ := covariance_sigma s q
  let e (k : Fin 4 → ZMod s) := omegaSymbol (p k) * G (p k) - (v m)⁻¹
  let U : Finset (Fin 4 → ZMod s) := univ.erase 0
  have hcentral : (9 / 25 : ℝ) ≤ σ 0 := covariance_sigma_central_lower hqn (hω 0)
  have hcentral₀ : 0 < σ 0 := (by norm_num : (0 : ℝ) < 9 / 25).trans_le hcentral
  have hbnd (k : Fin 4 → ZMod s) (hk : k ∈ U) :
      |σ k * e k| ≤ covariance_aliasSq q k * σ 0 * ((C / 2 + 12 * K) * u m ^ 2) := by
    have hk₀ := ne_of_mem_erase hk
    let R := (s : ℝ) * euclidNorm (p k)
    let i := momentumLevel b (euclidNorm (p k))
    obtain ⟨hR, hi, hdiff⟩ := covariance_noncentral_level hb hm hqn hk₀
    have hR' : 5 < R := by simpa only [R, s, p, Nat.cast_pow] using hR
    clear hR

    change i < m at hi
    have hdiff' : (m : ℝ) - i ≤ R := by simpa only [R, s, p, i, Nat.cast_pow] using hdiff
    let d := (m : ℝ) - i
    have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hi.le)
    have hda : |(i : ℝ) - m| = d := by rw [abs_sub_comm, abs_of_nonneg hd]
    have hR₀ : 0 < R := by linarith only [hR']
    have hn : 0 < euclidNorm (p k) := pos_of_mul_pos_right hR₀ (by positivity)
    have hF : 0 ≤ covariance_aliasSq q k := sq_nonneg _
    have hσ : 0 ≤ σ k :=
      div_nonneg (mul_nonneg hF (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (hω k).le)
    have hσk := covariance_sigma_offcenter (covariance_centeredAlias_mem_zone ho.pow hq k) hn hcentral
    have hcoupl := (hflow i).1
    rw [hda] at hcoupl
    have hstiff := (hflow i).2
    rw [hda] at hstiff
    have he : |e k| ≤ (C * (1 + K * g * d) ^ 2 + K * (1 + d) ^ 2) * u m ^ 2 := by
      have ht := abs_sub_le (omegaSymbol (p k) * G (p k)) ((v i)⁻¹) ((v m)⁻¹)
      have hu' := pow_le_pow_left₀ (hu i) hcoupl 2
      have heq : C * ((1 + K * g * d) * u m) ^ 2 + K * (1 + d) ^ 2 * u m ^ 2 =
          (C * (1 + K * g * d) ^ 2 + K * (1 + d) ^ 2) * u m ^ 2 := by ring
      exact ht.trans ((add_le_add ((hih k hk₀).trans (mul_le_mul_of_nonneg_left hu' hC)) hstiff).trans_eq heq)
    have hcoef := contraction_arithmetic hR' hd hdiff' (mul_nonneg hK hg) hsmall hC hK
    rw [abs_mul, abs_of_nonneg hσ]
    calc
      _ ≤ σ k * ((C * (1 + K * g * d) ^ 2 + K * (1 + d) ^ 2) * u m ^ 2) :=
        mul_le_mul_of_nonneg_left he hσ
      _ ≤ (8 * covariance_aliasSq q k / R ^ 2 * σ 0) *
          ((C * (1 + K * g * d) ^ 2 + K * (1 + d) ^ 2) * u m ^ 2) :=
        mul_le_mul_of_nonneg_right hσk (by positivity)
      _ = (covariance_aliasSq q k * σ 0 * u m ^ 2) *
          ((8 * (C * (1 + K * g * d) ^ 2 + K * (1 + d) ^ 2)) / R ^ 2) := by ring
      _ ≤ (covariance_aliasSq q k * σ 0 * u m ^ 2) * (C / 2 + 12 * K) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hR₀)).mpr hcoef) (by positivity)
      _ = _ := by ring
  have hmass : ∑ k ∈ U, covariance_aliasSq q k ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)).trans_eq ?_
    exact covariance_centered_mass hpw ho.pow q
  have htail : |∑ k ∈ U, σ k * e k| ≤ σ 0 * ((C / 2 + 12 * K) * u m ^ 2) := by
    calc
      _ ≤ ∑ k ∈ U, |σ k * e k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ U, covariance_aliasSq q k * (σ 0 * ((C / 2 + 12 * K) * u m ^ 2)) := by
        simpa only [mul_assoc] using sum_le_sum hbnd
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) hmass
  have hsplit : σ 0 * e 0 = (∑ k, σ k * e k) - ∑ k ∈ U, σ k * e k := by
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin 4 → ZMod s))]
    ring
  have hcA : A ≤ σ 0 * (32 * A) := by
    have hh : (1 / 32 : ℝ) ≤ σ 0 := (by norm_num : (1 / 32 : ℝ) ≤ 9 / 25).trans hcentral
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 32 * A by positivity)
    linarith only [hh']
  apply (mul_le_mul_iff_right₀ hcentral₀).mp
  rw [← abs_of_pos hcentral₀, ← abs_mul, hsplit]
  calc
    _ ≤ |∑ k, σ k * e k| + |∑ k ∈ U, σ k * e k| := abs_sub _ _
    _ ≤ A * u m ^ 2 + σ 0 * ((C / 2 + 12 * K) * u m ^ 2) := add_le_add hsum htail
    _ ≤ (σ 0 * (32 * A) * u m ^ 2) + σ 0 * ((C / 2 + 12 * K) * u m ^ 2) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hcA (sq_nonneg _)) _
    _ = σ 0 * ((32 * A + (C / 2 + 12 * K)) * u m ^ 2) := by ring
    _ ≤ σ 0 * (C * u m ^ 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hconst]) (sq_nonneg _)) hcentral₀.le
    _ = _ := by rw [abs_of_pos hcentral₀]

/-- Starting with the alias comparison in line 3088, prove the estimate on
every momentum level with a single constant. -/
public theorem covariance_momentum_induction
    (hpw : GaussianReference.planeWave.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    {C A K g : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hsmall : K * g ≤ 1 / 25) (hconst : 32 * (A + K / 64) + 12 * K ≤ C / 2)
    {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 < v i) (hv₀ : v 0 = 1)
    (hflow : ∀ i m : ℕ, u i ≤ (1 + K * g * |(i : ℝ) - m|) * u m ∧
      |(v i)⁻¹ - (v m)⁻¹| ≤ K * (1 + |(i : ℝ) - m|) ^ 2 * u m ^ 2)
    {G : (Fin 4 → ℝ) → ℝ}
    (halias : ∀ m : ℕ, ∀ᵐ q ∂volume.restrict brillouinZone, (b : ℝ)⁻¹ ^ 2 / 8 < omegaSymbol q →
      let s := b ^ m
      let p (k : Fin 4 → ZMod s) := covariance_centeredAlias s q k
      |(s : ℝ)⁻¹ ^ 2 * ∑ k : Fin 4 → ZMod s, covariance_aliasSq q k *
        (covariance_smoothing (p k) ^ 2 * G (p k) + covariance_smoothing (p k) / 64 -
          covariance_smoothing (p k) / (v m * omegaSymbol (p k)))| ≤ A * u m ^ 2) :
    ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone → 0 < euclidNorm p →
      let m := momentumLevel b (euclidNorm p)
      |omegaSymbol p * G p - (v m)⁻¹| ≤ C * u m ^ 2 := by
  have hb₀ : 0 < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hAk : 0 ≤ A + K / 64 := by positivity
  have hlevels (m : ℕ) : ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone → 0 < euclidNorm p →
      momentumLevel b (euclidNorm p) = m → |omegaSymbol p * G p - (v m)⁻¹| ≤ C * u m ^ 2 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      let s := b ^ m
      have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
      let p (q : Fin 4 → ℝ) (k : Fin 4 → ZMod s) := covariance_centeredAlias s q k
      have hIH : ∀ᵐ q : Fin 4 → ℝ, ∀ k : Fin 4 → ZMod s, ∀ i < m,
          p q k ∈ brillouinZone → 0 < euclidNorm (p q k) →
          momentumLevel b (euclidNorm (p q k)) = i →
          |omegaSymbol (p q k) * G (p q k) - (v i)⁻¹| ≤ C * u i ^ 2 := by
        rw [ae_all_iff]
        intro k
        have hI : ∀ᵐ z : Fin 4 → ℝ, ∀ i : Fin m, z ∈ brillouinZone → 0 < euclidNorm z →
            momentumLevel b (euclidNorm z) = i → |omegaSymbol z * G z - (v i)⁻¹| ≤ C * u i ^ 2 :=
          ae_all_iff.mpr fun i => ih i i.isLt
        exact ((covariance_centeredAlias_quasiMeasurePreserving k).ae hI).mono
          fun _ h i hi => h ⟨i, hi⟩
      have hraw := (ae_restrict_iff' (s := brillouinZone) measurableSet_Icc).mp (halias m)
      have hqae : ∀ᵐ q : Fin 4 → ℝ, q ∈ brillouinZone → (b : ℝ)⁻¹ ≤ euclidNorm q →
          (0 < m → euclidNorm q ≤ 1) →
          |omegaSymbol (p q 0) * G (p q 0) - (v m)⁻¹| ≤ C * u m ^ 2 := by
        filter_upwards [hIH, hraw] with q hqIH hqraw hq hqn hqu
        have hpzone (k : Fin 4 → ZMod s) := covariance_centeredAlias_mem_zone ho.pow hq k
        have hn₀ : 0 < euclidNorm (p q 0) := by
          change 0 < euclidNorm (covariance_centeredAlias s q 0)
          rw [covariance_centeredAlias_zero, covariance_euclidNorm_smul, abs_of_pos (inv_pos.mpr hs)]
          exact mul_pos (inv_pos.mpr hs) ((inv_pos.mpr hb₀).trans_le hqn)
        have hn (k : Fin 4 → ZMod s) : 0 < euclidNorm (p q k) := by
          by_cases h : k = 0
          · rwa [h]
          have hm : 0 < m := by
            by_contra! hz
            have he : s = 1 := by simp only [s, Nat.eq_zero_of_le_zero hz, pow_zero]
            have : Subsingleton (Fin 4 → ZMod s) := he ▸ inferInstanceAs (Subsingleton (Fin 4 → ZMod 1))
            exact h (Subsingleton.elim _ _)
          have hh := (covariance_noncentral_level hb hm (hqu hm) h).1
          have hr : 0 < (b : ℝ) ^ m * euclidNorm (p q k) := (by norm_num : (0 : ℝ) < 5).trans hh
          exact pos_of_mul_pos_right hr (by positivity)
        have hω (k : Fin 4 → ZMod s) := dispersion_pos (hpzone k) (hn k)
        have hνcmp := (hflow 0 m).2
        simp only [hv₀, inv_one, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hνcmp
        have hsum := covariance_remove_observation_noise hpw hb ho (hv m) hK hνcmp hω
          (hqraw hq (annulus_dispersion hq hqn))
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hsumb : |covariance_sigma 1 q 0 * (omegaSymbol (p q 0) * G (p q 0) - (v 0)⁻¹)| ≤
              (A + K / 64) * u 0 ^ 2 := by
            have hs0 (k : Fin 4 → ZMod (b ^ 0)) : k = 0 :=
              @Subsingleton.elim (Fin 4 → ZMod 1) inferInstance k 0
            rw [sum_eq_single 0 (fun k _ hk => (hk (hs0 k)).elim)
              (fun h => (h (mem_univ _)).elim)] at hsum
            exact hsum
          have hσ := covariance_sigma_one_lower hpw (hω 0)
          rw [abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 32).trans hσ)] at hsumb
          have hC' : 32 * (A + K / 64) ≤ C := by linarith only [hAk, hK, hconst]
          have hprod := mul_le_mul_of_nonneg_right hσ (abs_nonneg (omegaSymbol (p q 0) * G (p q 0) - (v 0)⁻¹))
          have hlast := mul_le_mul_of_nonneg_right hC' (sq_nonneg (u 0))
          linarith only [hsumb, hprod, hlast]
        · refine weighted_contraction hpw hb ho hm hq (hqu hm) hC hAk hK hg hsmall hconst
            hu (fun i => hflow i m) hω ?_ hsum
          intro k hk
          have hi := (covariance_noncentral_level hb hm (hqu hm) hk).2.1
          exact hqIH k _ hi (hpzone k) (hn k) rfl
      have hscale := (Measure.quasiMeasurePreserving_smul (volume : Measure (Fin 4 → ℝ)) hs.ne').ae hqae
      filter_upwards [hscale] with x hx hxzone hxpos hlevel
      let q := (s : ℝ) • x
      have hqn : euclidNorm q = (s : ℝ) * euclidNorm x := by rw [covariance_euclidNorm_smul, abs_of_pos hs]
      have hspec := (momentumLevel_spec (by omega : 2 ≤ b) hxpos)
      have hqmin : (b : ℝ)⁻¹ ≤ euclidNorm q := by
        rw [hqn, show (s : ℝ) = (b : ℝ) ^ m from Nat.cast_pow .., ← hlevel]
        exact hspec.1
      have hqu (hm : 0 < m) : euclidNorm q ≤ 1 := by
        have hxlt : euclidNorm x < (b : ℝ)⁻¹ := by
          by_contra! hh
          have := hspec.2 0 (by simpa only [pow_zero, one_mul] using hh)
          omega
        have hh := momentumLevel_mul_lt_one (by omega : 2 ≤ b) hxpos hxlt
        rw [hlevel, ← Nat.cast_pow, ← hqn] at hh
        exact hh.le
      have hqzone : q ∈ brillouinZone := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simpa only [q, s, pow_zero, Nat.cast_one, one_smul] using hxzone
        · have hi (i : Fin 4) : |q i| ≤ Real.pi :=
            (covariance_coordinate_le_norm q i).trans ((hqu hm).trans (by linarith only [Real.pi_gt_three]))
          exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
      have hpx : p q 0 = x := by
        change covariance_centeredAlias s q 0 = x
        rw [covariance_centeredAlias_zero, show q = (s : ℝ) • x from rfl, smul_smul,
          inv_mul_cancel₀ hs.ne', one_smul]
      have hey := hx hqzone hqmin hqu
      change |omegaSymbol (p q 0) * G (p q 0) - (v m)⁻¹| ≤ C * u m ^ 2 at hey
      rwa [hpx] at hey
  filter_upwards [ae_all_iff.mpr hlevels] with p hp hpzone hpos
  exact hp _ hpzone hpos rfl

end Phi44.Proofs
