module

public import SigmaModel.Proofs.Mob.UpperProfile.Profiles
public import SigmaModel.Proofs.Mob.UpperProfile.Scales

/-! MobUpperProfile, paper L5651–L5665. The deterministic profiles are estimated
in Profiles.lean; the variance input is used on their lifted zero-sum array. -/

public section

namespace SigmaModel

open MeasureTheory
open MobUpperProfile

noncomputable section

private theorem variance_observable_fold {n R : ℕ} [NeZero R] (hn : 3 ≤ n)
    (W : Lattice →₀ ℂ) (b : Site R R → ℂ)
    (hb : ∀ x, Finsupp.mapDomain (Periods.square R R).proj W x = b x)
    (q : Config (Site R R) n) :
    spinVarianceObservable (Periods.square R R) ⟨0, by omega⟩ W q =
      ∑ x, b x * (firstCoord (q x : Amb n) : ℂ) := by
  let i : Fin n := ⟨0, by omega⟩
  change spinVarianceObservable (Periods.square R R) i W q = _
  have h (x : Site R R) : firstCoord (q x : Amb n) = (q x : Amb n) i := by
    rw [firstCoord, dite_eq_left (by omega)]
  simp_rw [h, ← hb]
  rw [← Finsupp.sum_fintype _ (fun x z => z * (((q x : Amb n) i : ℝ) : ℂ)) (by simp),
    Finsupp.sum_mapDomain_index (by simp) (by intro; intros; ring)]
  rfl

private theorem variance_scaled {n R L j : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β B A r C S : ℝ} (hB : 0 < B) (hr : 0 < r) (hL : 2 ≤ L)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hscale : (L : ℝ) ^ j / r ≤ S / mobEpsilon B)
    (hratio : r / (L : ℝ) ^ j ≤ S * mobEpsilon B)
    (W : Lattice →₀ ℂ) (b : Site R R → ℂ)
    (hb : ∀ x, Finsupp.mapDomain (Periods.square R R).proj W x = b x)
    (hW : W.sum (fun _ z => ‖z‖ ^ 2) ≤ C)
    (k : Site R R)
    (henergy : |spinMinusSq W / r ^ 2 -
      (1 + r ^ 2 * torusSymbol k)⁻¹ ^ 2 * r ^ 2 * torusSymbol k| ≤ C * (r / (L : ℝ) ^ j))
    (hvar : SpinVarianceBound (n := n) (R := R) L j β B A ⟨0, by omega⟩ W) :
    |(β / r ^ 2) / mobilityScale n β B *
        (∫ q : Config (Site R R) n, ‖∑ x, b x * (firstCoord (q x : Amb n) : ℂ)‖ ^ 2
          ∂torusLaw β R R n) -
      (((n : ℝ) - 1) / n) * (1 + r ^ 2 * torusSymbol k)⁻¹ ^ 2 * r ^ 2 *
        torusSymbol k| ≤ (A * C * S ^ 2 + C * S) * mobEpsilon B := by
  let X := fun q : Config (Site R R) n => ∑ x, b x * (firstCoord (q x : Amb n) : ℂ)
  let I := ∫ q, ‖X q‖ ^ 2 ∂torusLaw β R R n
  let d := ((n : ℝ) - 1) / n
  let t := mobilityScale n β B
  let E := (1 + r ^ 2 * torusSymbol k)⁻¹ ^ 2 * r ^ 2 * torusSymbol k
  dsimp only [SpinVarianceBound] at hvar
  have hv := hvar.2
  simp_rw [variance_observable_fold hn W b hb] at hv
  change |β / t * I - d * spinMinusSq W| ≤ _ at hv
  have hsp : 0 < (L : ℝ) ^ j := pow_pos (by exact_mod_cast (show 0 < L by omega)) _
  have h1 : |(β / r ^ 2) / t * I - d * (spinMinusSq W / r ^ 2)| ≤
      A * C * S ^ 2 * mobEpsilon B := by
    have hh := div_le_div_of_nonneg_right hv (sq_nonneg r)
    rw [← abs_of_nonneg (sq_nonneg r), ← abs_div, abs_of_nonneg (sq_nonneg r)] at hh
    rw [show (β / t * I - d * spinMinusSq W) / r ^ 2 =
      (β / r ^ 2) / t * I - d * (spinMinusSq W / r ^ 2) by ring] at hh
    refine hh.trans ?_
    calc
      _ = (A * W.sum (fun _ z => ‖z‖ ^ 2)) * (((L : ℝ) ^ j) ^ 2 / (B * r ^ 2)) := by
        ring
      _ ≤ (A * C) * (S ^ 2 * mobEpsilon B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW hA) (box_ratio_error hB hr hsp hscale)
          (div_nonneg (sq_nonneg _) (mul_nonneg hB.le (sq_nonneg r))) (mul_nonneg hA hC)
      _ = _ := by ring
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hnpos.le
  have hd1 : d ≤ 1 := (div_le_iff₀ hnpos).mpr (by linarith)
  have h2 : |d * (spinMinusSq W / r ^ 2) - d * E| ≤ C * S * mobEpsilon B := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hd0]
    refine (mul_le_mul_of_nonneg_left henergy hd0).trans ?_
    have hh := mul_le_mul_of_nonneg_left hratio hC
    calc
      _ ≤ 1 * (C * (S * mobEpsilon B)) := mul_le_mul hd1 hh
        (mul_nonneg hC (div_nonneg hr.le hsp.le)) zero_le_one
      _ = _ := by ring
  change |(β / r ^ 2) / t * I - d * ((1 + r ^ 2 * torusSymbol k)⁻¹ ^ 2) *
      r ^ 2 * torusSymbol k| ≤ _
  rw [show d * (1 + r ^ 2 * torusSymbol k)⁻¹ ^ 2 * r ^ 2 * torusSymbol k = d * E by ring]
  exact (abs_sub_le _ (d * (spinMinusSq W / r ^ 2)) _).trans
    ((add_le_add h1 h2).trans_eq (by ring))

theorem MobUpperProfile.proof_of (hscale : MobWaveScales.Stmt) (hSpin : SpinVariance.Stmt) :
    MobUpperProfile.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₀, hL₀, hSpin⟩ := hSpin n hn φ hφ
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL hd K A σ hA hK κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨H₀, hH₀, hSpin⟩ := hSpin L hL hd
  refine ⟨max 2 H₀, le_max_left _ _, ?_⟩
  intro H hH m hm ζ hζ
  have hL2 : 2 ≤ L := by omega
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  obtain ⟨Sv, Bv, hSv, hBv, hscale⟩ := hscale n L hn hL2 H hH2 m hm 1
    (by norm_num) (2 * Real.log L + 1) (by linarith) 1 (by norm_num)
  obtain ⟨Av, Pv, hAv, hPv, hSpin⟩ := hSpin H ((le_max_right _ _).trans hH) m hm
  obtain ⟨C, hC, hprofile⟩ := profiles_estimate hζ
  let Ctot := C + C * Sv + Av * C * Sv ^ 2
  have hC0 : 0 ≤ C := by linarith
  have hCs : 0 ≤ C * Sv := mul_nonneg hC0 hSv.le
  have hCa : 0 ≤ Av * C * Sv ^ 2 := mul_nonneg (mul_nonneg hAv.le hC0) (sq_nonneg _)
  refine ⟨Ctot, Pv, by dsimp [Ctot]; linarith, hPv, ?_⟩
  intro Pper hPper
  obtain ⟨Bs, hBs, hSpin⟩ := hSpin Pper hPper
  let Bmin := max (100 * (n : ℝ)) (max Bv Bs)
  refine ⟨Bmin, lt_of_lt_of_le hBs ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro β b B Y
  dsimp only
  intro setup R _ hR r Br hr hbig hw a k
  let J := mobWaveBoxLevel L r Br
  let N := gridTop n L H β
  have hsetup : ∀ i ≤ N, IsRemaining n β ((L : ℝ) ^ i) (B i) :=
    fun i hi => (setup.strength i hi).2.1
  have hJ : J ≤ N := hw.1
  have hbig' : Bmin ≤ B J := hbig
  have hBlarge : 100 * (n : ℝ) ≤ B J := (le_max_left _ _).trans hbig'
  have hBspin : Bs ≤ B J := (le_max_right _ _).trans ((le_max_right _ _).trans hbig')
  have hBscale : Bv ≤ B J := (le_max_left _ _).trans ((le_max_right _ _).trans hbig')
  obtain ⟨hrN, hj⟩ := box_scale_access hn hL2 hr hsetup hJ hBlarge
  obtain ⟨Br', hr', hsc⟩ := hscale β r B setup.beta_ge hr.1 hrN
    hsetup (hBscale.trans hj) R hR
  have hBr : Br' = Br := isRemaining_unique hn hr' hr
  subst Br'
  dsimp only at hsc
  obtain ⟨_, _, _, _, hb1, _, _, _, _, hratio, hscale', _, _, _⟩ := hsc
  have hBpos : 0 < B J := zero_lt_one.trans hb1
  have hF : IsForm F laplaceForm := by rw [← setup.base]; exact setup.form 0
  have hs0 : 0 < L ^ J := pow_pos (by omega) _
  have hsR : L ^ J ≤ R := by
    have hh : 2 * L ^ J ≤ R := hw.2.2.2.1
    omega
  let p := (Periods.square R R).proj
  let o := (Periods.square R R).lift a
  have ho : p o = a := (Periods.square R R).proj_lift a
  obtain ⟨W, hWs, hWm, hfold, hWnorm, hbsupp, hcsupp, hsum, hbound, hcnorm, henergy⟩ :=
    hprofile o (L ^ J) hs0 hsR r hr.1 k hF
  dsimp only at hfold hbsupp hcsupp hsum hbound hcnorm henergy
  rw [ho] at hfold hbsupp hcsupp hsum hbound hcnorm
  have hv := hSpin β (B J) J R setup.beta_ge hBspin hw.2.1 hJ (hsetup J hJ)
    (Or.inl hR) o W hWm hWs ⟨0, by omega⟩
  let g := fun x => (mobWaveCutoff ζ a (L ^ J) r x : ℂ) * mobWaveProfile k (L ^ J) x
  let α := (1 + r ^ 2 * torusSymbol k)⁻¹
  let b' := fun x => ((α * r ^ 2 : ℝ) : ℂ) * mobWaveLaplacian g x
  have henergy' : |spinMinusSq W / r ^ 2 - α ^ 2 * r ^ 2 * torusSymbol k| ≤
      C * (r / (L : ℝ) ^ J) := by simpa only [Nat.cast_pow] using henergy
  have hvar := variance_scaled hn hBpos (zero_lt_one.trans_le hr.1) hL2 hAv.le hC0
    hscale' hratio W b' hfold hWnorm k henergy' hv
  refine ⟨hbsupp, hcsupp, hsum, ?_, ?_, ?_⟩
  · refine ⟨fun x hx => (hbound.1 x hx).trans ?_,
      fun x hx i hi => (hbound.2 x hx i hi).trans ?_⟩ <;> dsimp [Ctot] <;> linarith
  · refine hcnorm.trans ?_
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left hratio hC0).trans
      (by rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hBpos.le _)
          dsimp [Ctot]; linarith)
  · exact hvar.trans (mul_le_mul_of_nonneg_right (by dsimp [Ctot]; linarith)
      (Real.rpow_nonneg hBpos.le _))

end

end SigmaModel
