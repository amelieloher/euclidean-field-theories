module

public import SigmaModel.Proofs.Loc.PinUpper.Density
public import SigmaModel.Proofs.Loc.PinUpper.Comparison
public import SigmaModel.Proofs.Loc.PinUpper.Scales
public import SigmaModel.Proofs.Loc.PinLower.Covariance
import SigmaModel.Proofs.Exp.ReferenceWindows.Scales
import SigmaModel.Proofs.Reflection.Periods.Gibbs

/-! LocPinUpper, L3152–L3168 and L3174–L3177. -/

public section

open MeasureTheory Filter
open scoped Matrix ENNReal

namespace SigmaModel

open LocPinUpperAux

private theorem free_card {t w : ℕ} [NeZero t] [NeZero w] :
    (Fintype.card (DriftTorus.FreeSites (0 : Site t w)) : ℝ) = (t : ℝ) * w - 1 := by
  classical
  have h : Fintype.card (Site t w) = t * w := by simp [Site]
  have h' : Fintype.card (DriftTorus.FreeSites (0 : Site t w)) = t * w - 1 := by
    change Fintype.card {x : Site t w // x ≠ 0} = _
    rw [Fintype.card_subtype_compl (· = (0 : Site t w)),
      Fintype.card_subtype_eq, h]
  have ht : 1 ≤ t := NeZero.pos t
  have hw : 1 ≤ w := NeZero.pos w
  have hm : 1 ≤ t * w := by simpa using Nat.mul_le_mul ht hw
  rw [h', Nat.cast_sub hm, Nat.cast_mul, Nat.cast_one]

private theorem pin_log_identity {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (b : ℝ) (κ : Lattice → ℝ)
    (hdet : (locPinnedMatrix κ t w).det = Real.exp (locReducedLog κ t w) / ((t : ℝ) * w)) :
    ((n - 1 : ℕ) : ℝ) / 2 *
        ((Fintype.card (DriftTorus.FreeSites (0 : Site t w)) : ℝ) *
          Real.log (2 * Real.pi / b) - Real.log (locPinnedMatrix κ t w).det) -
      (Fintype.card (DriftTorus.FreeSites (0 : Site t w)) : ℝ) *
        Real.log (locSphereArea n) = locPinnedLog n b κ t w := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast NeZero.pos t
  have hw : 0 < (w : ℝ) := by exact_mod_cast NeZero.pos w
  rw [free_card, hdet, Real.log_div (Real.exp_pos _).ne' (mul_pos ht hw).ne', Real.log_exp,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  unfold locPinnedLog
  ring

private theorem level_positive {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {s : StepScales n} (hSL : s.L = L) (hH : 2 ≤ s.H) {i : ℕ} {b : ℝ}
    (h : s.InRange i b) : 0 < b := by
  have hγ : 0 ≤ stiffGamma n s.L := by
    rw [hSL]
    exact ExpReferenceWindows.gamma_nonneg hn (by omega)
  have hh : 0 < s.h i := ExpReferenceWindows.height_pos hγ (by linarith)
  linarith [h.1]

theorem LocPinUpper.proof : LocPinUpper.Stmt := by
  classical
  intro n L _ hn hL φ A F K σ C_L rate Croot hCL hreg hgrid hv hc hcoef
    κ hκ₀ hκ hroot hsym
  refine ⟨32, ?_⟩
  intro P D hP r₀ r₁ hr₀ hr₁ bareMax
  obtain ⟨Ccov, hCcov, hCov⟩ := LocPinnedCovariance.proof F r₀ r₁ hr₀ hr₁
  obtain ⟨c, hc', hTail⟩ := LocBondTail.proof n L hn hL φ A K C_L σ
    hreg hgrid hv hc hcoef P D hP
  obtain ⟨_, bt, _, hbt, hTail'⟩ := hTail 1 zero_lt_one
  obtain ⟨Dcap, hDcap, hcap⟩ := LocRough.productCap_mass n (by omega)
  let C := 320 * C_L + 3 + 4 * ((n - 1 : ℕ) : ℝ) * Ccov
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((eventual_pin_scales P D hP).and
      ((Tools.eventually_rpow_mul_exp_log_le_inv hc' (by norm_num : (0 : ℝ) < 2) 1 1
        (p := 16) (by decide)).and ((eventually_bare_tail Dcap hDcap bareMax).and
        ((Real.tendsto_log_atTop.eventually_ge_atTop
          (max 2 (8 * ((n - 1 : ℕ) : ℝ) * Ccov))).and (eventually_ge_atTop bt)))))
  refine ⟨C, max 2 b₀, hC, by linarith [le_max_left (2 : ℝ) b₀], ?_⟩
  intro s β b Y i t w _ _ hβ hY hrange hs hbig ht hw haspect hdiv hside hav
  obtain ⟨hsc, hdecay, hbare, hlogcov, hbt'⟩ := hb₀ (b i) ((le_max_right _ _).trans hbig)
  obtain ⟨hb, hlog, hru, hu, hδ⟩ := hsc s i hs.2.1 hs.2.2.1 (hrange i le_rfl)
  let X := rectChain (towerSide L t i) (towerSide L w i)
  let t' := towerSide L t i i
  let w' := towerSide L w i i
  have ht' : t' = t := by simp [t', towerSide]
  have hw' : w' = w := by simp [w', towerSide]
  let T : Periods (Site t' w') := X.per i
  let Z := periodPartition (X.per 0).proj n β
  let d := X.locDensity (n := n) K.grid b β i
  let μ := X.locMarginal (n := n) K.grid b β i
  let r := (√(b i))⁻¹ * Real.log (b i) ^ 8
  let B := {q : Config (Site t' w') n | ∀ e, ‖T.diff q e‖ ≤ r}
  let M : Matrix (Site t' w') (Site t' w') ℝ := foldKernel T.lift T.proj (convKer (κ i))
  let N := locPinnedMatrix (κ i) t' w'
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp⟩
  have hcomp : X.IsCompatible K.grid i := by
    rw [hgrid]
    exact rectChain_isCompatible φ L _ _ i
      (fun _ hj => towerSide_eq_mul L t hj) (fun _ hj => towerSide_eq_mul L w hj)
  have hpos (j : ℕ) (hj : j < i) : 0 < b j :=
    level_positive hn hL hs.1 hs.2.2.2.1 (hrange j hj.le)
  have hprefix (j : ℕ) (hj : j < i) : (K.grid j).IsRegular A ∧ 0 < b j :=
    ⟨by rw [hgrid]; exact hreg, hpos j hj⟩
  have hμ : IsProbabilityMeasure μ :=
    ((LocHistoryMarginals.proof n hn K.grid A b β i X hcomp hprefix).2
      ⟨i, Nat.lt_succ_self _⟩).2.2.1
  let : IsProbabilityMeasure ((productUnif (Site t' w') n).withDensity
      fun q => ENNReal.ofReal (d q)) := hμ
  have hZ : 0 < Z := (PeriodNormalisation.proof n (by omega) β (X.per 0).proj).2.1
  have hcard : (Fintype.card (Site t' w') : ℝ) = (t : ℝ) * w := by
    simp [Site, ht', hw']
  obtain ⟨hN, hdet, _, htr⟩ := hCov (κ i) (hκ i) t' w'
    (ht' ▸ ht) (hw' ▸ hw) (by simpa [ht', hw'] using haspect)
  have htr' : N⁻¹.trace ≤ Ccov * t * w * Real.log (2 * w) := by
    simpa only [ht', hw'] using htr
  obtain ⟨harea, hclose, hsmall, htrace⟩ :=
    pin_side_bounds (n := n) hb hlogcov hCcov ht hw hside htr'
  obtain ⟨hM, _, hkin⟩ := folded_kinetic T (show 0 ≤ K.geom.c₀ by linarith [hv.pos.1, hv.pos.2.1])
    (root_zero_rate hv (hroot i))
  have hB : MeasurableSet B := short_measurable T r
  have hbad : μ Bᶜ ≤ ENNReal.ofReal (b i)⁻¹ := by
    rcases hdiv with ⟨h4t, h4w⟩ | ⟨hi, htbare, hwbare⟩
    · have he (f : EdgeOf (Site t' w')) :
          μ {q | r < ‖T.diff q f‖} ≤ ENNReal.ofReal (Real.exp (-c * Real.log (b i) ^ 16)) := by
        have h := (hTail' s β b Y i t w hβ hpos hs hbt' h4t h4w hav {f}).1
        simpa [X, μ, r, T, t', w'] using h
      refine (short_tail_union T μ r _ he).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hcard]
      have hd : 2 * ((t : ℝ) * w) * Real.exp (-c * Real.log (b i) ^ 16) ≤ (b i)⁻¹ := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harea (by norm_num))
          (Real.exp_nonneg _)).trans ?_
        simpa only [Real.rpow_one, Real.rpow_neg (by positivity : 0 ≤ b i)] using hdecay
      linarith
    · subst i
      have hm := hcap (G := Site t' w') e (b 0) (by linarith) (by linarith)
      have hh := bare_bad_bound (by omega : 0 < n) T e (by linarith : 1 ≤ b 0)
        (by linarith : 1 ≤ Real.log (b 0)) hm
      have hsize : Fintype.card (Site t' w') ≤ bareMax ^ 2 := by
        simp only [Site, Fintype.card_prod, ZMod.card, ht', hw']
        simpa [pow_two] using Nat.mul_le_mul htbare hwbare
      have hh' := hh.trans (ENNReal.ofReal_le_ofReal (hbare _ hsize))
      change ((productUnif (Site t' w') n).withDensity (fun q => ENNReal.ofReal
        (Real.exp (-periodEnergy T.proj β q) / periodPartition T.proj n β)))
        {q | ¬ ∀ f : EdgeOf (Site t' w'), ‖T.diff q f‖ ≤ r} ≤ _
      simpa only [r, hβ] using hh'
  have hpt (q : Config (Site t' w') n) (hq : q ∈ B) :
      Z * d q ≤ Real.exp (
        ((Y i).vol * Fintype.card (Site t' w') + (320 * C_L + 1) *
          Fintype.card (Site t' w') * (b i)⁻¹ * Real.log (b i) ^ 32) -
          b i * (∑ x, ∑ y, M x y * inner ℝ (q x : Amb n) (q y : Amb n)) / 2) := by
    have h := observed_majorant X K hv hc hcoef s b β Y i hβ hY hav
      (by linarith) (by linarith) rfl hru hu hδ q hq
    rw [hkin q] at h
    change Z * (X.observed K.grid b (X.gibbs β) i q / Z) ≤ _
    rw [mul_div_cancel₀ _ hZ.ne']
    change X.observed K.grid b (X.gibbs β) i q ≤ Real.exp (
      (Y i).vol * Fintype.card (Site t' w') + (320 * C_L + 1) *
        Fintype.card (Site t' w') * (b i)⁻¹ * Real.log (b i) ^ 32 -
        b i * ((∑ x, ∑ y, M x y * inner ℝ (q x : Amb n) (q y : Amb n)) / 2)) at h
    convert h using 1; ring_nf
  have hclose' (q : Config (Site t' w') n) (hq : q ∈ B) (x : Site t' w') :
      ‖(q x : Amb n) - (q 0 : Amb n)‖ ≤ 1 / 2 := by
    refine (rectangle_chord q (by dsimp [r]; positivity) hq x 0).trans ?_
    simpa only [ht', hw'] using hclose
  have h := log_upper_of_good (by omega : 0 < n) 0 e hM hN hb hZ hsmall
    hB hbad hclose' hpt
  dsimp only at h
  have hpin := pin_log_identity hn (b i) (κ i) hdet
  have hpin' : locPinnedLog n (b i) (κ i) t' w' = locPinnedLog n (b i) (κ i) t w := by
    simp only [ht', hw']
  have hcorr : 2 * (b i)⁻¹ ≤ 2 * (t : ℝ) * w * (b i)⁻¹ * Real.log (b i) ^ 32 := by
    have ha : (1 : ℝ) ≤ (t : ℝ) * w := by
      have hm : 1 ≤ t * w := by
        simpa using Nat.mul_le_mul (show 1 ≤ t by omega) (show 1 ≤ w by omega)
      exact_mod_cast hm
    have hh : 1 ≤ (t : ℝ) * w * Real.log (b i) ^ 32 :=
      one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * (b i)⁻¹ by positivity)]
  change Real.log (partitionFn β (towerSide L t i 0) (towerSide L w i 0) n) ≤ _
  have hZeq : Z = partitionFn β (towerSide L t i 0) (towerSide L w i 0) n :=
    periodPartition_reduceSite n _ _ β
  rw [← hZeq]
  rw [hcard] at h
  change Real.log Z ≤ (Y i).vol * ((t : ℝ) * w) + (320 * C_L + 1) *
      ((t : ℝ) * w) * (b i)⁻¹ * Real.log (b i) ^ 32 + 2 * (b i)⁻¹ +
      2 * ((n - 1 : ℕ) : ℝ) * N⁻¹.trace / b i +
      ((n - 1 : ℕ) : ℝ) / 2 *
        ((Fintype.card (DriftTorus.FreeSites (0 : Site t' w')) : ℝ) *
          Real.log (2 * Real.pi / b i) - Real.log N.det) -
      (Fintype.card (DriftTorus.FreeSites (0 : Site t' w')) : ℝ) * Real.log (locSphereArea n) at h
  have hpinN : ((n - 1 : ℕ) : ℝ) / 2 *
        ((Fintype.card (DriftTorus.FreeSites (0 : Site t' w')) : ℝ) *
          Real.log (2 * Real.pi / b i) - Real.log N.det) -
      (Fintype.card (DriftTorus.FreeSites (0 : Site t' w')) : ℝ) * Real.log (locSphereArea n) =
      locPinnedLog n (b i) (κ i) t w := hpin.trans hpin'
  dsimp only [C]
  linarith only [h, hpinN, htrace, hcorr]

end SigmaModel
