module

public import SigmaModel.Proofs.Excess.Bands.Projection
public import SigmaModel.Proofs.Excess.RealTime.RealTime
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Proofs.Excess.Spectra.CountSpectra
public import SigmaModel.Proofs.Excess.Slope.Grid

/-! CountBandsCyclic, L7320–L7325 and L7329–L7340. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel

open CountBands ExcessHilbertSchmidt

noncomputable section

namespace CountBands

private theorem double_replacement {n : ℕ} (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    (a d b k : ℕ) [NeZero (a + d + 1 + b + k)] (hk : 1 ≤ k)
    (hR : 3 ≤ a + d + 1 + b + k)
    (D : CountSpectrum n β (a + d + 1 + b + k))
    (first : Bool) (o : ZMod (a + d + 1 + b + k))
    (S T : Finset (Site (a + d + 1 + b + k) (a + d + 1 + b + k)))
    (hS : ∀ x ∈ S, ∃ i : ℕ, i ≤ a ∧ rowCoord first x = o + (i : ZMod _))
    (hT : ∀ x ∈ T, ∃ i : ℕ, i ≤ b ∧ rowCoord first x = o + ((a + d + 1 + i : ℕ) : ZMod _)) :
    countBandTV (n := n) β S T ≤
      3 * (ENNReal.ofReal (D.closingError (a + d + 1 + b) k) +
        ENNReal.ofReal (Real.sqrt (D.excited (2 * ((d + 1 : ℕ) : ℝ))))) := by
  let R := a + d + 1 + b + k
  let m := a + d + 1 + b
  let μ := torusLaw β R R n
  let f := countStripRestrict (n := n) (a := m) (b := k) (w := R)
  let g := bandRows (X := Row n R) a b d
  have hf : Measurable f := Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := measurable_bandRows a b d
  have : IsProbabilityMeasure (productUnif (Fin R) n) := isProbabilityMeasure_rows (by omega) R
  obtain ⟨ψ, hψ, hHS⟩ := CountHS.proof n hn β hβ R hR D
  obtain ⟨hprob, hclose⟩ := CountReplace.proof n hn β hβ m k R hR hR
    (by dsimp [m]; omega) hk D ψ hψ
  have := openStrip_probability D hψ a
  have := openStrip_probability D hψ b
  have hbridge : Measure.map g (D.openStrip m ψ) =
      bridgeLaw D a b (fun p => D.kernel (d + 1) p.1 p.2) ψ :=
    map_openStrip_bands D hψ a b d
  have hpbridge : IsProbabilityMeasure (bridgeLaw D a b (fun p => D.kernel (d + 1) p.1 p.2) ψ) :=
    hbridge ▸ ((Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 hprob)
  have hsecond := bridge_tv D hψ a b (d + 1) (by omega) (hHS (d + 1) (by omega)).2.1
    hpbridge
  have hfirst := Bg.TotalVariation.map (μ.map f) (D.openStrip m ψ) hg
  have hbound := band_projection (by omega : 0 < n) β a d b k first o S T hS hT
    (D.openStrip a ψ) (D.openStrip b ψ)
  change countBandTV (n := n) β S T ≤
    3 * Bg.tv (μ.map (g ∘ f)) ((D.openStrip a ψ).prod (D.openStrip b ψ)) at hbound
  rw [← Measure.map_map hg hf] at hbound
  refine hbound.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Bg.TotalVariation.triangle _ (Measure.map g (D.openStrip m ψ)) _).trans ?_
  rw [hbridge]
  exact add_le_add (hbridge ▸ hfirst.trans hclose) hsecond

private theorem excited_le_of_log {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hlog : Real.log (1 + q) ≤ x) : q ≤ 2 * x := by
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by linarith)] at h
  have h' := Real.abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by rwa [abs_of_nonneg hx])
  have h'' := (abs_le.mp h').2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]

private theorem closing_bridge_bound {n R : ℕ} {β x : ℝ} (D : CountSpectrum n β R)
    {s m j k : ℕ} (hs : 1 ≤ s) (hm : s ≤ m) (hj : s ≤ j) (hk : s ≤ k)
    (hR : 2 * s ≤ m + k)
    (hmono : AntitoneOn D.excited (Set.Ici 2)) (hnon : ∀ t : ℝ, 0 ≤ D.excited t)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hlog : Real.log (1 + D.excited (2 * (s : ℝ))) ≤ x) :
    3 * (ENNReal.ofReal (D.closingError m k) +
      ENNReal.ofReal (Real.sqrt (D.excited (2 * (j : ℝ))))) ≤
        ENNReal.ofReal (15 * Real.sqrt x) := by
  have hs2 : (2 : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (show 2 ≤ 2 * s by omega)
  have hcnt {t : ℝ} (ht : 2 * (s : ℝ) ≤ t) : D.excited t ≤ 2 * x :=
    (hmono hs2 (hs2.trans ht) ht).trans (excited_le_of_log (hnon _) hx hx1 hlog)
  have hm' : D.excited (2 * (m : ℝ)) ≤ 2 * x := hcnt (by exact_mod_cast Nat.mul_le_mul_left 2 hm)
  have hj' : D.excited (2 * (j : ℝ)) ≤ 2 * x := hcnt (by exact_mod_cast Nat.mul_le_mul_left 2 hj)
  have hk' : D.excited (2 * (k : ℝ)) ≤ 2 * x := hcnt (by exact_mod_cast Nat.mul_le_mul_left 2 hk)
  have hmk' : D.excited (m + k : ℕ) ≤ 2 * x := hcnt (by exact_mod_cast hR)
  have hp : D.excited (2 * (k : ℝ)) * (1 + D.excited (2 * (m : ℝ))) ≤ 9 * x := by
    calc
      _ ≤ (2 * x) * 3 := mul_le_mul hk'
        (show 1 + D.excited (2 * (m : ℝ)) ≤ 3 by linarith) (by linarith [hnon (2 * (m : ℝ))])
        (by positivity)
      _ ≤ _ := by linarith
  have hclose : D.closingError m k ≤ 3 * Real.sqrt x := by
    have hroot : Real.sqrt (D.excited (2 * (k : ℝ)) * (1 + D.excited (2 * (m : ℝ)))) ≤
        3 * Real.sqrt x := by
      calc
        _ ≤ Real.sqrt (9 * x) := Real.sqrt_le_sqrt hp
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
            show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]]
    have hsq := Real.sq_sqrt hx
    have hnonneg := Real.sqrt_nonneg x
    have hsmall : Real.sqrt x ≤ 1 := by nlinarith
    have hxsqrt : x ≤ Real.sqrt x := by nlinarith
    unfold CountSpectrum.closingError
    linarith
  have hbridge : Real.sqrt (D.excited (2 * (j : ℝ))) ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
  calc
    _ ≤ 3 * (ENNReal.ofReal (3 * Real.sqrt x) + ENNReal.ofReal (2 * Real.sqrt x)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (ENNReal.ofReal_le_ofReal hclose) (ENNReal.ofReal_le_ofReal hbridge))
        (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

private theorem small_countBandTV {n R s : ℕ} [NeZero R] (hn : 3 ≤ n) {β x : ℝ}
    (hβ : 0 < β) (hR : 3 ≤ R) (hs : 1 ≤ s)
    (D : CountSpectrum n β R) (hmono : AntitoneOn D.excited (Set.Ici 2))
    (hnon : ∀ t : ℝ, 0 ≤ D.excited t)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hlog : Real.log (1 + D.excited (2 * (s : ℝ))) ≤ x)
    (S T : Finset (Site R R)) (hsep : CountBandsSeparated s S T) :
    countBandTV (n := n) β S T ≤ ENNReal.ofReal (15 * Real.sqrt x) := by
  rcases hsep with h | h | ⟨first, o, a, b, j, k, hr, hj, hk, hS, hT⟩
  · rw [countBandTV_empty (by omega) β S T (Or.inl h)]
    exact bot_le
  · rw [countBandTV_empty (by omega) β S T (Or.inr h)]
    exact bot_le
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have heq : a + d + 1 + b + k = R := by omega
    subst R
    have hT' : ∀ z ∈ T, ∃ i : ℕ, i ≤ b ∧
        rowCoord first z = o + ((a + d + 1 + i : ℕ) : ZMod _) := by
      intro z hz
      obtain ⟨i, hi, he⟩ := hT z hz
      exact ⟨i, hi, by simpa only [rowCoord, Nat.succ_eq_add_one, ← Nat.add_assoc] using he⟩
    have h := double_replacement hn hβ a d b k (by omega) hR D first o S T hS hT'
    exact h.trans (closing_bridge_bound D hs (by omega) hj hk (by omega) hmono hnon hx hx1 hlog)

private theorem amplitude_bound {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u) :
    15 * Real.sqrt (A * u ^ 2) ≤ (15 * (A + 1) + 2) * u := by
  have hroot : Real.sqrt A ≤ A + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [sq_nonneg A]
  rw [Real.sqrt_mul hA.le, Real.sqrt_sq hu]
  calc
    _ = (15 * Real.sqrt A) * u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hu

end CountBands

theorem CountBandsCyclic.proof_of (hrect : CountRect.Stmt) : CountBandsCyclic.Stmt := by
  classical
  intro n hn
  obtain ⟨A, c, β₁, hA, hc, hβ₁, hrect⟩ := hrect n hn
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp ((tendsto_rBeta hn).eventually_ge_atTop 1)
  let C := 15 * (A + 1) + 2
  let β₀ := max β₁ (max 1 β₂)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c, β₀, hC, hc, hβ₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ R s _ hR hRs hscale S T hsep
  have hβpos : 0 < β := hβ₁.trans_le ((le_max_left _ _).trans hβ)
  have hr1 : 1 ≤ rBeta n β := hβ₂ β ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have hr : 0 < rBeta n β := Real.exp_pos _
  have hC2 : (2 : ℝ) ≤ C := by dsimp [C]; linarith
  have hs2 : (2 : ℝ) ≤ s := by
    calc
      _ ≤ C * 1 := by simpa using hC2
      _ ≤ C * rBeta n β := mul_le_mul_of_nonneg_left hr1 hC.le
      _ ≤ _ := hscale
  have hs : 2 ≤ s := by exact_mod_cast hs2
  let u := Real.sqrt ((R : ℝ) / s) * Real.exp (-(c * s / rBeta n β))
  let x := A * u ^ 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hamb : 15 * Real.sqrt x ≤ C * u := amplitude_bound hA hu
  by_cases hx1 : x ≤ 1
  · obtain ⟨p, hp⟩ := LocPressureExists.proof n hn β hβpos
    obtain ⟨D⟩ := CountSpectra.proof n hn
    have ht : 3 ≤ 2 * s := by omega
    have : NeZero (2 * s) := ⟨by omega⟩
    have hscaleA : A * rBeta n β ≤ ((min (2 * s) R : ℕ) : ℝ) := by
      rw [min_eq_left hRs]
      have hAC : A ≤ C := by dsimp [C]; linarith
      exact ((mul_le_mul_of_nonneg_right hAC hr.le).trans hscale).trans (by
        exact_mod_cast (show s ≤ 2 * s by omega))
    have hrect' := hrect β p ((le_max_left _ _).trans hβ) hp D (2 * s) R ht hR hscaleA
    let E := D β hβpos R hR
    have hlog : Real.log (1 + E.excited (2 * (s : ℝ))) ≤ x := by
      have hlog' := hrect'.2.1.trans hrect'.2.2.2
      rw [min_eq_left hRs] at hlog'
      have hlog'' : Real.log (1 + E.excited (2 * (s : ℝ))) ≤
          A * ((2 * (s : ℝ)) * R / (2 * (s : ℝ)) ^ 2) *
            Real.exp (-(c * (2 * (s : ℝ)) / rBeta n β)) := by
        simpa only [CountFamily.s, CountFamily.eval, dite_eq_left hβpos, dite_eq_left hR,
          Nat.cast_mul, Nat.cast_ofNat, E] using hlog'
      refine hlog''.trans ?_
      have hsq : u ^ 2 = ((R : ℝ) / s) * Real.exp (-(c * (2 * (s : ℝ)) / rBeta n β)) := by
        dsimp [u]
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rw [show x = A * u ^ 2 from rfl, hsq, ← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ hA.le
      have hsr : (0 : ℝ) < s := by linarith
      have hrR : (0 : ℝ) ≤ R := by positivity
      apply (div_le_div_iff₀ (by positivity : 0 < (2 * (s : ℝ)) ^ 2) hsr).2
      nlinarith [mul_nonneg hrR (sq_nonneg (s : ℝ))]
    have hre := CountRealTime.proof n hn β p hβpos hp R hR E
    have hnon (t : ℝ) : 0 ≤ E.excited t := tsum_nonneg fun i =>
      Real.rpow_nonneg (div_nonneg (E.isEigenbasis i.val).1.1 E.norm_pos.le) _
    refine (small_countBandTV hn hβpos hR (by omega) E hre.2.2.1 hnon hx hx1 hlog S T hsep).trans ?_
    exact ENNReal.ofReal_le_ofReal (by simpa only [u, mul_assoc] using hamb)
  · have hroot : 1 ≤ Real.sqrt x := by
      apply Real.le_sqrt_of_sq_le
      linarith
    have hlarge : 1 ≤ C * u := by linarith
    refine (countBandTV_le_one (by omega) β S T).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by simpa only [u, mul_assoc] using hlarge)

end

end SigmaModel

