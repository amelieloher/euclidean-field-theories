module

public import SigmaModel.Proofs.Loc.Score.Probability
public import SigmaModel.Proofs.Loc.Score.GoodCharts
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Statements.Loc.Chain

/-! The good set for the conditional chart score, L3044. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.LocScore

open Bg

private theorem graphBall_card_real {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    (x : G) {r : ℝ} (hr : 0 ≤ r) :
    let S := Finset.univ.filter fun y => T.graphDist x y ≤ ⌊r⌋₊
    (S.card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  classical
  intro S
  have h : (S.card : ℝ) ≤ (2 * (⌊r⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast graphBallSize T x ⌊r⌋₊
  exact h.trans (by gcongr; exact Nat.floor_le hr)

private theorem output_polylog (s : ℝ) (hs : 224 ≤ s) :
    s ^ 28 ≤ Real.exp (s ^ 16 / 8) := by
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hpow : s ^ 2 ≤ s ^ 16 := pow_le_pow_right₀ hs1 (by norm_num)
  have hl := Real.log_le_sub_one_of_pos hs0
  have h : (28 : ℝ) * Real.log s ≤ s ^ 16 / 8 := by nlinarith
  rw [← Real.exp_log (pow_pos hs0 _), Real.log_pow]
  exact Real.exp_le_exp.mpr (by push_cast; exact h)

private theorem coeff_bound {t : ℝ} (L : ℕ) (hp : 1 ≤ t) :
    t + 2 * (4 * L + 1) ≤ (8 * L + 4) * t := by
  have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ (8 * L + 3 : ℝ) by positivity)
  linarith only [h]

private theorem good_chart_sizes {L : ℕ} {b b' s M C τ : ℝ}
    (hb : 0 < b) (hs : 1 ≤ s) (hτ : τ = (Real.sqrt b)⁻¹ * s ^ 8)
    (hN : Real.sqrt b' ≤ 2 * Real.sqrt b)
    (hC : 2 * M ≤ C) (hM : 0 ≤ M)
    (hCoeff : s ^ 20 + 2 * (4 * L + 1) ≤ M * s ^ 20) :
    Real.sqrt b * ((s ^ 20 + (4 * L + 1)) * τ) ≤ C * s ^ 30 ∧
      Real.sqrt b' * ((s ^ 20 + 2 * (4 * L + 1)) * τ) ≤ C * s ^ 30 := by
  have hτ₀ : 0 ≤ τ := by rw [hτ]; positivity
  have hMp : M ≤ C := by linarith
  have hp : s ^ 28 ≤ s ^ 30 := pow_le_pow_right₀ hs (by norm_num)
  constructor
  · calc
      _ ≤ Real.sqrt b * ((M * s ^ 20) * τ) := by
        gcongr
        exact (by linarith : s ^ 20 + (4 * L + 1) ≤ s ^ 20 + 2 * (4 * L + 1)).trans hCoeff
      _ = M * s ^ 28 := by rw [hτ]; field_simp [(Real.sqrt_pos.2 hb).ne']
      _ ≤ _ := mul_le_mul hMp hp (by positivity) (by linarith)
  · calc
      _ ≤ (2 * Real.sqrt b) * ((M * s ^ 20) * τ) := by gcongr
      _ = (2 * M) * s ^ 28 := by rw [hτ]; field_simp [(Real.sqrt_pos.2 hb).ne']
      _ ≤ _ := mul_le_mul hC hp (by positivity) (by linarith)

private theorem good_measure_budget {d : ℕ} {v : ℝ≥0∞}
    {s ℓ c c₀ Csite C cN : ℝ} (hs : 224 ≤ s)
    (hc : c ≤ 1 / 8) (hcN : 0 < cN) (hCs : 0 < Csite)
    (hK : Csite + 25 * cN⁻¹ ≤ C) (hsize : (d : ℝ) ≤ 25 * s ^ 28)
    (hExp : Real.exp (-c₀ * ℓ ^ 12) ≤ Real.exp (-c * s ^ 12))
    (hm : v ≤ ENNReal.ofReal (Csite * Real.exp (-c₀ * ℓ ^ 12)) +
      (d : ℝ≥0∞) * ENNReal.ofReal (cN⁻¹ * Real.exp (-(1 / 4) * s ^ 16))) :
    v ≤ ENNReal.ofReal (C * Real.exp (-c * s ^ 12)) := by
  have hs1 : 1 ≤ s := by linarith only [hs]
  have hs0 := zero_le_one.trans hs1
  have hout : (d : ℝ) * (cN⁻¹ * Real.exp (-(1 / 4) * s ^ 16)) ≤
      (25 * cN⁻¹) * Real.exp (-c * s ^ 12) := by
    have hx := output_polylog s hs
    have hY : c * s ^ 12 ≤ (1 / 8) * s ^ 16 :=
      mul_le_mul hc (pow_le_pow_right₀ hs1 (by norm_num)) (pow_nonneg hs0 _) (by norm_num)
    calc
      _ ≤ (25 * s ^ 28) * (cN⁻¹ * Real.exp (-(1 / 4) * s ^ 16)) :=
        mul_le_mul_of_nonneg_right hsize (by positivity)
      _ ≤ (25 * Real.exp (s ^ 16 / 8)) * (cN⁻¹ * Real.exp (-(1 / 4) * s ^ 16)) := by gcongr
      _ = (25 * cN⁻¹) * Real.exp (-(1 / 8) * s ^ 16) := by
        rw [← show Real.exp (s ^ 16 / 8) * Real.exp (-(1 / 4) * s ^ 16) =
          Real.exp (-(1 / 8) * s ^ 16) by rw [← Real.exp_add]; congr 1; ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hout' : (d : ℝ≥0∞) * ENNReal.ofReal (cN⁻¹ * Real.exp (-(1 / 4) * s ^ 16)) ≤
      ENNReal.ofReal ((25 * cN⁻¹) * Real.exp (-c * s ^ 12)) := by
    have he : (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := by simp
    rw [he, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hout
  refine hm.trans ((add_le_add le_rfl hout').trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Csite * Real.exp (-c * s ^ 12) + (25 * cN⁻¹) * Real.exp (-c * s ^ 12) :=
      add_le_add (mul_le_mul_of_nonneg_left hExp hCs.le) le_rfl
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

theorem score_good_at_exponent {D : ℕ} (hNear : LocDerivativeNear.AtExponent D)
    (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ)
    (hg : LocRegularRules K φ L A C_L σ)
    (P Dlog Cstrength : ℝ) (hP : 1000 ≤ P) (_hCstrength : 0 ≤ Cstrength) :
    ∃ c Kc b₀ : ℝ, 0 < c ∧ 1 ≤ Kc ∧ 1 < b₀ ∧ ∀ H : ℝ, 2 ≤ H →
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
    LocChordScales s L P Dlog H Cstrength β b B →
    let X := rectChain t w
    X.IsAdmitted K.grid s C_L J → K.IsAvailable s β b Y J X →
    ∀ i : Fin J, LocDerivativeSides D (t i) (w i) (b i) → b₀ ≤ b i →
    ∀ x : X.Grp i,
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let T := X.per i.val
    let s₀ := Real.log (b i)
    let pole : X.LocHistory J n → Sph n :=
      fun q => q i.succ (T.blockOf (K.grid i) (X.per (i.val + 1)) x)
    ∃ F : TermFamily ℝ n (X.Grp i),
      (0 < i.val → F.IsRegular T 8 (s.M i) (s.u i) 64 (s.δ i)) ∧
      ∃ good : Set (X.LocHistory J n), MeasurableSet good ∧
        μ goodᶜ ≤ ENNReal.ofReal (Kc * Real.exp (-c * s₀ ^ 12)) ∧
        ∀ Q ∈ good,
          (∀ j, (T.graphDist x j : ℝ) ≤ s₀ ^ 20 →
            1 / 2 ≤ inner ℝ (pole Q : Amb n) (Q i.castSucc j : Amb n) ∧
            ‖chartCoord (b i) (pole Q) (Q i.castSucc j)‖ ≤ Kc * s₀ ^ 30) ∧
          (∀ j, (T.graphDist x j : ℝ) ≤ 2 * s₀ ^ 14 →
            let V := Q i.succ (T.blockOf (K.grid i) (X.per (i.val + 1)) j)
            1 / 2 ≤ inner ℝ (pole Q : Amb n) (V : Amb n) ∧
            ‖chartCoord (b (i.val + 1)) (pole Q) V‖ ≤ Kc * s₀ ^ 30) ∧
          (∀ a : EdgeOf (X.Grp i), (T.graphDist x a.1 : ℝ) ≤ s₀ ^ 20 →
            ‖T.diff (Q i.castSucc) a‖ ≤ (Real.sqrt (b i))⁻¹ * s₀ ^ 8) ∧
          ∀ j, (T.graphDist x j : ℝ) ≤ s₀ ^ 14 →
            ∀ R : Amb n →L[ℝ] Amb n, SpinSkew R → ‖R‖ ≤ 1 →
            let exponent := if i.val = 0 then fun q' => -periodEnergy T.proj β q'
              else locExponent T K i (b i) (s.u i) F true (s₀ ^ 14) (Q i.castSucc)
            |locWordDeriv [(j, R)] (fun q' => X.locAction K.grid b β i q' + exponent q')
              (Q i.castSucc)| ≤ Kc * Real.exp (-c * s₀ ^ 9) := by
  classical
  obtain ⟨c₀, C₀, hc₀, hC₀, hNear'⟩ :=
    LocDerivativeNear.onChain hNear n L hn hL K φ A C_L σ hg P Dlog hP
  obtain ⟨Csite, bNear, hCs, hbNear, hLocal⟩ := hNear' 1 zero_lt_one
  obtain ⟨cN, _, hcN, _, hN⟩ := Normaliser.proof n (by omega)
  let Cs : ℝ := 2 * Cstrength + ((n : ℝ) - 2) * Real.log L
  let S₀ : ℝ := max 224 (max (4 * L + 4) (2 * n))
  let M : ℝ := 8 * L + 4
  have hM : 0 < M := by dsimp [M]; positivity
  let c := min (c₀ / 2 ^ 12) (1 / 8)
  have hc : 0 < c := lt_min (div_pos hc₀ (by norm_num)) (by norm_num)
  let Kc := 1 + 2 * M + C₀ + Csite + 25 * cN⁻¹
  have hKc : 1 ≤ Kc := by
    dsimp [Kc]
    linarith [inv_pos.mpr hcN]
  have hE := (eventual_log_ge S₀).and
    ((logPower_eventually_le 28 (a := 1) (ε := (9 : ℝ)⁻¹) (by norm_num) (by norm_num)).and
      (logPower_eventually_le 28 (a := 1 / 2) (ε := (4 * M)⁻¹) (by norm_num) (by positivity)))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hE
  let b₀ := max bNear (max B₀ (max (Real.exp 2) (max (2 * Cstrength)
    (max (4 * stiffGamma n L) Cs))))
  refine ⟨c, Kc, b₀, hc, hKc, hbNear.trans_le (le_max_left _ _), ?_⟩
  intro H hH s β b B Y J t w _ _ hSc X had hav i hSide hb x μ T s₀ pole
  obtain ⟨hs, hβ, hbβ, hsc⟩ := hSc
  subst s
  have hJN : J ≤ gridTop n L H β := had.le
  have hiN : i.val + 1 ≤ gridTop n L H β := i.isLt.trans_le hJN
  have hiNl : i.val ≤ gridTop n L H β := i.isLt.le.trans hJN
  have hsc₁ := hsc i hiNl
  have hsc₂ := hsc (i.val + 1) hiN
  have hbSc : b₀ ≤ b i := hb
  dsimp only [b₀] at hbSc
  have hbNear' := (le_max_left ..).trans hbSc
  have hbSc := (le_max_right ..).trans hbSc
  obtain ⟨hLog, hCard, hSmall⟩ := hB₀ (b i) ((le_max_left ..).trans hbSc)
  have hlog₁ : 1 ≤ s₀ := by
    have h : 224 ≤ s₀ := (le_max_left _ _).trans hLog
    linarith
  have hlogL : 4 * L + 4 ≤ s₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hLog)
  have hlog0 : 0 ≤ s₀ := by linarith
  have hb2 : Real.exp 2 ≤ b i := (le_max_left ..).trans ((le_max_right ..).trans hbSc)
  have hb0 := (Real.exp_pos _).trans_le hb2
  have hr (k : ℕ) (hk : k ≤ gridTop n L H β) : 1 ≤ b k := by
    have h := stepScale_pos (P := P) (D := Dlog) hn hL hH (gridTop n L H β) k
    have h' := (hsc k hk).1.1
    linarith
  have hreg : ∀ k < J, (K.grid k).IsRegular A ∧ 0 < b k := fun k hk =>
    ⟨by rw [hg.2.1]; exact hg.1, zero_lt_one.trans_le (hr k (hk.le.trans had.le))⟩
  have hcompat : X.IsCompatible (fun _ => ordinaryGrid φ L) J := hg.2.1 ▸ had.compatible
  have hrec := rectChain_sides φ L t w J hcompat
  have hav' : i.val = 0 ∨ K.IsAvailable _ β b Y i X :=
    Or.inr fun k hk => hav k (hk.trans i.isLt.le)
  have hBRange := remainingInRange hn hL hH hβ hiNl hsc₁.2.1
    (by
      have h₁ : 4 * stiffGamma n L ≤ b i :=
        (le_max_left ..).trans ((le_max_right ..).trans
          ((le_max_right ..).trans ((le_max_right ..).trans hbSc)))
      have hHi := hsc₁.1.2
      change b i ≤ 2 * stepH n L H (gridTop n L H β - i.val) at hHi
      linarith)
  have hscale : LocScaleRange n L P Dlog _ i (b i) :=
    ⟨rfl, rfl, rfl, hH, hiNl, hsc₁.1⟩
  let S := Finset.univ.filter fun j => T.graphDist x j ≤ ⌊s₀ ^ 14⌋₊
  have hSbound : (S.card : ℝ) ≤ b i ^ (1 : ℝ) := by
    have hs := graphBall_card_real T x (by positivity : 0 ≤ s₀ ^ 14)
    have h : (2 * s₀ ^ 14 + 1) ^ 2 ≤ 9 * s₀ ^ 28 := by
      have hp : 1 ≤ s₀ ^ 14 := one_le_pow₀ hlog₁
      calc
        _ ≤ (3 * s₀ ^ 14) ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
        _ = _ := by ring
    rw [Real.rpow_one]
    exact hs.trans (h.trans (by
      change s₀ ^ ((28 : ℕ) : ℝ) ≤ _ at hCard
      rw [Real.rpow_natCast, Real.rpow_one] at hCard
      linarith))
  have hS (j : X.Grp i) (hj : (T.graphDist x j : ℝ) ≤ s₀ ^ 14) : j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.le_floor_iff (by positivity)).mpr hj⟩
  obtain ⟨F, hF, Qgood, hQ, hQprob, hQprop⟩ :=
    hLocal _ β b B Y i t w hbβ (fun k hk => hr k (hk.le.trans hiNl))
      (fun k hk => hrec k (hk.trans i.isLt)) hscale (fun k hk => (hsc k (hk.trans hiNl)).1)
      hbNear' hsc₁.2.1 hBRange hSide hav' S hSbound
  clear hNear hNear' hLocal
  let τ := (Real.sqrt (b i))⁻¹ * s₀ ^ 8
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hBonds (q : Config (X.Grp i) n) (hq : q ∈ Qgood) :
      ∀ a : EdgeOf (X.Grp i), (T.graphDist x a.1 : ℝ) ≤ s₀ ^ 20 → ‖T.diff q a‖ ≤ τ := by
    intro a ha
    apply (hQprop q hq).1
    have hxS : x ∈ S := hS x (by
      rw [ObsLoads.graphDist_self, Nat.cast_zero]
      exact pow_nonneg hlog0 14)
    refine ⟨x, hxS, ?_⟩
    exact (min_le_left _ _).trans ha
  have hρ : 2 * s₀ ^ 14 + 2 * L ≤ s₀ ^ 20 := by
    have h₁ : s₀ ≤ s₀ ^ 14 := by
      simpa only [pow_one] using pow_le_pow_right₀ hlog₁ (by norm_num : 1 ≤ (14 : ℕ))
    have h₂ : 4 ≤ s₀ ^ 6 := by
      have h : 4 ≤ s₀ := by linarith
      exact h.trans (by simpa only [pow_one] using
        pow_le_pow_right₀ hlog₁ (by norm_num : 1 ≤ (6 : ℕ)))
    rw [show (20 : ℕ) = 14 + 6 by decide, pow_add]
    have ht := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hlog0 14)
    nlinarith only [ht, h₁, hlogL]
  have hτBig : M * s₀ ^ 20 * τ ≤ 1 / 4 := by
    have h := hSmall
    change s₀ ^ ((28 : ℕ) : ℝ) ≤ _ at h
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h
    have h' : (Real.sqrt (b i))⁻¹ * s₀ ^ 28 ≤ (4 * M)⁻¹ := by
      apply (inv_mul_le_iff₀ (Real.sqrt_pos.2 hb0)).mpr
      rwa [mul_comm]
    calc
      _ = M * ((Real.sqrt (b i))⁻¹ * s₀ ^ 28) := by dsimp [τ]; ring
      _ ≤ M * (4 * M)⁻¹ := mul_le_mul_of_nonneg_left h' hM.le
      _ = _ := by field_simp [hM.ne']
  have hMτ : M * τ ≤ 1 / 4 := by
    refine le_trans ?_ hτBig
    rw [show M * s₀ ^ 20 * τ = (M * τ) * s₀ ^ 20 by ring]
    exact le_mul_of_one_le_right (mul_nonneg hM.le hτ) (one_le_pow₀ hlog₁)
  have hsmall : (2 * L : ℝ) * τ < 1 / 4 := by
    have hτ0 : 0 < τ := by dsimp [τ]; positivity
    exact (mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hτ0).trans_le hMτ
  have heps : (s₀ ^ 20 + 2 * (4 * L + 1)) * τ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hτ) (hτBig.trans (by norm_num))
    exact coeff_bound L (one_le_pow₀ hlog₁)
  let g := ordinaryGrid φ L
  let U := X.per (i.val + 1)
  have hTU : T.IsCoarse g U := hcompat i i.isLt
  let Sbig : Finset (X.Grp i) := Finset.univ.filter fun j => T.graphDist x j ≤ ⌊2 * s₀ ^ 14⌋₊
  let Sout := Sbig.image (T.blockOf g U)
  have hBranch (q : Config (X.Grp i) n) (hq : q ∈ Qgood)
      (Z : X.Grp (i.val + 1)) (hZ : Z ∈ Sout) : 3 / 4 ≤ ‖observationMean K.grid i q Z‖ := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hZ
    have hj' : (T.graphDist x j : ℝ) ≤ 2 * s₀ ^ 14 :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_filter.mp hj).2
    let m := g.mean (fun k => (q (T.siteOf g U (T.blockOf g U j) k) : Amb n))
    have h := mean_near_parent T U φ L hg.1 hTU q x j hτ (fun e he => hBonds q hq e
      ((Nat.le_floor_iff (by positivity)).mp he))
      ((Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith))
    change ‖m - (q j : Amb n)‖ ≤ _ at h
    push_cast at h
    have hh := abs_norm_sub_norm_le m (q j : Amb n)
    rw [spinNorm, abs_le] at hh
    have he : observationMean K.grid i q (T.blockOf g U j) = m := by
      rw [observationMean, hg.2.1]
    rw [he]
    linarith [hh.1]
  have hsTail : max 1 (2 * (n : ℝ)) ≤ s₀ := by
    exact max_le hlog₁ ((le_max_right _ _).trans ((le_max_right _ _).trans hLog))
  obtain ⟨good, hgood, hmeasure, hgoodprop⟩ :=
    keepMeanOutputs hn K.grid b β had.compatible hreg i Sout hQ hcN hsTail
      (fun e => (hN (b i) e (hr i (by omega))).1) hBranch
  have hBclose := abs_le.mp hsc₁.2.2
  have hBlarge : 2 * Cstrength ≤ b i :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hbSc))
  have hlogB := (scaleLogs hb2 (by linarith : b i / 2 ≤ B i) (by linarith : B i ≤ 2 * b i)).2.2.1
  have hsig (k : ℕ) : s₀ ^ k / 2 ^ k ≤ (1 + Real.log (B i)) ^ k := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hExp (k : ℕ) (hk : k = 9 ∨ k = 12) :
      Real.exp (-c₀ * (1 + Real.log (B i)) ^ k) ≤ Real.exp (-c * s₀ ^ k) := by
    have h : c ≤ c₀ / (2 : ℝ) ^ k := by
      rcases hk with rfl | rfl
      · exact (min_le_left _ _).trans
          (div_le_div_of_nonneg_left hc₀.le (by norm_num) (by norm_num))
      · exact min_le_left _ _
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (hsig k) hc₀.le
    have h₂ := mul_le_mul_of_nonneg_right h (pow_nonneg (by positivity : 0 ≤ s₀) k)
    rw [mul_div_left_comm] at h₁
    linarith
  have hKcC₀ : C₀ ≤ Kc := by
    dsimp [Kc]
    linarith [inv_nonneg.mpr hcN.le]
  have hKc0 : 0 ≤ Kc := zero_le_one.trans hKc
  have hExp9 := hExp 9 (Or.inl rfl)
  refine ⟨F, fun hi => (hF hi).choose_spec.1, good, hgood, ?_, ?_⟩
  · have hsize : (Sout.card : ℝ) ≤ 25 * s₀ ^ 28 := by
      have h := graphBall_card_real T x (by positivity : 0 ≤ 2 * s₀ ^ 14)
      refine (Nat.cast_le.mpr Finset.card_image_le).trans (h.trans ?_)
      have ht : (2 * (2 * s₀ ^ 14) + 1) ^ 2 ≤ (5 * s₀ ^ 14) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [one_le_pow₀ hlog₁ (n := 14)]
      exact ht.trans_eq (by ring)
    have hK : Csite + 25 * cN⁻¹ ≤ Kc := by
      dsimp [Kc]
      linarith only [hM, hC₀]
    exact good_measure_budget ((le_max_left _ _).trans hLog) (min_le_right _ _) hcN hCs
      hK hsize (hExp 12 (Or.inr rfl)) (hmeasure.trans (add_le_add hQprob le_rfl))
  · intro q hq
    obtain ⟨hQq, hVq⟩ := hgoodprop q hq
    have hNext : Real.sqrt (b (i.val + 1)) ≤ 2 * Real.sqrt (b i) := by
      have hCoarse := (strengthChange hn hL hH hβ hiN hsc₁.2.1 hsc₂.2.1).1
      have hdiff : b (i.val + 1) ≤ b i + Cs := by
        have h₁ := abs_le.mp hsc₁.2.2
        have h₂ := abs_le.mp hsc₂.2.2
        dsimp [Cs]
        have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
        have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
        have h : 0 ≤ ((n : ℝ) - 2) * Real.log L :=
          mul_nonneg (by linarith only [hn']) (Real.log_nonneg (by linarith only [hL']))
        linarith only [hCoarse, h₁.1, h₂.2, h]
      have hbCs : Cs ≤ b i := (le_max_right ..).trans ((le_max_right ..).trans
        ((le_max_right ..).trans ((le_max_right ..).trans hbSc)))
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hb0.le]
      linarith only [hdiff, hbCs, hb0]
    have hOut (j : X.Grp i) (hj : (T.graphDist x j : ℝ) ≤ 2 * s₀ ^ 14) :
        ‖(q i.succ (T.blockOf g U j) : Amb n) -
            ‖g.mean (fun k => (q i.castSucc (T.siteOf g U (T.blockOf g U j) k) : Amb n))‖⁻¹ •
              g.mean (fun k => (q i.castSucc (T.siteOf g U (T.blockOf g U j) k) : Amb n))‖ ≤ τ := by
      have hj' : j ∈ Sbig :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.le_floor_iff (by positivity)).mpr hj⟩
      simpa only [observationMean, hg.2.1] using hVq _ (Finset.mem_image_of_mem _ hj')
    have hCharts := charts_of_shortBonds T U φ L hg.1 hTU (q i.castSucc) (q i.succ) x
      (b := b i) (b' := b (i.val + 1)) hτ (by positivity) hρ heps (hBonds _ hQq) hOut hsmall
    have hGrid := hg.2.1
    have hBlock (j : X.Grp i) : T.blockOf (K.grid i) U j = T.blockOf g U j := by rw [hGrid]
    have hPole : pole q = q i.succ (T.blockOf g U x) := congrArg (q i.succ) (hBlock x)
    have hCoeff : (s₀ ^ 20 + 2 * (4 * L + 1)) ≤ M * s₀ ^ 20 :=
      coeff_bound L (one_le_pow₀ hlog₁)
    have hK : 2 * M ≤ Kc := by dsimp [Kc]; linarith [inv_nonneg.mpr hcN.le]
    obtain ⟨hFineSize, hCoarseSize⟩ :=
      good_chart_sizes hb0 hlog₁ (rfl : τ = (Real.sqrt (b i))⁻¹ * s₀ ^ 8) hNext hK hM.le hCoeff
    refine ⟨fun j hj => ?_, fun j hj => ?_, hBonds _ hQq, ?_⟩
    · rw [hPole]
      exact ⟨(hCharts.1 j hj).1, (hCharts.1 j hj).2.trans hFineSize⟩
    · change _ ∧ ‖chartCoord _ (pole q) (q i.succ (T.blockOf (K.grid i) U j))‖ ≤ _
      rw [hPole, hBlock]
      exact ⟨(hCharts.2 j hj).1, (hCharts.2 j hj).2.trans hCoarseSize⟩
    · intro j hj R hR hRn exponent
      have h := (hQprop _ hQq).2 ([(j, R)] : LocWord (X.Grp i) n) (by simp) (by simp)
        (by simpa [LocWord.IsUnit] using And.intro hR hRn)
        (by intro a ha; have he : a = (j, R) := List.mem_singleton.mp ha; simpa [he] using hS j hj)
        true
      exact h.trans (mul_le_mul hKcC₀ hExp9 (Real.exp_pos _).le hKc0)

end SigmaModel.LocScore

