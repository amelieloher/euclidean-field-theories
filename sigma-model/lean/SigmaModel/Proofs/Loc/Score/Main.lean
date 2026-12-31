module

public import SigmaModel.Proofs.Loc.Score.SiteEstimate
public import SigmaModel.Proofs.Loc.Score.Good
public import SigmaModel.Proofs.Loc.Near.Near
public import SigmaModel.Proofs.Loc.ActionDerivative.Action

/-! `LocChordScore` from the local derivative estimate and the covariance bound, L3039–L3076. -/

public section

namespace SigmaModel

open MeasureTheory Filter LocScore Bg
open scoped ENNReal

theorem LocChordScore.proof_of (hCov : Covariance.Stmt) : LocChordScore.Stmt := by
  classical
  obtain ⟨D, hD, hNear⟩ := LocDerivativeNear.proof
  refine ⟨D, hD, ?_⟩
  intro n hn φ A F L _ hL _ K C_L σ κ C hK hκ hκ₀ hTower
  let g := ordinaryGrid φ L
  have hGrid := hK.2.1
  have hTower' : IsFreeTower (fun _ => g) κ C := hGrid ▸ hTower
  obtain ⟨a, N, Ktail, bTail, ha, hN, hKtail, hbTail, hCon⟩ :=
    contraction_of_covariance hCov A F g hK.1
  have hC_L : 0 ≤ C_L := by
    have h := (hK.2.2.2.2.2 0) (1, 1) (by simp [polyOrders])
    simpa using h.2 ∅
  have hUpper : 0 ≤ F.upper := by simpa using (hκ 0).decay ∅
  refine ⟨206, ?_⟩
  intro P Dlog Cstrength hP hCstrength
  let Δ : ℝ := 2 * Cstrength + ((n : ℝ) - 2) * Real.log L
  have hΔ : 0 ≤ Δ := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    exact add_nonneg (mul_nonneg (by norm_num) hCstrength)
      (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  obtain ⟨c, M, bGood, hc, hM, hbGood, hGood⟩ :=
    score_good_at_exponent hNear n L hn hL K φ A C_L σ hK P Dlog Cstrength hP hCstrength
  let U := 6 * N
  let Kkin := 2 * M * (M ^ 2 + 2) * F.upper * N
  let Kpoly := 120 * 9 * C_L * (4 * M) ^ 5 * U
  let Ktransition := (300 * (2 * M) ^ 3 + 4 * Δ * M) * N
  let Kjac := 4 * M * N
  let Klocal := Kkin + Kpoly + Ktransition + Kjac + M + 1
  let Kc := M + 9 * Klocal + Ktail
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hKlocal : 0 ≤ Klocal := by
    dsimp [Klocal, Kkin, Kpoly, Ktransition, Kjac]
    positivity
  have hKc : 1 ≤ Kc := by dsimp [Kc]; linarith
  let R₀ : ℝ := max (4 * (L : ℝ) + 4) (max (4 * U) (max 1
    (max c⁻¹ (max (F.rate / 2)⁻¹ ((a / 2)⁻¹)))))
  have hE := (eventual_log_ge R₀).and
    ((logPower_eventually_le 30 (a := 1 / 2) (ε := (8 * M)⁻¹) (by norm_num) (by positivity)).and
      (smoothBudget_eventually Dlog))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hE
  let b₀ := max bGood (max bTail (max B₀ (max (Real.exp 2) (max (2 * Δ) (U ^ 2)))))
  refine ⟨c, Kc, b₀, hc, hKc, hbGood.trans_le (le_max_left _ _), ?_⟩
  intro H hH s β b B Y J t w _ _ hSc X had hav i hSide hb μ x y hy pole s₀
  obtain ⟨f, hf, good, hgood, hμgood, hprop⟩ := hGood H hH s β b B Y J t w hSc had hav i hSide
    ((le_max_left ..).trans hb) x
  refine ⟨good, hgood, hμgood.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_right (by dsimp [Kc]; linarith) (Real.exp_pos _).le
  intro q hq
  obtain ⟨hChart, hChartV, hShort, hNearScore⟩ := hprop q hq
  have hbTail' : bTail ≤ b i := (le_max_left ..).trans ((le_max_right ..).trans hb)
  have hbst : max B₀ (max (Real.exp 2) (max (2 * Δ) (U ^ 2))) ≤ b i :=
    (le_max_right ..).trans ((le_max_right ..).trans hb)
  obtain ⟨hLog, hSmall, hBudget⟩ := hB₀ (b i) ((le_max_left ..).trans hbst)
  have hb2 := (le_max_left ..).trans ((le_max_right ..).trans hbst)
  have hb0 := (Real.exp_pos _).trans_le hb2
  have hb1 : 1 ≤ b i := (Real.one_le_exp (by norm_num)).trans hb2
  have hLog' := hLog
  simp only [R₀, max_le_iff] at hLog'
  have hs1 : 1 ≤ s₀ := hLog'.2.2.1
  have hs0 : 0 ≤ s₀ := by linarith
  have hsL : 4 * L + 4 ≤ s₀ := (le_max_left _ _).trans hLog
  have hsU : 4 * U ≤ s₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hLog)
  have hsN : 2 * s₀ ^ 14 ≤ s₀ ^ 20 := by
    have h : 2 ≤ s₀ := by linarith
    have hpow := pow_le_pow_right₀ hs1 (by norm_num : 1 ≤ (6 : ℕ))
    rw [pow_one] at hpow
    have h' := h.trans hpow
    rw [show (20 : ℕ) = 14 + 6 by decide, pow_add]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h' (pow_nonneg hs0 14)
  refine ⟨fun j hj => ?_, ?_⟩
  · exact ⟨lt_of_lt_of_le (by norm_num) (hChart j (hj.trans hsN)).1,
      (hChart j (hj.trans hsN)).2.trans (mul_le_mul_of_nonneg_right
        (by dsimp [Kc]; linarith) (pow_nonneg hs0 _))⟩
  · intro d hd hdn v z
    let T := X.per i.val
    let T' := X.per (i.val + 1)
    let e := pole q
    let q₀ := q i.castSucc
    let q₁ := q i.succ
    let L₀ := M * s₀ ^ 30
    let ε := 2 * L₀ / Real.sqrt (b i)
    have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
    let Kt := foldKernel T.lift T.proj (convKer (κ i))
    let Qt := foldKernel T'.lift T.proj g.avg
    let z₀ (j : X.Grp i) := chartCoord (b i) e (q₀ j)
    let w₀ (Y : X.Grp (i.val + 1)) := chartCoord (b (i.val + 1)) e (q₁ Y)
    let force j := (∑ k, Kt j k • z₀ k) +
      ∑ Y, Qt Y j • ((∑ k, Qt Y k • z₀ k) - w₀ Y)
    have hTU : T.IsCoarse g T' := by
      have h := had.compatible i i.isLt
      rwa [hGrid] at h
    have hy' : ∀ j, y = some j → T.Adj x j := hy
    obtain ⟨hRead, hContract⟩ := hCon T T' hTU (κ i) (C i) (hκ i) (hTower'.cov i) x y hy'
    have hDir := directionBound (C i) i x y (s₀ ^ 14) d ha.le hdn hRead
    have hvBound (j : X.Grp i) : ‖v j‖ ≤ N :=
      (Finset.single_le_sum (f := fun j => ‖v j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans hDir.1
    have hvTan (j : X.Grp i) : inner ℝ (e : Amb n) (v j) = 0 := hDir.2 e hd j
    obtain ⟨hs, hβ, hbβ, hsc⟩ := hSc
    subst s
    have hJN : J ≤ gridTop n L H β := had.le
    have hiN : i.val + 1 ≤ gridTop n L H β := i.isLt.trans_le hJN
    have hsc₁ := hsc i (i.isLt.le.trans hJN)
    have hsc₂ := hsc (i.val + 1) hiN
    have hdb : |b (i.val + 1) - b i| ≤ Δ := by
      have he := strengthChange hn hL hH hβ hiN hsc₁.2.1 hsc₂.2.1
      have h₁ := abs_le.mp hsc₁.2.2
      have h₂ := abs_le.mp hsc₂.2.2
      rw [abs_le]
      dsimp [Δ]
      constructor <;> linarith
    have hbΔ : 2 * Δ ≤ b i := (le_max_left ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans hbst))
    have hbU : U ^ 2 ≤ b i := (le_max_right ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans hbst))
    have hbNext : b i / 2 ≤ b (i.val + 1) ∧ b (i.val + 1) ≤ 2 * b i := by
      have hh := abs_le.mp hdb
      exact ⟨by linarith, by linarith⟩
    have hSqrt₁ : Real.sqrt (b (i.val + 1)) ≤ 2 * Real.sqrt (b i) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hb0.le]
      linarith [hbNext.2]
    have hSqrt₂ : Real.sqrt (b i) ≤ 2 * Real.sqrt (b (i.val + 1)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith [hbNext.1])]
      linarith [hbNext.1]
    have hContract' := hContract (b i) hbTail' z₀ w₀
      (fun j => (chartCoord_norm (b i) e (q₀ j)).trans
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)))
      (fun Y => (chartCoord_norm (b (i.val + 1)) e (q₁ Y)).trans hSqrt₁) d hdn
    have hR₀ := hLog
    simp only [R₀, max_le_iff] at hR₀
    have hTail : Real.exp (-(F.rate / 2) * s₀ ^ 14) ≤ (b i)⁻¹ :=
      exp_logPower_le_inv (half_pos F.rate_pos) (max_le hs1 hR₀.2.2.2.2.1) (by norm_num) hb0
    have hTail' : Real.exp (-(a / 2) * s₀ ^ 14) ≤ (b i)⁻¹ :=
      exp_logPower_le_inv (half_pos ha) (max_le hs1 hR₀.2.2.2.2.2) (by norm_num) hb0
    have hExp : Real.exp (-c * s₀ ^ 9) ≤ (b i)⁻¹ :=
      exp_logPower_le_inv hc (max_le hs1 hR₀.2.2.2.1) (by norm_num) hb0
    have hRpow : (2 * s₀ ^ 14 + 1) ^ 2 ≤ 9 * s₀ ^ 28 := by
      have hpow : 1 ≤ s₀ ^ 14 := one_le_pow₀ hs1
      calc
        _ ≤ (3 * s₀ ^ 14) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
    have hrange (k : ℕ) (hk : k ≤ J) : 1 ≤ b k := by
      have hh := stepScale_pos (P := P) (D := Dlog) hn hL hH (gridTop n L H β) k
      have hh' := (hsc k (hk.trans had.le)).1.1
      linarith
    have hRatio (k : ℕ) (hk : k < J) : (K.grid k).IsRegular A ∧ b k ≤ (1 + Δ) * b (k + 1) := by
      refine ⟨by rw [hGrid]; exact hK.1, ?_⟩
      have hkk : k + 1 ≤ gridTop n L H β := hk.trans_le had.le
      have h₁ := hsc k (Nat.le_trans (Nat.le_succ k) hkk)
      have h₂ := hsc (k + 1) hkk
      have hB := strengthChange hn hL hH hβ hkk h₁.2.1 h₂.2.1
      have hbB₁ := abs_le.mp h₁.2.2
      have hbB₂ := abs_le.mp h₂.2.2
      have hΔ' : b k ≤ b (k + 1) + Δ := by dsimp [Δ]; linarith
      have hh := mul_nonneg hΔ (sub_nonneg.mpr (hrange (k + 1) hk))
      exact hΔ'.trans (by nlinarith only [hh])
    have hSide3 : 3 ≤ t i := by
      obtain ⟨m, hm⟩ := hSide.1
      have ht := NeZero.ne (t i)
      omega
    have hε₁ : ε ≤ 1 / 4 := by
      change s₀ ^ ((30 : ℕ) : ℝ) ≤ _ at hSmall
      rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hSmall
      dsimp only [ε, L₀]
      rw [div_le_iff₀ (Real.sqrt_pos.2 hb0)]
      have h := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ 2 * M by positivity)
      have he : 2 * M * ((8 * M)⁻¹ * Real.sqrt (b i)) = 1 / 4 * Real.sqrt (b i) := by
        field_simp [(show 0 < M by linarith).ne']
        ring
      rw [he] at h
      linarith
    let h := stepH n L H (gridTop n L H β - i.val)
    let u := stepU n L H P (gridTop n L H β - i.val)
    let δ := stepDelta n L H Dlog (gridTop n L H β - i.val)
    have hH₁ : h / 2 ≤ b i := hsc₁.1.1
    have hH₂ : b i ≤ 2 * h := hsc₁.1.2
    have hHlo : b i / 2 ≤ h := by linarith only [hH₂]
    have hHhi : h ≤ 2 * b i := by linarith only [hH₁]
    have hUlow := stepU_lower_simple hb2 hHlo hHhi (by linarith only [hP] : 1 ≤ P)
    have hu : 0 < u := hUlow.1
    have hUcap : U / Real.sqrt (b i) ≤ u := by
      refine le_trans ?_ hUlow.2
      rw [div_eq_mul_inv, mul_comm U]
      exact mul_le_mul_of_nonneg_left (by linarith only [hsU]) (by positivity)
    have hSmBudget : (2 * s₀ ^ 14 + 1) ^ 2 * δ ≤ (b i)⁻¹ := hBudget h hHlo hHhi
    have hDeltaPos : 0 ≤ δ := by
      have hh := (scaleLogs hb2 hHlo hHhi).2.1
      exact div_nonneg (Real.rpow_nonneg (by linarith only [hh]) _)
        (pow_nonneg (by linarith only [hHlo, hb0]) _)
    have hbNext₀ : 0 < b (i.val + 1) := (half_pos hb0).trans_le hbNext.1
    have hSite (j : X.Grp i) (hj : (T.graphDist x j : ℝ) ≤ s₀ ^ 14) :
        |locWordDeriv [(j, chartGenerator (b i) e (q₀ j) (v j))] (fun q' =>
          X.locAction K.grid b β i q' - Real.log (X.locTransition K.grid b i q' q₁)) q₀ -
          inner ℝ (chartCoord (b i) e (q₀ j)) (v j) /
            (b i * inner ℝ (e : Amb n) (q₀ j : Amb n) ^ 2) -
          inner ℝ (v j) (force j)| ≤ Klocal * (b i)⁻¹ * s₀ ^ 178 := by
      have hj' : (T.graphDist x j : ℝ) ≤ 2 * s₀ ^ 14 :=
        hj.trans (le_mul_of_one_le_left (pow_nonneg hs0 14) (by norm_num))
      have hV := hChartV j hj'
      change 1 / 2 ≤ inner ℝ (e : Amb n) (q₁ (T.blockOf (K.grid i) T' j) : Amb n) ∧
        ‖chartCoord (b (i.val + 1)) e (q₁ (T.blockOf (K.grid i) T' j))‖ ≤ L₀ at hV
      have hblock : T.blockOf (K.grid i) T' j = T.blockOf g T' j := by rw [hGrid]
      rw [hblock] at hV
      have hvd := (chartDistance_of_bound hbNext₀ hL₀ e (q₁ (T.blockOf g T' j))
        (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hV.1) hV.2).1
      have hV' : ‖(q₁ (T.blockOf g T' j) : Amb n) - e‖ ≤ 2 * ε := by
        refine hvd.trans ?_
        dsimp only [ε]
        rw [show 2 * (2 * L₀ / Real.sqrt (b i)) = 4 * L₀ / Real.sqrt (b i) by ring,
          div_le_div_iff₀ (Real.sqrt_pos.2 hbNext₀) (Real.sqrt_pos.2 hb0)]
        have hm := mul_le_mul_of_nonneg_left hSqrt₂ (show 0 ≤ 2 * L₀ by positivity)
        linarith only [hm]
      have hAct (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) (hRn : ‖R‖ ≤ 1) :
          DifferentiableAt ℝ (fun a : Fin 1 → ℝ =>
            X.locAction K.grid b β i (locSpinFlow [(j, R)] a q₀)) 0 := by
        have hCont := ((LocActionDerivative.proof n hn A (1 + Δ) (by linarith only [hΔ])
          1 le_rfl).choose_spec.2 K.grid X b β J had.compatible hbβ hrange hRatio i i.isLt.le
          [(j, R)] rfl (by simp [LocWord.IsUnit, hR, hRn])).2 q₀
        exact (hCont.1.differentiable (by simp)).differentiableAt
      exact scoreAtSite_bound (by omega : 2 ≤ n) hK hC_L hUpper κ C hκ hκ₀ hTower'
        t w i hSide3 b β s₀ M N Δ u δ (Real.exp (-c * s₀ ^ 9))
        (stepM n L H (gridTop n L H β - i.val)) q₀ q₁ e x j (v j) f hTU
        (fun hi => by rw [hi, hbβ]) hb1 hbNext₀.le hdb hΔ hs1 hsL hsN hM hN.le (hvBound j)
        (hvTan j) hu hUcap hbU hDeltaPos hε₁ hj hTail hExp hSmBudget hV' hf hChart hAct
        (hNearScore j hj)
    have hSum := conditionalScore_sum_bound K.grid b β i e q₀ q₁ (C i) x y (s₀ ^ 14) d
      (Klocal * (b i)⁻¹ * s₀ ^ 178) force hSite
    let Psum := ∑ j, if (T.graphDist x j : ℝ) ≤ s₀ ^ 14 then
      locRead x y (foldKernel T.lift T.proj (C i) j) * inner ℝ d (force j) else 0
    have hres : z =
        locRead x y (fun j => z₀ j - ∑ Y, foldKernel T.lift T'.proj (g.pred (C i)) j Y • w₀ Y) := by
      unfold z locFreeResidual z₀ w₀ chartCoord e pole
      rw [hGrid]
    have hBnd : |Psum - inner ℝ d z| ≤ Ktail * (b i)⁻¹ := by
      rw [hres]
      exact hContract'.trans (mul_le_mul_of_nonneg_left hTail' hKtail.le)
    let I := Finset.univ.filter fun j => (T.graphDist x j : ℝ) ≤ s₀ ^ 14
    have hI : (I.card : ℝ) ≤ 9 * s₀ ^ 28 := by
      have he : I = Finset.univ.filter fun j => T.graphDist x j ≤ ⌊s₀ ^ 14⌋₊ := by
        ext j
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Nat.le_floor_iff (pow_nonneg hs0 _)).symm
      rw [he]
      have h₁ : ((Finset.univ.filter fun j => T.graphDist x j ≤ ⌊s₀ ^ 14⌋₊).card : ℝ) ≤
          (2 * (⌊s₀ ^ 14⌋₊ : ℝ) + 1) ^ 2 := by
        exact_mod_cast graphBallSize T x ⌊s₀ ^ 14⌋₊
      have hf : (2 * (⌊s₀ ^ 14⌋₊ : ℝ) + 1) ^ 2 ≤ (2 * s₀ ^ 14 + 1) ^ 2 := by
        gcongr
        exact Nat.floor_le (pow_nonneg hs0 14)
      exact h₁.trans (hf.trans hRpow)
    refine (abs_sub_le _ Psum _).trans ((add_le_add hSum hBnd).trans ?_)
    change (I.card : ℝ) * (Klocal * (b i)⁻¹ * s₀ ^ 178) + Ktail * (b i)⁻¹ ≤ _
    calc
      _ ≤ (9 * s₀ ^ 28) * (Klocal * (b i)⁻¹ * s₀ ^ 178) + Ktail * (b i)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hI (by positivity)) le_rfl
      _ = (9 * Klocal) * (b i)⁻¹ * s₀ ^ 206 + Ktail * (b i)⁻¹ := by ring
      _ ≤ Kc * (b i)⁻¹ * s₀ ^ 206 := by
        have h : Ktail * (b i)⁻¹ ≤ Ktail * (b i)⁻¹ * s₀ ^ (206 : ℕ) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs1)
        dsimp [Kc]
        nlinarith only [h, show 0 ≤ M * (b i)⁻¹ * s₀ ^ 206 by positivity]

end SigmaModel


