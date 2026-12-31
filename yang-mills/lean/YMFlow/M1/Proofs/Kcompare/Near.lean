module

public import YMFlow.M1.Proofs.Kcompare.NearSet
public import YMFlow.M1.Proofs.Kcompare.NearEn
public import YMFlow.M1.Proofs.Kcompare.AsymB
public import YMFlow.M1.Proofs.Kcompare.Large
public import YMFlow.M1.Proofs.Kcompare.Event
public import YMFlow.M1.Proofs.Kcompare.TaylorApp
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.Misc.Misc21

/-!
# Kcompare, helper: Steps 1-3 of the note, assembled (`TorusNear`)

For `α = β_m` above a threshold and coarse links `e₁, e₂` with `|e₁ - e₂| ≤ (log α)^4`: the setting of
Step 1 with centre `e₁`, the conditional side (Statements 6.5, 6.14, 6.15), the energy side and the
integration over `𝒰` give `|K'^Λ(e₁,e₂) - (β'/α)K̃^Λ(e₁,e₂)| ≤ C α^{-1/2+ε'} (log α)^{110}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The real facts on `α`, `β'`, `R_Y` above the threshold. -/
theorem alpha_facts {α ℓ : ℝ} {RY : ℕ} (hα : Real.exp 2048 ≤ α) (hℓ : ℓ = Real.log α)
    (hRY : ℓ ^ 6 ≤ 2 * (RY : ℝ) + 1) :
    1 < α ∧ 2 ≤ ℓ ∧ ℓ ^ 4 + 1 ≤ (RY : ℝ) ∧ (ℓ ^ 6 - 3) / 2 ≤ (RY : ℝ) - 1 := by
  have h1 : 1 < α := lt_of_lt_of_le (by have := Real.add_one_le_exp (2048 : ℝ); linarith) hα
  have h2 : (2048 : ℝ) ≤ ℓ := hℓ ▸ log_ge_of_ge hα
  have h4 : (16 : ℝ) ≤ ℓ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ ℓ by linarith) 4
    norm_num at this; exact this
  have h6 : 4 * ℓ ^ 4 ≤ ℓ ^ 6 := by
    have hsq : (4 : ℝ) ≤ ℓ ^ 2 := by nlinarith
    have : ℓ ^ 6 = ℓ ^ 2 * ℓ ^ 4 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  exact ⟨h1, by linarith, by linarith, by linarith⟩

theorem small_facts {α β ε' : ℝ} (hα : 1 < α) (hβ1 : α / 2 ≤ β) :
    0 ≤ α ^ (-(1 / 2 : ℝ)) ∧ α ^ (-(1 / 2 : ℝ)) ≤ 1 ∧
      (0 < ε' → α ^ (-(1 / 2 : ℝ)) ≤ α ^ (-(1 / 2 : ℝ) + ε')) ∧
      α ^ (-(3 : ℝ)) ≤ α ^ (-(1 / 2 : ℝ)) ∧ α ^ 2 * α ^ (-(3 : ℝ)) ≤ α ^ (-(1 / 2 : ℝ)) ∧
      (2 ≤ α → 1 ≤ β) := by
  have hα0 : 0 < α := by linarith
  refine ⟨(Real.rpow_pos_of_pos hα0 _).le,
    Real.rpow_le_one_of_one_le_of_nonpos hα.le (by norm_num),
    fun h => Real.rpow_le_rpow_of_exponent_le hα.le (by linarith),
    Real.rpow_le_rpow_of_exponent_le hα.le (by norm_num), ?_, fun h => by linarith⟩
  rw [← Real.rpow_natCast, ← Real.rpow_add hα0]
  exact Real.rpow_le_rpow_of_exponent_le hα.le (by norm_num)

theorem bc_le {a x y : ℝ} (ha : 0 ≤ a) (hx : x ≤ y) (hy : 0 < y) : a * x / y ≤ a := by
  rw [div_le_iff₀ hy]
  calc a * x ≤ a * y := mul_le_mul_of_nonneg_left hx ha
    _ = a * y := rfl

theorem torus_near (hHaar : Facts.Haar.ChartStmt N) (hSU : Facts.SU.Stmt N) (hTail : Tail.Stmt N ε K)
    (hTG : TreeGauge.Stmt N) (hData : Data.Stmt N ε K) (hTay : Taylor.Stmt N ε K)
    (hPZ : PolyZero.Stmt N ε K) (hHess : Hessian.Stmt N ε K) (hSE : SmoothEnergy.Stmt N ε K)
    (hSbar : Sbar.Stmt N ε K) (hHinv : Hinv.Stmt N ε K) (hPR : PerRule.Stmt N)
    (hKF : KForm.Stmt N ε K) (hNormal : Normal.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) : ∃ A₀ C : ℝ, ∃ P : ℕ, 0 ≤ C ∧ TorusNear K A₀ C (ε₁ / 2) P := by
  obtain ⟨-, ⟨H⟩⟩ := hHaar
  obtain ⟨hmul, -, hinv, hexp, ⟨Clog, -, hlogC⟩, ⟨c₁, hL⟩, -⟩ := hSU K.two_le_N
  choose logW hlogW using hlogC
  obtain ⟨χ₀, hχ⟩ := exists_cutoffSpec
  obtain ⟨Aev, -, hev⟩ := exists_event K.two_le_N hTail hTG hData.1 hL χ₀
  obtain ⟨AH, -, hH⟩ := hHess c₁ hL χ₀ hχ H 10 (by norm_num)
  obtain ⟨AP, -, hPP⟩ := hPZ.1 c₁ hL χ₀ hχ 10 (by norm_num) 1 one_pos 2 (ε₁ / 2) (by positivity)
  obtain ⟨A1, -, hP1⟩ := hPZ.2 c₁ hL χ₀ hχ 10 (by norm_num)
  obtain ⟨c₂, Ct, hc₂, hT⟩ := score_taylor hTay H
  obtain ⟨Cp, hCp, hrow⟩ := primeT_rows hFl hKF
  obtain ⟨CE, CEm, c', C', Cw, hCE, hCEm, hc', hCw, hEn⟩ :=
    energy_setting hData hSbar hSE hHinv hPR hKF hNormal (fun V => (hlogW V).1)
  obtain ⟨Cc, hCc⟩ := hSE.2.1 11 (by norm_num)
  obtain ⟨cD, AD, -, -, hDA⟩ := hData.1.2
  obtain ⟨AW, -, hAW⟩ := tail_W (C' := C') hc'
  obtain ⟨As1, -, hs1⟩ := small_s (δ := c₂ / 2) (by positivity)
  obtain ⟨As2, -, hs2⟩ := small_s (δ := K.δ₀ / 8) (by have := K.δ₀_pos; positivity)
  set M := Mloc K.params N + 1 with hMd
  have hM0 : 0 ≤ M := by rw [hMd]; linarith [Mloc_nonneg K.params N]
  have hfin : (0 : ℝ) ≤ (Module.finrank ℝ (Lie N) : ℝ) := Nat.cast_nonneg _
  set e₀ := max Ct 0 * 4 with he₀
  set c₀ := 1 + CT K.params * 2 with hc₀
  set c₅ := 2 * CEm + 2 + (Module.finrank ℝ (Lie N) : ℝ) * Cw with hc₅
  set Nc := Ncnt N * max Cc 0 with hNc
  have he₀0 : 0 ≤ e₀ := by rw [he₀]; positivity
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; have := CT_nonneg K.params; positivity
  have hc₅0 : 0 ≤ c₅ := by rw [hc₅]; positivity
  have hNc0 : 0 ≤ Nc := by rw [hNc]; have := Ncnt_nonneg N; positivity
  refine ⟨max (max (max Aev AH) (max AP A1)) (max (max AD AW) (max (max As1 As2) (Real.exp 2048))),
    e₀ + e₀ * (2 * c₀ + e₀) + e₀ * (c₀ + e₀) + Cp * e₀ + c₅ + 1 + M ^ 2 + M * (c₀ + e₀) +
      Cp * M + CE * Nc + 1, 110, by positivity, ?_⟩
  intro F m hm1 hA e₁ e₂ hd
  simp only [max_le_iff] at hA
  obtain ⟨⟨⟨hAev, hAH⟩, hAP, hA1⟩, ⟨hAD, hAW'⟩, ⟨hAs1, hAs2⟩, hAe⟩ := hA
  obtain ⟨S, hSo⟩ := hev F m hm1 hAev e₁.1
  have he₁ : e₁.1 = S.o := hSo.symm
  set α := F.βs m with hαd
  set ℓ := Real.log α with hℓd
  obtain ⟨hα1, hℓ2, hRY, hRYW⟩ := alpha_facts hAe hℓd S.RY_lo
  have hℓ1 : 1 ≤ ℓ := by linarith
  obtain ⟨-, -, hβlo⟩ := hDA F m hm1 hAD
  have hβlt : F.βs (m + 1) < α := (hData.1.1 F m hm1).2
  obtain ⟨hs0, hs1', hsu, h3s, h2s, hβ1⟩ := small_facts (ε' := ε₁ / 2) hα1 hβlo
  have hβ1' : 1 ≤ F.βs (m + 1) := hβ1 (by have := Real.add_one_le_exp (2048 : ℝ); linarith)
  have hd1 : (pdist e₁.1 S.o : ℝ) ≤ ℓ ^ 4 := by
    rw [he₁, Lib.LatticeSym.pdist_self]; simp only [Nat.cast_zero]; positivity
  have hd2 : (pdist e₂.1 S.o : ℝ) ≤ ℓ ^ 4 := by rw [← he₁, Lib.LatticeSym.pdist_comm]; exact hd
  obtain ⟨hV1, hV2, hV3all⟩ := hH F m hm1 S hAH
  have hV3 := (hV3all e₁ e₂ S.Xstar S.Xstar hd1 hd2 S.Xstar_norm.le S.Xstar_norm.le).2
  have hcb := hCc (lieBasis N) F (m + 1) hm1
  have hpd2 : pdist e₂.1 S.o + 1 ≤ S.RY := by
    have : (pdist e₂.1 S.o : ℝ) + 1 ≤ S.RY := by linarith
    exact_mod_cast this
  have hen := fun V (hV : V ∈ S.𝒰) => hEn F m hm1 S hα1 e₁ e₂ he₁ hpd2 V (hV1 V hV)
  have hss : S.s = α ^ (-(1 / 2 : ℝ)) := rfl
  have hl27 : 0 < ℓ ^ 27 := by positivity
  have hδ : 8 * S.s * ℓ ^ 27 ≤ K.δ₀ := by
    have := hs2 α hAs2; rw [hss]; linarith
  have hc₂s : S.s ≤ c₂ / (2 * ℓ ^ 27) := by
    have := hs1 α hAs1
    rw [hss, le_div_iff₀ (by positivity)]; linarith
  -- the energy constant
  obtain ⟨hEC0, hEC⟩ := ec_le (CEm := CEm) (Cw := Cw) (fin := (Module.finrank ℝ (Lie N) : ℝ))
    hα1.le hβlo hβlt.le hℓ1
    (hAW α (F.βs (m + 1)) ((S.RY : ℝ) - 1) hAW' hβ1' hβlt.le hRYW) hCEm hCw hfin
  -- the bounds of the error functions
  have hb0 := exp_gap (α := α) (le_trans (Real.exp_le_exp.2 (by norm_num)) hAe)
  have hlc := log_coord hAe hβlo
  have hbcle : Ncnt N * (max Cc 0 * Real.exp (-(Real.log (F.βs (m + 1)) ^ (11 : ℝ)))) /
      Real.exp (-(ℓ ^ (10 : ℝ))) ≤ Nc := by
    rw [hNc, ← mul_assoc]
    exact bc_le (by have := Ncnt_nonneg N; positivity) (Real.exp_le_exp.2 (by linarith))
      (Real.exp_pos _)
  have key := near_integ hL hχ H hmul hinv hexp S e₁ e₂ he₁ hd (by linarith) hα1 hℓ1 hδ
    (r := 2 * ℓ ^ 27) rfl rfl rfl rfl hMd hc₂s (hT F m hm1) (Lib.Misc.gamma_psd hFl hKF F m hm1) hCp
    (hrow F m hm1) (fun V hV => hV2 V hV) hV3
    (fun 𝒴 f h1 h2 h3 => hPP F m hm1 S 𝒴 f hAP h1 h2 h3) (hP1 F m hm1 S hA1)
    (coordSum_meas (by norm_num) hcb e₁ e₂) (coordSum_norm1U S (by norm_num) hcb e₁ e₂)
    hCE hEC0 (by have := Real.exp_pos (ℓ ^ (10 : ℝ) - ℓ ^ ((10 : ℝ) + 1)); positivity)
    (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    (by have := Ncnt_nonneg N; have := Real.exp_pos (-(Real.log (F.βs (m + 1)) ^ (11 : ℝ)));
        have := Real.exp_pos (-(ℓ ^ (10 : ℝ))); positivity) hen
  rw [sum_errK] at key
  exact near_final key hs0 hs1' (hsu (by positivity)) hℓ1 rfl he₀ rfl hc₀ (CT_nonneg K.params) rfl
    hCp hEC hc₅0 (hb0.trans h3s) ((mul_le_mul_of_nonneg_left hb0 (sq_nonneg α)).trans h2s) hbcle
    (by have := Ncnt_nonneg N; have := Real.exp_pos (-(Real.log (F.βs (m + 1)) ^ (11 : ℝ)));
        have := Real.exp_pos (-(ℓ ^ (10 : ℝ))); positivity) hM0 hCE

end YMFlow.M1.Kcompare
