module

public import SigmaModel.Proofs.Spin.Smoothing.LevelEstimate
public import SigmaModel.Proofs.Spin.Smoothing.SignedJets
public import SigmaModel.Proofs.Spin.Smoothing.MainJets
public import SigmaModel.Proofs.Spin.Smoothing.PatchBounds
public import SigmaModel.Proofs.Spin.Smoothing.Remainder
public import SigmaModel.Proofs.Spin.Smoothing.Scales
public import SigmaModel.Proofs.Spin.Rough.RoughAction

/-!
# SpinActionSmoothing

Use signed zonal averages of the entire rough patch action. Subtract the
explicit part to obtain the remainder in the fixed statement. The score
estimate follows L3275–L3285, and the controlled jets use L3267–L3269.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel

open Bg SpinSmoothing LocDerivative

private theorem score_mono {n : ℕ} {K : StepRules} {X : TorusChain} {β : ℝ} {b : ℕ → ℝ}
    {i : ℕ} {F : Lattice → Config Lattice n → ℝ} {p : ℝ≥0} {E E' : ℝ}
    (h : SpinScoreLe K X β b i F p E) (hle : E ≤ E') : SpinScoreLe K X β b i F p E' := by
  intro w hl hw
  exact ⟨(h w hl hw).1, (h w hl hw).2.trans (ENNReal.ofReal_le_ofReal hle)⟩

private theorem rotWord_zero' {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (w : LocWord ι n) : rotWord w (0 : (ι → Amb n) → ℝ) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [rotWord, ih]
    funext v
    simp [rotDeriv]

private theorem main_rotation_bounds (n : ℕ) (F : FormClass) (A₀ : ℝ) (hA : 0 < A₀) :
    ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧
      ∀ (r : ℕ) (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ) (τ : ℕ → ℕ → ℝ),
        1 ≤ σ → 1 ≤ b → CoefBound (K.poly i) τ A₀ → IsForm F κ →
        let S := spinActionPatch σ 0
        let M := ambientMainPatch (n := n) K i σ b κ
        ContDiff ℝ (⊤ : ENat) M ∧
          ∀ (w : LocWord S n) (q : Config S n), w.IsUnit → w.length ≤ r →
            ‖rotWord w M (ambientConfig q)‖ ≤ C r * b := by
  classical
  choose C hC h using ambientMainPatch_jets n
  choose K hK hr using rotation_jet_bound
  let D r := K r * (2 * |F.upper| + C r * A₀) * 18 ^ r
  have hD (r) : 0 < D r := by
    have hk := hK r
    have hc := hC r
    dsimp [D]
    positivity
  refine ⟨D, hD, ?_⟩
  intro r K' i σ b κ τ hσ hb hcoef hκ S M
  obtain ⟨hf, hj⟩ := h r K' i σ b κ F τ A₀ hσ hb hA hcoef hκ
  have hf₀ : 0 ≤ F.upper := by simpa using hκ.decay ∅
  refine ⟨hf, fun w q hw hl => ?_⟩
  have hh := hr r M q ((2 * F.upper + C r * A₀) * b) 18 (by have := hC r; positivity) (by norm_num)
    (hf.of_le (by simp)).contDiffAt (hj q) w hw hl
  refine hh.trans ?_
  dsimp only [D]
  rw [abs_of_nonneg hf₀]
  have hk := hK r
  have hc := hC r
  calc
    _ ≤ K r * ((2 * F.upper + C r * A₀) * b) * 18 ^ r := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl)
      positivity
    _ = _ := by ring

private theorem score_error_absorb {b accuracy Cr Ct Cc J Cw : ℝ} {m : ℕ}
    (hb : 1 ≤ b) (ha : accuracy ≤ (m : ℝ)) (hCr : 0 ≤ Cr) (hCt : 0 ≤ Ct)
    (hCc : 0 ≤ Cc) (hJ : 0 ≤ J) :
    Ct * Cc * J / b ^ (2 * m + 1) + Cw * Cc * (Cr * b ^ (-accuracy)) ≤
      (1 + Cr + Ct * Cc * J + Cw * Cc * Cr) * b ^ (-accuracy) := by
  have hExp : accuracy ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hb₀ := zero_le_one.trans hb
  have hPow : (b ^ (2 * m + 1 : ℕ))⁻¹ ≤ b ^ (-accuracy) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hb₀]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ Ct * Cc * J by positivity)
  rw [div_eq_mul_inv]
  nlinarith only [h, mul_nonneg hCr (Real.rpow_nonneg hb₀ (-accuracy)),
    Real.rpow_nonneg hb₀ (-accuracy)]

private theorem rough_value_bound {b σ δ Cδ Crough Cmain : ℝ} {d₀ : ℕ}
    (hb : 1 ≤ b) (hσ : 1 ≤ σ) (hσb : σ ≤ 4 * b)
    (hg : 0 ≤ spinNoise b) (hg₁ : spinNoise b ≤ 1)
    (hδb : δ ≤ Cδ * spinNoise b ^ 6 * σ ^ d₀)
    (hCδ : 0 ≤ Cδ) (hCr : 0 ≤ Crough) (hCm : 0 ≤ Cmain) :
    Cmain * b + Crough * δ ≤
      (Cmain + Crough * Cδ * (4 : ℝ) ^ d₀) * b ^ (d₀ + 1) := by
  have hδ' : δ ≤ Cδ * 4 ^ d₀ * b ^ d₀ := by
    refine hδb.trans ?_
    have hh := pow_le_pow_left₀ (zero_le_one.trans hσ) hσb d₀
    rw [mul_pow] at hh
    have hgg : spinNoise b ^ 6 ≤ 1 := by
      simpa using pow_le_pow_left₀ hg hg₁ 6
    calc
      _ ≤ Cδ * (4 ^ d₀ * b ^ d₀) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hCδ
        exact (mul_le_of_le_one_left (by positivity) hgg).trans hh
      _ = _ := by ring
  have hkm : b ≤ b ^ (d₀ + 1) := le_self_pow₀ hb (by omega)
  have hkf : b ^ d₀ ≤ b ^ (d₀ + 1) := pow_le_pow_right₀ hb (by omega)
  nlinarith only [mul_le_mul_of_nonneg_left hkm hCm,
    mul_le_mul_of_nonneg_left (hδ'.trans
      (mul_le_mul_of_nonneg_left hkf (by positivity))) hCr]

private theorem score_density_small {b C : ℝ} (hb : 1 ≤ b)
    (hreq : 8 * C / Real.log 2 ≤ b) :
    8 * (C * b) * (b ^ 4)⁻¹ * b ≤ Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' := (div_le_iff₀ hlog).mp hreq
  have hsq : b ≤ b ^ 2 := le_self_pow₀ hb (by decide)
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  calc
    _ = (8 * C) / b ^ 2 := by field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      (h'.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hsq hlog.le))

private theorem smoothing_action_aux (rough : SpinRoughAction.Stmt) : SpinActionSmoothing.Stmt := by
  classical
  intro n hn φ hφ Agrid F
  obtain ⟨L₀, hL₀, hrough⟩ := rough n hn φ hφ Agrid F
  obtain ⟨Crough, Drough, hCr, hDr, hroughPatch⟩ := rough_patch_bounds n
  obtain ⟨Cs, hCs, hsmooth⟩ := smooth_patch_once n (by omega)
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL hdy K A τ hA hRules P D H M₀ hP hH hM₀
  have hL₃ : 3 ≤ L := hL₀.trans hL
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨Cmain, hCm, hmain⟩ := main_rotation_bounds n F A hA
  obtain ⟨Bs, Cδ, hBs, hCδ, hscales⟩ := strength_patch_large P D hP
  let d₀ := ⌈max D 0⌉₊
  let d (r : ℕ) := 4 * r + d₀ + 73
  let Q : ℝ := 4 + 2 * stiffGamma n L
  have hQ : 1 ≤ Q := by
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL₂
    have hγ : 0 ≤ stiffGamma n L := by
      unfold stiffGamma
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
    dsimp [Q]
    linarith
  choose Ctrue hCtrue htrue using fun r : ℕ =>
    LocActionDerivative.proof n hn Agrid Q hQ (r + 1) (Nat.succ_pos _)
  refine ⟨d, ?_⟩
  intro accuracy hAccuracy
  let m := ⌈accuracy⌉₊
  obtain ⟨t, c, ht, hc⟩ := signed_nodes m
  let Cc : ℝ := ∑ j, |c j|
  have hCc : 0 ≤ Cc := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hc₀ : ∑ j, c j = 1 := by simpa using hc 0 (Nat.zero_le _)
  obtain ⟨Ct, Cw, hCt, hCw, hlevel⟩ := level_score_bound n m hn
  let J := ∑ r ∈ Finset.range (m + 2), Ctrue r
  have hJ : 0 ≤ J := Finset.sum_nonneg fun r _ => (hCtrue r).le
  let Kval := Cmain 0 + Crough * Cδ * (4 : ℝ) ^ d₀
  let Klow := Crough * Cδ * (1 + 100 * Drough) ^ 6 + 200 * Cmain 7
  let Jhigh (r : ℕ) := ∑ j, |c j| * (Cs r * Kval / (t j) ^ r + Cmain r)
  let Cjet (r : ℕ) := 1 + Jhigh r + Cc * Klow
  obtain ⟨CroughScore, Prough, hCrScore, hPrough, hroughAt⟩ :=
    hrough L hL hdy K A τ hA hRules P D H M₀ hP hH hM₀ accuracy hAccuracy
  let P₀ := max 2 Prough
  let Cscore (p : ℝ≥0) :=
    1 + CroughScore p + Ct * Cc * J + Cw * Cc * CroughScore p
  have hKval : 0 < Kval := by
    have := hCm 0
    dsimp [Kval]
    positivity
  have hKlow : 0 ≤ Klow := by
    have := hCm 7
    dsimp [Klow]
    positivity
  have hJhigh r : 0 ≤ Jhigh r :=
    Finset.sum_nonneg fun j _ => by have := (ht j).1; have := hCs r; have := hCm r; positivity
  refine ⟨Cjet, Cscore, P₀, fun r => by
    have := hJhigh r; dsimp [Cjet]; positivity,
    fun p hp => by have := hCrScore p hp; dsimp [Cscore]; positivity,
    (by norm_num : 0 < (2 : ℝ)).trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Br, hBr, hroughData⟩ := hroughAt Pper ((le_max_right _ _).trans hPper)
  let Breq := max Bs (max 2 (8 * Ctrue 0 / Real.log 2))
  let b₀ := max Br (max (Breq + M₀) (max 2 (M₀ + 1)))
  refine ⟨b₀, hBr.trans_le (le_max_left _ _), ?_⟩
  intro β N b B Y κ s hin hchord i hi hBi σ hσ₁ hσ₂ S
  have hBrB : Br ≤ B i := (le_max_left _ _).trans hBi
  have hReq : Breq + M₀ ≤ B i :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hBi)
  have hB₂ : 2 ≤ B i :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hBi))
  have hB₁ : M₀ + 1 ≤ B i :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hBi))
  have hclose := ((hchord.2.2.2 i hi).2.2)
  have hbReq : Breq ≤ b i := by linarith [(abs_le.mp hclose).1]
  have hbB : b i ≤ B i ^ 2 := by
    nlinarith [(abs_le.mp hclose).2,
      mul_nonneg (show 0 ≤ B i - 2 by linarith) (by positivity : 0 ≤ B i)]
  have hinRange (j : ℕ) (hj : j ≤ i) : s.InRange j (b j) :=
    (hin.2.2.2.2.2 j (hj.trans hi)).2.2.1
  obtain ⟨hσ, hsize, hg, hgu, hu₁, hδ, hδb⟩ :=
    hscales s i (b i) σ rfl rfl ((le_max_left _ _).trans hbReq) (hinRange i le_rfl) hσ₁ hσ₂
  have hb : 2 ≤ b i := (le_max_left _ _).trans ((le_max_right _ _).trans hbReq)
  have hb₁ : 1 ≤ b i := by linarith
  have hu : 0 < s.u i := hg.trans_le hgu
  have hκ := (hin.2.2.2.2.2 i hi).1
  have hcoef := (hin.2.2.2.2.2 i hi).2.1
  by_cases hi₀ : i = 0
  · refine ⟨0, contDiff_const, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro w q hw
      rw [rotWord_zero']
      simp only [Pi.zero_apply, abs_zero]
      exact mul_nonneg (by dsimp [Cjet]; have := hJhigh w.length; positivity)
        (pow_nonneg (show 0 ≤ b i by linarith) _)
    · intro w q hw hl
      rw [rotWord_zero']
      simp only [Pi.zero_apply, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by dsimp [Cjet]; have := hJhigh 6; positivity)
        (pow_nonneg hg.le _)) (pow_nonneg (show 0 ≤ σ by linarith) _)
    · intro t' w' _ _ X hAdm hMargin p hp
      have hr := hroughData β N b B Y κ hin hchord i hi hBrB σ hσ₁ hσ₂ t' w' hAdm hMargin p hp
      simp only [hi₀, ite_true, spinActionTranslate, Pi.zero_apply] at hr ⊢
      apply score_mono hr
      have hbzero : 0 ≤ b 0 := by simpa [hi₀] using (show 0 ≤ b i by linarith)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hbzero _)
      have hcr := hCrScore p hp
      dsimp [Cscore]
      linarith [mul_nonneg (mul_nonneg hCt.le hCc) hJ,
        mul_nonneg (mul_nonneg hCw.le hCc) hcr.le]
  let M := ambientMainPatch (n := n) K i σ (b i) (κ i)
  obtain ⟨hM, _⟩ := hmain 0 K i σ (b i) (κ i) τ (by linarith) hb₁ hcoef hκ
  have hmNorm (r) (w : LocWord S n) (q : Config S n) (hw : w.IsUnit) (hl : w.length ≤ r) :
      ‖rotWord w M (ambientConfig q)‖ ≤ Cmain r * b i :=
    (hmain r K i σ (b i) (κ i) τ (by linarith) hb₁ hcoef hκ).2 w q hw hl
  obtain ⟨F₀, hF₀, hF₀trace, hF₀inv, hF₀jets⟩ := hroughPatch (σ := σ) hu hu₁ hδ
    ((hin.1 i hi).1 i le_rfl).smooth e
  have hY := (hin.1 i hi).1 i le_rfl
  have hMtrace (q : Config S n) :
      M (ambientConfig q) = spinActionMain K i σ (b i) (κ i) 0 (extend_patch e q) :=
    ambientMainPatch_trace K i hσ (b i) hκ e q
  have hMInv (q : Config S n) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
      M (ambientConfig (rotConfig g q)) = M (ambientConfig q) := by
    rw [hMtrace, hMtrace, ← main_invariant _ _ _ _ _ _ (extend_patch e q) g]
    exact main_dependsOn K i hσ _ _ (fun x hx => by
      change x ∈ S at hx
      simp only [extend_patch, rotConfig, dite_eq_left hx])
  have hσb : σ ≤ 4 * b i := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < b i by linarith)
    linarith
  have hg₁ : spinNoise (b i) ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ ((Real.one_le_sqrt).mpr hb₁)
  have hFval (q : Config S n) : ‖(M + F₀) (ambientConfig q)‖ ≤ Kval * b i ^ (d₀ + 1) := by
    have hm := hmNorm 0 [] q (by simp [LocWord.IsUnit]) (by simp)
    have hf := hF₀jets [] q (by simp [LocWord.IsUnit]) (by simp)
    simp only [rotWord, List.length_nil, pow_zero, mul_one] at hm hf
    exact (norm_add_le _ _).trans ((add_le_add hm hf).trans
      (rough_value_bound hb₁ (by linarith) hσb hg.le hg₁ hδb hCδ.le hCr.le (hCm 0).le))
  let eps (j : Fin (m + 1)) := (b i ^ 4)⁻¹ * t j
  have hEps (j) : 0 < eps j ∧ eps j ≤ 1 / 4 := by
    have hb4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 4
    have he : (4 : ℝ) ≤ b i ^ 4 := by linarith
    refine ⟨by dsimp [eps]; have := (ht j).1; positivity, ?_⟩
    exact (mul_le_of_le_one_right (by positivity) (ht j).2).trans (by
      rw [one_div]
      exact inv_anti₀ (by norm_num) he)
  let Hjet (r : ℕ) := Crough * s.δ i * ((1 + 4 * Drough * S.card) / s.u i) ^ r
  choose G hG hGtrace hGInv hGjet hGlow using fun j : Fin (m + 1) =>
    hsmooth M F₀ Hjet (hEps j).1 (hEps j).2 (show 0 ≤ Kval * b i ^ (d₀ + 1) by positivity)
      (show 0 ≤ Cmain 7 * b i by have := hCm 7; positivity) hM hF₀ hFval
      (fun q g => by simp only [Pi.add_apply, hMInv, hF₀inv])
      (fun q w hw hl => hF₀jets w q hw hl)
      (fun q w hw hl => by simpa only [Real.norm_eq_abs] using hmNorm 7 w q hw hl)
  let Gs v := ∑ j, c j • G j v
  let rem v := Gs v - M v
  have hGs : ContDiff ℝ (⊤ : ENat) Gs := ContDiff.sum fun j _ => (hG j).const_smul _
  have hrem : ContDiff ℝ (⊤ : ENat) rem := hGs.sub hM
  refine ⟨rem, hrem, fun h => (hi₀ h).elim, ?_, ?_, ?_, ?_⟩
  · intro q g
    simp only [rem, Gs, hGInv, hMInv]
  · intro w q hw
    rw [← Real.norm_eq_abs]
    have hh := signed_high_jet (k := d₀) (d := w.length) (E := d w.length)
      (V := Kval) (C := Cs w.length) (B := Cmain w.length) t c hb₁ hKval.le
      (hCs _).le (hCm _).le (fun j => (ht j).1) hc₀ (by dsimp [d]; omega)
      M G hM hG w q (hmNorm _ w q hw le_rfl) (fun j => hGjet j w q hw)
    refine hh.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change Jhigh w.length ≤ Cjet w.length
    dsimp [Cjet]
    linarith [mul_nonneg hCc hKlow]
  · intro w q hw hl
    rw [← Real.norm_eq_abs]
    have hh := signed_low_jet (k := d₀) (E := d 6) (B := Cmain 7)
      t c (by linarith : 1 ≤ σ) hb₁ hg hg₁ hu hgu hδ hCr.le hDr hCδ.le
      (hCm 7).le hδb ht hc₀ (by dsimp [d]; omega) M G hM hG w q hl
      (fun j => by simpa only [Fintype.card_coe] using hGlow j w q hw hl)
    refine hh.trans ?_
    have hCJ : Cc * Klow ≤ Cjet 6 := by dsimp [Cjet]; linarith [hJhigh 6]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCJ (pow_nonneg hg.le _))
      (pow_nonneg (by linarith : 0 ≤ σ) _)
  · intro t' w' _ _ X hAdm hMargin p hp
    have hCompat : X.IsCompatible (fun _ => ordinaryGrid φ L) i :=
      hRules.2.1 ▸ hAdm.compatible
    have hSides := rectChain_sides φ L t' w' i hCompat
    obtain ⟨hsideT, hsideW⟩ :=
      margin_patch_sides hL₃ ((le_max_left _ _).trans hPper) hB₂ hbB hSides hMargin
    have hsideBound : 4 * (⌈σ ^ 6⌉₊ : ℝ) + 1 ≤ b i :=
      (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by decide : 2 ≠ 0)).trans hsize
    have hT : (X.per i).Long (4 * (⌈σ ^ 6⌉₊ : ℝ) + 1) :=
      Periods.long_square _ _ _ (hsideBound.trans hsideT) (hsideBound.trans hsideW)
    have hbAll (k) (hk : k ≤ i) : 1 ≤ b k := by
      have h := LocScore.stepScale_pos (P := P) (D := D) hn hL₂ hH N k
      change 2 ≤ s.h k at h
      exact (show 1 ≤ s.h k / 2 by linarith).trans (hinRange k hk).1
    have hReg (k : ℕ) : (K.grid k).IsRegular Agrid := by rw [hRules.2.1]; exact hRules.1
    have hRat := (LocFar.strengthRatio hn hL₂ (s := s) rfl hH hi hinRange).2
    have hStep (k : ℕ) (hk : k < i) : (K.grid k).IsRegular Agrid ∧
        b k ≤ Q * b (k + 1) := ⟨hReg k, hRat k hk⟩
    have hFirst (q : Config (X.Grp i) n) (w : LocWord (X.Grp i) n)
        (hw : w.IsUnit) (hl : w.length = 1) :
        |locWordDeriv w (X.locAction K.grid b β i) q| ≤ Ctrue 0 * b i := by
      simpa only [Nat.zero_add, pow_one] using
        ((htrue 0 K.grid X b β i hAdm.compatible hin.2.2.1 hbAll hStep i le_rfl w hl hw).2 q).2
    have hJet (q : Config (X.Grp i) n) (w : LocWord (X.Grp i) n)
        (hw : w.IsUnit) (hw₁ : 1 ≤ w.length) (hw₂ : w.length ≤ m + 2) :
        |locWordDeriv w (X.locAction K.grid b β i) q| ≤ J * b i ^ (m + 2) := by
      let k := w.length - 1
      have hk : k + 1 = w.length := by omega
      have hCk : Ctrue k ≤ J := Finset.single_le_sum (fun j _ => (hCtrue j).le)
        (Finset.mem_range.mpr (by omega))
      have hh := htrue k K.grid X b β i hAdm.compatible hin.2.2.1 hbAll hStep i le_rfl w hk.symm hw
      refine (hh.2 q).2.trans ?_
      rw [hk]
      gcongr
    have hsmall := score_density_small hb₁ (C := Ctrue 0)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hbReq))
    have hroughHere := hroughData β N b B Y κ hin hchord i hi hBrB σ hσ₁ hσ₂ t' w'
      hAdm hMargin p hp
    simp only [ite_eq_right hi₀] at hroughHere
    have hCase := hlevel X K i b β σ J (CroughScore p * b i ^ (-accuracy)) (Ctrue 0 * b i)
      t c p s Agrid (κ i) (Y i) e M (M + F₀) G hσ hb hsize hT hJ
      (by have := hCrScore p hp; positivity)
      (by have := hCtrue 0; positivity) hsmall hp ht hc hAdm.compatible
      (fun k hk => ⟨hReg k, zero_lt_one.trans_le (hbAll k hk.le)⟩) hY hM
      ((hM.of_le (by simp)).add (hF₀.of_le (by decide))) hG hMtrace
      (fun q => by rw [Pi.add_apply, hMtrace, hF₀trace]) hGtrace hFirst hJet hroughHere
    apply score_mono hCase
    exact score_error_absorb hb₁ (Nat.le_ceil accuracy) (hCrScore p hp).le hCt.le hCc hJ

theorem SpinActionSmoothing.proof : SpinActionSmoothing.Stmt :=
  smoothing_action_aux SpinRoughAction.proof

end SigmaModel


