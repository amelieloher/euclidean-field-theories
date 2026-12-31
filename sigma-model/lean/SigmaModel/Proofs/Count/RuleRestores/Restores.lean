module

public import SigmaModel.Proofs.Count.RuleRestores.Over
public import SigmaModel.Proofs.Step.Induction.StepErrors

/-! CountRuleRestores (L6976, L6984–L6988, L6998–L7033).
-/

public section

open scoped ENNReal
open MeasureTheory

namespace SigmaModel.CountRuleRestore

/-- The two scale inequalities of one contraction (L6984–L6988, L7030), from `StepErrors` at the
constant `4 * K`. -/
theorem countRestoreScales {n L m i j : ℕ} {H P Dlog Cs K b : ℝ} (hL : 2 ≤ L)
    (hLCs : 128 * Cs ≤ L) (hj : 1 ≤ j)
    (h : IsStepError n L H P Dlog m (4 * K) j b) :
    let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
    Cs / (L : ℝ) ^ 2 * (8 * s.δ i) + K * ((√b)⁻¹) ^ 6 * (1 + s.M i + s.p i) ^ m ≤
        1 / 4 * s.δ (i + 1) ∧
      K * ((√b)⁻¹) ^ (1 / 4 : ℝ) * Real.exp (-√(s.p i)) ≤ 1 / 4 * s.ω (i + 1) := by
  obtain ⟨⟨h0, -⟩, h1, h2, h3, -, -⟩ := h
  have e1 : i + j - i = j := by omega
  have e2 : i + j - (i + 1) = j - 1 := by omega
  simp only [StepScales.δ, StepScales.M, StepScales.p, StepScales.ω, e1, e2]
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hq : Cs / (L : ℝ) ^ 2 ≤ 1 / 128 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right hq h0]

end SigmaModel.CountRuleRestore

namespace SigmaModel

open CountRuleRestore in
theorem CountRuleRestores.proof_of (hD : RestoredDisk.Stmt) : CountRuleRestores.Stmt := by
  intro n hn φ hφ Cl hCl
  obtain ⟨Cs, hCs, m, L₀, P₀, h⟩ := hD n Cl 64 hn hCl (by norm_num)
  obtain ⟨P₁, D₀, hD₀, hS⟩ := StepErrors.proof n m hn
  refine ⟨max L₀ ⌈128 * Cs⌉₊, D₀, hD₀, ?_⟩
  intro L hL hL2 hev T V hT hV σ A C ρ hA hC hρ hρ' hco hdiff
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_left _ _).trans hL) σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max 3 K, max (max P₀ P₁) 1001, le_max_left _ _, lt_max_of_lt_right (by norm_num), ?_⟩
  intro C' hC' P Dlog hP hDl
  obtain ⟨H₁, h⟩ := h P (((le_max_left _ _).trans (le_max_left _ _)).trans hP)
  have hP1 : 1000 < P := by linarith [(le_max_right (max P₀ P₁) 1001).trans hP]
  obtain ⟨H₂, hH₂, hO⟩ := countStepOver n L hn hL2 φ hφ P Dlog hP1
  obtain ⟨H₃, -, hS⟩ := hS L (4 * K) P Dlog hL2 (by linarith)
    (((le_max_right _ _).trans (le_max_left _ _)).trans hP) hDl
  refine ⟨max H₁ (max H₂ H₃), lt_max_of_lt_right (lt_max_of_lt_left hH₂), ?_⟩
  intro H hH e v hf j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' i hi s b hb F hF
  have hH1 := (le_max_left _ _).trans hH
  have hH2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hH3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have hsc := hO H hH2 i j hi hj
  have hFr : F.formal.sym = turnCodes ∧ F.formal.grid i = ordinaryGrid φ L ∧
      F.formal.IsRegular Cl F.form (fun i => (F.formal.ops i).cov) F.root ∧
      CoefBound (F.formal.poly i) σ C := by
    rcases hF with rfl | rfl
    · refine ⟨hT.2.2.1, ?_, hT.2.2.2, (hco i).1⟩
      rw [hT.2.1]; cases i with
      | zero => omega
      | succ i => rfl
    · refine ⟨hV.2.2.1, ?_, hV.2.2.2, (hco i).2⟩
      rw [hV.2.1]; cases i with
      | zero => omega
      | succ i => rfl
  obtain ⟨hsym, hgrid, hreg, hcoef⟩ := hFr
  have hFn : F.formal.n = n := by rcases hF with rfl | rfl; exacts [hT.1, hV.1]
  intro X
  have hXr : X.IsRegular Cl n L σ C W Kc P H j := by
    have := hreg.isRegular_stepData (s := s) (W := W) (Kc := Kc) (i := i) (b := b)
      (by rw [hgrid]; exact .inl rfl) hcoef hb
    rwa [show s.N - i = j by change i + j - i = j; omega] at this
  have hKw : K * s.M (i + 1) ≤ w' := by
    refine le_trans ?_ hm'
    have : s.M (i + 1) = stepM n L H (j - 1) := by
      change stepM n L H (i + j - (i + 1)) = _
      congr 1; omega
    rw [this]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC') (Nat.cast_nonneg _)
  have hLCs : 128 * Cs ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  obtain ⟨hs1, hs2⟩ := countRestoreScales (i := i) (K := K) hL2 hLCs hj (hS H hH3 j b hj
    (by have := hb.1; rwa [StepScales.h, show i + j - i = j by omega] at this)
    (by have := hb.2; rwa [StepScales.h, show i + j - i = j by omega] at this))
  have hside : (X.g.side : ℝ) = L := by change ((F.formal.grid i).side : ℝ) = L; rw [hgrid]; rfl
  have hstepH : ∀ k, 1 ≤ stepH n L H (s.N - k) := fun k => by
    have h1 : 1 < H := hH₂.trans_le hH2
    have : 0 ≤ stiffGamma n L * ((s.N - k : ℕ) : ℝ) :=
      mul_nonneg (Tools.stiffGamma_nonneg hn (by omega)) (Nat.cast_nonneg _)
    unfold stepH; linarith
  have hdelta : ∀ k, 0 ≤ s.δ k := fun k => by
    have h2 := hstepH k
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg h2) _) (by positivity)
  have hd' : 0 ≤ 1 / 2 * s.δ (i + 1) ∧ 0 ≤ 1 / 2 * s.ω (i + 1) :=
    ⟨mul_nonneg (by norm_num) (hdelta _), mul_nonneg (by norm_num) (Real.exp_pos _).le⟩
  have main : ∀ (r : ℕ) (p B : ℝ), (r = 7 ∨ r = 8) → 32 ≤ p → 0 ≤ B → B ≤ 4 →
      ∀ a : CountRemainder n G,
        a.Admitted U turnCodes s i r p B w → _ := fun r p B hr hp hB hB4 a ha => by
    have hd : 0 ≤ s.δ i ∧ 0 ≤ s.ω i := ⟨hdelta _, (Real.exp_pos _).le⟩
    have hover := hsc.2.2 b hb X rfl hgrid hsym rfl rfl rfl rfl G G' U U' w w' K hc hl' hww hKw
      r p B hr hp hB hB4 a ha
    have key := h H hH1 j hj X hXr G G' U U' a.bulk ⟨0, 0, 0⟩ a.smooth 0 a.cover 0 r
      (2 * B * s.δ i) (2 * B * s.ω i) w' (1 / 4 * s.δ (i + 1)) (1 / 4 * s.ω (i + 1)) 0 1 2
      one_pos one_lt_two (fun z _ => by simpa using hover) (by
        refine le_trans (add_le_add_left ?_ _) hs1
        rw [hside]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hd.1]) (by positivity)) hs2 e v hf
    simp only [smul_zero, mul_zero, add_zero] at key
    exact (key.2.2.2.2.2 0 (by simp))
  have out : ∀ (r : ℕ) (p B : ℝ), (r = 7 ∨ r = 8) → 32 ≤ p → 0 ≤ B → B ≤ 4 →
      ∀ a : CountRemainder n G, a.Admitted U turnCodes s i r p B w →
      (countRule hf G G' X U U' a).remainder.Admitted U' X.sym s (i + 1) r 64 (1 / 2) w' := by
    intro r p B hr hp hB hB4 a ha
    obtain ⟨-, h2, h3, h4, -, -⟩ := main r p B hr hp hB hB4 a ha
    obtain ⟨e1, e2⟩ := hd'
    have hF := termFamily_isRegular_add (h4 true).1 (h4 false).1
    have hK := weightFamily_isRegular_add (h4 true).2 (h4 false).2
    rw [splitRestoredTerms_add, show 1 / 4 * s.δ (i + 1) + 1 / 4 * s.δ (i + 1) =
      1 / 2 * s.δ (i + 1) by ring] at hF
    rw [splitRestoredCover_add, show 1 / 4 * s.ω (i + 1) + 1 / 4 * s.ω (i + 1) =
      1 / 2 * s.ω (i + 1) by ring] at hK
    refine ⟨bulkPart_isRegular_of_vol (h2.mono (by linarith) (by linarith)) 0,
      termFamily_zero_isRegular _ hF.scale_pos _ _ e1, hF,
      weightFamily_isRegular_zero _ hF.scale_pos _ _ e2, hK, ?_⟩
    rw [show (countRule hf G G' X U U' a).remainder.smooth = _ from zero_add _,
      show (countRule hf G G' X U U' a).remainder.cover = _ from zero_add _]
    intro P E hP hE q
    exact h3 P E hP hE q
  have hb0 : 0 ≤ X.b := by
    have h2 : stepH n L H (s.N - i) / 2 ≤ b := hb.1
    have h3 := hstepH i
    change 0 ≤ b
    linarith
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [show X.sym = turnCodes from hsym, show X.lvl = i from rfl] at ha
    have ha : a.Admitted U turnCodes s i 7 32 4 w := by
      simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using ha
    obtain ⟨h1, -, -, -, h5, h6⟩ := main 7 32 4 (.inl rfl) le_rfl (by norm_num) le_rfl a ha
    obtain ⟨h6, h7⟩ := h6
    refine ⟨half_le_re hb0 h1, h6, fun hr => ?_, fun q => ?_,
      out 7 32 4 (.inl rfl) le_rfl (by norm_num) le_rfl a ha⟩
    · obtain ⟨r1, r2, r3, r4⟩ := hr
      have hin : RestoredRealData a.bulk (X.onTorus U U' a.smooth a.cover).F
          (X.onTorus U U' a.smooth a.cover).K :=
        ⟨by simp [CountRemainder.bulk], r1, r2,
          fun o P E q => by
            change (a.foldedSmooth o P E q + a.periodSmooth o P E q).im = 0
            rw [Complex.add_im, (r3 o P E q).1, (r3 o P E q).2, add_zero],
          fun P E q => by
            change (a.foldedCover P E q + a.periodCover P E q).im = 0
            rw [Complex.add_im, (r4 P E q).1, (r4 P E q).2, add_zero]⟩
      obtain ⟨o1, o2⟩ := h5 hin
      have oT := o2 true
      have oF := o2 false
      refine ⟨o1, oT.1, oT.2.1, oT.2.2.1,
      fun o P E q => ⟨rfl, ?_⟩, fun P E q => ⟨rfl, ?_⟩⟩
      · have e := congrFun (congrFun (congrFun (congrFun (splitRestoredTerms_add U' w'
          (countRule hf G G' X U U' a).remainder.periodSmooth) o) P) E) q
        rw [← e]
        change (_ + _ : ℂ).im = 0
        rw [Complex.add_im]
        exact (congrArg₂ (· + ·) (oT.2.2.2.1 o P E q) (oF.2.2.2.1 o P E q)).trans (add_zero _)
      · have e := congrFun (congrFun (congrFun (splitRestoredCover_add U' w'
          (countRule hf G G' X U U' a).remainder.periodCover) P) E) q
        rw [← e]
        change (_ + _ : ℂ).im = 0
        rw [Complex.add_im]
        exact (congrArg₂ (· + ·) (oT.2.2.2.2 P E q) (oF.2.2.2.2 P E q)).trans (add_zero _)
    · obtain ⟨u1, u2, -, -, u5, u6⟩ := countRule_usesRestoration hf G G' X U U' a
      have hp : (X.restoration a.bulk hf).poly = F.formal.poly (i + 1) :=
        (congrArg (fun k => (X.formalOut k).poly) hFn).symm
      have hv : a.bulk.vol = 0 := rfl
      have h8 := h7 q
      rw [hp, hv] at h8
      simp only [CountStepResult.density, u1, u2, u5, u6]
      exact h8
  · rw [show X.sym = turnCodes from hsym, show X.lvl = i from rfl] at ha
    have ho := out 8 64 2 (.inr rfl) (by norm_num) (by norm_num) (by norm_num) a ha
    have k1 : 1 / 2 * s.δ (i + 1) ≤ 1 * s.δ (i + 1) := by linarith [hd'.1]
    have k2 : 1 / 2 * s.ω (i + 1) ≤ 1 * s.ω (i + 1) := by linarith [hd'.2]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ho
    exact ⟨o1.mono k1 k2, o2.mono k1, o3.mono k1, o4.mono k2, o5.mono k2, o6⟩

end SigmaModel
