module

public import YMFlow.M1.Proofs.Data.PartB
public import YMFlow.M1.Proofs.Data.WEvery
public import YMFlow.M1.Proofs.Data.Append
import YMFlow.Lib.OneStep.OneStep05

/-!
# Statement 6.4(c)
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem exp_decay_mono {c₁ c₂ R' D : ℝ} (h : c₁ ≤ c₂) (hR : 0 ≤ R') (hD : 0 < D) :
    Real.exp (-(c₂ * R') / D) ≤ Real.exp (-(c₁ * R') / D) := by
  apply Real.exp_le_exp.2
  apply div_le_div_of_nonneg_right _ hD.le
  nlinarith

theorem partC (hS : Facts.SU.Stmt N) (hE : Facts.Calc.ExpBoundsStmt N) (K : Construction N ε)
    (hN : Normal.Stmt N ε K) : Data.PartC N ε K := by
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  obtain ⟨-, -, Cj, -, hd⟩ := hN
  intro c C hc
  set q : ℝ := max 1 K.c⁻¹ with hq
  set C₀ : ℝ := max (max 40 (CEtot c Cm q 0 * max C 0)) (Lib.OneStep.CWtot K.c Cm Cj) with hC₀
  have hC₀40 : 40 ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hcK := K.c_pos
  refine ⟨min (c / 2) (K.c / 2), 2 * C₀, lt_min (by linarith) (by linarith), ?_⟩
  intro F m hm e hfe
  have hα3 := (F.adm m hm).three_le
  have hα0 : 0 < F.βs m := by linarith
  have hα1 : 1 ≤ F.βs m := by linarith
  have hC₀0 : 0 ≤ C₀ := by linarith
  obtain ⟨d, hWa, -, -, hWt, -⟩ := hd F m hm
  obtain ⟨hs0, hs1⟩ := beta_rpow_pos_le hα3
  -- the three decompositions
  have hhE := ehyp_of_family F m hm hc hfe (F.βs m) le_rfl (max C 0) (by
    refine mul_le_of_le_one_right (le_max_right _ _) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos hα1 (by linarith))
  have tE := hhE.termwise hS hC
  have tW : Data.TorusTermwise (torusDecompOf (F.side m) (F.Wterm m hm) (F.βs m)
      (F.βs m ^ (-(1 / 2 : ℝ))))
      (fun A => F.βs m * F.Wt m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) := by
    rw [← hWa]
    exact torusTermwise_W d.W (F.βs m) _ hS hC hs0 hs1 _ (fun A => Wt_eq F m hm d.W hWa hWt _ A)
  have eE : EveryFieldAt (min (c / 2) (K.c / 2)) C₀ (F.βs m)
      (torusDecompOf (F.side m) e 1 (F.βs m ^ (-(1 / 2 : ℝ)))) := by
    refine ⟨tE.2.2.1, fun A e₁ R' hR j hj => ?_⟩
    refine (hhE.every hS hC (F.βs m) hα3 rfl A e₁ R' hR (Finset.mem_range.1 hj)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hx := exp_decay_mono (c₁ := min (c / 2) (K.c / 2)) (c₂ := c / 2) (R' := R')
      (D := 1 + Real.log (F.βs m) ^ 2) (min_le_left _ _) hR (by positivity)
    have h40 : F.βs m ^ (40 : ℝ) ≤ F.βs m ^ C₀ := Real.rpow_le_rpow_of_exponent_le hα1 hC₀40
    have hCE : CEtot c Cm q 0 * max C 0 ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
    exact mul_le_mul (mul_le_mul hCE h40 (by positivity) hC₀0) hx (Real.exp_pos _).le (by positivity)
  have eW : EveryFieldAt (min (c / 2) (K.c / 2)) C₀ (F.βs m)
      (torusDecompOf (F.side m) (F.Wterm m hm) (F.βs m) (F.βs m ^ (-(1 / 2 : ℝ)))) := by
    refine ⟨tW.2.2.1, fun A e₁ R' hR j hj => ?_⟩
    have hconv := W_every_conv d.W (F.βs m) hα3 hS hC A e₁ R' hR (Finset.mem_range.1 hj)
    rw [hWa] at hconv
    refine hconv.trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hx := exp_decay_mono (c₁ := min (c / 2) (K.c / 2)) (c₂ := K.c / 2) (R' := R')
      (D := 1 + Real.log (F.βs m) ^ 2) (min_le_right _ _) hR (by positivity)
    have h1 : F.βs m ^ (1 : ℝ) ≤ F.βs m ^ C₀ := Real.rpow_le_rpow_of_exponent_le hα1 (by linarith)
    have hCW : Lib.OneStep.CWtot K.c Cm Cj ≤ C₀ := le_max_right _ _
    rw [Real.rpow_one] at h1
    exact mul_le_mul (mul_le_mul hCW h1 hα0.le hC₀0) hx (Real.exp_pos _).le (by positivity)
  have hfun : (fun A : Field (Torus (F.side m)) (Lie N) =>
      F.Sbar m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) = fun A =>
      (F.Ebar m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) +
        F.βs m * F.Wt m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A)) := by
    funext A
    unfold Flow.Sbar
    ring
  refine ⟨tE, tW, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact torusTermwise_append tE tW
  · exact EveryFieldAt.mono eE (by linarith) hC₀0 hα1
  · exact EveryFieldAt.mono eW (by linarith) hC₀0 hα1
  · exact EveryFieldAt.append eE eW hC₀0 hα1

end YMFlow.M1.Data
