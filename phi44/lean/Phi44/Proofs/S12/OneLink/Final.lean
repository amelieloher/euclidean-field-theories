module

public import Phi44.Proofs.S12.OneLink.Core
import Mathlib.Tactic.Linarith

/-!
# The constants of Lemma 12.1 (paper line 3889)

The four bounds of `oneLink_step`, which hold with the rates `c₀`, `s/64`, `s/128` and constants that are products, are put in the form of
the statement of Lemma 12.1: one absolute rate `c = s/128`, one constant `C`, the coupling `g_j` as a factor.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

/-- The exponential at the absolute rate dominates the exponential at a larger rate. -/
theorem oneLink_exp_rate {r r' d : ℝ} (hr : r' ≤ r) (hd : 0 ≤ d) :
    Real.exp (-r * d) ≤ Real.exp (-r' * d) :=
  Real.exp_le_exp.mpr (by nlinarith)

/-- **The four bounds of Lemma 12.1 in the form of the statement**, at the absolute rate `c = s/128`. -/
public theorem oneLink_final {b N' : ℕ} [NeZero b] [NeZero N'] {s c₀ CF CEs Cx Cy CE' Bc gj C : ℝ}
    (hs : 0 < s) (hc₀ : s ≤ c₀) (hCF : 0 ≤ CF) (hCEs : 0 ≤ CEs) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy) (hCE' : 0 ≤ CE')
    (hBc : 0 ≤ Bc) (hgj : 0 ≤ gj)
    (hC : 1 + CF + CEs * CE' + Cx * Bc * CF + Cy * (Cx * Bc * CF) ≤ C)
    (law : Measure (TorusField (b * N'))) (φ' : TorusField N')
    (Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
    (Jr : Matrix (TorusSite (b * N')) (TorusSite N') ℝ) (y : TorusSite N')
    (A1 : ∀ (u : TorusSite (b * N')) (φ : TorusField (b * N')),
      |Jl φ' φ u y| ≤ CF * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y)))
    (A2 : ∀ u : TorusSite (b * N'), eLpNorm (fun φ => Jl φ' φ u y - Jr u y) 8 law ≤
      ENNReal.ofReal (CEs * (CE' * gj) * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)))
    (A3 : ∀ x u : TorusSite (b * N'), eLpNorm (fun φ => sitePartial x (fun χ => Jl φ' χ u y) φ) 8 law ≤
      ENNReal.ofReal (Cx * (Bc * gj) * CF * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) *
        envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)))
    (A4 : ∀ (y' : TorusSite N') (u : TorusSite (b * N')),
      eLpNorm (fun φ => sitePartial y' (fun ψ' => Jl ψ' φ u y) φ') 8 law ≤
        ENNReal.ofReal (Cy * (Cx * (Bc * gj) * CF) * envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) *
          Real.exp (-(((s / 64) / 2) / b) * torusDist u (scaleSite b y)) *
          Real.exp (-((s / 64) / 2) * torusDist y y')))
    (u x : TorusSite (b * N')) (y' : TorusSite N') :
    (∀ φ, |Jl φ' φ u y| ≤ C * Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b)) ∧
    eLpNorm (fun φ => Jl φ' φ u y - Jr u y) 8 law ≤
      ENNReal.ofReal (C * gj * Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b) *
        envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4)) ∧
    eLpNorm (fun φ => sitePartial x (fun ψ => Jl φ' ψ u y) φ) 8 law ≤
      ENNReal.ofReal (C * gj * Real.exp (-(s / 128) * (torusDist u (scaleSite b y) + torusDist x (scaleSite b y)) / b) *
        envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4)) ∧
    eLpNorm (fun φ => sitePartial y' (fun ψ' => Jl ψ' φ u y) φ') 8 law ≤
      ENNReal.ofReal (C * gj * Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b - (s / 128) * torusDist y y') *
        envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4)) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hPx : 0 ≤ Cx * Bc * CF := mul_nonneg (mul_nonneg hCx hBc) hCF
  have hCpos : 0 ≤ C := by
    have : 0 ≤ CEs * CE' := mul_nonneg hCEs hCE'
    have : 0 ≤ Cy * (Cx * Bc * CF) := mul_nonneg hCy hPx
    linarith
  have hq1 : 0 ≤ CEs * CE' := mul_nonneg hCEs hCE'
  have hq2 : 0 ≤ Cy * (Cx * Bc * CF) := mul_nonneg hCy hPx
  have hl1 : CF ≤ C := by linarith
  have hl2 : CEs * CE' ≤ C := by linarith
  have hl3 : Cx * Bc * CF ≤ C := by linarith
  have hl4 : Cy * (Cx * Bc * CF) ≤ C := by linarith
  have hd1 := coercive_dist_nonneg u (scaleSite b y)
  have hd2 := coercive_dist_nonneg x (scaleSite b y)
  have hd3 := coercive_dist_nonneg y y'
  have hgrow := oneLink_env_anti (r := s / 64) (r' := s / 128) (by linarith) (N := N') ![y] (fun z => φ' z / 4)
  have hgrow0 : 0 ≤ envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) :=
    le_trans (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (oneLink_grow_ge (s / 64) φ' y)
  -- the exponentials
  have hr : (s / 128) / b ≤ (s / 64) / b := div_le_div_of_nonneg_right (by linarith) hb.le
  have hrc : (s / 128) / b ≤ c₀ / b := div_le_div_of_nonneg_right (by linarith) hb.le
  have e1 : Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) ≤
      Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b) := by
    rw [show -(s / 128) * torusDist u (scaleSite b y) / b = -((s / 128) / b) * torusDist u (scaleSite b y) by ring]
    exact oneLink_exp_rate hr hd1
  have e1' : Real.exp (-(c₀ / b) * torusDist u (scaleSite b y)) ≤
      Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b) := by
    rw [show -(s / 128) * torusDist u (scaleSite b y) / b = -((s / 128) / b) * torusDist u (scaleSite b y) by ring]
    exact oneLink_exp_rate hrc hd1
  have e2 : Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) ≤
      Real.exp (-((s / 128) / b) * torusDist x (scaleSite b y)) := oneLink_exp_rate hr hd2
  have e3 : Real.exp (-(((s / 64) / 2) / b) * torusDist u (scaleSite b y)) =
      Real.exp (-((s / 128) / b) * torusDist u (scaleSite b y)) := by
    congr 1; ring
  have e4 : Real.exp (-((s / 64) / 2) * torusDist y y') = Real.exp (-(s / 128) * torusDist y y') := by
    congr 1; ring
  have hex0 : ∀ t : ℝ, 0 ≤ Real.exp t := fun t => Real.exp_nonneg t
  refine ⟨fun φ => ?_, ?_, ?_, ?_⟩
  · refine (A1 u φ).trans ?_
    exact mul_le_mul hl1 e1' (hex0 _) hCpos
  · refine (A2 u).trans (ENNReal.ofReal_le_ofReal ?_)
    calc CEs * (CE' * gj) * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
          envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)
        = ((CEs * CE') * gj) * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
          envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) := by ring
      _ ≤ (C * gj) * Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b) *
          envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4) := by
        refine mul_le_mul (mul_le_mul ?_ e1 (hex0 _) (mul_nonneg hCpos hgj)) hgrow hgrow0
          (mul_nonneg (mul_nonneg hCpos hgj) (hex0 _))
        exact mul_le_mul_of_nonneg_right hl2 hgj
      _ = _ := by ring
  · refine (A3 x u).trans (ENNReal.ofReal_le_ofReal ?_)
    have ee : Real.exp (-(s / 128) * (torusDist u (scaleSite b y) + torusDist x (scaleSite b y)) / b) =
        Real.exp (-((s / 128) / b) * torusDist u (scaleSite b y)) *
          Real.exp (-((s / 128) / b) * torusDist x (scaleSite b y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e1'' : Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) ≤
        Real.exp (-((s / 128) / b) * torusDist u (scaleSite b y)) := oneLink_exp_rate hr hd1
    rw [ee]
    calc Cx * (Bc * gj) * CF * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
          Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) *
          envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)
        = ((Cx * Bc * CF) * gj) * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
          Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) *
          envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) := by ring
      _ ≤ (C * gj) * Real.exp (-((s / 128) / b) * torusDist u (scaleSite b y)) *
          Real.exp (-((s / 128) / b) * torusDist x (scaleSite b y)) *
          envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul ?_ e1'' (hex0 _) (mul_nonneg hCpos hgj)) e2 (hex0 _)
          (mul_nonneg (mul_nonneg hCpos hgj) (hex0 _))) hgrow hgrow0
          (mul_nonneg (mul_nonneg (mul_nonneg hCpos hgj) (hex0 _)) (hex0 _))
        exact mul_le_mul_of_nonneg_right hl3 hgj
      _ = _ := by ring
  · refine (A4 y' u).trans (ENNReal.ofReal_le_ofReal ?_)
    have ee : Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b - (s / 128) * torusDist y y') =
        Real.exp (-((s / 128) / b) * torusDist u (scaleSite b y)) * Real.exp (-(s / 128) * torusDist y y') := by
      rw [← Real.exp_add]; congr 1; ring
    rw [ee, e3, e4]
    calc Cy * (Cx * (Bc * gj) * CF) * envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) *
          Real.exp (-((s / 128) / b) * torusDist u (scaleSite b y)) * Real.exp (-(s / 128) * torusDist y y')
        = ((Cy * (Cx * Bc * CF)) * gj) * envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) *
          Real.exp (-((s / 128) / b) * torusDist u (scaleSite b y)) * Real.exp (-(s / 128) * torusDist y y') := by ring
      _ ≤ (C * gj) * envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4) *
          Real.exp (-((s / 128) / b) * torusDist u (scaleSite b y)) * Real.exp (-(s / 128) * torusDist y y') := by
        have hG1 : 0 ≤ (C * gj) * envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4) :=
          mul_nonneg (mul_nonneg hCpos hgj) (hgrow0.trans hgrow)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hl4 hgj) hgrow hgrow0 (mul_nonneg hCpos hgj)) (hex0 _)) (hex0 _)
      _ = _ := by ring

end Phi44.Proofs
