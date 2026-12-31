module

public import SigmaModel.Proofs.Stiff.LocalMinimum.Uncut
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity

/-!
# Coercivity of the weighted compressed precision
ConditionalLocalMinimum, P2:L3122–3125.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact CompactMinimumComparison
open scoped Matrix

noncomputable section

theorem weighted_quadratic {L : ℕ} {γ r B : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r/2 ∧
      ∀ (g : Grid), g.Legal → g.L = L → ∀ (n : ℕ) (T : Config g.X n)
        (A : Matrix g.X g.X ℝ), A.transpose = A →
        (∀ f, γ * ∑ x, f x^2 ≤ quadratic A f) →
        (∀ x y, |A x y| ≤ B*Real.exp (-r*siteDist (g.index x) (g.index y))) →
        ∀ (o : g.Y) (z : TangentCoords T),
          let w := fun x : g.X => Real.exp (-ε*siteDist o (g.index x))
          γ/2 * ∑ x, (w x * ‖z x‖)^2 ≤ fderiv ℝ (tangentQuad T A) z
            (fun x => w x^2 • z x) := by
  obtain ⟨M, hM, hsum⟩ := fine_exp_mass (c := r/4) (by positivity) L
  let ε := min (r/2) (γ*r/(8*B*M))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε ≤ r/2 := min_le_left _ _
  have hεM : 4*ε/r*B*M ≤ γ/2 := by
    have hh := (le_div_iff₀ (show 0 < 8*B*M by positivity)).mp (min_le_right
      (r/2) (γ*r/(8*B*M)))
    apply (mul_le_mul_iff_of_pos_right hr).mp
    field_simp
    nlinarith
  refine ⟨ε, hε, hεr, ?_⟩
  intro g hg hgL n T A hA hpos hdec o z
  dsimp only
  let H := fderiv ℝ (fderiv ℝ (tangentQuad T A)) z
  have hentry (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)) :
      H (Pi.single x v) (Pi.single y w) = A x y * inner ℝ (v : Amb n) (w : Amb n) := by
    simpa only [H, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      tangentQuad_hessian T A hA z x y v w
  have hcoer : ∀ u, γ * ∑ x, ‖u x‖^2 ≤ H u u := by
    have hh := tangent_coercivity T A H γ 0 (fun _ _ => 0) hpos
      (fun _ _ => le_rfl) (fun _ => by simp) (fun _ => by simp)
      (fun x y v w => by simp [hentry])
    simpa using hh
  have hHdec (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)) :
      |H (Pi.single x v) (Pi.single y w)| ≤
        B*Real.exp (-r*siteDist (g.index x) (g.index y))*‖v‖*‖w‖ := by
    rw [hentry, abs_mul, mul_assoc]
    exact mul_le_mul (hdec x y) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
  let K (x y : g.X) := 4*ε/r*B*Real.exp (-(r/4)*siteDist (g.index x) (g.index y))
  have hk (x y : g.X) : 0 ≤ K x y := by dsimp [K]; positivity
  have hkr (x : g.X) : ∑ y, K x y ≤ γ/2 := by
    dsimp only [K]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hsum g hg hgL (g.index x)) (by positivity)).trans hεM
  have hkc (y : g.X) : ∑ x, K x y ≤ γ/2 := by
    simpa only [K, Bg.PathGeometry.dist_comm] using hkr y
  have h := weighted_bilinear_lower H γ (γ/2) K hk hkr hkc hcoer
    (fun x => Real.exp (-ε*siteDist o (g.index x))) (fun _ => Real.exp_pos _)
    (exponential_conjugation T H hr hε hεr hB.le hHdec o) z
  rw [tangentQuad_fderiv_hess T A hA]
  convert h using 1
  ring

end

end SigmaModel.ConditionalLocalMinimum
