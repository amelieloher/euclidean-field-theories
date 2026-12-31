module

public import SigmaModel.Defs.Pred.Matrix
import SigmaModel.Proofs.Pred.ReferenceVariance.Variance

/-!
# Reference covariance with the constant fixed by the class of forms

For TiltBlockVariance (P2:L5455–5463). This is `CutReferenceVariance` with another order of the
constants: the additive constant is chosen from the bump and the class of forms only, before the
strip width. The argument is that of `SigmaModel/Proofs/Pred/ReferenceVariance/Variance.lean`
in the sigma-model repository, from whose public lemmas it is assembled.
-/

public section

namespace SigmaModel.TiltBlockVariance

open Compact SigmaModel.Pred Bg Bg.TorusGreenLemmas Finset
open scoped Matrix

private theorem neighbour_bound {R : ℕ} [NeZero R] (d : ℝ) (hd : 0 < d)
    (a : Site R R → ℝ)
    (ha : ∀ k, k ≠ 0 → d * (∑ j, torusMomentum k j ^ 2) ≤ a k)
    (x y : Site R R) (hxy : siteDist x y ≤ 1) :
    2 * (∑ k ∈ univ.erase (0 : Site R R), pairNumerator k x y / a k) / (R : ℝ)^2 ≤
      d⁻¹ := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast NeZero.pos R
  have hn : (siteDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
  have hcard : ((univ.erase (0 : Site R R)).card : ℝ) ≤ (R : ℝ)^2 := by
    have h := card_le_univ (univ.erase (0 : Site R R))
    simp only [Fintype.card_prod, ZMod.card] at h
    exact_mod_cast (show (univ.erase (0 : Site R R)).card ≤ R^2 by simp [pow_two])
  calc
    _ ≤ 2 * (∑ _k ∈ univ.erase (0 : Site R R), (2*d)⁻¹) / (R : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro k hk
      have hq := momentum_square_pos k (mem_erase.mp hk).1
      have hp := (mul_pos hd hq).trans_le (ha k (mem_erase.mp hk).1)
      have h1 : pairNumerator k x y ≤ (∑ j, torusMomentum k j ^ 2) / 2 := by
        calc
          _ ≤ (siteDist x y : ℝ)^2 / 2 * (∑ j, torusMomentum k j ^ 2) :=
            pairNumerator_le k x y
          _ ≤ 1 / 2 * (∑ j, torusMomentum k j ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hq.le
            apply div_le_div_of_nonneg_right _ (by norm_num)
            simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hn 2
          _ = _ := by ring
      rw [← one_div, div_le_div_iff₀ hp (by positivity : 0 < 2*d)]
      have hh := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*d by positivity)
      nlinarith only [hh, ha k (mem_erase.mp hk).1]
    _ ≤ 2 * ((R : ℝ)^2 * (2*d)⁻¹) / (R : ℝ)^2 := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by field_simp [hR.ne', hd.ne']

private theorem support_diameter (g : Grid) (hg : g.Legal) (φ : ℝ → ℝ)
    (Y : g.Y) (x y : g.X) (hx : g.Q φ Y x ≠ 0) (hy : g.Q φ Y y ≠ 0) :
    (siteDist x y : ℝ) ≤ 2 * g.L := by
  have h1 : g.index x = Y := by
    by_contra hn
    exact hx (CompactMargins.Q_zero_of_outside g φ Y x hn)
  have h2 : g.index y = Y := by
    by_contra hn
    exact hy (CompactMargins.Q_zero_of_outside g φ Y y hn)
  exact_mod_cast CompactMargins.block_diameter g hg (h1.trans h2.symm)

/-- Neighbouring pairs and blocks of the reference covariance on a grid with equal blocks. The
constant `C` depends on the class of forms only. -/
theorem reference_variance (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h < F.rate / 4 → ∀ L : ℕ, 10 ≤ L → ∀ CL : ℝ, 0 < CL →
    ∃ C' b₀ : ℝ, 0 < C' ∧ 1 ≤ b₀ ∧
    ∀ b κ κ₀, b₀ ≤ b → ReferenceBound F h CL b κ κ₀ →
    ∀ g : Grid, g.Legal → g.L = L → g.remainder = 0 → 4 ≤ g.coarse →
      let V := g.C φ (planeFold g.fine (convKer κ))
      (∀ x y, siteDist x y ≤ 1 → V x x + V y y - 2 * V x y ≤ C) ∧
      ∀ Y, (∑ x, g.Q φ Y x * V x x) - (g.Q φ * V * (g.Q φ).transpose) Y Y ≤
        Real.log L / (2 * Real.pi) + C + C' / b := by
  classical
  obtain ⟨T, hT, hpolar⟩ := CutPolarTail.proof
  let d := F.lower * (4 / Real.pi^2) / 2
  let D := (max 0 F.upper + 1/12) / d
  have hd : 0 < d := by have := F.lower_pos; dsimp [d]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := 1 + d⁻¹ + T + D + 2*T/d
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro h hh hF L hL CL hCL
  obtain ⟨c, B, hc, hB, href⟩ := CutReferenceForm.proof F h hh hF
  obtain ⟨_, _, hfold⟩ := CutReferenceFold.proof (h/2) (by positivity)
  have hl : 0 ≤ Real.log L / (2*Real.pi) := by
    apply div_nonneg _ (by positivity)
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨bmin, hbmin, hr⟩ := href CL hCL
  let C' := B*CL/d * (Real.log L / (2*Real.pi)+T)
  let b₀ := max bmin (2*B*CL/F.lower)
  refine ⟨C', b₀, by dsimp [C']; positivity, hbmin.trans (le_max_left _ _), ?_⟩
  intro b κ κ₀ hb hbound g hg hLg hrem hcoarse
  have hbpos : 0 < b := zero_lt_one.trans_le (hbmin.trans ((le_max_left _ _).trans hb))
  have hbg := (le_max_left bmin (2*B*CL/F.lower)).trans hb
  obtain ⟨hplane, hsymbol⟩ := hr b κ κ₀ hbg hbound
  have hs := PredReference.planeForm_abs (by positivity : 0 < h/2) hB.le hplane
  have heven := FreeStep.even_of_turn (fun x => (hbound.2.2.2.2.1 x).1)
  have hR : 4*L ≤ g.fine := by
    have hh := hg.2.2.1
    rw [hLg] at hh
    simpa only [Nat.mul_comm L 4] using (Nat.mul_le_mul_left L hcoarse).trans hh
  have hR3 : 3 ≤ g.fine := by omega
  let K := planeFold g.fine (convKer κ)
  let V := g.C φ K
  obtain ⟨hKs, _, _, hKf⟩ := hfold c B hc hB κ hplane g.fine hR3
  have hK : K.PosSemidef := posSemidef_of_quadratic K hKs fun f =>
    (mul_nonneg hc.le (sum_nonneg fun _ _ => sq_nonneg _)).trans (hKf f).1
  let e := B*CL/b
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he' : e ≤ F.lower/2 := by
    have he₁ := (le_max_right bmin (2*B*CL/F.lower)).trans hb
    have he₂ := (div_le_iff₀ F.lower_pos).mp he₁
    dsimp [e]
    rw [div_le_iff₀ hbpos]
    nlinarith only [he₂]
  let a : g.X → ℝ := fun k => formSymbol κ (torusMomentum k)
  have hrec (k : g.X) (hk : k ≠ 0) :
      d * (∑ j, torusMomentum k j ^ 2) ≤ a k ∧
      (a k)⁻¹ ≤ (1+e/d)*(∑ j, torusMomentum k j ^ 2)⁻¹ + D :=
    reference_reciprocal F hbound.1 e he he' _ (momentum_bound k) (momentum_square_pos k hk)
      (a k) (hsymbol _ (momentum_bound k))
  have ha (k : g.X) (hk : k ≠ 0) : 0 < a k :=
    (mul_pos hd (momentum_square_pos k hk)).trans_le (hrec k hk).1
  have hQ := CompactMargins.Q_sum g hg (by simpa only [hLg] using hL) hφ
  have hA : (g.A φ K).PosDef := by
    unfold Grid.A
    apply add_gram_posDef_of_constant_kernel K (g.Q φ) hK _ hQ
    exact fold_kernel_constant hs heven (fun k hk => (ha k hk).ne') hKs
  have hpair := covariance_pair_le g φ κ hs heven (fun k hk => (ha k hk).ne') hK hA
  refine ⟨?_, ?_⟩
  · intro x y hxy
    exact (hpair x y).trans ((neighbour_bound d hd a (fun k hk => (hrec k hk).1)
      x y hxy).trans (by
        dsimp [C]
        linarith only [hD, hT, show 0 ≤ 2*T/d by positivity]))
  · intro Y
    let f := g.Q φ Y
    have hf : ∑ x, f x = 1 := CompactMargins.Q_sum g hg (by simpa only [hLg] using hL) hφ Y
    have hn : ∀ x, 0 ≤ f x := CompactMargins.Q_nonneg g hφ Y
    let N (k : g.X) := ∑ x, ∑ y, f x*f y*pairNumerator k x y
    have hN : ∀ k, N k ≤ 1 := weighted_pairNumerator_le f hf
    have hsmall (k : g.X) : N k ≤ 2*(L : ℝ)^2 * ∑ j, torusMomentum k j ^ 2 := by
      have hh := weighted_pairNumerator_small f hf hn (2*(g.L : ℝ))
        (support_diameter g hg φ Y) k
      rw [hLg] at hh
      convert hh using 1; ring
    have hsum := frequency_average_bound T hpolar (show 2 ≤ L by omega) hR
      d D (e/d) hd hD (by positivity) a N (fun k hk => (hrec k hk).1)
      (fun k hk => (hrec k hk).2) hN hsmall
    have hv := weighted_covariance_fourier_le V f a hf hn hpair
    have hrow : (g.Q φ * V * (g.Q φ).transpose) Y Y = quadratic V (g.Q φ Y) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, quadratic, sum_mul]
      rw [sum_comm]
    change (∑ x, f x * V x x) - (g.Q φ * V * (g.Q φ).transpose) Y Y ≤ _
    rw [hrow]
    refine hv.trans (hsum.trans ?_)
    have hC' : e/d * (Real.log L / (2*Real.pi)+T) = C'/b := by
      dsimp only [e, C']
      ring
    rw [hC']
    dsimp only [C]
    linarith only [hd, inv_nonneg.mpr hd.le]

end SigmaModel.TiltBlockVariance
