module

public import SigmaModel.Proofs.Exp.WeightSplit.WeightIntegral

/-!
# WeightSplit (p.exp.product/local, L1484–L1487, L1501–L1507)

The geometric buffer and the independent retained laws establish the
factorization for two admissible selections on their tested output.
-/

public section

namespace SigmaModel

open Bg.Polymer ExpWeightSplit

private theorem output_scales_uniform (hLarge : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ _ _ _ X =>
      0 < X.u' ∧ X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side := by
  obtain ⟨P₀,hLarge⟩ := hLarge n 0 Cl hn
  refine ⟨0,2,P₀,fun L hL σ a => ⟨1,le_rfl,fun W hW =>
    ⟨1,le_rfl,fun Kc hKc => ⟨1,le_rfl,fun P hP => ?_⟩⟩⟩⟩
  let J : ℝ := max 1 (5 * (L : ℝ) * Cl.R)
  obtain ⟨H₀,hLarge⟩ := hLarge P hP L hL J (le_max_left _ _)
  refine ⟨H₀,?_⟩
  intro H hH k hk X₀ hX 𝕜 _ G G' _ _ X r δ κ he hR
  subst X₀
  have hs := hLarge H hH σ a W Kc k hk X.toStepData hX
  obtain ⟨ε,κ₀,C₀,hS,hKer,_⟩ := hX.kernels
  have hside : (X.g.side : ℝ) ≤ 5 * L := by
    rcases hX.side with he | he
    · rw [he]
      linarith [Nat.cast_nonneg (α := ℝ) L]
    · rw [he]
      push_cast
      rfl
  have hRad : X.S.rStar = Cl.R := by rw [hS]; rfl
  have hRp : 0 < Cl.R := by
    have h₂ : 0 < 2 * √(2 : ℝ) := by positivity
    exact pos_of_mul_pos_right (h₂.trans_le hCl.radius) hCl.c_pos.le
  have hJ : (X.g.side : ℝ) * Cl.R ≤ J :=
    (mul_le_mul_of_nonneg_right hside hRp.le).trans (le_max_right _ _)
  have hu' : 0 < X.u' := hs.ratioU.1.trans_le hs.ratioU.2.1
  have hlog : Real.log (2 / X.u') ≤ Real.log (2 / X.u) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hs.ratioU.1 hs.ratioU.2.1
  refine ⟨hu',?_⟩
  rw [hRad]
  have hside' : (0 : ℝ) < X.g.side := by exact_mod_cast hKer.grid.lawful.side_pos
  apply (le_div_iff₀ hside').mpr
  by_cases hsign : 0 ≤ Real.log (2 / X.u')
  · calc
      _ = ((X.g.side : ℝ) * Cl.R) * Real.log (2 / X.u') := by ring
      _ ≤ J * Real.log (2 / X.u') := mul_le_mul_of_nonneg_right hJ hsign
      _ ≤ J * Real.log (2 / X.u) := mul_le_mul_of_nonneg_left hlog
        ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
      _ ≤ _ := hs.mask
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hRp.le (le_of_not_ge hsign)) hside'.le).trans
        (Nat.cast_nonneg _)

private theorem trivial_mono {n : ℕ}
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

theorem WeightSplit.proof_of (hLarge : LargeStep.Stmt) (hBound : IntegrandBounded.Stmt) :
    WeightSplit.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hG := ExpRegion.readScales_uniform hLarge n Cl hn hCl
  have hP := ExpRegion.covariance_uniform n Cl hn hCl
  have hO := output_scales_uniform hLarge n Cl hn hCl
  have hB := hBound n Cl hn hCl
  have h₁ := hG.and hn₂ hP (trivial_mono _) (trivial_mono _)
  have h₂ := h₁.and hn₂ hO ((trivial_mono _).and (trivial_mono _)) (trivial_mono _)
  refine ((h₂.and hn₂ hB (((trivial_mono _).and (trivial_mono _)).and
    (trivial_mono _)) (trivial_mono _)).mono hn₂) ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ he hR C D V hC hD hdisj hVC hVD
  obtain ⟨⟨⟨hGeom,hPSD⟩,hu',hmask⟩,hBounded⟩ := h 𝕜 G G' X r δ κ he hR
  have hgC := X.goodOutput_of_test hu' hVC
  have hgD := X.goodOutput_of_test hu' hVD
  let hctx : IntegralContext X C D V r δ κ := {
    scales := hGeom
    coarse := hR.coarse
    disj := hdisj
    testC := hVC
    testD := hVD
    outputThreshold := hu'
    outputMask := hmask
    smooth := hR.smooth
    cover := hR.cover
    psd := hPSD V
    measC := fun A => (hBounded C _ V A hC (Finset.Subset.refl _) hgC).1
    measD := fun A => (hBounded D _ V A hD (Finset.Subset.refl _) hgD).1 }
  exact hctx.split_weight

end SigmaModel
