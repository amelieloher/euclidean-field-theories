module

public import YMFlow.M3.Proofs.Annulus.VarData
public import YMFlow.Lib.Resolvent.PK2
public import YMFlow.Lib.Critical.Critical08
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.annulus, helper: the varied line commutes with `ad_X`

`𝒢̇`, `𝒢^χ` and `V_x` commute with `ad_X` (colour by colour), as asked by the reindexing by colours.
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {S S' S'' : Type}

lemma commColourX_mul_gen {X : Lie N} {F : TKer N S S'} {G : TKer N S' S''} (hF : F.CommColourX X)
    (hG : G.CommColourX X) : (F.mul G).CommColourX X := by
  intro n s s''
  simp only [TKer.mul, mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs
  · by_cases hs : Summable fun s' => F a s s' * G b s' s''
    · rw [← hs.tsum_mul_left, ← hs.tsum_mul_right]
      refine tsum_congr fun s' => ?_
      rw [← mul_assoc, hF a s s', mul_assoc, hG b s' s'', ← mul_assoc]
    · rw [tsum_eq_zero_of_not_summable hs, mul_zero, zero_mul]
  · rw [mul_zero, zero_mul]

lemma commColourX_cutoff {X : Lie N} (dS : SiteData S) (dS' : SiteData S') (ψ : (Dir → ℝ) → ℝ)
    {F : TKer N S S'} (h : F.CommColourX X) : (F.cutoff dS dS' ψ).CommColourX X := by
  intro n s s'
  simp only [TKer.cutoff, Matrix.mul_smul, Matrix.smul_mul, h n s s']

lemma commColourX_GchiKer (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) : (GchiKer χ X R).CommColourX X := by
  have hA : ((Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) -
      ((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)).CommColourX X :=
    YMFlow.Lib.Misc.commColourX_sub
      (commColourX_mul_gen (YMFlow.Lib.Resolvent.D_col X) (commColourX_cutoff _ _ _ (YMFlow.Lib.Critical.Mdot_commColour X)))
      (commColourX_cutoff _ _ _ (commColourX_mul_gen (YMFlow.Lib.Resolvent.D_col X) (YMFlow.Lib.Critical.Mdot_commColour X)))
  exact YMFlow.Lib.Resolvent.commColourX_add hA (YMFlow.Lib.Resolvent.commColourX_adj hA)

lemma commute_Gdot (X : Lie N) (t : ℝ) (i j : Dir) (y : Dir → ℝ) : Commute (Gdot X t i j y) (adMat X) := by
  have hz : Commute (zfrak X t) (adMat X) := ((Commute.refl (adMat X)).smul_left t)
  exact ((hz.smul_left _).add_left ((hz.mul_left hz).smul_left _)).smul_left _

lemma commColourX_GdotKer (X : Lie N) : (GdotKer X).CommColourX X :=
  YMFlow.Lib.Torus.commColourX_ofFrame _ _
    (fun e e' a c => (cd_t_Gdot X e.2 e'.2 _ a c).of_le (WithTop.coe_le_coe.2 le_top))
    (fun t e e' => commute_Gdot X t e.2 e'.2 _)

lemma commColourX_Vk (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) : (Vk χ X R x).CommColourX X := by
  intro n e f
  have h1 := commColourX_GdotKer X n e f
  have h2 := commColourX_GchiKer χ X R n e f
  simp only [Vk, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]

lemma commColourX_lst (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (b : Fin 3) {G : TKer N (Link ℤ) (Link ℤ)}
    (hG : G.CommColourX X) (x : Dir → ℝ) (c : Fin 3) : (lst b (Vk χ X R x) G c).CommColourX X := by
  by_cases hc : c = b
  · rw [hc, lst_self]; exact commColourX_Vk χ X R x
  · rw [lst_ne hc]; exact hG

end YMFlow.M3.Proofs.Annulus
