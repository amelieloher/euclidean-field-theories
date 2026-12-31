module

public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06

/-!
# YMFlow.Lib.Gaussian.Gaussian04

Library subject `Gaussian`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Scaling.Flux`
- `YMFlow.M3.Proofs.Scaling.Trans`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open Matrix
open YMFlow
variable {N : ℕ}

/-- The factor `b⁻²`. -/
abbrev cb (b : ℕ) : ℝ := ((b : ℝ) ^ 2)⁻¹

theorem cb_pow (b n : ℕ) : cb b ^ n = ((b : ℝ) ^ (2 * n))⁻¹ := by
  rw [cb, inv_pow, pow_mul]

theorem cb_pos {b : ℕ} (hb : 1 ≤ b) : 0 < cb b := by
  have : (0 : ℝ) < b := by exact_mod_cast hb
  positivity

theorem cb_le_one {b : ℕ} (hb : 1 ≤ b) : cb b ≤ 1 := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast hb
  exact inv_le_one_of_one_le₀ (one_le_pow₀ this)

theorem magField_fineX (b : ℕ) (X : Lie N) (t : ℝ) : magField (fineX b X) t = magField X (cb b * t) := by
  funext e
  simp only [magField, fineX, smul_smul]
  congr 3
  ring

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem fluxScale_apply (b : ℕ) (F : TKer N S S') (n : Fin 3) (s : S) (s' : S') :
    F.fluxScale b n s s' = cb b ^ (n : ℕ) • F n s s' := by
  rw [cb_pow]
  rfl

theorem cb_pow_mul_add (b : ℕ) (a c : ℕ) : cb b ^ a * cb b ^ c = cb b ^ (a + c) := (pow_add _ _ _).symm

theorem fluxScale_mul (b : ℕ) (F : TKer N S S') (G : TKer N S' S'') :
    (F.fluxScale b).mul (G.fluxScale b) = (F.mul G).fluxScale b := by
  funext n s s''
  rw [fluxScale_apply]
  simp only [TKer.mul, fluxScale_apply, smul_mul_smul_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [tsum_const_smul'', cb_pow_mul_add, h]
  · simp

theorem fluxScale_adj (b : ℕ) (F : TKer N S S') : (F.fluxScale b).adj = F.adj.fluxScale b := by
  funext n s' s
  simp only [TKer.adj, fluxScale_apply, Matrix.transpose_smul]

theorem fluxScale_add (b : ℕ) (F G : TKer N S S') : (F + G).fluxScale b = F.fluxScale b + G.fluxScale b := by
  funext n s s'
  simp only [fluxScale_apply, Pi.add_apply, smul_add]

theorem fluxScale_one [DecidableEq S] (b : ℕ) : (TKer.one : TKer N S S).fluxScale b = TKer.one := by
  funext n s s'
  rw [fluxScale_apply]
  simp only [TKer.one]
  split_ifs with h
  · rw [h.1]
    simp
  · simp

theorem fluxScale_zero (b : ℕ) (F : TKer N S S') (s : S) (s' : S') : F.fluxScale b 0 s s' = F 0 s s' := by
  rw [fluxScale_apply]
  simp

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian.MulSummable

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem fluxScale (b : ℕ) {F : TKer N S S'} {G : TKer N S' S''} (h : F.MulSummable G) :
    (F.fluxScale b).MulSummable (G.fluxScale b) := by
  intro a c s s'' α β
  simp only [fluxScale_apply, smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
  exact (h a c s s'' α β).mul_left _

end YMFlow.Lib.Gaussian.MulSummable

namespace YMFlow.Lib.Gaussian

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem eval_fluxScale (b : ℕ) (F : TKer N S S') (t : ℝ) (s : S) (s' : S') :
    (F.fluxScale b).eval t s s' = F.eval (cb b * t) s s' := by
  simp only [TKer.eval, fluxScale_apply, smul_smul, mul_pow, mul_comm]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian.CommInversion

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem fluxScale (b : ℕ) {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.CommInversion dS dS') : (F.fluxScale b).CommInversion dS dS' := by
  intro n s s'
  simp only [fluxScale_apply, smul_comm _ (cb b ^ (n : ℕ))]
  rw [h n s s']

end YMFlow.Lib.Gaussian.CommInversion

namespace YMFlow.Lib.Gaussian.LatticeSymmAtZero

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem fluxScale (b : ℕ) {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.LatticeSymmAtZero dS dS') : (F.fluxScale b).LatticeSymmAtZero dS dS' := by
  simp only [TKer.LatticeSymmAtZero, fluxScale_zero]
  exact h

end YMFlow.Lib.Gaussian.LatticeSymmAtZero

namespace YMFlow.Lib.Gaussian.PolyGrowth

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem fluxScale {b : ℕ} (hb : 1 ≤ b) {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.PolyGrowth dS dS') : (F.fluxScale b).PolyGrowth dS dS' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n s s' α β => ?_⟩
  rw [fluxScale_apply, Matrix.smul_apply, smul_eq_mul, abs_mul]
  have h0 : 0 ≤ cb b ^ (n : ℕ) := pow_nonneg (cb_pos hb).le _
  have h1 : cb b ^ (n : ℕ) ≤ 1 := pow_le_one₀ (cb_pos hb).le (cb_le_one hb)
  rw [abs_of_nonneg h0]
  calc cb b ^ (n : ℕ) * |F n s s' α β| ≤ 1 * |F n s s' α β| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hC n s s' α β

end YMFlow.Lib.Gaussian.PolyGrowth

namespace YMFlow.Lib.Gaussian

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}
variable {S S' : Type}

theorem eval_sub (F F' : TKer N S S') (t : ℝ) (s : S) (s' : S') :
    (F - F').eval t s s' = F.eval t s s' - F'.eval t s s' := by
  simp only [TKer.eval, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem frame_sub (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F F' : TKer N S S') (t : ℝ) (s : S)
    (s' : S') : (F - F').frame X dS dS' t s s' = F.frame X dS dS' t s s' - F'.frame X dS dS' t s s' := by
  simp only [TKer.frame, eval_sub, Matrix.mul_sub]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian.CommCentraliser

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem fluxScale {b : ℕ} (hb : 1 ≤ b) {X : Lie N} {F : TKer N S S'}
    (h : F.CommCentraliser X) : (F.fluxScale b).CommCentraliser (fineX b X) := by
  intro g hg n s s'
  have hg' : adSU g X = X := by
    have h1 : cb b • adSU g X = cb b • X := by rw [← YMFlow.Lib.SUChart.adSU_smul]; exact hg
    exact smul_right_injective _ (cb_pos hb).ne' h1
  simp only [fluxScale_apply, Matrix.mul_smul, Matrix.smul_mul]
  rw [h g hg' n s s']

end YMFlow.Lib.Gaussian.CommCentraliser

namespace YMFlow.Lib.Gaussian

open Matrix
open YMFlow
variable {N : ℕ}

theorem zfrak_fineX (b : ℕ) (X : Lie N) (t : ℝ) : zfrak (fineX b X) t = zfrak X (cb b * t) := by
  simp only [zfrak, fineX, YMFlow.Lib.SUChart.adMat_smul, smul_smul, mul_comm]

theorem Upsilon_fineX (b : ℕ) (X : Lie N) (t : ℝ) (x y : Dir → ℝ) :
    Upsilon (fineX b X) t x y = Upsilon X (cb b * t) x y := by
  simp only [Upsilon, zfrak_fineX]

theorem magPhase_fineX (b : ℕ) (X : Lie N) (t r : ℝ) :
    magPhase (fineX b X) t r = magPhase X (cb b * t) r := by
  simp only [magPhase, fineX, YMFlow.Lib.SUChart.adMat_smul, smul_smul]
  congr 2
  ring

theorem transField_fineX (b : ℕ) (X : Lie N) (t : ℝ) :
    transField (fineX b X) t = transField X (cb b * t) := by
  funext A e
  simp only [transField, Upsilon_fineX, magField_fineX]

theorem transDA_fineX (b : ℕ) (X : Lie N) (t : ℝ) : transDA (fineX b X) t = transDA X (cb b * t) := by
  funext A φ e
  simp only [transDA, Upsilon_fineX, magField_fineX]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem frame_fluxScale (b : ℕ) (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S')
    (t : ℝ) (s : S) (s' : S') :
    (F.fluxScale b).frame (fineX b X) dS dS' t s s' = F.frame X dS dS' (cb b * t) s s' := by
  simp only [TKer.frame, eval_fluxScale, Upsilon_fineX]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open Matrix
open YMFlow
variable {N : ℕ}

theorem Scirc_fineX (b : ℕ) (X : Lie N) (t R : ℝ) : Scirc (fineX b X) t R = Scirc X (cb b * t) R := by
  funext x
  simp only [Scirc, zfrak_fineX]

theorem Gcirc_fineX (b : ℕ) (X : Lie N) (t R : ℝ) : Gcirc (fineX b X) t R = Gcirc X (cb b * t) R := by
  funext i j x
  simp only [Gcirc, Scirc_fineX, zfrak_fineX]

theorem Ncirc_fineX (b : ℕ) (X : Lie N) (t R : ℝ) : Ncirc (fineX b X) t R = Ncirc X (cb b * t) R := by
  funext i x
  simp only [Ncirc, Dop2, Scirc_fineX, zfrak_fineX]

theorem Gdot_fineX (b : ℕ) (X : Lie N) (t : ℝ) : Gdot (fineX b X) t = Gdot X (cb b * t) := by
  funext i j x
  simp only [Gdot, zfrak_fineX]

theorem Sdot_fineX (b : ℕ) (X : Lie N) (t : ℝ) : Sdot (fineX b X) t = Sdot X (cb b * t) := by
  funext x
  simp only [Sdot, zfrak_fineX]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem Kker_fineX {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (b : ℕ) (X : Lie N) :
    Kker W (fineX b X) = (Kker W X).fluxScale b := by
  funext n e e' α β
  rw [fluxScale_apply]
  simp only [Kker, transK, transField_fineX, Matrix.smul_apply, smul_eq_mul]
  exact YMFlow.Lib.Taylor.taylorCoeff_comp_mul (cb b) (fun t => ∑' (p : Pt ℤ × Finset (Link ℤ)),
    dirDeriv (fun A => W.a p.2 (translate p.1 (transField X t A))) 0 ![e, e']
      ![(lieBasis N) α, (lieBasis N) β]) n

theorem Dker_fineX (b : ℕ) (X : Lie N) {l : ℕ} (is : Fin l → FLab N) :
    Dker (fineX b X) is = (Dker X is).fluxScale b := by
  funext n e x α β
  rw [fluxScale_apply]
  simp only [Dker, transDA_fineX, Matrix.smul_apply, smul_eq_mul]
  exact YMFlow.Lib.Taylor.taylorCoeff_comp_mul (cb b) (fun t => dirDeriv (fun A => inner ℝ ((lieBasis N) α)
    (transDA X t A (Pi.single x ((lieBasis N) β)) e)) 0 (fun m => (is m).1) fun m => (lieBasis N) (is m).2) n

theorem Dker0_fineX (b : ℕ) (X : Lie N) : Dker0 (fineX b X) = (Dker0 X).fluxScale b :=
  Dker_fineX b X _

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian.CommMagneticBy

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem fluxScale (b : ℕ) {X : Lie N} {L : Pt ℤ → Prop} {dS : SiteData S}
    {dS' : SiteData S'} {F : TKer N S S'} (h : F.CommMagneticBy X L dS dS') :
    (F.fluxScale b).CommMagneticBy (fineX b X) L dS dS' := by
  intro u hu n s s' α β
  simp only [magPhase_fineX, eval_fluxScale]
  rw [YMFlow.Lib.Taylor.taylorCoeff_comp_mul (cb b) (fun t => (magPhase X t ((u 0 : ℝ) * dS.pos s 1) *
      F.eval t (dS.shift u s) (dS'.shift u s') * magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β) n,
    h u hu n s s' α β, fluxScale_apply, Matrix.smul_apply, smul_eq_mul]

end YMFlow.Lib.Gaussian.CommMagneticBy
