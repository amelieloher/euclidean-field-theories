module

public import SigmaModel.Proofs.Mob.WaveScore.Local
public import SigmaModel.Proofs.Mob.WaveScore.TotalCost
public import SigmaModel.Proofs.Mob.Boundary.Proof
public import SigmaModel.Proofs.Cost.TraceLow.Norms

/-!
# MobWaveScore
t.mob/i, L5593–L5596. Combine the total matrix cost and boundary strip
energy by the weighted score estimate, preserving the exterior moment.
-/

public section

namespace SigmaModel

open MeasureTheory MobWaveScore
open scoped ENNReal

theorem MobWaveScore.proof_of (htrace : CostTraceRate.Stmt)
    (hclose : MobDirectionCloseness.Stmt) (hgram : MobDirectionGram.Stmt) :
    MobWaveScore.Stmt := by
  classical
  have hb := MobBoundaryCost.proof_of htrace MobWaveScales.proof
  have hm := total_cost htrace hclose hgram
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lb,hLb,hb⟩ := hb n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm,hLm,hm⟩ := hm n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Lb Lm, hLb.trans (le_max_left _ _), ?_⟩
  intro L _ hL hd K A σ hA hK κ C₀ O ε P D M₀ hP hM
  obtain ⟨Hb,hHb,hb⟩ := hb L ((le_max_left _ _).trans hL) hd
    K A σ hA hK κ C₀ O ε P D M₀ hP hM
  obtain ⟨Hm,hHm,hm⟩ := hm L ((le_max_right _ _).trans hL) hd
    K A σ hA hK κ C₀ O ε P D M₀ hP hM
  refine ⟨max Hb Hm,hHb.trans (le_max_left _ _),?_⟩
  intro H hH m hms ζ hζ
  obtain ⟨C,hC,hLip⟩ := MobLower.cutoff_lipschitz hζ
  obtain ⟨Cb,Pb,hCb,hPb,hb⟩ := hb H ((le_max_left _ _).trans hH) m hms ζ hζ
  obtain ⟨Cm,Pm,hCm,hPm,hm⟩ := hm H ((le_max_right _ _).trans hH) m hms ζ hζ
  let D := 2*(4*C+1)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Cm+D*Cb,max Pb Pm,by positivity,hPb.trans_le (le_max_left _ _),?_⟩
  intro Pper hPper
  obtain ⟨Bb,hBb,hb⟩ := hb Pper ((le_max_left _ _).trans hPper)
  obtain ⟨Bm,hBm,hm⟩ := hm Pper ((le_max_right _ _).trans hPper)
  refine ⟨max Bb Bm,hBb.trans_le (le_max_left _ _),?_⟩
  intro β b B Y scales hsetup R _ hR r Br hr J hbig hw a k
  have hβ : 0 < β := by
    linarith only [hsetup.beta_ge, hHb, (le_max_left Hb Hm).trans hH]
  have hB : 0 < B J := zero_lt_one.trans
    (hBb.trans_le ((le_max_left _ _).trans hbig))
  have hLpos : 0 < L := by omega
  have hs : 0 < L^J := pow_pos hLpos _
  have hsR : L^J < R := by have hh := hw.2.2.2.1; omega
  obtain ⟨Eb,hEbm,hEbext,hEbn,hEba⟩ :=
    hb β b B Y hsetup R hR r Br hr ((le_max_left _ _).trans hbig) hw a k
  obtain ⟨Em,hEmm,hEmext,hEmn,hEma⟩ :=
    hm β b B Y hsetup R hR r Br hr ((le_max_right _ _).trans hbig) hw a k
  let E := fun η => Em η + D*Eb η
  have hε : 0 ≤ mobEpsilon (B J) := Real.rpow_nonneg hB.le _
  refine ⟨E,hEmm.add (measurable_const.mul hEbm),?_,?_,?_⟩
  · intro η η' hη
    change Em η + D*Eb η = Em η' + D*Eb η'
    rw [hEmext η η' hη,hEbext η η' hη]
  · have hh := CostTraceLow.scaled_moment hD hEbn
    have he := (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ ENNReal.ofReal 2)).trans
      (add_le_add hEmn hh)
    rw [← ENNReal.ofReal_add (mul_nonneg hCm hε) (mul_nonneg hD (mul_nonneg hCb hε))] at he
    convert he using 1
    ring
  · filter_upwards [hEma,hEba] with η hma hba
    refine ⟨add_nonneg hma.1 (mul_nonneg hD hba.1), ?_⟩
    refine local_score hn hβ hr.1 hB hζ hC hLip a k hs hsR η hma.1 hba.1 hma.2 ?_
    let I := Finset.univ.filter (fun x : square a (L^J) =>
      ((x.val-a).1.val : ℝ)+1 ≤ 8*r ∨ (L^J : ℕ)-(x.val-a).1.val ≤ 8*r ∨
      ((x.val-a).2.val : ℝ)+1 ≤ 8*r ∨ (L^J : ℕ)-(x.val-a).2.val ≤ 8*r)
    have hI : I = Finset.univ.filter (strip (a := a) (s := L^J) r) := by
      ext x
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, strip]
    rw [← hI]
    exact hba.2

end SigmaModel
