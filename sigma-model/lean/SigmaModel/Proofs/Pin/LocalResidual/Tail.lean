module

public import SigmaModel.Proofs.Lift.ErrorApprox.PatchTail
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Lift.Chords.Weights

/-! The probability of the exceptional patch in L4563–L4565. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.PinLocalResidual

open LiftErrorApproxProof Tools

open Classical in
theorem receiving_patch_card (L : ℕ) [NeZero L] :
    ∃ N : ℝ, 0 < N ∧ ∀ (X : TorusChain) (g : StepGrid) (i : ℕ) (s : ℝ),
      g.IsLawful → g.side = L → (X.per i).IsCoarse g (X.per (i+1)) → 1 ≤ s →
      ∀ x, let S := X.liftBlocks g i x (s^25)
      ((X.liftBlockSites g i S).card * 3 + S.card * 2 : ℝ) ≤ N * s^50 := by
  obtain ⟨K,hK,hcard⟩ := TorusSiteDist.proof
  refine ⟨9*K*(3*(L:ℝ)^2+2),by positivity,?_⟩
  intro X g i s hg hL hc hs x S
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hS : (S.card:ℝ) ≤ K * (1+(s^25+1))^2 := by
    apply (hcard _ (X.per (i+1))).growth ((X.per i).blockOf g (X.per (i+1)) x)
      _ S (by positivity)
    intro Y hY
    have hh : X.liftParentDist g i x Y ≤ s^25 := (Finset.mem_filter.mp hY).2
    have hd := LiftChordProof.parentDist_lower X hg i hc x Y
    rw [hL] at hd
    let hdist := (X.per (i+1)).dist ((X.per i).blockOf g (X.per (i+1)) x) Y
    rw [Tools.dist_symm]
    change hdist ≤ _
    by_cases h : 0 ≤ hdist - 1
    · nlinarith [mul_le_mul_of_nonneg_left hL' h]
    · linarith [one_le_pow₀ hs (n := 25)]
  have hS' : (S.card:ℝ) ≤ 9*K*s^50 := calc
    _ ≤ K * (3*s^25)^2 := hS.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ hs (n := 25)]) _) hK.le)
    _ = _ := by ring
  have ht := blockSites_card hg hc S
  rw [show Fintype.card g.block = L^2 by simpa [hL] using ObsEdgeMap.grid_card hg] at ht
  have ht' : ((X.liftBlockSites g i S).card : ℝ) ≤ S.card*(L:ℝ)^2 := by exact_mod_cast ht
  calc
    _ ≤ (S.card:ℝ)*(3*(L:ℝ)^2+2) := by linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_right hS' (by positivity)).trans_eq (by ring)

theorem receiving_bad_probability {n J : ℕ} (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : Fin J) (hi : i.val+1 < J)
    (μ : Measure (X.LocHistory J n)) (S : Finset (X.Grp (i.val+1)))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hs : 2 ≤ Real.log (b i))
    (hlog : Real.log (b i)/2 ≤ Real.log (b (i.val+1)))
    (hlog' : Real.log (b (i.val+1)) ≤ 2*Real.log (b i))
    (htail : ∀ e : LocChord X i, μ {q | Real.log (b i)/3 < |locChord g b i e q|} ≤
      ENNReal.ofReal (C*Real.exp (-c*Real.log (b i)^(3/2:ℝ))))
    (htail' : ∀ e : LocChord X (i.val+1),
      μ {q | Real.log (b (i.val+1))/3 < |locChord g b ⟨i.val+1,hi⟩ e q|} ≤
      ENNReal.ofReal (C*Real.exp (-c*Real.log (b (i.val+1))^(3/2:ℝ)))) :
    μ {q | ¬∀ e, X.liftPatchChords (g i) (b i) (b (i.val+1)) i S
        (q i.castSucc) (q i.succ) e < Real.log (b i)} ≤
      (((X.liftBlockSites (g i) i S).card*3+S.card*2:ℕ):ℝ≥0∞) *
        ENNReal.ofReal (C*Real.exp (-(c/4)*Real.log (b i)^(3/2:ℝ))) := by
  let s := Real.log (b i)
  let t := Real.log (b (i.val+1))
  let τ := ENNReal.ofReal (C*Real.exp (-(c/4)*s^(3/2:ℝ)))
  have ht : 0 ≤ t := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hpow : s^(3/2:ℝ)/4 ≤ t^(3/2:ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ s/2 by positivity) hlog (by norm_num : 0 ≤ (3/2:ℝ))
    rw [Real.div_rpow hs0 (by norm_num)] at h
    have h2 : (2:ℝ)^(3/2:ℝ) ≤ 4 := by
      calc
        _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by norm_num
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hs0 _) (by positivity) h2).trans h
  have hτ : ENNReal.ofReal (C*Real.exp (-c*s^(3/2:ℝ))) ≤ τ := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    nlinarith [Real.rpow_nonneg hs0 (3/2:ℝ)]
  have hτ' : ENNReal.ofReal (C*Real.exp (-c*t^(3/2:ℝ))) ≤ τ := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
  apply patch_bad_le X (g i) (b i) (b (i.val+1)) s i S μ (by linarith) τ
  · intro e
    refine (measure_mono (fun q hq => ?_)).trans ((htail (.inl e)).trans hτ)
    change s ≤ locChord g b i (.inl e) q at hq
    exact (by linarith : s/3<s).trans_le (hq.trans (le_abs_self _))
  · intro e
    refine (measure_mono (fun q hq => ?_)).trans ((htail' (.inl e)).trans hτ')
    change s ≤ locChord g b (⟨i.val+1,hi⟩ : Fin J) (.inl e) q at hq
    exact (by linarith : t/3<s).trans_le (hq.trans (le_abs_self _))
  · intro x
    refine (measure_mono (fun q hq => ?_)).trans ((htail (.inr x)).trans hτ)
    change s ≤ locChord g b i (.inr x) q at hq
    exact (by linarith : s/3<s).trans_le (hq.trans (le_abs_self _))

/-- Absorb the size of the radius-25 patch into an arbitrary inverse power. -/
theorem tail_budget25 {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (i : Fin J) (hi : i.val+1 < J) (μ : Measure (X.LocHistory J n))
    (S : Finset (X.Grp (i.val+1))) (c C N Cp R : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hN : 0 < N)
    (hb : 1 ≤ b i) (hs : 2 ≤ Real.log (b i))
    (hlog : Real.log (b i)/2 ≤ Real.log (b (i.val+1)))
    (hlog' : Real.log (b (i.val+1)) ≤ 2*Real.log (b i))
    (htail : ∀ e : LocChord X i, μ {q | Real.log (b i)/3 < |locChord g b i e q|} ≤
      ENNReal.ofReal (C*Real.exp (-c*Real.log (b i)^(3/2:ℝ))))
    (htail' : ∀ e : LocChord X (i.val+1),
      μ {q | Real.log (b (i.val+1))/3 < |locChord g b ⟨i.val+1,hi⟩ e q|} ≤
      ENNReal.ofReal (C*Real.exp (-c*Real.log (b (i.val+1))^(3/2:ℝ))))
    (hcard : ((X.liftBlockSites (g i) i S).card*3+S.card*2:ℝ) ≤ N*Real.log (b i)^50)
    (hpower : (b i)^40*Real.exp (-(c/4)*Real.log (b i)^(3/2:ℝ)) ≤ Cp*(b i)^(-(R+10))) :
    μ {q | ¬∀ e, X.liftPatchChords (g i) (b i) (b (i.val+1)) i S
        (q i.castSucc) (q i.succ) e < Real.log (b i)} ≤
        ENNReal.ofReal ((N*C*Cp)*(b i)^(-R)) := by
  refine (receiving_bad_probability X g b i hi μ S hc hC hs hlog hlog' htail htail').trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hb0 := zero_lt_one.trans_le hb
  have hcard' : (((X.liftBlockSites (g i) i S).card*3+S.card*2:ℕ):ℝ) ≤ N*(b i)^50 := by
    push_cast
    exact hcard.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hb)
        (by linarith [Real.log_le_sub_one_of_pos hb0]) _) hN.le)
  calc
    _ ≤ N*(b i)^50*(C*Real.exp (-(c/4)*Real.log (b i)^(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = N*C*(b i)^10*((b i)^40*Real.exp (-(c/4)*Real.log (b i)^(3/2:ℝ))) := by ring
    _ ≤ N*C*(b i)^10*(Cp*(b i)^(-(R+10))) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = _ := by
      have he : (b i)^10*(b i)^(-(R+10)) = (b i)^(-R) := by
        rw [← Real.rpow_natCast,← Real.rpow_add hb0]
        congr 1
        ring
      rw [show N*C*(b i)^10*(Cp*(b i)^(-(R+10))) = N*C*Cp*((b i)^10*(b i)^(-(R+10))) by ring,he]

end SigmaModel.PinLocalResidual
