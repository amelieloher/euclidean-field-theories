module

public import SigmaModel.Proofs.Tilt.Intermediate.Restart
public import SigmaModel.Proofs.Cal.EntropyJoint.Closed.CalEntropyJoint
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltFailRuns
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltReplay

/-!
# TiltIntermediate (P2:L5661–5667)
Choose the fine depth so the projected coupling, amplified by the descendant gain,
fits the inner tolerance. The additive failure contribution sums to an exponential
in the target depth. TiltPathGain uses CalEntropyJoint to transfer the gain moments.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

open TiltIntermediate in
/-- Step 3 of the local tilt proof, from the projected coupling, growth and joint-window
stability. -/
theorem TiltIntermediate.proof_of (projected : TiltProjectedCoupling.Stmt)
    (growth : TiltGrowth.Stmt) : TiltIntermediate.Stmt := by
  classical
  have gains := uniform_run_gains
    (TiltPathGain.proof_of growth CalEntropyJoint.proof CalTiltProjection.proof)
  have failures := uniform_failure_bounds TiltFailRuns.proof
  have replay : TiltReplay.Stmt := TiltReplay.proof
  refine forLargeRules_mono (fun r hr h => ?_)
    (forLargeRules_and projected (forLargeRules_and gains (forLargeRules_and failures replay)))
  obtain ⟨⟨Hp, hHp, hp⟩, ⟨Hg, hHg, hg⟩, ⟨Hf, cf, hHf, hcf, hf⟩,
    Hr, Cr, Pr, Cs, hHr, _, _, hReplay⟩ := h
  let H₀ := max (max Hp Hg) (max Hf Hr)
  have hHp' : Hp ≤ H₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hHg' : Hg ≤ H₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hHf' : Hf ≤ H₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hHr' : Hr ≤ H₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H₀, hHp.trans hHp', fun H hH => ?_⟩
  have hH1 := hHp.trans (hHp'.trans hH)
  obtain ⟨Cp, kp, hCp, hp⟩ := hp H (hHp'.trans hH) 2 (by norm_num)
  obtain ⟨M, hM, hg⟩ := hg H (hHg'.trans hH)
  have hM0 := zero_lt_one.trans_le hM
  have hCL : 0 < r.CL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C, c, hC, hc, htail⟩ :=
    exists_failure_tail H M (cf/(4*r.CL)) hH1 hM0 (by positivity)
  refine ⟨C, c, hC, hc, fun i A _ δ hδ => ?_⟩
  obtain ⟨k₀, hik₀, hsmall⟩ :=
    fine_threshold H r.CL M Cp (δ/2) hH1 hCL hM0 hCp (half_pos hδ) i
  refine ⟨max k₀ kp, hik₀.trans_le (le_max_left _ _), fun k hk => ?_⟩
  have hki : i < k := hik₀.trans_le ((le_max_left _ _).trans hk)
  let N := pathRadius r.L 0 0 (offsetRadius A) i k
  have hbox : (offsetBox N).Nonempty := ⟨0, by
    exact (Tilt.PathBoxes.mem_offsetBox_iff N 0 0).mpr
      ⟨⟨by omega, by omega⟩, by omega, by omega⟩⟩
  let α := δ/(2*(M*(H+k)^(5/4 : ℝ)))
  have hHk : 0 < H + (k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨hp₀, βp, εp, hhp, hβp, hεp, hp⟩ :=
    hp k ((le_max_right _ _).trans hk) (offsetBox N) hbox (α^2) (sq_pos_of_pos hα)
  obtain ⟨hg₀, βg, εg, hhg, hβg, hεg, hg⟩ := hg i k N hki
  obtain ⟨εf, hεf, hf⟩ := hf H (hHf'.trans hH) k
  refine ⟨max hp₀ hg₀, max βp βg, min εf (min εp εg), hhp.trans_le (le_max_left _ _),
    hβp.trans (le_max_left _ _), lt_min hεf (lt_min hεp hεg), ?_⟩
  intro s hs D hsH hβ hkJ E hE hO o h hh hside T hT hkl ik hiJ
  let ii := Cal.levelAt s i hiJ
  let G := square o h
  have hfineq := min_le_left εf (min εp εg)
  have hpineq := (min_le_right εf (min εp εg)).trans (min_le_left εp εg)
  have hgineq := (min_le_right εf (min εp εg)).trans (min_le_right εp εg)
  have hKL (ε : ℝ) (he : min εf (min εp εg) ≤ ε) :=
    hkl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he (sq_nonneg (h:ℝ))))
  have hne : klDiv T E.P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hac : T ≪ E.P := (klDiv_ne_top_iff.mp hne).1
  have hGcard : G.card = h^2 := by
    have := s.levelNeZero hs true (Fin.last s.J)
    refine PathAsm.card_square o h ?_
    change h ≤ s.sideAt true s.J
    omega
  have hG : 0 < G.card := by
    rw [hGcard]
    exact pow_pos (hhp.trans_le ((le_max_left _ _).trans hh)) _
  have hKLf : (klDiv T E.P).toReal ≤ εf * (G.card : ℝ) := by
    rw [hGcard, Nat.cast_pow]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hεf.le (sq_nonneg _)) (hKL _ hfineq)
  have hdepth : Cal.depth ik = k := by change s.J-(s.J-k) = k; omega
  have ⟨_, hbL, hbU⟩ := level_scale hE.1 ik
  rw [hsH, hdepth] at hbL hbU
  have ⟨hLag, hInitial⟩ := hsmall k ((le_max_left _ _).trans hk) _ hbL hbU
  obtain ⟨hLag', π₀, hπ₀, hstart⟩ := hp s hs D hsH ((le_max_left _ _).trans hβ) hkJ E hE hO o h
    ((le_max_left _ _).trans hh) hside T (hKL _ hpineq)
  let t := k-Cal.bumpLag (D.b ik.val)
  let it := Cal.levelAt s t (by dsimp [t]; omega)
  let B := Cp*(1+(Cal.bumpLag (D.b ik.val) : ℝ))^3*spinNoise (D.b ik.val)^3
  have hkt : ik ≤ it := by change s.J-k ≤ s.J-t; dsimp [t]; omega
  have hti : it ≤ ii := by change s.J-t ≤ s.J-i; exact Nat.sub_le_sub_left hLag.le _
  have htd : Cal.depth it = t := by change s.J-(s.J-t) = t; omega
  have hid : Cal.depth ii = i := by change s.J-(s.J-i) = i; omega
  have hN (d : Fin (s.J+1)) (h₁ : it ≤ d) (_h₂ : d ≤ ii) :
      pathRadius s.L 0 0 (offsetRadius A) (Cal.depth ii) (Cal.depth d) ≤ N := by
    rw [hid, hE.1.2.1]
    exact PathSumAsm.pathRadius_mono (by have := hr.2.1; omega) 0 0 (offsetRadius A) i
      (hdepth ▸ Nat.sub_le_sub_left (hkt.trans h₁) s.J)
  have hg := hg s hs D hsH ((le_max_right _ _).trans hβ) hkJ E hE hO o h
    ((le_max_right _ _).trans hh) hside T (hKL _ hgineq) hiJ
  choose κ hκ using hReplay s hs D (hsH ▸ hHr'.trans hH) hE.1
  have hb (a : Site 0 0) (ha : a ∈ offsetBox N) :
      (∑ x : G, ∫⁻ z, ENNReal.ofReal (dist (z.1.v it (placeAt it x.val a))
        (z.2.v it (placeAt it x.val a))) ^ (2:ℝ) ∂π₀ x) / (G.card : ℝ≥0∞) ≤
        (ENNReal.ofReal (B+α))^2 := by
    have hB : 0 ≤ B := by dsimp [B, spinNoise]; positivity
    have hh' := hstart a ha
    rw [← ENNReal.ofReal_pow (add_nonneg hB hα.le)]
    refine (le_of_eq ?_).trans (hh'.trans ?_)
    · have he : s.J-it.val = t := htd
      simp only [placeAt, he]
      rfl
    · apply ENNReal.ofReal_le_ofReal
      simp only [Real.rpow_two]
      change B^2 + α^2 ≤ (B+α)^2
      nlinarith
  obtain ⟨π, hπ, hcost⟩ :=
    restart_bound hr hE hκ hkt hti hac hG hN hg (failureScale D cf) (ENNReal.ofReal (B+α))
      (fun Q _ law l hl a => hf s hs D hsH E hE ik it ii hdepth hkt T hne G hG hKLf Q law l hl a)
      π₀ hπ₀ hb
  refine ⟨π, hπ, fun a ha => ?_⟩
  have hInit : gainScale H M it * ENNReal.ofReal (B+α) ≤ ENNReal.ofReal δ :=
    initial_budget hM0 hH1 hδ (htd ▸ Nat.sub_le _ _) hInitial
  have hTail := tail_budget hE.1 hcf hCL hsH hH1 hM0.le htail it ii
  rw [hid] at hTail
  have hh' := (hcost a ha).trans (add_le_add hInit hTail)
  have hpos : 0 ≤ C * Real.exp (-c*(H+i)) := mul_nonneg hC.le (Real.exp_pos _).le
  rw [add_comm (ENNReal.ofReal δ), ← ENNReal.ofReal_add hpos hδ.le] at hh'
  have he : s.J-ii.val = i := hid
  simpa only [placeAt, he] using hh'

end SigmaModel
