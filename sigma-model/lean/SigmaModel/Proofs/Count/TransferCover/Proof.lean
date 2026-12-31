module

public import SigmaModel.Proofs.Count.TransferCover.DepthCaps
public import SigmaModel.Proofs.Count.TransferCover.TowerPair
public import SigmaModel.Proofs.Count.TransferCover.StepTransfer
public import SigmaModel.Proofs.Count.TransferCover.RawDistance
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Count.TransferCover.RestoredCoverFrame
public import SigmaModel.Proofs.Step.DiskHolomorphic.Inputs
public import SigmaModel.Proofs.Step.RestoreBounds.Proof
public import SigmaModel.Proofs.Step.ChangeBounds.Proof
public import SigmaModel.Proofs.Exp.CoverChanges.Proof

/-! CountTransferCover, L7023–L7028 and L7055–L7071. -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

private theorem fixed_depth_transfer {n : ℕ} {e v : Amb n} (h : IsFrame e v)
    (T V : CountTower) (Cl : StepClass) (φ : ℝ → ℝ) (L : ℕ)
    (H P Dlog W Kc C₀ : ℝ)
    (htower : towerConclusion n T V Cl φ L H)
    (hraw : BulkFrameAt rawConclusion n T V Cl φ L H P Dlog W Kc C₀)
    (henergy : BulkFrameAt energyConclusion n T V Cl φ L H P Dlog W Kc C₀)
    (hchange : BulkFrameAt changeConclusion n T V Cl φ L H P Dlog W Kc C₀)
    (hrest : BulkFrameAt restoredConclusion n T V Cl φ L H P Dlog W Kc C₀) :
    CountDepthDomain n φ L H C₀ fun j U U' w _ =>
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < i →
        let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
        ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          let X := T.stepData Cl s i b W Kc
          let Y := V.stepData Cl s i b W Kc
          max (countRawDistance false 32 h X Y U U' s i a)
            (max (countRawDistance true 32 h X Y U U' s i a)
              (countStrengthDistance h X Y U U' s i a)) ≤ ENNReal.ofReal η →
          countRestoredDistance true h X Y U U' s i a ≤ ENNReal.ofReal ε := by
  unfold towerConclusion at htower
  obtain ⟨hn, hL, hH, hCl, hT, hV, σ, rate, C, ρ, hrate, hC, hρ, hρ', hco, hdiff⟩ := htower
  obtain ⟨_, _, _, ml, Kl, hraw⟩ := hraw
  obtain ⟨_, _, _, me, Ke, henergy⟩ := henergy
  obtain ⟨_, _, _, mm, Km, hchange⟩ := hchange
  obtain ⟨_, _, _, mr, Kr, hrest⟩ := hrest
  intro j hj G G' _ _ _ _ U U' w w' hcoarse hl hl' hww hmw hmw' ε hε
  let M := stepM n L H (j - 1)
  let u := stepU n L H P (j - 1)
  let δ := stepDelta n L H Dlog (j - 1)
  let ω := stepW n L H P (j - 1)
  have hM : 1 ≤ M := stepM_pos hn hL hH _
  have hu : 0 < u := stepU_pos (by omega) (by omega) hH P _
  have hδ : 0 < δ := stepDelta_positive hn hL hH Dlog _
  have hω : 0 < ω := Real.exp_pos _
  obtain ⟨A, hA, hBA, hCA, hKe, hcaps⟩ := fixed_depth_caps hn hL hH hj hT hV Kr Km Ke C mm
  obtain ⟨t, ht, htrans⟩ := step_transfer (n := n) (G := G) U' M u A (ε * ω) hM hu hA
    (mul_pos hε hω)
  let η := t / (1 + δ + ω)
  have hη : 0 < η := div_pos ht (by positivity)
  have hηt : η ≤ t := div_le_self ht.le (by linarith)
  have hηδ : η * δ ≤ t := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + δ + ω)]
    nlinarith
  have hηω : η * ω ≤ t := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + δ + ω)]
    nlinarith
  have hlim : Filter.Tendsto (fun i : ℕ => C * ρ ^ (i + 1)) Filter.atTop (nhds 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ'
    simpa [pow_succ, mul_assoc] using
      ((tendsto_const_nhds.mul hh).mul_const ρ : Filter.Tendsto
        (fun i : ℕ => C * ρ ^ i * ρ) Filter.atTop (nhds (C * 0 * ρ)))
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds ht))
  refine ⟨η, hη, i₀, ?_⟩
  intro i hi hi' s b hb a ha X Y hd
  have hdM : s.M (i + 1) = M := by simp [s, StepScales.M, M, show i + j - (i+1) = j-1 by omega]
  have hdu : s.u (i + 1) = u := by simp [s, StepScales.u, u, show i + j - (i+1) = j-1 by omega]
  have hdδ : s.δ (i + 1) = δ := by simp [s, StepScales.δ, δ, show i + j - (i+1) = j-1 by omega]
  have hdω : s.ω (i + 1) = ω := by simp [s, StepScales.ω, ω, show i + j - (i+1) = j-1 by omega]
  have hstepAbs (F : CountTower) (hF : F = T ∨ F = V) :
      AbsoluteStep (F.stepData Cl s i b W Kc) U U' a h σ A := by
    obtain ⟨hlP, hlT⟩ := hraw j hj G G' U U' w w' hcoarse hl hl' hww hmw hmw' i hi' b hb a ha F hF
    obtain ⟨heP, _⟩ := henergy j hj G G' U U' w w' hcoarse hl hl' hww hmw hmw' i hi' b hb a ha F hF
    obtain ⟨hmP, hmT⟩ :=
      hchange j hj G G' U U' w w' hcoarse hl hl' hww hmw hmw' i hi' b hb a ha F hF
    obtain ⟨hrP, hrT⟩ := hrest j hj G G' U U' w w' hcoarse hl hl' hww hmw hmw' i hi' b hb a ha F hF
    have hcap := hcaps i b W Kc hb F hF
    have hroot : ∀ e', (Summable fun f => ‖rootRow
        ((F.stepData Cl s i b W Kc).restoration a.bulk h) e' f‖) ∧
        (∑' f, ‖rootRow ((F.stepData Cl s i b W Kc).restoration a.bulk h) e' f‖) ≤ A := by
      intro e'
      rcases hF with rfl | rfl
      · obtain ⟨hs, hsum⟩ := restoration_root_row hT s i b W Kc a.bulk h e'
        exact ⟨hs, hsum.trans hBA⟩
      · obtain ⟨hs, hsum⟩ := restoration_root_row hV s i b W Kc a.bulk h e'
        exact ⟨hs, hsum.trans hBA⟩
    have hc : CoefBound ((F.stepData Cl s i b W Kc).restoration a.bulk h).poly σ A := by
      rcases hF with rfl | rfl
      · rw [restoration_poly_eq hT]
        exact coefBound_mono (hco _).1 hCA
      · rw [restoration_poly_eq hV]
        exact coefBound_mono (hco _).2 hCA
    exact absoluteStep_of _ U U' a h σ A Ke Kr Km Kl mm ml hA hKe hcap
      hlP hlT heP hmP hmT hrP hrT hroot hc
  have hX := hstepAbs T (.inl rfl)
  have hY := hstepAbs V (.inr rfl)
  have hd' := max_le_iff.mp hd
  have hd'' := max_le_iff.mp hd'.2
  obtain ⟨hsP, hsT⟩ := rawSmoothNorm_le h X Y U U' s i a 32 η
    (hdδ ▸ hδ) hη.le hd'.1
  obtain ⟨hcP, hcT⟩ := rawCoverNorm_le h X Y U U' s i a 32 η
    (hdω ▸ hω) hη.le hd''.1
  rw [hdδ] at hsP hsT
  rw [hdω] at hcP hcT
  have hstrength : ‖(X.restoration a.bulk h).strength -
      (Y.restoration a.bulk h).strength‖ ≤ t :=
    ((ENNReal.ofReal_le_ofReal_iff hη.le).mp hd''.2).trans hηt
  obtain ⟨hroot, hcoef⟩ := hdiff (i + 1) (by omega)
  have hpair := towerPairInputs hT hV σ rate (C * ρ ^ (i + 1)) t hrate.le
    (hi₀ i hi).le s i b W Kc a.bulk h hroot hcoef
    (hsP.trans (ENNReal.ofReal_le_ofReal hηδ)) hstrength
  rw [hdM, hdu] at hsT
  rw [hdM] at hcP hcT
  obtain ⟨hb', ht'⟩ := htrans U X Y a h σ hdM hdM hdu hdu hX hY hpair
    (hsT.trans (ENNReal.ofReal_le_ofReal hηδ))
    (hcP.trans (ENNReal.ofReal_le_ofReal hηω)) (hcT.trans (ENNReal.ofReal_le_ofReal hηω))
  apply restoredDistance_le h X Y U U' s i a ε hε.le (hdω ▸ hω)
  · simpa only [hdM, hdω] using hb'
  · simpa only [hdM, hdω] using ht'

end SigmaModel.CountTransferCover

namespace SigmaModel

theorem CountTransferCover.proof_of (hRaw : RawError.Stmt) : CountTransferCover.Stmt := by
  have hE := DiskHolomorphic.logInput
  have hS := NominalFold.largeStepInput
  have hC := ChangeBounds.proof_of hE hRaw RestoreBounds.proof (NominalTerms.proof_of hS) hS
  refine ⟨32, le_rfl, ?_⟩
  apply CountContinuityFrame.map
    (CountContinuityFrame.and CountTransferCover.tower_frame
      (CountContinuityFrame.and (CountTransferCover.raw_frame hE)
        (CountContinuityFrame.and (CountTransferCover.energy_frame EnergyTerms.proof)
          (CountContinuityFrame.and (CountTransferCover.change_frame hC)
            (CountTransferCover.restored_cover_frame hE hC CoverChanges.proof hS)))))
  intro n e v h T V Cl φ L H P Dlog W Kc C₀ _ _ hh
  exact CountTransferCover.fixed_depth_transfer h T V Cl φ L H P Dlog W Kc C₀
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2

end SigmaModel


