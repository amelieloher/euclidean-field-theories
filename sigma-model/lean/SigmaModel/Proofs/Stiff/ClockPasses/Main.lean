module

public import SigmaModel.Proofs.Stiff.ClockPasses.Pair
import SigmaModel.Proofs.Stiff.ClockPasses.Margins
import SigmaModel.Proofs.Stiff.ClockPasses.Tests
import SigmaModel.Proofs.Compact.Allocation.Coefficients
import SigmaModel.Proofs.Compact.Margins.Residual
import SigmaModel.Proofs.Compact.Margins.Running
import SigmaModel.Proofs.Compact.Margins.TestMargins
import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
import SigmaModel.Proofs.Compact.PassExtension.Jets
import SigmaModel.Proofs.Compact.Profiles.PassProfile
import SigmaModel.Proofs.Compact.Transfer.Chord
import SigmaModel.Proofs.Compact.Transfer.Failure
import SigmaModel.Proofs.Moves.MeanTransport.Margin

/-!
# `ClockPasses`: the observation passes on both grids, P2:L1100–1166, L1471–1512

The coefficient masses and the local tests fix the margins in the order of `ForLocalTests`.
The resulting extension and selectors apply on either grid at every level.
-/

public section

open SigmaModel.Compact SigmaModel.Compact.AllocationProof SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel

open ClockPasses in
theorem ClockPasses.proof : ClockPasses.Stmt := by
  intro d hd φ hφ pen cut a₂ ha₂ c B aPred cK csp η hc hB ha hcK hcsp hη
  have hn : 3 ≤ d+1 := by omega
  obtain ⟨c₁, C₁, hc₁, hC₁, htransfer⟩ := CompactChordTransfer.proof (d+1) hn φ hφ
    aPred B ha hB
  obtain ⟨G, hG, Lalloc, hLalloc, halloc⟩ :=
    CompactAllocationCoefficients.proof φ hφ C₁ c₁ hC₁ hc₁ pen
  obtain ⟨B₁, hB₁, hmargins⟩ := CompactTestMargins.proof (d+1) hn φ hφ C₁ c₁ hC₁ hc₁
  obtain ⟨W₁, hW₁, hmass₁⟩ := input_exp_mass hc₁
  let R := 2*C₁*W₁
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨X₁, _, hX₁⟩ := small_neg_power (a := 1/4) (by norm_num)
    (show 0 < (1/128)/B₁ by positivity)
  obtain ⟨X₂, _, hX₂⟩ := small_neg_power (a := 9/10) (by norm_num)
    (show 0 < (1/16)/R by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge X₁
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge X₂
  let L₀ := max Lalloc (max 1000001 (max N₁ N₂))
  refine ⟨1, one_pos, fun ε _ _ => ⟨L₀, by dsimp [L₀]; omega, ?_⟩⟩
  intro L hL _ _ M M' p₀ Cc ac _ _ _ hCc hac
  have hLA : Lalloc ≤ L := (le_max_left _ _).trans hL
  have hL10 := hLalloc.trans hLA
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL₁ : X₁ ≤ L := hN₁.trans (by exact_mod_cast (show N₁ ≤ L by dsimp [L₀] at hL; omega))
  have hL₂ : X₂ ≤ L := hN₂.trans (by exact_mod_cast (show N₂ ≤ L by dsimp [L₀] at hL; omega))
  have hBsmall : B₁ * (L : ℝ)^(-1/4 : ℝ) ≤ 1/128 := by
    rw [neg_div, mul_comm B₁]
    exact (le_div_iff₀ hB₁).mp (hX₁ L hL₁)
  have hRsmall : R * (L : ℝ)^(-9/10 : ℝ) ≤ 1/16 := by
    rw [neg_div, mul_comm R]
    exact (le_div_iff₀ hR).mp (hX₂ L hL₂)
  obtain ⟨c₂, C₂, τtr, hc₂, hC₂, hτtr, htransfer⟩ := htransfer L hL10 Cc ac hCc hac
  obtain ⟨B₂, B₃, hB₂, _, hmargins⟩ := hmargins L hL10 C₂ c₂ hC₂ hc₂
  obtain ⟨W₂, hW₂, hmass₂⟩ := input_exp_mass hc₂
  obtain ⟨h₀, k₀, τa, hh₀, hk₀, hτa, halloc⟩ := halloc L hLA C₂ c₂ hC₂ hc₂
  obtain ⟨τres, hτres, _, hresidual⟩ := CompactResidualMeans.proof (d+1) hn φ hφ
    aPred B ha hB L hL10 Cc ac hCc hac
  obtain ⟨τchart, hτchart, _, hchart⟩ := CompactChartMeanMargin.proof φ hφ L hL10
  obtain ⟨CR, _, hrunning⟩ := CompactRunningMeans.proof φ hφ
  obtain ⟨CF, hCF, hfailure⟩ := CompactFailureTrigger.proof (d+1) hn φ hφ
    aPred B ha hB L hL10 Cc ac hCc hac
  obtain ⟨τm, hτm, hτmargins⟩ := exists_mul_rpow_le B₂ (show 0 < p by norm_num [p])
    (show (0 : ℝ) < 1/128 by norm_num)
  let τrow := C₁ * (L : ℝ)^(-9/10 : ℝ) * W₁ / (C₂ * W₂)
  have hτrow : 0 < τrow := by dsimp [τrow]; positivity
  let τ₀ := min (1/2) (min τtr (min τa (min τres (min τchart (min τm τrow)))))
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  refine ⟨h₀, k₀, hh₀, hk₀, fun h kpen hh hk hkk => ?_⟩
  refine ⟨1, τ₀, one_pos, le_rfl, hτ₀, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro ζ τ _ _ hτ hτle
  have hτs := hτle.trans (min_le_right _ _)
  have ht₁ := hτs.trans (min_le_left _ _)
  have ht₂ := hτs.trans (min_le_right _ _)
  have ht₃ := ht₂.trans (min_le_right _ _)
  have ht₄ := ht₃.trans (min_le_right _ _)
  have ht₅ := ht₄.trans (min_le_right _ _)
  have hτA : τ ≤ τa := ht₂.trans (min_le_left _ _)
  have hτR : τ ≤ τres := ht₃.trans (min_le_left _ _)
  have hτC : τ ≤ τchart := ht₄.trans (min_le_left _ _)
  have hτM := hτmargins τ hτ.le (ht₅.trans (min_le_left _ _))
  have hτW := (le_div_iff₀ (mul_pos hC₂ hW₂)).mp (ht₅.trans (min_le_right _ _))
  have hE : B₁ * (L : ℝ)^(-1/4 : ℝ) + B₂ * τ^p < 1/32 := by linarith
  obtain ⟨ν₁, hν₁, hscales⟩ := margin_scales (B₃ := B₃) (CR := CR) hL10 hτ hc₁ hc₂ hB₂
  refine ⟨ν₁, hν₁, fun ν hν hνle => ?_⟩
  obtain ⟨T₁, hT₁, hscales⟩ := hscales ν hν hνle
  refine ⟨T₁, hT₁, fun T hT hTle => ?_⟩
  obtain ⟨ω₁, hω₁, hω₁', hscales⟩ := hscales T hT hTle
  refine ⟨ω₁, hω₁, hω₁', fun ω hω hωle => ?_⟩
  obtain ⟨σ₁, hσ₁, hscales⟩ := hscales ω hω hωle
  refine ⟨σ₁, hσ₁, fun σ hσ hσle => ?_⟩
  obtain ⟨hrate, hres, hnoise, hcoarse, hrun, hσsmall⟩ := hscales σ hσ hσle
  refine ⟨0, 1, one_pos, fun rc u _ hu _ a₃ _ => ⟨0, fun mesh _ S₀ _ => ?_⟩⟩
  obtain ⟨δ₁, hδ₁, hδscale⟩ := failure_scale hCF hτ hu hν hσ hk (hh₀.trans_le hh)
  refine ⟨δ₁, hδ₁, fun δ hδ hδle r => ?_⟩
  obtain ⟨hfmargin, hfpenalty⟩ := hδscale δ hδ hδle
  intro rφ ht rpen _ _ _ _ rB rPred _ _ _ _ rL _ _ _ rCc rac
    rh rk _ rτ rν rT rω rσ _ ru _ rδ _ hs _ hpred
  subst rφ rpen rB rPred rL rCc rac rh rk rτ rν rT rω rσ ru rδ
  clear * - r hn hφ ht hs hpred hτ hL10 G C₁ c₁ C₂ c₂ hG hC₁ hc₁ hC₂ hc₂ hac
    ht₁ hτA hτR hτC halloc htransfer hresidual hchart hmass₁ hmass₂ hτW hRsmall
    hσ hh hkk hmargins hrate hE hres hnoise hcoarse hσsmall hrunning hrun
    hfailure hfmargin hfpenalty
  obtain ⟨cτ⟩ := CompactPassProfileExists.proof (r.t.τ/4) (r.t.τ/2) (by linarith)
  obtain ⟨cm⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  let M₀ := 10 * (r.j + 2)
  let rad := 10 * (M₀ + r.j + r.t.rcut + 1) + 3
  obtain ⟨BJ, hBJ, hjets⟩ := CompactPassJets.proof (d+1) hn r.φ hφ r.t ht cτ cm r.L r.j M₀ hL10
    G C₁ c₁ C₂ c₂ r.ac r.Ader hG hC₁ hc₁ hC₂ hc₂ hac
  let cost := BJ * (max 1 (((2*rad+1)^2*((r.L+1)^2+1) : ℕ) : ℝ))^9
  let P : PassConstants r.t.τ := ⟨cτ, cm, G, C₁, c₁, C₂, c₂, M₀, rad, max 9 cost⟩
  have hP : P.Positive := ⟨hG, hC₁, hc₁, hC₂, hc₂, le_max_of_le_left (by norm_num)⟩
  refine ⟨P, hP, passes_of hn hτ hs hpred ?_⟩
  intro g hg hgL hsize b hb I hPB hpRows Sstar S hcen
  obtain ⟨_, hlocal, _, hSjets, hclose⟩ := hcen
  have hclose' := fun V hV x => (hclose V hV x).2.2
  have hgL10 : 10 ≤ g.L := hgL ▸ hL10
  have hadj (x : g.X) (μ : Fin 2) :=
    CompactPass.index_tip_dist g hg (x, μ)
  have hc := CompactMinimumComparison.block_card_bound g hg

  have hrow := fine_rows M₀ hC₁ hC₂ hτ (hmass₁ g hadj hc) (hmass₂ g hadj hc)
    (by rw [hgL]; exact hτW) (by rw [hgL]; exact hRsmall)
  obtain ⟨hA, hdom⟩ := halloc r.t ht rfl hh hkk hτA g M₀ hg hgL
  have hchords := htransfer r.t.τ hτ ht₁ r.j g I.K hg hgL hPB hpRows S hlocal hclose'
  have hresid := hresidual r.t.τ r.t.σ hτ hτR hσ (by linarith) g I.K hg hgL hPB hpRows S hclose'
  have hrun' := hrunning r.t ht g hg hgL10 (by simpa only [hgL] using hrun) (d+1) hn
  have hF : GridPassFacts r P b g I S := by
    refine ⟨hA, ?_, hlocal, ?_, ?_, ?_⟩
    · refine observation_margins hτ (fun q hq =>
        hchart g hg hgL (d+1) hn q (fun e => (hq e).trans_le hτC)) hresid hchords ?_
      intro V hV q hm hqr hch
      obtain ⟨hchart', _, he⟩ := hmargins r.t ht hrate hE hres hnoise hcoarse hσsmall
        g M₀ hg hgL hrow V hV q (S V) hm hqr (fun e => hch (.inl e)) (fun Y => hch (.inr Y))
      exact ⟨hchart', he⟩
    · intro V hV q hm
      exact hdom (d+1) hn q V (S V) (fun Y => norm_pos_iff.mp (by linarith only [hm Y]))
        (hchords V (fun e => (hV e).trans (by linarith only [hτ])) q hm)
    · intro a ha
      obtain ⟨hm, hV⟩ := hrun' a.1 a.2 ha.1
      exact ⟨hV ha.2, hm⟩
    · intro a ha θ hθ j
      have hθ' : 1/2 ≤ θ ∧ θ ≤ 2 := hθ
      obtain ⟨hm, hV⟩ := hrun' a.1 a.2 ha.1
      refine hfailure r.t ht hfmargin hfpenalty g r.j I.K hg hgL ?_ hPB hpRows
        S hlocal hclose' _ hA ?_ ?_ ?_ a.1 a.2 (hV ha.2) hm
        b θ j (zero_lt_one.trans_le hb) hθ'.1 hθ'.2
      · dsimp [P] at hsize
        omega
      · intro j x hj hx
        change g.bCoeff r.φ C₂ j x = 0 at hx
        exact hj (by simp only [Allocation.literal, hx, mul_zero])
      · intro e x
        change (if x = e.1 ∨ x = e.tip then (1 : ℝ) else 0) ≠ 0 ↔ _
        split_ifs with hx
        · exact iff_of_true one_ne_zero hx
        · exact iff_of_false (not_not_intro rfl) hx
      · intro Y x
        change C₂ * g.Q r.φ Y x ≠ 0 ↔ _
        simp [hC₂.ne']
  have hJ : PassJetBound r P g S I b BJ := by
    intro θ hθ j
    dsimp only
    intro q m hm hm9 i v hv
    have hθ' : 1/2 ≤ θ ∧ θ ≤ 2 := hθ
    exact hjets g hg hgL hsize hA S hlocal (fun m _ => hSjets m) hF.dominates
      b θ hb hθ'.1 hθ'.2 j q m hm hm9 i v hv
  refine passInput hn hg hgL10 hφ ht hP hb hBJ (le_max_left _ _) hsize le_rfl ?_ hF hJ
  rw [hgL]
  exact le_max_right _ _

end SigmaModel
