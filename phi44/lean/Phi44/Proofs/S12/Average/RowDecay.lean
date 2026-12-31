module

public import Phi44.Proofs.S12.Average.RowMartingale
public import Phi44.Proofs.S12.Average.WeightCommute
public import Phi44.Statements.S12.ConditionalLinkBounds
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S7b.MixtureCoercivity
import Phi44.Proofs.S12.Average.RowScore
import Phi44.Proofs.S12.Average.RowContraction
import Phi44.Proofs.S12.Average.RowGrowth
import Phi44.Proofs.S12.Average.WeightedRows
import Phi44.Proofs.S12.Average.Terminal
import Phi44.Proofs.S12.Average.NativeLinks
import Phi44.Proofs.S12.Average.SetupBounds
import Phi44.Proofs.S12.Testing.Tuning
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Decay of a single conditioned response row

Steps 3–7 of Proposition 12.7 (paper lines 4252–4293). The row's
size controls its ordinary gradient norms. Its weighted initial
gradient controls the corresponding mixed norm at the response scale.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.Average

private theorem rate_pow {b κ : ℝ} (hb : 0 < b) {j n : ℕ} (hj : j ≤ n) :
    (b ^ (-4 * κ)) ^ (n - j) = b ^ (-(4 * κ * ((n : ℝ) - j))) := by
  rw [← Real.rpow_mul_natCast (x := b) hb.le, Nat.cast_sub hj]
  congr 1
  ring

private theorem row_gradient_inputs (hS : SchurTest.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (hb : 1 < (b : ℝ)) :
    let Ch := depthChain b Q M mass g
    ∀ J : Ch.LinkFamily, ∀ C ρ D K : ℝ, 0 ≤ C → 0 < ρ → 1 ≤ D → 0 ≤ K →
    ∀ P : ∀ e, rowSpace Ch e →+ rowSpace Ch (e + 1),
    (∀ e (he : e ≤ M) F s y, (P e F).1 s y =
      Ch.linkStepExt J e he (fun z (_ : Unit) u => F.1 z u) s () y) →
    (∀ s z u y, u ≠ y → J 0 s z u y = 0) →
    (∀ j (hj : j < M) s z u y,
      |J (j + 1) s z u y| ≤ C * Real.exp (-ρ * torusDist (castSite (Ch.side_step j hj) u) (scaleSite b y))) →
    (∀ j < M, ∀ s u y, Measurable (fun z => J (j + 1) s z u y)) →
    (∀ i n (hin : i ≤ n) (_hn : n ≤ M + 1) (F : rowSpace Ch i),
      instantaneousRowNorm Ch n (propagate (fun e => rowSpace Ch e) P i n hin F) ≤
        D * (b : ℝ) ^ (n - i) * instantaneousRowNorm Ch i F) →
    ∀ B > (0 : ℝ),
    (∀ (C' : ObservationChain) (j : ℕ) (_hj : j ≤ C'.M) (x : TorusSite (C'.side 0)) (F : rowSpace C' (j + 1)),
      mixedRowNorm C' (j + 1) F ≤ B * (instantaneousRowNorm C' (j + 1) F +
        instantaneousRowNorm C' (j + 1) (spatialWeight C' (j + 1)
          (fun y => max (torusDist x y / C'.extEll (j + 1) - 1) 0 ^ 4) F))) →
    ∀ j ≤ M, ∀ (x : TorusSite (Ch.side 0)) (U : rowSpace Ch 0),
    let G := predictedGradient Ch P U
    (∀ e, 0 < e → e ≤ M + 1 → ∀ u, Measurable (fun z => (G e).1 z u)) →
    ∀ δ > (0 : ℝ),
    (∀ n ≤ M, instantaneousRowNorm Ch (n + 1) (G (n + 1)) ≤ K * δ) →
    instantaneousRowNorm Ch 0 (spatialWeight Ch 0
      (fun y => max (torusDist x y / Ch.extEll (j + 1) - 1) 0 ^ 4) U) ≤ δ / (b : ℝ) ^ j →
    let p := Real.sqrt (Real.sqrt ((b : ℝ)⁻¹))
    mixedRowNorm Ch (j + 1) (G (j + 1)) ≤
      (B * (K + (1 + D * (b : ℝ)) *
        Real.exp ((D * (commutatorKernelBound C ρ * (1 + K))) * (1 - p ^ 3)⁻¹))) * δ := by
  intro Ch J C ρ D K hC hρ hD hK P hP hdiag hlink hmeas hgrow B hB hmixed j hj x U G hG δ hδ hnorm h0 p
  have hw := weighted_rows_mixed_at_scale hS hCons hDom b Q M mass g hg hb J C ρ D K hC hρ hD hK
    P hP hdiag hlink hmeas hgrow j hj x G (fun e _ => predictedGradient_succ Ch P U e)
    (fun e he hE u => hG e he (hE.trans (Nat.succ_le_succ hj)) u) δ hδ
    (fun e he hE => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      exact hnorm n (by omega))
    (by simpa only [G, predictedGradient_zero] using h0)
  rw [mul_assoc, add_mul]
  exact (hmixed Ch j hj x (G (j + 1))).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hnorm j hj) hw) hB.le)

/-- The single-row estimate with both input sizes controlled by the
same positive amplitude. -/
public theorem tuned_row_decay (hRule : ConditionalChainRule.Stmt) (hTr : TransferOfGradients.Stmt)
    (hL : ConditionalLinkBounds.Stmt) (hTB : TransferBounds.Stmt) (hBL : BrascampLieb.Stmt)
    (hAt : BoundsAtEveryField.Stmt) (hS : SchurTest.Stmt) (hT : TunedMass.Stmt)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hW : SpinPotential.Regular.Stmt)
    (hMix : MixtureCoercivity.Stmt) (hDom : ChainDomination.Stmt) (hCons : ChainConsistency.Stmt)
    (hD : FlowDomain.Stmt) (hEx : TransferMatrix.ExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ j ≤ M, ∀ (x : TorusSite (Ch.side 0)) (F : TorusField (Ch.extSide 0) → ℂ) (U : rowSpace Ch 0),
      IsWeakGrad (Ch.extLaw 0) F U.1 →
      (∫ z, F z ∂Ch.extLaw 0) = 0 →
      ∀ δ > (0 : ℝ), cubicNorm (Ch.extLaw 0) F ≤ δ →
      instantaneousRowNorm Ch 0 (spatialWeight Ch 0
        (fun y => max (torusDist x y / Ch.extEll (j + 1) - 1) 0 ^ 4) U) ≤ δ / (D.b : ℝ) ^ j →
      ∀ n, j ≤ n → ∀ hn : n ≤ M, cubicNorm (Ch.extLaw (n + 1)) (Ch.spinsTo n hn F) ≤
        C * (δ * (D.b : ℝ) ^ (-(4 * D.kap * ((n : ℝ) - j)))) := by
  obtain ⟨ρ₀, hρ₀, hNative⟩ := tuned_native_links hL hT hD hSite hW
  obtain ⟨B, hB, hBmix⟩ := matching_scale_mixed
  let AND := @MobilityAux.tunedEventually_and
  refine MobilityAux.tunedEventually_mono ?_ (AND averaged_setup_bounds (AND hNative
    (AND (tuned_row_growth hTr hCons) (AND (tuned_link_columns hT hMix hTB)
      (AND (tuned_mixed_row_contraction hD hCons hDom hT hMix hTB)
        (AND (predictedGradient_identification hRule)
          (AND (tuned_terminal_hessian hT hAt) (martingale_row_decay hD hCons hDom hBL hTr))))))))
  intro D ⟨⟨hκ, hb3, hodd, hMass⟩, ⟨L, hL, hNative⟩, ⟨A, hA, hGrow⟩, ⟨c, hc, hCo⟩, hContract,
    hIdent, ⟨a, ha, hTop⟩, ⟨V, hV, hMart⟩⟩
  let b := (D.b : ℝ)
  let q := b ^ (-4 * D.kap)
  let p := Real.sqrt (Real.sqrt (b⁻¹))
  let ρ := ρ₀ / b
  let K := Real.sqrt (max (64 ^ 2 / 63 : ℝ) c⁻¹)
  let C₀ := B * (K + (1 + A * b) *
    Real.exp ((A * (commutatorKernelBound L ρ * (1 + K))) * (1 - p ^ 3)⁻¹))
  let C₁ := Real.sqrt ((V + a⁻¹) / (1 - q ^ 2))
  have hb : 1 < b := by
    change (1 : ℝ) < (D.b : ℝ)
    exact_mod_cast (show 1 < D.b by omega)
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hq : 0 < q := Real.rpow_pos_of_pos hb₀ _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 < C₁ := Real.sqrt_pos.2 (div_pos (by positivity)
    (sub_pos.mpr (pow_lt_one₀ hq.le hq₁ (by decide))))
  refine ⟨C₁ * C₀, mul_pos hC₁ hC₀, ?_⟩
  filter_upwards [hMass, hNative, hGrow, hCo, hContract, hIdent, hTop, hMart] with
    g hMass hNative hGrow hCo hContract hIdent hTop hMart
  intro hg T M hM Ch j hj x F U hF hmean δ hδ hsize hweight n hjn hn
  have hm := hMass.2 T M hM
  have hstep := hCo T M hM
  obtain ⟨J, hJ⟩ := S12Testing.linkFamily_of_step_hessian hEx hW Ch hg (show 0 < 64 + T.lam M by linarith)
    (fun k hk => (hstep k hk).1) (fun k hk => ⟨c * (b ^ 2)⁻¹, by positivity, (hstep k hk).2.1⟩)
  obtain ⟨hdiag, hspin, hlink, hmeas⟩ := hNative hg T M hM hm J hJ
  have hρ : 0 < ρ := div_pos hρ₀ hb₀
  have hbnd (e : ℕ) (he : e ≤ M) (s z u y) : |J e s z u y| ≤ max 2 L := by
    cases e with
    | zero => exact (hspin s z u y).trans (le_max_left ..)
    | succ k =>
      have hh := hlink k he s z u y
      have hex : Real.exp (-ρ * torusDist (castSite (Ch.side_step k he) u) (scaleSite D.b y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (Real.sqrt_nonneg _))
      exact hh.trans (((mul_le_mul_of_nonneg_left hex hL.le).trans_eq (mul_one L)).trans (le_max_right ..))
  obtain ⟨P, hP⟩ := native_row_maps hCons hDom D.b D.Q M (T.lam M) g hg J _ (le_max_of_le_left (by norm_num)) hbnd hmeas
  let G := predictedGradient Ch P U
  have hG := hIdent T M hM J hJ P hP F U hF
  have hGm (e : ℕ) (he : 0 < e) (hM' : e ≤ M + 1) (u : TorusSite (Ch.extSide e)) :
      Measurable (fun z => (G e).1 z u) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    let f := predictedRow Ch F (k + 1) (show k + 1 ≤ Ch.M + 1 from hM')
    have heq : (fun z => (G (k + 1)).1 z u) = fun z => partialAt f u z :=
      funext fun z => ((hG k (by omega)).2 z u).symm
    rw [heq]
    exact measurable_fderiv_apply_const ℝ f (Pi.single u 1)
  have hNorm (n : ℕ) (hn : n ≤ M) : instantaneousRowNorm Ch (n + 1) (G (n + 1)) ≤ K * δ :=
    (propagated_score_le hBL hW hCons hDom D.b D.Q M (T.lam M) g hg hodd hm hc
      (fun k hk => ⟨(hstep k hk).1, (hstep k hk).2.1⟩) F G hF.1 hG n hn).trans
      (mul_le_mul_of_nonneg_left hsize (Real.sqrt_nonneg _))
  have hMix0 : mixedRowNorm Ch (j + 1) (G (j + 1)) ≤ C₀ * δ :=
    row_gradient_inputs hS hCons hDom D.b D.Q M (T.lam M) g hg hb J L ρ A K hL.le hρ hA (Real.sqrt_nonneg _) P hP
      hdiag hlink (fun k hk s u y => (hmeas (k + 1) hk u y).comp (measurable_prodMk_left (x := s)))
      (hGrow hg T M hM J hJ P hP) B hB hBmix j hj x U hGm δ hδ hNorm hweight
  have hIter := mixed_row_iterate Ch G M j hq.le hMix0 (fun k hk => by
    change mixedRowNorm Ch (k + 2) (predictedGradient Ch P U (k + 1 + 1)) ≤ _
    rw [predictedGradient_succ]
    exact hContract hg T M hM J hJ P hP k hk (G (k + 1)) (hGm _ (by omega) (by omega)))
  have h := hMart hg T M hM J hJ F G hF.1 hmean
    (fun e he heM => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      exact (hG k (by omega)).1)
    a ha (hTop T M hM).1 (hTop T M hM).2 j hj q hq hq₁ (C₀ * δ) (by positivity) hIter n hjn hn
  change _ ≤ C₁ * ((C₀ * δ) * q ^ (n - j)) at h
  rw [rate_pow hb₀ hjn, mul_assoc C₀, ← mul_assoc C₁] at h
  exact h

end Phi44.Proofs.Average
