module

public import Phi44Eps.Statements.S9.Transfer
import Phi44Eps.Proofs.S9.Transfer.Formula
import Phi44Eps.Proofs.S9.Transfer.LawBounds
import Phi44Eps.Proofs.S9.Transfer.OneLawControl
import Phi44Eps.Proofs.S9.Transfer.OneLawPath
import Phi44Eps.Proofs.S9.Transfer.Truncated
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The formula e.src.transfer in situation (b)

Itô's formula for the function `ϰ_{r,R} ∂ˡT_r(ψ_L h_r)[ψ_L 𝒥_r q]` gives the formula for the truncated source (`sourceTransferTruncated`), and its limit is the formula for the whole source (`sourceTransferLoss`). `paper/phi44eps.tex`, lines 3176–3208.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open Transfer PathPosed

namespace Transfer

variable {ε : ℝ} {g : ℝ≥0∞} {lam a b : ℝ} {R₁ : ℝ≥0∞} {ϰ : ℝ → ℝ} {T S : ℝ → SourceJet} {l : ℕ}

private theorem lossFactor_pos (ϰ : ℝ → ℝ) (r b : ℝ) : 0 < lossFactor ϰ r b := Real.exp_pos _

/-- Itô's forcing for `ϰ_{r,b}T_r` is `ϰ_{r,b}Y^L_r`. -/
private theorem cutForcing_loss (ψ : Space → ℝ) (L r : ℝ) (k : Field) (v : Fin l → Field) :
    cutForcing (flowKernel ε) (fun r l h q => lossFactor ϰ r b * T r l h q) (lossRhs ε g lam b ϰ T S) (fun x => ψ (scaledSite L x)) r k ((latticeBackwardSystem ε g lam).drift r k) v (fun i => (latticeBackwardSystem ε g lam).response r k (v i)) =
      lossFactor ϰ r b * truncatedForcing ε g lam T S ψ L r k v := by
  have e1 : (∑' p : Site × Site, flowKernel ε r (p.1 - p.2) * ψ (scaledSite L p.1) * ψ (scaledSite L p.2) * (lossFactor ϰ r b * T r (l + 1 + 1) (cutField (fun x => ψ (scaledSite L x)) k)
      (snoc (snoc (fun i => cutField (fun x => ψ (scaledSite L x)) (v i)) (Pi.single p.1 1)) (Pi.single p.2 1)))) = lossFactor ϰ r b * ∑' p : Site × Site, flowKernel ε r (p.1 - p.2) * ψ (scaledSite L p.1) * ψ (scaledSite L p.2) *
        T r (l + 1 + 1) (truncatedSource ψ L k) (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) (fun i => truncatedSource ψ L (v i)) (Pi.single p.1 1)) (Pi.single p.2 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [truncatedSource_eq]
    simp only [truncatedSource_eq, snoc]
    ring
  rw [cutForcing, e1, truncatedForcing, lossRhs, ← Finset.mul_sum]
  simp only [truncatedSource_eq, snoc]
  ring

/-- The forcing for the whole source, after the cancellations. -/
private theorem fullForcing_loss (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (ha : 1 ≤ a) (hab : a ≤ b) {C : ℝ} {Cl cl : ℕ → ℝ} (HL : LawBounds ε g lam C Cl cl (Set.Icc a b)) (H : IsLossSolution ε g lam a R₁ ϰ T S) (hb : ENNReal.ofReal b < R₁) {r : ℝ} (hr : r ∈ Set.Icc a b)
    (hl : 1 ≤ l) (hl' : l ≤ 4) {A : ℝ} (hA : 1 ≤ A) {k : Field} (hk : GrowsBy A k) {v : Fin l → Field} {c : ℝ} (hv : ∀ i x, |v i x| ≤ c * (siteWeight x ^ 400)⁻¹) :
    (Summable (jetTerm (T r) k v) ∧ Summable (jetTerm (S r) k v) ∧ ∀ I : Finset (Fin l), 2 ≤ I.card →
      (∀ y, Summable (jetTerm (logZJet ε g lam r) k (subfamilySnoc v I (Pi.single y 1)))) ∧ (∀ x, Summable fun y => flowKernel ε r (x - y) * jetSeries (logZJet ε g lam r) k (subfamilySnoc v I (Pi.single y 1))) ∧
        Summable (jetTerm (T r) k (subfamilySnoc v Iᶜ (jetPush (flowKernel ε r) (logZJet ε g lam r) k v I)))) ∧
    fullForcing (flowKernel ε) (fun r l h q => lossFactor ϰ r b * T r l h q) (lossRhs ε g lam b ϰ T S) r k ((latticeBackwardSystem ε g lam).drift r k) v (fun i => (latticeBackwardSystem ε g lam).response r k (v i)) =
      lossFactor ϰ r b * (jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) k v + jetSeries (S r) k v) := by
  have ha0 := one_pos.trans_le ha
  have hks := isSource_of_growsBy hk
  have hJ := H.jet r hr.1 (lossSolution_mem hb hr).2
  have hB (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 7) := lossSolution_bounds hε H ha hb h1 h2
  obtain ⟨κ, hκ, hQ⟩ := exists_flowKernel_decay ε ha0 hab 400
  have hw (x : Site) : 0 < siteWeight x ^ 400 := pow_pos (siteWeight_pos x) _
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hv ⟨0, hl⟩ 0)) (inv_pos.2 (hw 0))
  have hslots : Slots v (fun _ => c) 0 400 ⟨0, hl⟩ := ⟨hv _, fun i x => (hv i x).trans (mul_le_mul_of_nonneg_left (by rw [pow_zero]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))) hc0)⟩
  -- the bounds of `W` and `T`
  have hW' : ∀ m, ∃ C, JetBound (logZJet ε g lam r) (m + 1) 384 1 C := fun m => by
    obtain ⟨C', hC'⟩ := HL.jetBound hε (b := b) (Set.Icc_subset_Icc_left ha) (n := m + 1) (by omega) 384
    exact ⟨C', hC' r hr⟩
  obtain ⟨CW, hCW⟩ := JetBound.common (n := l) (D := {r}) (T := logZJet ε g lam) (N := 384) (p := 1) fun m _ => (hW' m).imp fun C hC r' hr' => by rw [Set.mem_singleton_iff.1 hr']; exact hC
  obtain ⟨CT, hCT⟩ := JetBound.common (n := l) (D := Set.Icc a b) (T := T) (N := 105) (p := 280) fun m hm => ((hB (m + 1) (by omega) (by omega)).1).imp fun C hC r hr => (hC r hr).mono (by norm_num) le_rfl le_rfl
  have hW : ∀ m, m ≤ l → JetBound (logZJet ε g lam r) (m + 1) 384 1 CW := fun m hm => hCW m hm r rfl
  have hT : ∀ m, m ≤ l → JetBound (T r) (m + 1) (1 + 100 + 4) 280 CT := fun m hm => hCT m hm r hr
  have hterm (I : Finset (Fin l)) := driftSeries_term (N := 100) (u := 1) (M := 400) hW hT (by norm_num) (by norm_num) (hQ r hr) (flowKernel_neg ε r) hA hk hl (by omega) hv I
  have hdr := driftSeries (N := 100) (u := 1) (M := 400) hW hT (by norm_num) (by norm_num) (hQ r hr) (flowKernel_neg ε r) hA hk hl (by omega) hv
  -- summability
  obtain ⟨C₀, hC₀⟩ := (hB l hl (by omega)).1
  obtain ⟨C₁, hC₁⟩ := (hB l hl (by omega)).2
  obtain ⟨C₂, hC₂⟩ := (hB (l + 1 + 1) (by omega) (by omega)).1
  have sT := summable_jetTerm (hC₀ r hr) (g := 0) (M := 400) ⟨by omega, by omega⟩ hA hk hslots
  have sS := summable_jetTerm (hC₁ r hr) (g := 0) (M := 400) ⟨by omega, by omega⟩ hA hk hslots
  have hK (p : Site × Site) : |flowKernel ε r (p.1 - p.2)| ≤ κ := (hQ r hr _).trans (mul_le_of_le_one_right hκ (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight _))))
  have bTr := jetBound_wTrace (N := 100) ((hC₂ r hr).mono (by norm_num) le_rfl le_rfl) (K := fun p => flowKernel ε r (p.1 - p.2)) hK
  have sTr : Summable (jetTerm (jetTrace (flowKernel ε r) (T r)) k v) := summable_jetTerm bTr (g := 0) (M := 400) ⟨by omega, by omega⟩ hA hk hslots
  refine ⟨⟨sT, sS, fun I hI => ⟨fun y => ?_, fun x => ?_, (hterm I).1⟩⟩, ?_⟩
  · have hc := Finset.card_le_univ I
    rw [Fintype.card_fin] at hc
    exact (push_eq (hW I.card hc) (M := 400) (by omega) (by omega) hA hk (v := subDir v I) (fun i x => hv _ x) (hQ r hr) 0).1 y
  · have hc := Finset.card_le_univ I
    rw [Fintype.card_fin] at hc
    exact (push_eq (hW I.card hc) (M := 400) (by omega) (by omega) hA hk (v := subDir v I) (fun i x => hv _ x) (hQ r hr) x).2.2.summable
  -- the cancellation
  have hcancel := cancel_forcing (Q := flowKernel ε r) (W := logZJet ε g lam r) (v := v) (isSymmAt_of_jet hJ.1 (by omega : 1 ≤ l + 1) hks) (isSymmAt_of_jet hJ.1 hl hks) (drift_eq_push hε ha hab HL hr hks v) fun j =>
    response_eq_push hε ha hab HL hr hks v j ⟨c, fun x => (hv j x).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (siteWeight_pos x) _) (pow_le_pow_right₀ (one_le_weight x) (by norm_num))) hc0)⟩
  rw [← hdr.2] at hcancel
  have s1 : Summable (jetTerm (fun l h q => 1 / 2 * jetTrace (flowKernel ε r) (T r) l h q) k v) := by
    rw [jetTerm_smul]
    exact sTr.mul_left _
  have h1 := jetSeries_add s1 hdr.1
  have h2 := jetSeries_add h1.1 sS
  have h3 : jetSeries (lossRhs ε g lam b ϰ T S r) k v = lossFactor ϰ r b * (1 / 2 * jetSeries (jetTrace (flowKernel ε r) (T r)) k v + jetSeries (jetDrift (flowKernel ε r) (logZJet ε g lam r) (T r)) k v + jetSeries (S r) k v) := by
    rw [← jetSeries_smul (1 / 2), ← h1.2, ← h2.2]
    exact jetSeries_smul _ _ k v
  have h4 : jetTrace (flowKernel ε r) (fun l h q => lossFactor ϰ r b * T r l h q) = fun l h q => lossFactor ϰ r b * jetTrace (flowKernel ε r) (T r) l h q := by
    funext n h q
    rw [jetTrace, jetTrace, ← tsum_mul_left]
    exact tsum_congr fun p => by ring
  rw [fullForcing, h3, h4]
  simp only [jetSeries_smul]
  rw [← Finset.mul_sum, hcancel]
  ring

end Transfer

/-- **The formula for the truncated source, situation (b)** (`paper/phi44eps.tex`, line 3200). -/
theorem sourceTransferTruncated : Phi44Eps.SourceTransfer.partTruncated.Stmt := by
  filter_upwards [exists_lawBounds] with Cw hCw
  obtain ⟨C, Cl, cl, hK⟩ := hCw
  refine hK.mono ?_
  rintro K - ⟨hR1, εstar, hεstar, h⟩
  refine ⟨εstar, hεstar, fun ε hε0 hεs g lam a R₁ hS ϰ T S HS b hab hbR Ω _ P M hN h₀ hh U hU l hl hl4 q hq V hV ψ hψ L hL => ?_⟩
  obtain ⟨hε, h⟩ := h ε hε0 hεs
  have ha : 1 ≤ a := hR1.trans hS.start
  have ha0 := one_pos.trans_le ha
  have HL : LawBounds ε g lam C Cl cl (Set.Icc a b) := (h g lam hS.param _ hS.weak (fun r hr t ht => ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hr.2⟩) fun r hr => hr.1).subset fun r hr => ⟨hS.start.trans hr.1, (lossSolution_mem hbR hr).2⟩
  have hP : IsProbabilityMeasure P := hN.gaussian.gaussian.isProbabilityMeasure
  obtain ⟨𝓕, M', k, w, A, heq, hX⟩ := exists_path_one hε ha hab HL hN hh hU hq hV
  have hϰ : ContinuousOn ϰ (Set.Icc a b) := HS.continuous_loss.mono fun r hr => lossSolution_mem hbR hr
  have hT := lossSolution_tame hε HS ha hbR (n₀ := l + 3) (by omega)
  have hT' := hT.smul (continuousOn_lossFactor ha0 hϰ hab)
  have hsupp := finite_profile hψ hL
  have hΘ := lossSolution_rhs hε HS ha hbR HL hab hψ hl hl4
  have hd : ∀ r ∈ Set.Ioo a b, ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → HasDerivAt (fun r => lossFactor ϰ r b * T r l h q) (r⁻¹ * lossRhs ε g lam b ϰ T S r l h q) r := fun r hr h hh q hq => lossSolution_deriv HS ha hbR hr hl hh hq
  obtain ⟨CΘ, hCΘ⟩ := hΘ.bound
  obtain ⟨i1, i2⟩ := truncated_formula hX ha0 hab hl hT' (by omega) hd ⟨100, 281, CΘ, by omega, fun r hr => hCΘ r (Set.Ioo_subset_Icc_self hr)⟩ (flowKernel_neg ε) (continuousOn_kernel ε ha0) hsupp
  -- the integrability, with a sequence of cutoff functions that starts with the given one
  have hψ' := isCutSeq_cons (fun x => hψ.mem_Icc (scaledSite L x)) hsupp (isCutSeq hψ)
  have hcT (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 6) := (lossSolution_control hε HS ha hbR hψ h1 h2).1.cons fun x => ψ (scaledSite L x)
  obtain ⟨c₀, hc₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_lossFactor ha0 hϰ hab)
  obtain ⟨κ, hκ, hQ⟩ := exists_flowKernel_decay ε ha0 hab 0
  have hF := dominated_forcing hX hl hψ' hT' (by omega) (fun n h1 h2 => ⟨280, (hcT n h1 (by omega)).smul hc₀⟩) (hΘ.cons _) (by omega) (κ := κ) fun r hr y => by simpa using hQ r hr y
  have hS' := dominated_tangent hX hψ' hl (hcT l hl (by omega)) (by omega)
  have haa : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hY (r : ℝ) (hr : r ∈ Set.Icc a b) : ∀ᵐ ω ∂P, truncatedForcing ε g lam T S ψ L r (U ω r) (fun i => V i ω r) = (lossFactor ϰ r b)⁻¹ *
      cutForcing (flowKernel ε) (fun r l h q => lossFactor ϰ r b * T r l h q) (lossRhs ε g lam b ϰ T S) (fun x => ψ (scaledSite L x)) r (k r ω) ((latticeBackwardSystem ε g lam).drift (clampLength a b r) (k (clampLength a b r) ω)) (fun i => w i r ω)
        (fun i => (latticeBackwardSystem ε g lam).response (clampLength a b r) (k (clampLength a b r) ω) (w i (clampLength a b r) ω)) := by
    filter_upwards [heq] with ω hω
    obtain ⟨h1, h2⟩ := hω r hr
    rw [clampLength_eq hr, cutForcing_loss, inv_mul_cancel_left₀ (lossFactor_pos ϰ r b).ne', h1]
    simp only [h2]
  have hYi (r : ℝ) (hr : r ∈ Set.Icc a b) : lossFactor ϰ r b * ∫ ω, truncatedForcing ε g lam T S ψ L r (U ω r) (fun i => V i ω r) ∂P = ∫ ω, cutForcing (flowKernel ε) (fun r l h q => lossFactor ϰ r b * T r l h q) (lossRhs ε g lam b ϰ T S)
      (fun x => ψ (scaledSite L x)) r (k r ω) ((latticeBackwardSystem ε g lam).drift (clampLength a b r) (k (clampLength a b r) ω)) (fun i => w i r ω) (fun i => (latticeBackwardSystem ε g lam).response (clampLength a b r) (k (clampLength a b r) ω) (w i (clampLength a b r) ω)) ∂P := by
    rw [integral_congr_ae (hY r hr), integral_const_mul, mul_inv_cancel_left₀ (lossFactor_pos ϰ r b).ne']
  have hstart : ∀ᵐ ω ∂P, T a l (truncatedSource ψ L (U ω a)) (fun i => truncatedSource ψ L (V i ω a)) = T a l (cutField (fun x => ψ (scaledSite L x)) (k a ω)) fun i => cutField (fun x => ψ (scaledSite L x)) (w i a ω) := by
    filter_upwards [heq] with ω hω
    obtain ⟨h1, h2⟩ := hω a haa
    rw [h1]
    simp only [h2, truncatedSource_eq]
  refine ⟨?_, fun r hr => ((hF.integrable_term hX.one_le hX.moments 0 hr).const_mul _).congr ((hY r hr).mono fun ω h => h.symm), ?_, ?_⟩
  · refine (hS'.integrable_term hX.one_le hX.moments 0 haa).congr (hstart.mono fun ω h => ?_)
    have hf (f : Field) : (cutField (fun x => ψ (scaledSite L x)) f).support.Finite := hsupp.subset fun x hx => by
      rw [Function.mem_support, cutField] at hx
      exact left_ne_zero_of_mul hx
    refine Eq.trans ?_ h.symm
    exact (jetSeries_eq_of_linear (hT.linear haa hl (isSource_of_finite (hf _))) fun i => hf _).2
  · refine i1.congr fun r hr => ?_
    rw [Set.uIoc_of_le hab] at hr
    rw [hYi r (Set.Ioc_subset_Icc_self hr)]
  · have e1 : lossFactor ϰ b b * T b l (cutField (fun x => ψ (scaledSite L x)) h₀) (fun i => cutField (fun x => ψ (scaledSite L x)) (q i)) = T b l (truncatedSource ψ L h₀) fun i => truncatedSource ψ L (q i) := by
      rw [lossFactor_self, one_mul]
      rfl
    rw [← e1, i2, integral_const_mul, integral_congr_ae hstart]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hab] at hr
    rw [hYi r hr]

/-- **The formula e.src.transfer in situation (b)** (`paper/phi44eps.tex`, line 3192). -/
theorem sourceTransferLoss : Phi44Eps.SourceTransfer.partLoss.Stmt := by
  filter_upwards [exists_lawBounds] with Cw hCw
  obtain ⟨C, Cl, cl, hK⟩ := hCw
  refine hK.mono ?_
  rintro K - ⟨hR1, εstar, hεstar, h⟩
  refine ⟨εstar, hεstar, fun ε hε0 hεs g lam a R₁ hS ϰ T S HS b hab hbR Ω _ P M hN h₀ hh U hU l hl hl4 q hq V hV => ?_⟩
  obtain ⟨hε, h⟩ := h ε hε0 hεs
  have ha : 1 ≤ a := hR1.trans hS.start
  have ha0 := one_pos.trans_le ha
  have HL : LawBounds ε g lam C Cl cl (Set.Icc a b) := (h g lam hS.param _ hS.weak (fun r hr t ht => ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hr.2⟩) fun r hr => hr.1).subset fun r hr => ⟨hS.start.trans hr.1, (lossSolution_mem hbR hr).2⟩
  have hP : IsProbabilityMeasure P := hN.gaussian.gaussian.isProbabilityMeasure
  obtain ⟨𝓕, M', k, w, A, heq, hX⟩ := exists_path_one hε ha hab HL hN hh hU hq hV
  have hϰ : ContinuousOn ϰ (Set.Icc a b) := HS.continuous_loss.mono fun r hr => lossSolution_mem hbR hr
  have hT := lossSolution_tame hε HS ha hbR (n₀ := l + 3) (by omega)
  obtain ⟨φ, hφ⟩ := exists_cutoffProfile
  have hcT (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 6) := (lossSolution_control hε HS ha hbR hφ h1 h2).1
  obtain ⟨c₀, hc₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_lossFactor ha0 hϰ hab)
  obtain ⟨κ, hκ, hQ⟩ := exists_flowKernel_decay ε ha0 hab 0
  have haa : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨i1, i2, i3, i4⟩ := transfer_formula hX ha0 hab hl hh hq (isCutSeq hφ) (hT.smul (continuousOn_lossFactor ha0 hϰ hab)) (by omega) (fun n h1 h2 => ⟨280, (hcT n h1 (by omega)).smul hc₀⟩) (lossSolution_rhs hε HS ha hbR HL hab hφ hl hl4) (by omega)
    (fun r hr h hh q hq => lossSolution_deriv HS ha hbR hr hl hh hq) (flowKernel_neg ε) (continuousOn_kernel ε ha0) (κ := κ) fun r hr y => by simpa using hQ r hr y
  obtain ⟨c, hc, hdec⟩ := hX.decay 400
  have hfull (r : ℝ) (hr : r ∈ Set.Icc a b) (ω : Ω) := fullForcing_loss hε ha hab HL HS hbR hr hl hl4 (hX.one_le r ω) (hX.grows r hr ω) (v := fun i => w i r ω) fun i x => (hdec r hr ω i x).1
  have hY (r : ℝ) (hr : r ∈ Set.Icc a b) : ∀ᵐ ω ∂P, jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) (U ω r) (fun i => V i ω r) + jetSeries (S r) (U ω r) (fun i => V i ω r) = (lossFactor ϰ r b)⁻¹ *
      fullForcing (flowKernel ε) (fun r l h q => lossFactor ϰ r b * T r l h q) (lossRhs ε g lam b ϰ T S) r (k r ω) ((latticeBackwardSystem ε g lam).drift (clampLength a b r) (k (clampLength a b r) ω)) (fun i => w i r ω)
        (fun i => (latticeBackwardSystem ε g lam).response (clampLength a b r) (k (clampLength a b r) ω) (w i (clampLength a b r) ω)) := by
    filter_upwards [heq] with ω hω
    obtain ⟨h1, h2⟩ := hω r hr
    rw [clampLength_eq hr, (hfull r hr ω).2, inv_mul_cancel_left₀ (lossFactor_pos ϰ r b).ne', h1]
    simp only [h2]
  have hYi (r : ℝ) (hr : r ∈ Set.Icc a b) : lossFactor ϰ r b * ∫ ω, (jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) (U ω r) (fun i => V i ω r) + jetSeries (S r) (U ω r) (fun i => V i ω r)) ∂P =
      ∫ ω, fullForcing (flowKernel ε) (fun r l h q => lossFactor ϰ r b * T r l h q) (lossRhs ε g lam b ϰ T S) r (k r ω) ((latticeBackwardSystem ε g lam).drift (clampLength a b r) (k (clampLength a b r) ω)) (fun i => w i r ω)
        (fun i => (latticeBackwardSystem ε g lam).response (clampLength a b r) (k (clampLength a b r) ω) (w i (clampLength a b r) ω)) ∂P := by
    rw [integral_congr_ae (hY r hr), integral_const_mul, mul_inv_cancel_left₀ (lossFactor_pos ϰ r b).ne']
  have hstart : ∀ᵐ ω ∂P, jetSeries (T a) (U ω a) (fun i => V i ω a) = (lossFactor ϰ a b)⁻¹ * jetSeries (fun l h q => lossFactor ϰ a b * T a l h q) (k a ω) fun i => w i a ω := by
    filter_upwards [heq] with ω hω
    obtain ⟨h1, h2⟩ := hω a haa
    rw [jetSeries_smul, inv_mul_cancel_left₀ (lossFactor_pos ϰ a b).ne', h1]
    simp only [h2]
  refine ⟨fun r hr => ?_, ⟨(i1.const_mul _).congr (hstart.mono fun ω h => h.symm), fun r hr => ((i2 r hr).const_mul _).congr ((hY r hr).mono fun ω h => h.symm), ?_, ?_⟩⟩
  · filter_upwards [heq] with ω hω
    obtain ⟨h1, h2⟩ := hω r hr
    rw [h1]
    simp only [h2]
    exact (hfull r hr ω).1
  · refine i3.congr fun r hr => ?_
    rw [Set.uIoc_of_le hab] at hr
    rw [hYi r (Set.Ioc_subset_Icc_self hr)]
  · have e1 : lossFactor ϰ b b * T b l h₀ q = T b l h₀ q := by rw [lossFactor_self, one_mul]
    rw [← e1, i4, integral_congr_ae hstart, integral_const_mul, mul_inv_cancel_left₀ (lossFactor_pos ϰ a b).ne']
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hab] at hr
    rw [hYi r hr]

end Phi44Eps.Proofs
