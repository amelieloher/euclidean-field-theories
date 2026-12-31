module

public import Phi44Eps.Statements.S9.Transfer
public import Phi44Eps.Proofs.S9.LinearLoss.JetValues
import Phi44Eps.Proofs.S9.BackwardPath.Main
import Phi44Eps.Proofs.S9.PathPosed.Main
import Phi44Eps.Proofs.S9.PathPosed.Noise
import Phi44Eps.Proofs.S9.Transfer.OneLaw
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The transfer formula and path in situation (b)

Paper `paper/phi44eps.tex`, lines 3183–3211. Restrict a loss solution to
any subinterval and apply the formula with the tangent representation and
the amplitude moments of Lemma 9.11.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearLoss

variable {ε : ℝ} {g : ℝ≥0∞} {lam R₀ R' R : ℝ} {R₁ : ℝ≥0∞}
variable {κ : ℝ → ℝ} {T S : ℝ → SourceJet}

/-- The assumptions of the loss equation can be restricted to a later start. -/
theorem restrict_lossSolution (H : IsLossSolution ε g lam R₀ R₁ κ T S)
    (hr : R₀ ≤ R') : IsLossSolution ε g lam R' R₁ κ T S where
  continuous_loss := H.continuous_loss.mono (fun _ hu => ⟨hr.trans hu.1, hu.2⟩)
  loss u hu h := H.loss u (hr.trans hu) h
  jet u hu h := H.jet u (hr.trans hu) h
  isLocal u hu h := H.isLocal u (hr.trans hu) h
  bounded l hl b hb := by
    obtain ⟨M, hM⟩ := H.bounded l hl b hb
    exact ⟨M, fun u hu => hM u ⟨hr.trans hu.1, hu.2⟩⟩
  continuous l hl h hh q hq := (H.continuous l hl h hh q hq).mono
    (fun _ hu => ⟨hr.trans hu.1, hu.2⟩)
  equation l hl h hh q hq u hu hu1 := H.equation l hl h hh q hq u (hr.trans_lt hu) hu1

private theorem isLinear_of_source {h : Field} (hh : IsSource h) :
    (latticeBackwardSystem ε g lam).IsLinear h := by
  obtain ⟨a, ha⟩ := hh
  exact ⟨a, fun x => by simpa [HasGrowth, latticeBackwardSystem, siteNorm] using ha x⟩

private theorem unitTest_source {p : Space} {t : Space → ℝ} (ht : IsUnitTest p t) :
    IsC2Source t := ⟨ht.contDiff, 1, fun k hk i z => (ht.bound k hk i z).trans (by linarith [norm_nonneg z])⟩

/-- The transfer identity, with the path estimates expressed in units of `r`.
The state and tangent remain lattice functions. -/
@[expose] def HasLossTransfer (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (κ : ℝ → ℝ)
    (T S : ℝ → SourceJet) (c B : ℝ) (D : ℕ → ℝ) (R' R : ℝ) : Prop :=
  ∀ f, IsC2Source f → ∀ l, 1 ≤ l → l ≤ 4 → ∀ (p : Fin l → Space)
    (t : Fin l → Space → ℝ), (∀ i, IsUnitTest (p i) (t i)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (U : Ω → ℝ → Field) (V : Ω → ℝ → Fin l → Field),
      IsTransfer R' R κ P (jetForm ε R (T R) l f t)
        (fun ω => jetSeries (T R') (U ω R') (V ω R'))
        (fun r ω => jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) (U ω r) (V ω r) +
          jetSeries (S r) (U ω r) (V ω r)) ∧
      ∀ r ∈ Set.Icc R' R, ∃ F : Ω → Space → ℝ,
        (∀ᵐ ω ∂P, U ω r = unitSource ε r (F ω) ∧ IsC2Source (F ω) ∧
          ∃ q : Fin l → Space → Space → ℝ, (∀ i b, IsUnitTest b (q i b)) ∧
          (∀ i, Measurable (Function.uncurry (q i))) ∧
          V ω r = latticeDirection ε r (pathWeight (B * (r / R) ^ pathExponent ε) c (r / R) p) q) ∧
        ∀ i b, HasAmplitudeMoment P (fun ω => c2Amplitude (F ω) b) (40 * l)
          (D (40 * l) * (1 + (r / R) ^ pathExponent ε * c2Amplitude f (p i) *
            (1 + ‖(r / R) • b - p i‖)) ^ (40 * l))

/-- The two statements `BackwardPath` and `SourceTransfer.partLoss`
provide the estimates for every subinterval with the same constants. -/
theorem exists_hasLossTransfer : ∀ᶠ Cw : ℝ in atTop,
    ∃ c > (0 : ℝ), ∃ (B : ℝ) (D : ℕ → ℝ), ForStaticConstants Cw fun K =>
    ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam R₀ : ℝ) (R₁ : ℝ≥0∞), IsOneLawSituation K ε g lam R₀ R₁ →
    ∀ (κ : ℝ → ℝ) (T S : ℝ → SourceJet), IsLossSolution ε g lam R₀ R₁ κ T S →
    1 ≤ R₀ → ∀ R' R : ℝ, R₀ ≤ R' → R' ≤ R → ENNReal.ofReal R < R₁ →
      HasLossTransfer ε g lam κ T S c B D R' R := by
  filter_upwards [sourceTransferLoss, backwardPath] with Cw k1 ⟨c, hc, B, D, k2⟩
  refine ⟨c, hc, B, D, (k1.and k2).mono ?_⟩
  rintro K - ⟨⟨ε₁, hε₁, k1⟩, ε₂, hε₂, k2⟩
  refine ⟨min (min ε₁ ε₂) (1 / 5), by positivity, ?_⟩
  intro ε h0 hε g lam R₀ R₁ H κ T S HS hR₀ R' R hR' hR hRR f hf l hl hl4 p t ht
  have hε1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0, (hε.trans_le (min_le_right _ _)).le⟩
  have hR'1 := hR₀.trans hR'
  have hR1 := hR'1.trans hR
  have hR'0 := one_pos.trans_le hR'1
  have hR0 := one_pos.trans_le hR1
  have H' : IsOneLawSituation K ε g lam R' R₁ := ⟨H.param, H.start.trans hR', H.weak⟩
  have hchi (u : ℝ) (hu : u ∈ Set.Icc R' R) : cutSusceptibility ε g lam u < ⊤ :=
    (H.weak _ ⟨H'.start.trans hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans_lt hRR⟩).chi_lt_top
  obtain ⟨Ω, mΩ, P, M, hM⟩ := (backwardNoiseExists ε hε5 R' R hR'0 hR).2 g lam
  have hwell := (backwardPathWellPosed ε hε5 R' R hR'0 hR).2 g lam H.param hchi
  have hbd := (k2 ε h0 hε2).2 g lam R' R₁ H' R hR hRR
  have hfs := Transfer.isSource_unitSource (ε := ε) hR1 hf
  have hts (i : Fin l) := Transfer.isSource_unitSource (ε := ε) hR1 (unitTest_source (ht i))
  choose! Φ hΦ using hwell
  let U : Ω → ℝ → Field := fun ω => Φ (M ω) (unitSource ε R f)
  have hU : ∀ᵐ ω ∂P, (latticeBackwardSystem ε g lam).IsPath R' R (M ω) (unitSource ε R f) (U ω) :=
    hM.tame.mono fun ω hω => (hΦ _ hω _ (isLinear_of_source hfs)).1
  have hex (i : Fin l) (ω : Ω) : ∃ W : ℝ → Field,
      (latticeBackwardSystem ε g lam).IsTame R' R (M ω) →
      (latticeBackwardSystem ε g lam).IsTangent R' R (U ω) (unitSource ε R (t i)) W := by
    by_cases hω : (latticeBackwardSystem ε g lam).IsTame R' R (M ω)
    · obtain ⟨W, hW, -⟩ := (hΦ _ hω _ (isLinear_of_source hfs)).2.2 _ (isLinear_of_source (hts i))
      exact ⟨W, fun _ => hW⟩
    · exact ⟨0, fun h => absurd h hω⟩
  choose W hW using hex
  have hT := (k1 ε h0 hε1 g lam R' R₁ H' κ T S (restrict_lossSolution HS hR') R hR hRR Ω P M hM _ hfs U hU l hl hl4
    (fun i => unitSource ε R (t i)) (fun i => Transfer.finite_unitSource hR0 (KernelNorm.unitTest_compact (ht i))) W
    (fun i => hM.tame.mono fun ω hω => hW i ω hω)).2
  refine ⟨Ω, mΩ, P, U, fun ω r i => W i ω r, hT, fun r hr => ?_⟩
  obtain ⟨F, hF1, hF2⟩ := hbd.size Ω P M hM f hf U hU r hr
  refine ⟨F, ?_, fun i b => hF2 (40 * l) (p i) b (by omega)⟩
  filter_upwards [hF1, hM.tame, hU] with ω h2 h3 h4
  have h5 (i : Fin l) := hbd.tangent _ h3 _ (isLinear_of_source hfs) _ h4 (p i) (t i) (ht i) _ (hW i ω h3) r hr
  choose q hq1 hq2 hq3 using h5
  refine ⟨h2.2, h2.1, q, hq1, hq2, ?_⟩
  funext i x
  rw [hq3 i x]
  simp only [latticeDirection, pathWeight]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact (mul_assoc _ _ _).symm

end Phi44Eps.Proofs.LinearLoss
