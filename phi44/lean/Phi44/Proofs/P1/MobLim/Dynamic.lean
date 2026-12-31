module

public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
import Phi44.Proofs.P1.MobLim.Momentum
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Bounds and convergence of the critical mobility symbol

The zero-mode limit in Step 2 of Theorem E (paper lines 5042–5048)
comes from Theorem 13.11. The hypotheses fix the setup and error constants
before the upper bound on the bare coupling.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.MobLim

private theorem depthRatio_exists (b : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ Q : ℕ, ∃ _ : 0 < Q, IsDepthRatio b θ Q := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  have hnR : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnN : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith only [hnR])
  refine ⟨2 * n, by omega, hθ, by omega, ⟨n, by omega⟩, ?_⟩
  push_cast
  have hratio := (le_max_right (1 : ℝ) ((b : ℝ) ^ 2 / θ)).trans_lt hn
  have hsq : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by positivity
  nlinarith only [hratio, hsq, hnR]

private theorem setup_and {P Q : TunedSetup → Prop}
    (hP : TunedSetup.Eventually P) (hQ : TunedSetup.Eventually Q) :
    TunedSetup.Eventually fun D => P D ∧ Q D := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hP, hQ] with k hkP hkQ
  filter_upwards [hkP, hkQ] with b hbP hbQ
  intro hb ho
  filter_upwards [hbP hb ho, hbQ hb ho] with θ hθP hθQ
  intro Q hQ hratio
  filter_upwards [hθP Q hQ hratio, hθQ Q hQ hratio] with C hCP hCQ
  exact hCP.and hCQ

private theorem exists_setup {P : TunedSetup → Prop} (hP : TunedSetup.Eventually P) :
    ∃ D : TunedSetup, 0 < D.kap ∧ 1 < D.b ∧ P D := by
  unfold TunedSetup.Eventually at hP
  obtain ⟨k, hk, hkP⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and hP).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 hkP
  let b := 2 * (N + 1) + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hb' : N ≤ b := by dsimp [b]; omega
  obtain ⟨θ, hθ, hθP⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (hN b hb' hb (odd_two_mul_add_one (N + 1)))).exists
  obtain ⟨Q, hQ, hratio⟩ := depthRatio_exists b hθ
  obtain ⟨C, hC⟩ := (hθP Q hQ hratio).exists
  obtain ⟨K, hK⟩ := hC.exists
  exact ⟨⟨k, b, θ, Q, C, K, hb, hQ⟩, hk, by dsimp [b]; omega, hK⟩

/-- At zero momentum the scaled symbol is exactly the zero-mode α, because the
infinite-length symbol vanishes there. -/
public theorem scaled_symbol_zero_eq_alpha {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → Ω → Field} {P : Measure Ω} {R : ℝ}
    (hreal : (dynSymbol φ P R 0).im = 0) (hinfty : symbolAtInfinity φ P 0 = 0) :
    (R : ℂ) ^ 2 * dynSymbol φ P R 0 = (alphaSymbol φ P R 0 : ℂ) := by
  have he : dynSymbol φ P R 0 = ((dynSymbol φ P R 0).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hreal
  rw [alphaSymbol, hinfty, sub_zero, Complex.ofReal_mul, Complex.ofReal_pow]
  exact congrArg ((R : ℂ) ^ 2 * ·) he

/-- D8 certificates, the bound over all momenta, and the zero-mode convergence
with the dynamical value of the inverse mobility. -/
public theorem dynamic_mobility
    (h1 : CriticalPoint.Stmt) (h2 : FlowStiffnessEq.Stmt) (h3 : CriticalFlow.Stmt)
    (h4 : TunedFlowExists.Stmt) (h9 : InfiniteVolume.Stmt) (h10 : Analyticity.Stmt)
    (h11 : SmallMomenta.Stmt) (h12 : Mobility.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
      CriticalObjectsWellDefined g ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
        (∀ R : ℝ, 0 < R → SymbolWellDefined φ P R) ∧
        (1 ≤ dynInverseMobility φ P) ∧
        (∀ p ∈ brillouinZone, ∀ R : ℝ, 0 < R → alphaSymbol φ P R p ≤ dynInverseMobility φ P) ∧
        Tendsto (fun R : ℝ => (R : ℂ) ^ 2 * dynSymbol φ P R 0) atTop (𝓝 (dynInverseMobility φ P : ℂ)) := by
  obtain ⟨D, hκ, hb, hstiff, hflow, hexists, hlimits, hbounds, hmom, hmob, hexp⟩ :=
    exists_setup (setup_and h2 (setup_and h3 (setup_and h4 (setup_and h9.1
      (setup_and h9.2 (setup_and h11 (setup_and h12.1 h12.2)))))))
  obtain ⟨c, hc, Cg, hCg, hflow⟩ := hflow
  obtain ⟨Cw, hCw, hbounds⟩ := hbounds
  obtain ⟨Cm, hCm, hmom⟩ := hmom
  obtain ⟨_C, _hC, hmob⟩ := hmob
  obtain ⟨_, _, hsym⟩ := h10
  obtain ⟨g₁, hg₁, _, _, _, _, hcrit⟩ := h1
  let d := Real.log (4 / 3) / (16 * Real.pi ^ 2)
  have hd : 0 < d := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hexp := hexp d hd
  have halpha := alpha_le_inverseMobility D hb hκ hCw hCm hc hCg
  have hparams := hstiff.and (hflow.and (hexists.and (hlimits.and (hbounds.and
    (hmom.and (hmob.and (hexp.and (hsym.and halpha))))))))
  obtain ⟨δ, hδ, hwin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hparams
  refine ⟨min δ g₁, lt_min hδ hg₁, fun g hg => ?_⟩
  obtain ⟨hstiff, hflow, ⟨T⟩, hlimits, hbounds, hmom, hmob, hexp, hsym, halpha⟩ :=
    hwin ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hspec, hfree, hgreen, _, _, _, hχ, _⟩ :=
    hcrit g hg.1 (hg.2.trans_le (min_le_right _ _)).le
  refine ⟨⟨hspec, hfree, hχ, hstiff.2.1.1, hstiff.2.1.2, hgreen⟩,
    fun Ω _ P _ ξ φ hφ => ?_⟩
  obtain ⟨_, hre, _, _, _, _, hinfty⟩ := hlimits T Ω P ξ φ hφ
  have hw := hbounds T Ω P ξ φ hφ
  have hgflow := (hflow.2 T).2.2.1
  obtain ⟨_, hlim, _⟩ := hmob T Ω P ξ φ hφ
  have hband (m : ℕ) : D.ell m ∈ Set.Icc (D.ell m) (D.ell (m + 1)) := by
    refine ⟨le_rfl, ?_⟩
    exact pow_le_pow_right₀ (by exact_mod_cast hb.le) (Nat.le_succ m)
  have hzero (m : ℕ) : d * T.critG m ≤ dynInverseMobility φ P - alphaSymbol φ P (D.ell m) 0 := by
    have hz := (abs_le.mp (hexp T Ω P ξ φ hφ m (D.ell m) (hband m))).1
    have hcoef : Real.log (4 / 3) / (8 * Real.pi ^ 2) = 2 * d := by
      unfold d
      ring
    rw [hcoef] at hz
    linarith only [hz]
  obtain ⟨hpos, hup⟩ :=
    halpha T (fun m => ⟨(hgflow m).1, (hgflow m).2.1⟩) Ω P φ
      (fun p hp R R' hR' hRR' => by
        obtain ⟨_, _, hmono, hi, h₁, h₂⟩ := (hw p hp).1 R R' hR' hRR'
        exact ⟨hmono, hi, h₁, h₂⟩)
      (fun p hp => (hw p hp).2.2)
      (fun m p hp => hmom T Ω P ξ φ hφ m (D.ell m) (hband m) p hp)
      hzero hlim
  refine ⟨fun R hR => (hsym Ω P ξ φ hφ R hR).1, hpos, hup, ?_⟩
  have hcast := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
  apply hcast.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact (scaled_symbol_zero_eq_alpha
    (hre 0 R (zero_lt_one.trans_le hR)).2.2.2.1 hinfty).symm

end Phi44.Proofs.MobLim
