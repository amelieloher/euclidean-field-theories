module

public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.S12.OneLink.Level
import Phi44.Proofs.S12.OneLink.Tile
import Phi44.Proofs.S12.OneLink.Large
import Phi44.Proofs.S12.OneLink.Conditional
import Phi44.Proofs.S12.OneLink.Mult

/-!
# One-link bounds at the tuned masses

Specialize the mixture estimates to the tuned energies of Proposition 12.7.
The large-block choice absorbs the prefactor in paper line 4267.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs.Average

/-- The window, reduced to the admissibility and size conditions needed for coercivity. -/
private theorem tuned_mixture {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M j : ℕ)
    (hθ : 0 < D.θ) (hj : j < M) (hb3 : 3 ≤ D.b) {cst : AdmConstants} (hcst : cst.θ = D.θ)
    {K R ε ν r gm : ℝ} (hK : 0 ≤ K) (hε : K * Real.sqrt (2 * g) ≤ ε)
    (hw : InWindow D.b j (levelSide D.Q D.b M j) cst (schedAt D.b M D.θ j) K R g 0
      (flowEnergy D.b D.Q M (T.lam M) g j) ν r gm)
    (hbase : AdmBase cst D.b j (levelSide D.Q D.b M j) (K * Real.sqrt gm)
      (flowEnergy D.b D.Q M (T.lam M) g j) ν (schedAt D.b M D.θ j)) :
    IsMixture cst D.b j (D.b * levelSide D.Q D.b M (j + 1)) ε
      (stepEnergy D.b D.Q M (T.lam M) g j) := by
  let V := stepEnergy D.b D.Q M (T.lam M) g j
  let s := K * Real.sqrt gm
  have hs : s ≤ ε := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw.2.2.2.2.2.1) hK).trans hε
  obtain ⟨_, hsch⟩ := oneLink_sched_bounds hb3 hθ hj
  have hstep : IsStepAdmissible cst D.b j (levelSide D.Q D.b M j) s
      (flowEnergy D.b D.Q M (T.lam M) g j) :=
    ⟨hw.2.1, ν, _, by rw [hcst]; exact hsch, hbase⟩
  have hside := levelSide_succ D.Q D.b M j hj
  have hV : IsStepAdmissible cst D.b j (D.b * levelSide D.Q D.b M (j + 1)) s V := by
    rw [show V = transportEnergy hside (flowEnergy D.b D.Q M (T.lam M) g j) from stepEnergy_eq _ _ _ _ _ _ hj]
    exact (transportEnergy_iff hside (fun k H => ∀ [NeZero k], IsStepAdmissible cst D.b j k s H) _).1 hstep
  refine ⟨0, ?_⟩
  apply subset_convexHull ℝ
  simp only [Set.mem_ofPred_eq, add_zero]
  simpa only [add_zero, zero_dotProduct, sub_zero] using
    (IsMixtureComponent.shifted V s 0 0 hs hV)

private theorem link_rate {ζ κ C : ℝ} (h : 4 * κ < ζ) :
    ∀ᶠ b : ℕ in atTop, C * (b : ℝ) ^ (-ζ) ≤ (b : ℝ) ^ (-4 * κ) := by
  filter_upwards [oneLink_eventually_small (ζ - 4 * κ) C 1 (sub_pos.mpr h) zero_lt_one,
    eventually_ge_atTop (1 : ℕ)] with b hb hb₁
  have hp : (0 : ℝ) < b := Nat.cast_pos.mpr hb₁
  have hh := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le (-4 * κ))
  rw [mul_assoc, ← Real.rpow_add hp, one_mul] at hh
  rw [show -(ζ - 4 * κ) + -4 * κ = -ζ by ring] at hh
  exact hh

/-- Tuned block posteriors have the (S1) lower Hessian bound and their links
satisfy (e.onesite), with column sums at most the rate of Step 5. -/
public theorem tuned_link_columns (hT : TunedMass.Stmt) (hC : MixtureCoercivity.Stmt)
    (hB : TransferBounds.Stmt) :
    TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
    let Ch := depthChain D.b D.Q M (T.lam M) g
    ∀ (j : ℕ) (hj : j < M),
      let N := levelSide D.Q D.b M (j + 1)
      let V := Ch.stepEnergy j hj
      HasBoundedHigherDerivs V ∧
      (∀ s : TorusField N, HessianGE (c * ((D.b : ℝ) ^ 2)⁻¹) (conditionalPotential D.b V s)) ∧
      ∀ J : TorusField N → TorusField (D.b * N) → Matrix (TorusSite (D.b * N)) (TorusSite N) ℝ,
        IsLink D.b V J →
        ∃ K : TorusSite (D.b * N) → TorusSite N → ℝ≥0∞,
          (∀ s u y, eLpNorm (fun φ => J s φ u y) 2 (conditionalLaw D.b V s) ≤ K u y) ∧
          ∀ u, ∑ y, K u y ≤ ENNReal.ofReal ((D.b : ℝ) ^ (-4 * D.kap)) := by
  obtain ⟨c, hc, hco⟩ := hC
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := eventually_mem_nhdsWithin
  obtain ⟨c₀, ⟨hco, hbnd⟩, hc₀⟩ := ((hco.and hB).and pos).exists
  obtain ⟨ϱ, ⟨hco, hbnd⟩, ht⟩ := ((hco.and hbnd).and hT).exists
  obtain ⟨κ, ⟨hco, hbnd⟩, ht⟩ := ((hco.and hbnd).and ht).exists
  obtain ⟨δ, ⟨hco, hbnd⟩, ht⟩ := ((hco.and hbnd).and ht).exists
  obtain ⟨Λ, ⟨hco, hbnd⟩, ht⟩ := ((hco.and hbnd).and ht).exists
  obtain ⟨ζ, ⟨hco, hbnd⟩, hζ⟩ := ((hco.and hbnd).and pos).exists
  obtain ⟨ϱ', ⟨hco, C, hC, hbnd⟩, ht⟩ := ((hco.and hbnd).and ht).exists
  let L := Real.exp (2 * c₀) * coerciveExpMass c₀
  unfold TunedSetup.Eventually
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ζ / 4 by positivity)] with kap hkap
  have hkap' : 4 * kap < ζ := by linarith only [hkap.2]
  filter_upwards [hco, hbnd, ht, eventually_ge_atTop 3, link_rate (C := C * L) hkap'] with
    b hco hbnd ht hb3 hrate
  intro hb hodd
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨ε, ⟨hco, hbnd⟩, hε⟩ := ((hco.and hbnd).and pos).exists
  filter_upwards [ht hodd, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ ht hθ
  obtain ⟨Λ', ht⟩ := ht.exists
  obtain ⟨ς, ht⟩ := ht.exists
  intro Q hQ hratio
  let : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨K, ht, hK⟩ := ((ht Q hratio).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨_, _, R, _, ht⟩ := ht
  filter_upwards [ht] with Cbar ht
  filter_upwards [ht] with K' ht
  refine ⟨c, hc, ?_⟩
  filter_upwards [ht, oneLink_eventually_small_g K ε hε] with g ht hsmall
  intro T M hM Ch j hj N V
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', hb, hQ⟩
  let s := Stop.last b θ M hM hb3 hodd hθ.1
  obtain ⟨α, β, hα, hβ, hU, hAll⟩ := (ht M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, r, gm, hFC⟩ := hU.exists_isFlowCoords
  obtain ⟨hw, -, -, -, hbase⟩ := hAll ν r gm hFC
  have hmix : IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b j (b * N) ε V := by
    change IsMixture _ b j (b * N) ε ((depthChain b Q M (T.lam M) g).stepEnergy j hj)
    rw [oneLink_chain_step b Q M (T.lam M) g j hj]
    exact tuned_mixture (D := D) T M j hθ.1 hj hb3
      (cst := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩) rfl hK hsmall
      ((hw j hj.le).2.2.2 (T.lam M) ⟨hα, hβ⟩) (hbase j hj.le).1
  have hN : Even N := hratio.2.2.1.mul_right _
  obtain ⟨hV, hCo⟩ := hco θ hθ Λ' ς hodd N hN j V hmix
  have hcV := oneLink_hessianGE_cond (b := b) (N' := N) (V := V) hV.contDiff c le_rfl hc.le
    (by simpa only [Pi.one_apply, one_mul, div_one] using
      hCo 1 (oneLink_isMultiplier_one b hc₀.le hζ.le))
  refine ⟨hV, hcV, fun J hJ => ?_⟩
  let f (u : TorusSite (b * N)) (y : TorusSite N) : ℝ :=
    Real.exp (-(c₀ / b) * torusDist u (scaleSite b y))
  let Cb := C * (b : ℝ) ^ (-ζ)
  have hCb : 0 ≤ Cb := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨fun u y => ENNReal.ofReal (Cb * f u y), ?_, fun u => ?_⟩
  · intro s u y
    have hh := (hbnd θ hθ Λ' ς hodd N hN j V hmix s).2.1 (J s) (hJ s) u y
    have hex : -(c₀ / (b : ℝ)) * torusDist u (scaleSite b y) = -c₀ * torusDist u (scaleSite b y) / b := by ring
    simpa only [Cb, f, hex] using hh
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg hCb (Real.exp_pos _).le), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Cb * L := mul_le_mul_of_nonneg_left (oneLink_sum_coarse_le hc₀ u) hCb
      _ = C * L * (b : ℝ) ^ (-ζ) := by dsimp only [Cb]; ring
      _ ≤ _ := hrate

end Phi44.Proofs.Average
