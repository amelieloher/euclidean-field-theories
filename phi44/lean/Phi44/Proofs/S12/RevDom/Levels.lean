module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsTransferMatrixSmoothInParameters
import Phi44.Proofs.S12.OneLink.Conditional
import Phi44.Proofs.S12.OneLink.Large
import Phi44.Proofs.S12.OneLink.Mult
import Phi44.Proofs.S12.OneLink.Param
import Phi44.Proofs.S12.OneLink.Level

/-!
# Measurability of the links between observation levels

The tuned-mass window puts each conditional potential in the class of
strongly convex smooth tilts, as in paper lines 1235–1238 and 3910.
-/

open Filter MeasureTheory
open scoped Topology ContDiff

namespace Phi44.Proofs.RevDom

/-- Eventual propositions about the same setup can be combined pointwise. -/
public theorem setup_mono {P Q : TunedSetup → Prop}
    (h : TunedSetup.Eventually P) (hPQ : ∀ D, P D → Q D) :
    TunedSetup.Eventually Q := by
  filter_upwards [h] with kap hk
  filter_upwards [hk] with b hb
  intro hb0 hodd
  filter_upwards [hb hb0 hodd] with θ hθ
  intro q hq hratio
  filter_upwards [hθ q hq hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  exact hPQ _ hK'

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

/-- Joint measurability on the transported side of each link with a positive earlier level. -/
public theorem measurable_levels (hTune : TunedMass.Stmt) (hD : FlowDomain.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J → ∀ j (_hj : j < M) u v,
        Measurable (fun p : TorusField (Ch.extSide (j + 1 + 1)) × TorusField (Ch.extSide (j + 1)) =>
          J (j + 1) p.1 p.2 u v) := by
  obtain ⟨c, hc, hco⟩ := mixtureCoercivity
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := eventually_mem_nhdsWithin
  obtain ⟨c₀, hco, hc₀⟩ := (hco.and pos).exists
  obtain ⟨ϱ, hco, ht⟩ := (hco.and hTune).exists
  obtain ⟨κ, hco, ht⟩ := (hco.and ht).exists
  obtain ⟨δ, hco, ht⟩ := (hco.and ht).exists
  obtain ⟨Λ, hco, ht⟩ := (hco.and ht).exists
  obtain ⟨ζ, hco, hζ⟩ := (hco.and pos).exists
  obtain ⟨ϱ', hco, ht⟩ := (hco.and ht).exists
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hco, ht, eventually_ge_atTop 3] with b hco ht hb3
  intro hb hodd
  have : NeZero b := ⟨hb.ne'⟩
  obtain ⟨ε, hco, hε⟩ := (hco.and pos).exists
  filter_upwards [ht hodd, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ ht hθ
  obtain ⟨Λ', ht⟩ := ht.exists
  obtain ⟨ς, ht⟩ := ht.exists
  intro Q hQ hratio
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨K, ht, hK⟩ := ((ht Q hratio).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨_, _, R, _, ht⟩ := ht
  filter_upwards [ht] with Cbar ht
  filter_upwards [ht] with K' ht
  filter_upwards [ht, pos, oneLink_eventually_small_g K ε hε] with g ht hg hsmall
  intro T M hM Ch J hJ j hj u v
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', hb, hQ⟩
  let s := Stop.last b θ M hM hb3 hodd hθ.1
  obtain ⟨α, β, hα, hβ, hU, hAll⟩ := (ht M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, r, gm, hFC⟩ := hU.exists_isFlowCoords
  obtain ⟨hw, -, -, -, hbase⟩ := hAll ν r gm hFC
  have hmix := tuned_mixture (D := D) T M j hθ.1 hj hb3
    (cst := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩) rfl hK hsmall
    ((hw j hj.le).2.2.2 (T.lam M) ⟨hα, hβ⟩) (hbase j hj.le).1
  let N := levelSide Q b M (j + 1)
  let V := stepEnergy b Q M (T.lam M) g j
  obtain ⟨hV, hCo⟩ := hco θ hθ Λ' ς hodd N (hratio.2.2.1.mul_right _) j V hmix
  let Jl : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ :=
    fun z x => Matrix.of fun u' v' => J (j + 1) z (castField (Ch.side_step j hj).symm x)
      (castSite (Ch.side_step j hj).symm u') v'
  have hJl : IsLink b V Jl := by
    have hh := hJ.2 j hj
    rw [oneLink_chain_step b Q M (T.lam M) g j hj] at hh
    exact hh
  have hc' : 0 < c * ((b : ℝ) ^ 2)⁻¹ := by positivity
  have hcV := oneLink_hessianGE_cond hV.contDiff c le_rfl hc.le
    (by simpa only [Pi.one_apply, one_mul, div_one] using
      hCo 1 (oneLink_isMultiplier_one b hc₀.le hζ.le))
  have hdV : ∀ z, HasGibbsDensity (conditionalPotential b V z) :=
    (stepDomain_iff_hasGibbsDensity b V).mp ((hD b Q M _ g hg).2.2.2 j hj)
  have hs := (oneLink_joint_smooth transferMatrixSmoothInParameters hV hc' hcV hdV hJl
    (castSite (Ch.side_step j hj) u) v).1.continuous
  have continuous_cast {n m : ℕ} (a : n = m) : Continuous (castField a : TorusField n → TorusField m) := by
    subst m
    exact continuous_id
  have fcast {n m : ℕ} (a : n = m) (x : TorusField n) : castField a.symm (castField a x) = x := by
    subst m; rfl
  have scast {n m : ℕ} (a : n = m) (x : TorusSite n) : castSite a.symm (castSite a x) = x := by
    subst m; rfl
  change Measurable (fun p : TorusField N × TorusField (Ch.extSide (j + 1)) => J (j + 1) p.1 p.2 u v)
  have he (p : TorusField N × TorusField (Ch.extSide (j + 1))) :
      Jl p.1 (castField (Ch.side_step j hj) p.2) (castSite (Ch.side_step j hj) u) v =
        J (j + 1) p.1 p.2 u v := by
    change J (j + 1) p.1 (castField (Ch.side_step j hj).symm (castField (Ch.side_step j hj) p.2))
      (castSite (Ch.side_step j hj).symm (castSite (Ch.side_step j hj) u)) v = _
    exact congrArg₂ (fun x u => J (j + 1) p.1 x u v)
      (fcast (Ch.side_step j hj) p.2) (scast (Ch.side_step j hj) u)
  simp_rw [← he]
  exact hs.measurable.comp
    (measurable_fst.prodMk ((continuous_cast (Ch.side_step j hj)).measurable.comp measurable_snd))

end Phi44.Proofs.RevDom
