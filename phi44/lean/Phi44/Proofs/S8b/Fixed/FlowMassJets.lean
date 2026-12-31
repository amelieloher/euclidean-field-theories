module

public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Defs.S8b.Flow
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.S8a.Cumbd.Factors
import Phi44.Proofs.S8a.Cumbd.Differentiation
import Phi44.Proofs.S7b.Cumul.Rates
import Phi44.Proofs.S7b.Ord5.Setup
import Phi44.Proofs.S8b.Fixed.EntryMassJets
import Phi44.Proofs.S8b.Fixed.LocalizedCumulants
import Phi44.Proofs.S8b.Fixed.StepMassJets
import Phi44.Proofs.S8b.FlowDiff.Laplace
import Phi44.Proofs.S8b.Zstep.FlowTransport
import Phi44.Proofs.S8b.Zstep.Interpolation
import Mathlib.Order.Filter.Finite

/-! The depth-uniform localized mass derivatives along a window at
every fixed level, paper lines 2413–2417. -/

open Filter Finset MeasureTheory Set
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Fixed

private theorem fderiv_zero_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hd : Differentiable ℝ F) (he : ∀ x, F (-x) = F x) : fderiv ℝ F 0 = 0 := by
  ext v
  have ha := (hd (-0)).hasFDerivAt.comp (0 : E) (hasFDerivAt_id (0 : E)).neg
  have hf : F ∘ (Neg.neg : E → E) = F := funext he
  rw [hf] at ha
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) (ha.unique (hd 0).hasFDerivAt)
  simp only [neg_zero, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at hv
  simp only [zero_apply]
  linarith only [hv]

private theorem hessian_add_const {X : Type} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ}
    (hW : ContDiff ℝ 2 W) {c : ℝ} (hH : HessianGE c W) (a : ℝ) :
    HessianGE c (fun x => W x + a) := by
  have hp (i : X) : sitePartial i (fun x => W x + a) = sitePartial i W := by
    funext x
    have hc : fderiv ℝ (fun _ : X → ℝ => a) x = 0 := congrFun (fderiv_const a) x
    rw [sitePartial, fderiv_fun_add (hW.differentiable (by simp) x) (differentiableAt_const a),
      hc, add_zero]
    rfl
  intro x v
  simpa only [hp] using hH x v

private theorem mass_jet_transport {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N')
    {r B : ℝ} {k : ℕ} {F : ℝ → TorusField N → ℝ} {a : ℝ}
    (h₁ : DerivBound r k (fun φ => deriv (fun l => F l φ) a) B)
    (h₂ : DerivBound r k (fun φ => deriv (fun l => deriv (fun u => F u φ) l) a) B) :
    DerivBound r k (fun φ => deriv (fun l => transportEnergy e (F l) φ) a) B ∧
    DerivBound r k (fun φ => deriv (fun l => deriv (fun u => transportEnergy e (F u) φ) l) a) B := by
  subst N'
  exact ⟨h₁, h₂⟩

private theorem jet_enlarge {N : ℕ} [NeZero N] {ρ B C : ℝ} {k : ℕ}
    {F : TorusField N → ℝ} (h : DerivBound ρ k F B) (hBC : B ≤ C) :
    DerivBound ρ k F C :=
  fun φ ys => (h φ ys).trans (mul_le_mul_of_nonneg_right hBC (Cumbd.envelope_nonneg _ _ _))

/-- The window hypotheses suffice for the induction uniformly in the torus
depth. The constants for the localized jets may grow with the level. -/
public theorem flow_mass_jet_bounds
    (hI : InterpolatedStep.Stmt) (hLarge : CumulantBounds.LargeBase.Stmt)
    (hd : JointCumulant.DerivCoarse.Stmt) (hmean : TiltedMean.hasDerivWithinAt_family.Stmt)
    (hfam : JointCumulant.hasDerivWithinAt_family.Stmt) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
    ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ K > (0 : ℝ), ∀ W > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ i : ℕ,
    ∃ B ≥ 0, ∀ (M : ℕ) (s : Stop b θ M), i ≤ s.n →
      ∀ (a z : ℝ) (ν r gm : ℕ → ℝ → ℝ), Ioo a z ⊆ Ioo (-1 : ℝ) 1 →
      (∀ m < i, ∀ l ∈ Ioo a z,
        InWindow b m (levelSide Q b M m) ⟨ϱ, ρ, κ * δ, δ, Λ, Λ', ς, θ⟩
          (s.sched m) K W g 0 (flowEnergy b Q M l g m) (ν m l) (r m l) (gm m l)) →
      ∀ l ∈ Ioo a z, ∀ k, 1 ≤ k → k ≤ 5 →
        DerivBound ρ k (fun φ => deriv (fun u => flowEnergy b Q M u g i φ) l) B ∧
        DerivBound ρ k (fun φ => deriv (fun u => deriv (fun v => flowEnergy b Q M v g i φ) u) l) B := by
  classical
  have hs := firstObservationPosteriorSite
  obtain ⟨c, hc, hco⟩ := mixtureCoercivity
  unfold CumulantBounds.LargeBase.Stmt at hLarge
  unfold InterpolatedStep.Stmt at hI
  obtain ⟨c₀, ⟨hLarge, hco⟩, hc₀⟩ :=
    ((hLarge.and hco).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  filter_upwards [hLarge, hco, hI] with ϱ hLarge hco hI
  filter_upwards [hLarge, hco, hI] with κ hLarge hco hI
  filter_upwards [hLarge, hco, hI] with δ hLarge hco hI
  filter_upwards [hLarge, hco, hI] with Λ hLarge hco hI
  obtain ⟨ζ, hco, hζ⟩ := (hco.and (show ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < ζ from self_mem_nhdsWithin)).exists
  have hρcut : 0 < min 1 (c₀ / 168) := lt_min zero_lt_one (div_pos hc₀.1 (by norm_num))
  filter_upwards [hLarge, hco, hI, Ioo_mem_nhdsGT hρcut] with ρ hLarge hco hI hρ
  obtain ⟨εcut, hεcut, hLarge⟩ := hLarge
  have hρ1 : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ.1, hρ.2.le.trans (min_le_left _ _)⟩
  have hbCases := Filter.eventually_all.mpr fun i : Fin 6 =>
    Filter.eventually_all.mpr fun j : Fin 5 =>
      hLarge (i.val + 2) (j.val + 1) (by omega) (by omega) 1 le_rfl ρ hρ1
  filter_upwards [hbCases, hco, hI, eventually_ge_atTop (3 : ℕ)] with b hbCases hco hI hb
  intro _ ho
  choose D hD hCumul using hbCases
  let L : ℝ := ∑ i, ∑ j, D i j
  have hDL (i : Fin 6) (j : Fin 5) : D i j ≤ L := by
    exact (single_le_sum (fun j _ => (hD i j).le) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, D i j) (fun i _ => sum_nonneg fun j _ => (hD i j).le) (mem_univ i))
  have hL : 0 ≤ L := (hD 0 0).le.trans (hDL 0 0)
  obtain ⟨ε, hco, hε⟩ := (hco.and (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin)).exists
  let ε₁ := min ε (εcut b)
  have he₁ : 0 < ε₁ := lt_min hε (hεcut b)
  filter_upwards [hI ho, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ hI hθ
  have hθ' : θ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hθ.1, hθ.2.le⟩
  filter_upwards [hI] with Λ' hI
  filter_upwards [hI] with ς hI
  intro Q _ hQ K hK W hW
  let g₀ := min 1 ((ε₁ / K) ^ 2 / 2)
  have hg₀ : 0 < g₀ := lt_min zero_lt_one (by positivity)
  filter_upwards [hI Q hQ K hK 1 le_rfl W hW, Ioo_mem_nhdsGT hg₀] with g hI hg
  have hg₁ : g ≤ 1 := hg.2.le.trans (min_le_left _ _)
  intro i
  induction i with
  | zero =>
    have hbase (j : Fin 5) := entry_mass_jets hs hfam (j.val + 1) (by omega)
    choose B hB hbase using hbase
    refine ⟨∑ j, B j, sum_nonneg (fun j _ => hB j), ?_⟩
    intro M s hi a z ν r gm hsub hw l hl k hk hk'
    let j : Fin 5 := ⟨k - 1, by omega⟩
    have hj : j.val + 1 = k := by dsimp [j]; omega
    have ha := hbase j (N := levelSide Q b M 0) (hsub hl) hg.1 hg₁ ρ
    rw [hj] at ha
    exact ⟨jet_enlarge ha.1 (single_le_sum (fun j _ => hB j) (mem_univ j)),
      jet_enlarge ha.2 (single_le_sum (fun j _ => hB j) (mem_univ j))⟩
  | succ i ih =>
    obtain ⟨B, hB, hprev⟩ := ih
    refine ⟨L * (B + B ^ 2), by positivity, ?_⟩
    intro M s hi a z ν r gm hsub hw l hl k hk hk'
    let N := levelSide Q b M (i + 1)
    let H (u : ℝ) := stepEnergy b Q M u g i
    have hN : Even N := hQ.2.2.1.mul_right _
    have hiM : i + 1 ≤ M := hi.trans s.n_le
    have hmod (u : ℝ) (hu : u ∈ Ioo a z) := (hI M s i (by omega) (H u) (ν i u) (r i u)
      (gm i u) 0 le_rfl (by
        have hh := (hw i (Nat.lt_succ_self i) u hu).2.2.2.2.1
        simpa only [one_mul] using hh.le)
      ((zstep_window_flow hiM).mpr (hw i (Nat.lt_succ_self i) u hu))).2.1.2
    have hsmall (u : ℝ) (hu : u ∈ Ioo a z) : K * Real.sqrt (gm i u) ≤ ε₁ := by
      have hh := (hw i (Nat.lt_succ_self i) u hu).2.2.2.2.2.1
      have hg' := hg.2.le.trans (min_le_right (1 : ℝ) ((ε₁ / K) ^ 2 / 2))
      have hs := (Real.sqrt_le_iff).mpr ⟨(div_pos he₁ hK).le, show gm i u ≤ (ε₁ / K) ^ 2 by
        linarith only [hh, hg']⟩
      simpa only [mul_comm] using (le_div_iff₀ hK).mp hs
    let V (u : ℝ) := interpEnergy b i (b * N) (ν i u) (s.sched i) (H u) 1
    have hMix (u : ℝ) (hu : u ∈ Ioo a z) := hmod u hu 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    have hV (u : ℝ) (hu : u ∈ Ioo a z) :=
      hco θ hθ' Λ' ς ho N hN i (V u)
        (cumulant_mixture_mono ((hsmall u hu).trans (min_le_left _ _)) (hMix u hu))
    have hc' : 0 < c * ((b : ℝ) ^ 2)⁻¹ := by positivity
    have hcoV (u : ℝ) (hu : u ∈ Ioo a z) (p : TorusField N) :=
      (ordFive_coercive_potential (hV u hu).1.1 hc.le
        (ordFive_unweighted_coercivity hc₀.1.le hζ.le (hV u hu).2) p).2
    have hco' (u : ℝ) (hu : u ∈ Ioo a z) (p : TorusField N) :
        HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b (H u) p) := by
      have he : conditionalPotential b (H u) p =
          fun φ => conditionalPotential b (V u) p φ + H u 0 := by
        funext φ
        simp only [V, conditionalPotential, interpEnergy, one_mul, stepV]
        ring
      rw [he]
      have hs : ContDiff ℝ 2 (conditionalPotential b (V u) p) := by
        unfold conditionalPotential
        apply ((hV u hu).1.1.of_le (by simp)).add
        unfold Matrix.mulVec dotProduct
        fun_prop
      exact hessian_add_const hs (hcoV u hu p) (H u 0)
    have hcum (u : ℝ) (hu : u ∈ Ioo a z) (d : ℕ) (hdl : 1 ≤ d) (hdu : d ≤ 2)
        (F : Fin d → TorusField (b * N) → ℝ) (Bf : Fin d → ℝ)
        (hsF : ∀ j, ContDiff ℝ 2 (F j))
        (h₁ : ∀ j, DerivBound ρ 1 (F j) (Bf j)) (h₂ : ∀ j, DerivBound ρ 2 (F j) (Bf j)) :
        ContDiff ℝ ∞ (fun p => jointCumulant (conditionalLaw b (H u) p) F) ∧
        ∀ k, 1 ≤ k → k ≤ 5 →
          DerivBound ρ k (fun p => jointCumulant (conditionalLaw b (H u) p) F) (L * ∏ j, Bf j) := by
      have hv := (hV u hu).1
      have hf j : Differentiable ℝ (F j) ∧ Differentiable ℝ (fderiv ℝ (F j)) :=
        ⟨(hsF j).differentiable (by norm_num),
          ((hsF j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)⟩
      have hexp j := Cumbd.exp_growth_of_first hρ.1.le (hf j).1 (h₁ j)
      have he (p : TorusField N) : conditionalLaw b (H u) p = conditionalLaw b (V u) p :=
        (zstep_interp_one_law (m := i) (ν := ν i u) (t := s.sched i) (H u) p).symm
      simp_rw [he]
      refine ⟨(hd b N (V u) _ hc' hv (hcoV u hu) d hdl F hexp).2.1, ?_⟩
      intro k hk hk'
      let p : Fin 6 := ⟨d + k - 2, by omega⟩
      let q : Fin 5 := ⟨k - 1, by omega⟩
      have hp : p.val + 2 = d + k := by dsimp [p]; omega
      have hq : q.val + 1 = k := by dsimp [q]; omega
      have hh := hCumul p q (εcut b) ⟨hεcut b, le_rfl⟩ θ hθ' Λ' ς ho N hN i (V u)
      rw [hp, hq] at hh
      have hrate : ρ ≤ cumulantRate c₀ (d + k) k := by
        have hdk : ((d + k : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show d + k ≤ 7 by omega)
        have hkR : (k : ℝ) + 1 ≤ 6 := by exact_mod_cast (show k + 1 ≤ 6 by omega)
        have hden : 4 * ((d + k : ℕ) : ℝ) * ((k : ℝ) + 1) ≤ 168 := by
          calc
            _ ≤ (4 : ℝ) * 7 * 6 := by gcongr
            _ = _ := by norm_num
        exact (hρ.2.le.trans (min_le_right _ _)).trans
          (div_le_div_of_nonneg_left hc₀.1.le (by positivity) hden)
      have heven : ∀ φ, H u (-φ) = H u φ :=
        ((zstep_window_flow hiM).mpr (hw i (Nat.lt_succ_self i) u hu)).2.2.1.1.2.2.2.1
      have hzero : fderiv ℝ (V u) 0 = 0 := by
        apply fderiv_zero_of_even (hv.1.differentiable (by simp))
        intro φ
        simp only [V, interpEnergy, stepV, refQuad, heven,
          Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      have hh' := (localized_conditional_cumulant hb hc₀.2.le hρ.1.le hdl (hD p q).le hrate hv hc'
        (hcoV u hu) (cumulant_mixture_mono ((hsmall u hu).trans (min_le_right _ _)) (hMix u hu))
        hzero hh hd F Bf hf h₁ h₂).2
      exact jet_enlarge hh' (mul_le_mul_of_nonneg_right (hDL p q) (prod_nonneg fun j _ =>
        nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h₁ j 0 (fun _ => 0)))
          ((mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le
            (Cumbd.envelope_term ρ (fun _ : Fin 1 => 0) 0 0 0))))
    have hH : ContDiff ℝ ∞ (Function.uncurry H) := by
      have h := flowEnergy_mass_field_contDiff flowDomain hs b Q M hg.1 i (by omega)
      have htr {P P' : ℕ} [NeZero P] [NeZero P'] (e : P = P')
          {F : ℝ → TorusField P → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
          ContDiff ℝ ∞ (fun p : ℝ × TorusField P' => transportEnergy e (F p.1) p.2) := by
        subst P'
        exact hf
      change ContDiff ℝ ∞ (fun p : ℝ × TorusField (b * N) => stepEnergy b Q M p.1 g i p.2)
      simp_rw [stepEnergy_eq b Q M _ g i hiM]
      exact htr (levelSide_succ Q b M i hiM) (F := fun u => flowEnergy b Q M u g i) h
    have hp (u : ℝ) (hu : u ∈ Ioo a z) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
        DerivBound ρ k (fun φ => deriv (fun l => H l φ) u) B ∧
        DerivBound ρ k (fun φ => deriv (fun l => deriv (fun v => H v φ) l) u) B := by
      obtain ⟨h₁, h₂⟩ := hprev M s (by omega) a z ν r gm hsub
        (fun m hm => hw m (by omega)) u hu k hk (by omega)
      simpa only [H, stepEnergy_eq b Q M _ g i hiM] using
        mass_jet_transport (levelSide_succ Q b M i hiM) h₁ h₂
    have hj := step_mass_jets isOpen_Ioo (convex_Ioo a z) hmean hH hc' hρ.1.le hB hB
      hco' hcum (fun u hu j hj hj' => (hp u hu j hj hj').1)
      (fun u hu j hj hj' => (hp u hu j hj hj').2) hl k hk hk'
    simp_rw [flowEnergy_succ b Q M _ g i hiM]
    exact ⟨jet_enlarge hj.1 (by nlinarith only [mul_nonneg hL (sq_nonneg B)]), hj.2⟩

end Phi44.Proofs.Fixed
