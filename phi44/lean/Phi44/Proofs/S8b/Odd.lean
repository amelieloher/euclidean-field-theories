module

public import Phi44.Statements.S8b.OddObservables
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S8b.Odd.Estimate
import Phi44.Proofs.S8b.Odd.Iteration
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S12.Chain
import Mathlib.Topology.Order.LeftRightNhds

/-! Lemma 8.20, odd observables, paper lines 2505–2525 and 2556–2583. -/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology Matrix

namespace Phi44.Proofs

open Phi44.Proofs.Odd

private theorem odd_admissible_transport {b N N' m : ℕ} [NeZero b] [NeZero N] [NeZero N']
    {k : AdmConstants} {ε : ℝ} (e : N = N') {H : TorusField N → ℝ}
    (h : IsAdmissible k b m N ε H) :
    IsAdmissible k b m N' ε (transportEnergy e H) := by
  subst N'
  exact h

private theorem odd_origin_transport {b N N' m : ℕ} [NeZero b] [NeZero N] [NeZero N']
    {ν t a ρ : ℝ} (e : N = N') {H : TorusField N → ℝ}
    (h : ∀ x y, |hessian H 0 x y - (refCov b m N ν t)⁻¹ x y| ≤ a * env ρ 1 ![x, y]) :
    ∀ x y, |hessian (transportEnergy e H) 0 x y - (refCov b m N' ν t)⁻¹ x y| ≤
      a * env ρ 1 ![x, y] := by
  subst N'
  exact h

private theorem odd_smooth_transport {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') {H : TorusField N → ℝ}
    (h : ContDiff ℝ 2 H) : ContDiff ℝ 2 (transportEnergy e H) := by
  subst N'
  exact h

private theorem odd_gibbs_density {b Q M : ℕ} [NeZero b] [NeZero Q]
    (hD : FlowDomain.Stmt) {mass g : ℝ} (hg : 0 < g) {m : ℕ} (hm : m ≤ M) :
    HasGibbsDensity (flowEnergy b Q M mass g m) :=
  (hD b Q M mass g hg).2.2.1 m hm

/-- Lemma 8.20 from the one-level estimate, the conditional curvature,
and the stopped-flow bounds. -/
public theorem oddObservable_of (h1 : Phi44.OddObservableStep.Stmt)
    (h2 : Phi44.LevelMoments.Stmt) (h3 : Phi44.BrascampLieb.Stmt)
    (h4 : Phi44.BoundsAtEveryField.Stmt) (h5 : Phi44.TunedMass.Stmt)
    (_h6 : Phi44.LevelLawChain.Stmt) (h7 : Phi44.ObservationPosterior.Stmt)
    (h8 : Phi44.FlowDomain.Stmt) : Phi44.OddObservable.Stmt := by
  classical
  have hCons := chainConsistency_of h8 h7
  unfold OddObservableStep.Stmt at h1
  unfold LevelMoments.Stmt at h2
  obtain ⟨c, hc, h4⟩ := h4
  unfold TunedMass.Stmt at h5
  obtain ⟨ϱ, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨κ, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨δ, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨Λ, h4, h5⟩ := (h4.and h5).exists
  unfold OddObservable.Stmt
  filter_upwards [h1, h4, h5, self_mem_nhdsWithin] with ρ h1 h4 h5 hρ
  have hR : 0 < ρ / 2 := half_pos hρ
  obtain ⟨CG, hCG, h1⟩ := h1
  obtain ⟨A, hA, h4⟩ := h4
  obtain ⟨b₀, hb₀⟩ := exists_nat_ge (4 * CG)
  filter_upwards [h1, h2, h5, eventually_ge_atTop (max 3 b₀)] with b h1 h2 h5 hb
  intro _ hOdd
  have hb₃ : 3 ≤ b := (le_max_left _ _).trans hb
  have hbR : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
  have hCGb : CG / b ≤ 1 / 4 := by
    have hh : (b₀ : ℝ) ≤ b := by exact_mod_cast (le_max_right 3 b₀).trans hb
    apply (div_le_iff₀ hbR).mpr
    linarith only [hb₀, hh]
  filter_upwards [h1 hOdd, h2 hOdd, h4 b hb₃ hOdd, h5 hOdd,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with θ h1 h2 h4 h5 hθ
  obtain ⟨Λ', h4, h5⟩ := (h4.and h5).exists
  obtain ⟨ς, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨_, _, hBounds, hBoundsStep⟩ := h4
  intro Q _ hQ
  obtain ⟨K, h5⟩ := (h5 Q hQ).exists
  obtain ⟨_, _, Cfit, hCfit, h5⟩ := h5
  filter_upwards [h1 Q hQ, h2 Q hQ, h5] with Cbar h1 h2 h5
  filter_upwards [h1, h2, h5] with K' h1 h2 h5
  obtain ⟨gS, hgS, h1⟩ := h1
  obtain ⟨Cmom, hCmom, h2⟩ := h2
  obtain ⟨gM, hgM, hmomSmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h2
  obtain ⟨gT, hgT, htuneSmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h5
  obtain ⟨Cs, hCs, hCanonicalStep⟩ := h1 (ρ / 2) ⟨hR, le_rfl⟩ 1 le_rfl
  let c₀ := c * (θ / (b : ℝ) ^ 2) / 2
  let c₁ := c * ((b : ℝ) ^ 2)⁻¹
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity [hθ.1]
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc01 : c₀ ≤ c₁ := by
    have ht : θ ≤ 2 := by linarith only [hθ.2]
    calc
      c₀ ≤ c * (2 / (b : ℝ) ^ 2) / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (by positivity)) hc.le)
          (by norm_num)
      _ = c₁ := by simp only [c₁, div_eq_mul_inv]; ring
  let gH := c₀ / (2 * A * Cfit)
  let gC := 1 / (8 * Cs)
  let g₀ := min gS (min gM (min gT (min gH gC)))
  have hg₀ : 0 < g₀ := lt_min hgS (lt_min hgM (lt_min hgT (lt_min (by positivity) (by positivity))))
  have hSmall (g : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) g₀) :=
    (le_min_iff.mp hg.2)
  have hsS (g : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) g₀) : g ∈ Set.Ioc (0 : ℝ) gS :=
    ⟨hg.1, (hSmall g hg).1⟩
  have hsM (g : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) g₀) : g ∈ Set.Ioc (0 : ℝ) gM :=
    ⟨hg.1, (le_min_iff.mp (hSmall g hg).2).1⟩
  have hsT (g : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) g₀) : g ∈ Set.Ioc (0 : ℝ) gT :=
    ⟨hg.1, (le_min_iff.mp (le_min_iff.mp (hSmall g hg).2).2).1⟩
  have hsH (g : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) g₀) : g ≤ gH :=
    (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp (hSmall g hg).2).2).2).1
  have hsC (g : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) g₀) : g ≤ gC :=
    (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp (hSmall g hg).2).2).2).2
  have hAt (g : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) g₀) (M : ℕ) (s : Stop b θ M)
      (mass : ℝ) (hMass : IsStopMass b Q M θ g s.n s.θ' Cbar K' mass) :
      SubGaussianMoments b Q M Cmom mass g s.n ∧
        (∃ ν rr gm : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g s.sched s.n {mass} ν rr gm ∧
          ∀ m ≤ s.n, 0 < gm m mass ∧ gm m mass ≤ 2 * g) ∧
        (∀ m ≤ s.n, IsRegularEnergy (flowEnergy b Q M mass g m)) ∧
        HessianGE c₀ (flowEnergy b Q M mass g s.n) ∧
        ∀ m < s.n, ContDiff ℝ 2 (stepEnergy b Q M mass g m) ∧
          ∀ y, HessianGE c₁ (conditionalPotential b (stepEnergy b Q M mass g m) y) := by
    obtain ⟨α, β, hα, hβ, hUnique, hTune⟩ := (htuneSmall (hsT g hg) M s).2 mass hMass
    obtain ⟨ν, rr, gm, hCoords⟩ := hUnique.exists_isFlowCoords
    have hT := hTune ν rr gm hCoords
    have hW (j : ℕ) (hj : j ≤ s.n) := (hT.1 j hj).2.2.2 mass ⟨hα, hβ⟩
    have hB (j : ℕ) (hj : j ≤ s.n) := (hT.2.2.2.2 j hj).1
    have hHess (j : ℕ) (hj : j ≤ s.n) := (hT.2.2.2.2 j hj).2.1
    have hgm_hi (j : ℕ) (hj : j ≤ s.n) : gm j mass ≤ 2 * g := (hW j hj).2.2.2.2.2.1
    have hgm_pos (j : ℕ) (hj : j ≤ s.n) : 0 < gm j mass := (hW j hj).2.2.2.2.1
    have hEven (j : ℕ) : Even (levelSide Q b M j) := by
      unfold levelSide
      exact hQ.2.2.1.mul_right _
    have hReg (j : ℕ) (hj : j ≤ s.n) : IsRegularEnergy (flowEnergy b Q M mass g j) :=
      (hW j hj).2.1.2.1
    have hPert (j : ℕ) (hj : j ≤ s.n) : A * (Cfit * gm j mass) ≤ c₀ := by
      have hh := mul_le_mul_of_nonneg_left (hgm_hi j hj) (show 0 ≤ A * Cfit by positivity)
      have hcut := (le_div_iff₀ (show 0 < 2 * A * Cfit by positivity)).mp (hsH g hg)
      nlinarith only [hh, hcut]
    refine ⟨(hmomSmall (hsM g hg) M s mass hMass).2.2,
      ⟨ν, rr, gm, ?_, fun m hm => ⟨hgm_pos m hm, hgm_hi m hm⟩⟩, hReg, ?_, ?_⟩
    · intro m hm l hl
      rw [Set.mem_singleton_iff.mp hl]
      exact hCoords m hm mass ⟨hα, hβ⟩
    · let j := s.n
      let H := flowEnergy b Q M mass g j
      have hSmooth : ContDiff ℝ 2 H := (hReg j le_rfl).1.of_le (by simp)
      have hbnd := hBounds (levelSide Q b M j) (hEven j) j _ H (hW j le_rfl).2.1
        (ν j mass) (hB j le_rfl).1 (s.sched j) (hB j le_rfl).2.1
        (Cfit * gm j mass) (mul_nonneg hCfit.le (hgm_pos j le_rfl).le) (hHess j le_rfl)
      have hcut : c₀ ≤ c * s.sched j / 2 := by
        dsimp [c₀, j]
        rw [s.sched_n]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s.lower hc.le) (by norm_num)
      have hh := Subgauss.terminal_hessian hSmooth hc ((hPert j le_rfl).trans hcut) (fun z => (hbnd z).1)
      exact fun z v =>
        (mul_le_mul_of_nonneg_right hcut (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hh z v)
    · intro j hj
      have hjM : j + 1 ≤ M := (Nat.succ_le_of_lt hj).trans s.n_le
      let N := levelSide Q b M (j + 1)
      let e : levelSide Q b M j = b * N := levelSide_succ Q b M j hjM
      let V := stepEnergy b Q M mass g j
      have hVeq : V = transportEnergy e (flowEnergy b Q M mass g j) := stepEnergy_eq _ _ _ _ _ _ hjM
      have hV : ContDiff ℝ 2 V := hVeq ▸ odd_smooth_transport e ((hReg j hj.le).1.of_le (by simp))
      have hAdm := odd_admissible_transport e (hW j hj.le).2.1
      have hOrigin := odd_origin_transport e (hHess j hj.le)
      rw [← hVeq] at hAdm hOrigin
      have hGram := hBoundsStep N (hEven (j + 1)) j _ V hAdm
        (ν j mass) (hB j hj.le).1 (s.sched j) (hB j hj.le).2.1 (Cfit * gm j mass)
        (mul_nonneg hCfit.le (hgm_pos j hj.le).le) hOrigin ((hPert j hj.le).trans hc01)
      exact ⟨hV, fun y => Subgauss.conditional_hessian hV hc.le hGram y⟩
  let P (r a : ℝ) : Prop := ∃ D > (0 : ℝ), ∀ g ∈ Set.Ioc (0 : ℝ) g₀,
    ∀ (M : ℕ) (s : Stop b θ M) (mass : ℝ), IsStopMass b Q M θ g s.n s.θ' Cbar K' mass →
    ∀ m ≤ s.n, ∀ (j : TorusSite (levelSide Q b M m)) (KF : ℝ) (F : TorusField (levelSide Q b M m) → ℂ),
      IsOddObservable j r a KF F → fderiv ℝ F 0 = 0 →
      MemLp F 2 (levelLaw b Q M mass g m) ∧
        lpNorm (perpPart (levelLaw b Q M mass g m) (wave j) F) 2 (levelLaw b Q M mass g m) ≤ D * KF
  have hLocal (r a : ℝ) := local_bounds (r := r) (a := a) h3 h8 hCons hc₀ hc₁ hCmom
  have hcP : P (ρ / 2) 1 := by
    obtain ⟨B, hB, hEstimate⟩ := hLocal (ρ / 2) 1 hR le_rfl
    refine ⟨2 * B, by positivity, ?_⟩
    intro g hg M s mass hMass
    obtain ⟨hmom, ⟨ν, rr, gm, hCoords, hgm⟩, hReg, hTerm, hCoercive⟩ := hAt g hg M s mass hMass
    let W (m : ℕ) := ∀ (j : TorusSite (levelSide Q b M m)) (KF : ℝ) (F : TorusField (levelSide Q b M m) → ℂ),
      IsOddObservable j (ρ / 2) 1 KF F → fderiv ℝ F 0 = 0 →
      MemLp F 2 (levelLaw b Q M mass g m) ∧
        lpNorm (perpPart (levelLaw b Q M mass g m) (wave j) F) 2 (levelLaw b Q M mass g m) ≤ (2 * B) * KF
    have hW (m : ℕ) (hm : m ≤ s.n) : W m := by
      induction hm using Nat.decreasingInduction with
      | self =>
        intro j KF F hF hz
        have h := hEstimate hg.1 s.n_le hmom s.n le_rfl (hReg s.n le_rfl)
          (fun _ => hTerm) (hCoercive s.n) j hF hz
        exact ⟨h.1, (h.2.1 rfl).trans (mul_le_mul_of_nonneg_right
          (by linarith only [hB]) (coefficient_nonneg hF))⟩
      | of_succ m hm ih =>
        intro j KF F hF hz
        have hl : m < s.n := hm
        have hjM := (Nat.succ_le_of_lt hl).trans s.n_le
        let e := levelSide_succ Q b M m hjM
        obtain ⟨hf, hf₁⟩ := cast_observable e hF hz
        have hS := hCanonicalStep g (hsS g hg) M s mass hMass m hl (castSite e j) KF
          (transportFun e F) hf hf₁
        let j' : TorusSite (levelSide Q b M (m + 1)) := foldMomentum (castSite e j)
        let μ' := levelLaw b Q M mass g (m + 1)
        let G := condExpStep b (stepEnergy b Q M mass g m) (transportFun e F)
        let L := (CG / b + Cs * gm m mass) * KF
        have hG : IsOddObservable j' (ρ / 2) 1 L G := hS.2.2.2 rfl rfl ν rr gm hCoords
        obtain ⟨t, U, hu, huz, hU, _⟩ := remove_linear_term hG
        have hUbound := ih j' L U hU huz
        have hY := (exports_memLp_waves_of_moments (Nat.succ_le_of_lt hl) hmom).1 j'
        have hYpos : 0 < sqNorm μ' (wave j') := exports_sqNorm_wave_pos
          (odd_gibbs_density h8 hg.1 (m := m + 1) hjM) j'
        have hrG := (residual_split hu hY hYpos hUbound.1).2
        have h := hEstimate hg.1 s.n_le hmom m hl.le (hReg m hl.le)
          (fun he => (hl.ne he).elim) (hCoercive m) j hF hz
        have hcoef : CG / b + Cs * gm m mass ≤ 1 / 2 := by
          have hg' := (le_div_iff₀ (show 0 < 8 * Cs by positivity)).mp (hsC g hg)
          have hgm' := mul_le_mul_of_nonneg_left (hgm m hl.le).2 hCs.le
          linarith only [hCGb, hg', hgm']
        have hLK : L ≤ KF / 2 := by
          exact (mul_le_mul_of_nonneg_right hcoef (coefficient_nonneg hF)).trans_eq (by ring)
        refine ⟨h.1, (h.2.2 hl j').trans ?_⟩
        change B * KF + lpNorm (perpPart μ' (wave j') G) 2 μ' ≤ _
        rw [hrG]
        calc
          _ ≤ B * KF + (2 * B) * L := add_le_add (le_refl _) hUbound.2
          _ ≤ B * KF + (2 * B) * (KF / 2) :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hLK (show 0 ≤ 2 * B by positivity))
          _ = (2 * B) * KF := by ring
    exact hW
  have hStepP (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (ρ / 2)) (a : ℝ) (ha : 1 ≤ a)
      (hNext : P (min (2 * r) (ρ / 2)) (max (a / 2) 1)) : P r a := by
    obtain ⟨B, hB, hEstimate⟩ := hLocal r a hr.1 ha
    obtain ⟨D, hD, hNext⟩ := hNext
    obtain ⟨Cr, hCr, hStep⟩ := h1 r hr a ha
    refine ⟨B + D * Cr, by positivity, ?_⟩
    intro g hg M s mass hMass m hm j KF F hF hz
    obtain ⟨hmom, _, hReg, hTerm, hCoercive⟩ := hAt g hg M s mass hMass
    have h := hEstimate hg.1 s.n_le hmom m hm (hReg m hm)
      (fun he => he.symm ▸ hTerm) (hCoercive m) j hF hz
    refine ⟨h.1, ?_⟩
    have hK := coefficient_nonneg hF
    rcases lt_or_eq_of_le hm with hl | he
    · have hjM := (Nat.succ_le_of_lt hl).trans s.n_le
      let e := levelSide_succ Q b M m hjM
      obtain ⟨hf, hf₁⟩ := cast_observable e hF hz
      have hS := hStep g (hsS g hg) M s mass hMass m hl (castSite e j) KF (transportFun e F) hf hf₁
      let j' : TorusSite (levelSide Q b M (m + 1)) := foldMomentum (castSite e j)
      let μ' := levelLaw b Q M mass g (m + 1)
      let G := condExpStep b (stepEnergy b Q M mass g m) (transportFun e F)
      have hG : IsOddObservable j' (min (2 * r) (ρ / 2)) (max (a / 2) 1) (Cr * KF) G := hS.2.2.1
      obtain ⟨t, U, hu, huz, hU, _⟩ := remove_linear_term hG
      have hUbound := hNext g hg M s mass hMass (m + 1) (Nat.succ_le_of_lt hl) j' _ U hU huz
      have hY := (exports_memLp_waves_of_moments (Nat.succ_le_of_lt hl) hmom).1 j'
      have hYpos : 0 < sqNorm μ' (wave j') := exports_sqNorm_wave_pos
        (odd_gibbs_density h8 hg.1 (m := m + 1) hjM) j'
      have hrG := (residual_split hu hY hYpos hUbound.1).2
      refine (h.2.2 hl j').trans ?_
      change B * KF + lpNorm (perpPart μ' (wave j') G) 2 μ' ≤ _
      rw [hrG]
      calc
        _ ≤ B * KF + D * (Cr * KF) := add_le_add (le_refl _) hUbound.2
        _ = (B + D * Cr) * KF := by ring
    · exact (h.2.1 he).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hK)
  refine ⟨g₀, hg₀, ?_⟩
  intro r hr a ha
  obtain ⟨D, hD, hBound⟩ := propagate_to_canonical hR P hcP hStepP r hr a ha
  refine ⟨D, hD, ?_⟩
  intro g hg M s mass hMass m hm
  let μ := levelLaw b Q M mass g m
  have hDensity := odd_gibbs_density h8 hg.1 (mass := mass) (Q := Q) (b := b) (hm.trans s.n_le)
  have hmom := (hmomSmall (hsM g hg) M s mass hMass).2.2
  refine ⟨hDensity.isProbabilityMeasure, ?_⟩
  intro j KF F hF
  have hY := (exports_memLp_waves_of_moments hm hmom).1 j
  have hYpos : 0 < sqNorm μ (wave j) := exports_sqNorm_wave_pos hDensity j
  obtain ⟨t, U, hu, huz, hU, _⟩ := remove_linear_term hF
  have hUbound := hBound g hg M s mass hMass m hm j KF U hU huz
  obtain ⟨hFLp, hResidual⟩ := residual_split hu hY hYpos hUbound.1
  refine ⟨hY, hYpos, hFLp, ?_⟩
  rw [hResidual, exports_sqNorm_eq_lpNorm_sq (exports_memLp_perpPart hY hUbound.1)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ lpNorm_nonneg hUbound.2 2)

end Phi44.Proofs
