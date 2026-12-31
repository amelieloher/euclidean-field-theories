module

public import Phi44.Proofs.S1011.Energy.Profile
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S1011.Energy.Derivatives
import Phi44.Proofs.S1011.Energy.Contractions
import Phi44.Proofs.S1011.Energy.Growth
import Phi44.Proofs.S8a.StepCCont.Bounds
import Phi44.Proofs.S8b.Shoot.StopGeometry
import Mathlib.Analysis.Calculus.MeanValue

/-! Lemma 11.2, the energy derivatives on a tuned torus (paper lines 3545–3551). -/

open Finset Filter Real
open scoped Matrix Topology ContDiff

namespace Phi44.Proofs

private theorem tuned_energy_field_bounds {N b : ℕ} [NeZero N] [NeZero b]
    (m : ℕ) {ν₀ ν t g ϱ P V R L : ℝ} (hϱ : 0 < ϱ)
    (hν₀ : ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2) (hg : 0 < g) (hg₁ : g ≤ 1)
    (hP : 0 ≤ P) (hV : 0 ≤ V) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (H : TorusField N → ℝ) (hH : ContDiff ℝ 2 H)
    (hC : (refCov b m N ν₀ t).PosDef)
    (hp : ∀ x y u v : TorusSite N, |quarticProfile b m N ν₀ t ![x, y, u, v]| ≤
      P * exp (-(ϱ / 4) * (torusDist x y + torusDist x u + torusDist x v)))
    (hv : ∀ u v, |refCov b m N ν₀ t u v| ≤ V)
    (hr₁ : DerivBound ϱ 1 (expandRemainder b m N ν₀ t g H) (R * g ^ 2))
    (hr₂ : DerivBound ϱ 2 (expandRemainder b m N ν₀ t g H) (R * g ^ 2))
    (hl : ∀ x y, |(refCov b m N ν₀ t)⁻¹ x y - (refCov b m N ν t)⁻¹ x y| ≤
      L * |ν - ν₀| * exp (-(ϱ / 4) * torusDist x y))
    (φ : TorusField N) :
    let a := (18 + 3 * V) * P * tunedEnergyExpMass (ϱ / 4) ^ 2
    let d := (2 * (1 + V)) * P * tunedEnergyExpMass (ϱ / 4)
    let C := 4 * a + 12 * d + R + L + 1
    (∀ x, |derivEntry 1 H φ ![x] - ((refCov b m N ν t)⁻¹ *ᵥ φ) x| ≤
      C * (g + |ν - ν₀|) * envGrowth (ϱ / 4) 1 ![x] φ) ∧
    ∀ x y, |hessian H φ x y - (refCov b m N ν t)⁻¹ x y| ≤
      C * (g + |ν - ν₀|) * envGrowth (ϱ / 4) 1 ![x, y] φ := by
  intro a d C
  let r := ϱ / 4
  let A₀ := (refCov b m N ν₀ t)⁻¹
  let A := (refCov b m N ν t)⁻¹
  let cov := refCov b m N ν₀ t
  let P₀ := quarticProfile b m N ν₀ t
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hd : 0 ≤ d := by
    dsimp only [d]
    exact mul_nonneg (by positivity) (tunedEnergyExpMass_pos (by positivity : 0 < ϱ / 4)).le
  have hνsq : ν₀ ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2 - ν₀ by linarith only [hν₀.2])
      (show 0 ≤ 2 + ν₀ by linarith only [hν₀.1])]
  have hgg : g ^ 2 ≤ g := by nlinarith only [mul_le_mul_of_nonneg_left hg₁ hg.le]
  have hrem {k : ℕ} (xs : Fin k → TorusSite N)
      (hRk : DerivBound ϱ k (expandRemainder b m N ν₀ t g H) (R * g ^ 2)) :
      |derivEntry k (expandRemainder b m N ν₀ t g H) φ xs| ≤
        (R * g) * envGrowth r 1 xs φ := by
    refine (hRk φ xs).trans ?_
    have he : 0 ≤ envGrowth ϱ 1 xs φ := sum_nonneg fun _ _ => by
      exact mul_nonneg (mul_nonneg zero_le_one (exp_nonneg _))
        (sum_nonneg fun _ _ => exp_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgg hR)
      (stepCCont_envGrowth_mono xs (by dsimp only [r]; linarith only [hϱ]) φ) he (mul_nonneg hR hg.le)
  have htotal (B : ℝ) (hB : B + R ≤ C) (E : ℝ) (hE : 0 ≤ E) :
      (B * g * E + R * g * E) + L * |ν - ν₀| * E ≤ C * (g + |ν - ν₀|) * E := by
    have hcL : L ≤ C := by dsimp only [C]; linarith only [ha, hd, hR]
    apply le_of_sub_nonpos
    ring_nf
    have h₁ := mul_le_mul_of_nonneg_right hB (mul_nonneg hg.le hE)
    have h₂ := mul_le_mul_of_nonneg_right hcL (mul_nonneg hE (abs_nonneg (ν - ν₀)))
    nlinarith only [h₁, h₂]
  obtain ⟨hgrad, hhess⟩ := tunedEnergy_derivatives m ν₀ t g H hH hC φ
  constructor
  · intro x
    let E := envGrowth r 1 ![x] φ
    have hE : 0 ≤ E := (sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (abs_nonneg _)).trans
      (tunedEnergy_weighted_field_le_env (r := r) x φ)
    have hgrad' := hgrad x
    rw [show (∑ a, condMean b 0 m N ν₀ t a x *
            (((condMean b 0 m N ν₀ t *ᵥ φ) a) ^ 3 -
              3 * levelZeroCov b m N ν₀ t a a * (condMean b 0 m N ν₀ t *ᵥ φ) a)) =
          _ from tunedEnergy_force_contract m ν₀ t φ x] at hgrad'
    have hwick := tunedEnergy_wickForce_bound (r := r) (div_pos hϱ (by norm_num)) hP hV x φ cov
      (fun u v z => P₀ ![x, u, v, z]) (hp x) hv
    have hf : |derivEntry 1 H φ ![x] - (A₀ *ᵥ φ) x| ≤ 4 * a * g * E + R * g * E := by
      rw [hgrad']
      refine (abs_add_le ..).trans (add_le_add ?_ (hrem ![x] hr₁))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hg.le)]
      calc
        _ ≤ (4 * g) * (a * E) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hνsq hg.le) hwick (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hmove : |(A₀ *ᵥ φ) x - (A *ᵥ φ) x| ≤ L * |ν - ν₀| * E := by
      simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul]
      refine (abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ y, L * |ν - ν₀| * exp (-r * torusDist x y) * |φ y| := by
          refine sum_le_sum fun y _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hl x y) (abs_nonneg _)
        _ ≤ _ := by
          simp only [mul_assoc, ← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (tunedEnergy_weighted_field_le_env x φ) (abs_nonneg _)) hL
    calc
      _ ≤ |derivEntry 1 H φ ![x] - (A₀ *ᵥ φ) x| + |(A₀ *ᵥ φ) x - (A *ᵥ φ) x| := abs_sub_le ..
      _ ≤ _ := (add_le_add hf hmove).trans (htotal (4 * a) (by dsimp only [C]; linarith only [hd, hL]) E hE)
  · intro x y
    let E := envGrowth r 1 ![x, y] φ
    have hE : 0 ≤ E := (exp_nonneg _).trans (tunedEnergy_decay_le_env (r := r) x y φ)
    have hhess' := hhess x y
    rw [show (∑ a, condMean b 0 m N ν₀ t a x * condMean b 0 m N ν₀ t a y *
            (((condMean b 0 m N ν₀ t *ᵥ φ) a) ^ 2 - levelZeroCov b m N ν₀ t a a)) =
          _ from tunedEnergy_hessian_contract m ν₀ t φ x y] at hhess'
    have hwick := tunedEnergy_wickHessian_bound (r := r) (div_pos hϱ (by norm_num)) hP hV x y φ cov
      (fun u v => P₀ ![x, y, u, v]) (hp x y) hv
    have hf : |hessian H φ x y - A₀ x y| ≤ 12 * d * g * E + R * g * E := by
      rw [hhess']
      refine (abs_add_le ..).trans (add_le_add ?_ (hrem ![x, y] hr₂))
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 3 * ν₀ ^ 2 * g by positivity)]
      calc
        _ ≤ (12 * g) * (d * E) := by
          have hh := mul_le_mul_of_nonneg_right hνsq hg.le
          exact mul_le_mul (by linarith only [hh]) hwick (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hmove : |A₀ x y - A x y| ≤ L * |ν - ν₀| * E :=
      (hl x y).trans (mul_le_mul_of_nonneg_left (tunedEnergy_decay_le_env x y φ) (by positivity))
    calc
      _ ≤ |hessian H φ x y - A₀ x y| + |A₀ x y - A x y| := abs_sub_le ..
      _ ≤ _ := (add_le_add hf hmove).trans (htotal (12 * d) (by dsimp only [C]; linarith only [ha, hL]) E hE)

/-- Lemma 11.2, comparison with the Gaussian precision on the tuned torus. -/
public theorem tunedEnergiesPartHdiff_of (h1 : TunedEnergies.partProfile.Stmt) (h2 : EnergyExpansion.Stmt)
    (h3 : TunedMass.Stmt) (h4 : GaussianReference.Stmt) (h5 : FlowDomain.Stmt) :
    TunedEnergies.partHdiff.Stmt := by
  obtain ⟨p, hp, P, hP, hprof⟩ := h1
  obtain ⟨r₀, hr₀, L, hL, href⟩ := h4
  obtain ⟨ϱ, h3⟩ := h3.exists
  obtain ⟨κ, h3⟩ := h3.exists
  obtain ⟨δ, h3⟩ := h3.exists
  obtain ⟨Λ, h3⟩ := h3.exists
  have hrate : 0 < min p r₀ := lt_min hp hr₀
  unfold TunedEnergies.partHdiff.Stmt
  filter_upwards [h2, h3, Ioo_mem_nhdsGT hrate] with ϱ' hExp hTune hϱ
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hTune, eventually_ge_atTop (3 : ℕ)] with b hb hb₃
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨Cexp, hCexp, hExp⟩ := hExp b hb₃ hodd
  filter_upwards [hb hodd, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with θ hθT hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hθT⟩ := hθT.exists
  obtain ⟨ς, hθT⟩ := hθT.exists
  obtain ⟨K, _, _, Cwin, hCwin, hCb⟩ := (hθT Q hratio).exists
  filter_upwards [hCb] with Cbar hCb
  filter_upwards [hCb, eventually_ge_atTop (1 : ℝ)] with K' hgT hK'
  let a := (18 + 3 * L) * P * tunedEnergyExpMass (ϱ' / 4) ^ 2
  let d := (2 * (1 + L)) * P * tunedEnergyExpMass (ϱ' / 4)
  let R := Cexp * (Cwin * K')
  have hK₀ : 0 ≤ Cwin * K' := mul_nonneg hCwin.le (zero_le_one.trans hK')
  have hR : 0 ≤ R := mul_nonneg hCexp.le hK₀
  have hd : 0 ≤ d := by
    dsimp only [d]
    exact mul_nonneg (by positivity) (tunedEnergyExpMass_pos (div_pos hϱ.1 (by norm_num))).le
  refine ⟨4 * a + 12 * d + R + L + 1, by dsimp only [a]; positivity, ?_⟩
  filter_upwards [hgT, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with g hgT hg
  intro T M i hM hi
  refine ⟨flowInDomain_of_flowDomain h5 b Q M hg.1, ?_⟩
  intro ν hν φ
  let s := Stop.last b θ M hM hb₃ hodd hratio.1
  obtain ⟨α, β, hα, hβ, hU, hWin⟩ := (hgT M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨w, rem, gm, hCoords⟩ := hU.exists_isFlowCoords
  obtain ⟨rem', hTCoords⟩ := T.isFlowCoords M hM
  have hmem : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
  have hi' : i ≤ s.n := hi
  have htc : IsCoords b i (levelSide Q b M i) θ (s.sched i)
      (flowEnergy b Q M (T.lam M) g i) (T.nu M i) (rem' i (T.lam M)) (T.coup M i) :=
    hTCoords i hi _ rfl
  have heq := (hU i hi' (T.lam M) hmem).unique
    (y₁ := (w i (T.lam M), rem i (T.lam M), gm i (T.lam M)))
    (y₂ := (T.nu M i, rem' i (T.lam M), T.coup M i)) (hCoords i hi' _ hmem) htc
  have hw : w i (T.lam M) = T.nu M i := congrArg Prod.fst heq
  have hgm : gm i (T.lam M) = T.coup M i := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) heq
  have hAt := ((hWin w rem gm hCoords).1 i hi').2.2.2 _ hmem
  rw [hw, hgm] at hAt
  obtain ⟨_, _, hco, hrest, hg₀, hg₂, _, hrem⟩ := hAt
  let N := levelSide Q b M i
  let t := s.sched i
  let ν₀ := T.nu M i
  let g₀ := T.coup M i
  let H := flowEnergy b Q M (T.lam M) g i
  have hN : Even N := shooting_levelSide_even hratio.2.2.1
  have hθ₁ : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hθ.1, by linarith only [hθ.2]⟩
  have htθ := shooting_sched_mem s hi'
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨htθ.1, htθ.2.trans hθ₁.2⟩
  have hν₀ : ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2 := hco.2.1
  have hg₁ : g₀ ≤ 1 := by linarith only [hg₂, hg.2]
  have hrem' : |rem i (T.lam M)| ≤ Cwin * K' * g₀ ^ 2 := by
    simpa only [add_zero] using hrem
  obtain ⟨hCov, hB, _⟩ := hExp θ hθ₁ (Cwin * K') hK₀ N hN i t H ν₀ (rem i (T.lam M)) g₀
    hco hg₀ hg₁ hrest hrem'
  have hρp : ϱ' / 4 ≤ p := by
    have := hϱ.2.trans_le (min_le_left p r₀)
    linarith only [this, hp]
  have hρr : ϱ' / 4 ≤ r₀ := by
    have := hϱ.2.trans_le (min_le_right p r₀)
    linarith only [this, hr₀]
  have hPf (x y u v : TorusSite N) :
      |quarticProfile b i N ν₀ t ![x, y, u, v]| ≤
        P * exp (-(ϱ' / 4) * (torusDist x y + torusDist x u + torusDist x v)) := by
    have hh := hprof b hb₃ hodd N hN i ν₀ hν₀ t ht (![x, y, u, v])
    have hh' := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
    refine hh'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hP.le)
    change -p * (torusDist x y + torusDist x u + torusDist x v) ≤ _
    exact mul_le_mul_of_nonneg_right (neg_le_neg hρp)
      (add_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sqrt_nonneg _))
  have hRef (w : ℝ) (hw : w ∈ Set.Icc (1 / 2 : ℝ) 2) :=
    (href b hb₃ hodd).1 N hN i w hw t ht
  have hV (u v : TorusSite N) : |refCov b i N ν₀ t u v| ≤ L := by
    have hh := (hRef ν₀ hν₀).2.2.2.2.2.2.2.1 (s.one_le_sched_mul_sq hratio hi) u v
    exact hh.trans (div_le_self hL.le (by
      have := sqrt_nonneg (∑ k, ((cdist (u k) (v k) : ℕ) : ℝ) ^ 2)
      change 1 ≤ (1 + Real.sqrt _) ^ 2
      nlinarith))
  have hν' : ν ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨by linarith only [hν.1], by linarith only [hν.2]⟩
  have hMove (x y : TorusSite N) :
      |(refCov b i N ν₀ t)⁻¹ x y - (refCov b i N ν t)⁻¹ x y| ≤
        L * |ν - ν₀| * exp (-(ϱ' / 4) * torusDist x y) := by
    let F (v : ℝ) := (refCov b i N v t)⁻¹ x y
    have hd (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) :
        ‖deriv F v‖ ≤ L * exp (-(ϱ' / 4) * torusDist x y) := by
      have hh := (hRef v hv).2.2.2.2.2.1 x y
      have he : ‖deriv F v‖ ≤ L * exp (-r₀ * torusDist x y) := by
        rw [Real.norm_eq_abs]
        exact ((le_add_of_nonneg_left (abs_nonneg _)).trans
          (le_add_of_nonneg_right (abs_nonneg _))).trans hh
      exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hρr) (sqrt_nonneg _))) hL.le)
    have he := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hRef v hv).2.1 x y) hd (convex_Icc (1 / 2 : ℝ) 2) hν' hν₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm ν₀ ν, mul_right_comm] at he
    exact he
  exact tuned_energy_field_bounds i hϱ.1 hν₀ hg₀ hg₁ hP.le hL.le hR hL.le H
    (hco.1.2.2.1.of_le (by norm_num)) hCov hPf hV
    (hB 1 (by decide) (by decide)) (hB 2 (by decide) (by decide)) hMove φ

end Phi44.Proofs
