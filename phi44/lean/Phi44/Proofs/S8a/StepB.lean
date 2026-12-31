module

public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S8a.StepB.Algebra
import Phi44.Proofs.S8a.StepB.Cancellation
import Phi44.Proofs.S8a.StepB.Expansion
import Phi44.Proofs.S8a.StepB.Gaussian
import Phi44.Proofs.S8a.StepB.Growth
import Phi44.Proofs.S8a.StepB.Profile
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.LinearCombination
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coupling and quartic part of one step (paper lines 2013, 2020–2026 and 2076–2082) -/

open Filter Topology MeasureTheory Finset Matrix
open scoped ContDiff

namespace Phi44.Proofs

private theorem sched_le {b M : ℕ} {θ : ℝ} (s : Stop b θ M) {j : ℕ} (hj : j ≤ s.n) :
    s.sched j ≤ θ := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (by have := s.three_le_b; omega : 1 ≤ b)
  calc
    s.sched j ≤ s.θ' * 1 := mul_le_mul_of_nonneg_left
      (zpow_le_one_of_nonpos₀ hb (by omega)) s.θ'_pos.le
    _ ≤ θ := by rw [mul_one]; exact s.upper

private theorem profile_weight_le {N : ℕ} [NeZero N] {ρ α : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ α)
    (xs : Fin 4 → TorusSite N) :
    Real.exp (-α * (torusDist1 (xs 0) (xs 1) + (torusDist1 (xs 0) (xs 2) : ℝ) +
      torusDist1 (xs 0) (xs 3))) ≤ env ρ 1 xs := by
  have hs : ∑ i, torusDist (xs 0) (xs i) ≤
      torusDist1 (xs 0) (xs 1) + (torusDist1 (xs 0) (xs 2) : ℝ) + torusDist1 (xs 0) (xs 3) := by
    rw [Fin.sum_univ_four, coercive_dist_self, zero_add]
    exact add_le_add (add_le_add (levels_dist_le_dist1 _ _) (levels_dist_le_dist1 _ _))
      (levels_dist_le_dist1 _ _)
  have hn : 0 ≤ ∑ i, torusDist (xs 0) (xs i) := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hα : 0 ≤ α := hρ.trans hr
  have h : Real.exp (-α * (torusDist1 (xs 0) (xs 1) + (torusDist1 (xs 0) (xs 2) : ℝ) +
      torusDist1 (xs 0) (xs 3))) ≤ Real.exp (-ρ * ∑ i, torusDist (xs 0) (xs i)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs hα, mul_le_mul_of_nonneg_right hr hn]
  exact h.trans (single_le_sum (f := fun z => Real.exp (-ρ * ∑ i, torusDist z (xs i)))
    (fun _ _ => Real.exp_nonneg _) (mem_univ (xs 0)) |>.trans_eq (by simp only [env, Pi.one_apply, one_mul]))

private theorem profile_move (h : GaussianReference.Stmt) :
    ∃ α > (0 : ℝ), ∃ U > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ ρ ∈ Set.Ioc (0 : ℝ) α, ∀ xs : Fin 4 → TorusSite N,
        |quarticProfile b m N ν t xs - quarticProfile b m N u t xs| ≤
          U * |u - ν| * env ρ 1 xs := by
  obtain ⟨α, hα, U, hU, hmove⟩ := StepB.stepB_quarticProfile_stiffness h
  refine ⟨α, hα, U, hU, ?_⟩
  intro b _ hb ho N _ he m t ht ν hν u hu ρ hρ xs
  have hx : ![xs 0, xs 1, xs 2, xs 3] = xs := by ext i; fin_cases i <;> rfl
  have hh := (hmove b hb ho N he m t ht ν hν u hu (xs 0) (xs 1) (xs 2) (xs 3)).2
  rw [hx] at hh
  refine hh.trans ?_
  rw [abs_sub_comm ν u, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (profile_weight_le hρ.1.le hρ.2 xs) (by positivity)

private theorem theta_bound {b M : ℕ} [NeZero b] {θ : ℝ} (s : Stop b θ M) {m : ℕ}
    (hm : m < s.n) (hθ : θ ≤ 1) :
    s.sched (m + 1) ∈ Set.Ioc (0 : ℝ) 1 ∧ s.sched m ∈ Set.Ioc (0 : ℝ) ((b : ℝ)^2)⁻¹ := by
  have hT := (sched_le s (Nat.succ_le_of_lt hm)).trans hθ
  have hb : (0 : ℝ) < (b : ℝ)^2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) 2
  refine ⟨⟨s.sched_pos _, hT⟩, s.sched_pos _, ?_⟩
  rw [s.sched_succ (NeZero.ne b), mul_comm] at hT
  simpa only [one_div] using (le_div_iff₀ hb).2 hT

private theorem total_lower {t τ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 2) :
    0 < ((1 + t * τ)⁻¹) ^ 4 ∧ 1 ≤ 81 * ((1 + t * τ)⁻¹) ^ 4 := by
  have hq : 0 < 1 + t * τ := by have := ht.1; have := hτ.1; positivity
  have hq₃ : 1 + t * τ ≤ 3 := by
    nlinarith only [mul_le_mul ht.2 hτ.2 hτ.1 (zero_le_one' ℝ)]
  have hi := inv_anti₀ hq hq₃
  have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (3 : ℝ)⁻¹) hi 4
  refine ⟨by positivity, ?_⟩
  have h81 : (3 : ℝ)⁻¹ ^ 4 = 1 / 81 := by norm_num
  rw [h81] at hh
  linarith only [hh]


private theorem errors_of_total {N : ℕ} [NeZero N]
    {ρ D₀ Δ U S A K' gm a ν u g' : ℝ}
    (hρ₀ : 0 < ρ) (hD₀ : 0 < D₀) (hΔ : 0 < Δ) (hU : 0 < U) (hS : 0 < S)
    (hA : 1 ≤ A) (hK'₁ : 1 ≤ K') (hK' : 0 < K')
    (hgm : 0 < gm) (hgm₁ : gm ≤ 1) (hKg : K' * gm ≤ 1)
    (ha₀ : 0 ≤ a) (hag : a ≤ A * gm)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hδ : |u - ν| ≤ Δ * K' * gm ^ 2)
    {H₄ J Nm P P' e : (Fin 4 → TorusSite N) → ℝ}
    (hp : 0 < tensorTotal P) (hinv : 1 ≤ 81 * tensorTotal P)
    (hPbd : ∀ xs, |P xs| ≤ S * env ρ 1 xs) (hNbd : ∀ xs, |Nm xs| ≤ S * env ρ 1 xs)
    (hdiff : ∀ xs, |P xs - P' xs| ≤ U * |u - ν| * env ρ 1 xs)
    (heBound : ∀ xs, |e xs| ≤ D₀ * (K' * gm ^ 3 + a * gm) * env ρ 1 xs)
    (heq' : ∀ xs, H₄ xs = 6 * ν ^ 2 * gm * P xs + J xs + ν ^ 4 * gm ^ 2 * Nm xs + e xs)
    (hJ : tensorTotal J = 0) (hfit : (6 * u ^ 2 * g') * tensorTotal P = tensorTotal H₄) :
    let Z := convexExpMass ρ ^ 4
    let Z₄ := convexExpMass (ρ / 4) ^ 4
    let η := K' * gm ^ 3 + a * gm
    let L := 6 * u ^ 2 * g'
    let L₀ := 24 + 81 * (16 * (S * Z) + D₀ * Z * (1 + A))
    let D := D₀ + 81 * (D₀ * Z) * S + L₀ * U * Δ
    let C := (81 * (D₀ * Z) + 16 * Δ * L₀ + D * Z₄) * K'
    let F := fun xs => H₄ xs - L * P' xs - J xs -
      ν ^ 4 * gm ^ 2 * (Nm xs - tensorTotal Nm / tensorTotal P * P xs)
    |g' - (gm - (-(ν ^ 2 / 6) * tensorTotal Nm / tensorTotal P) * gm ^ 2)| ≤ C * (gm ^ 3 + a * gm) ∧
    norm4 ρ F ≤ C * (gm ^ 3 + a * gm) ∧
    ∀ xs, |F xs| ≤ D * η * env ρ 1 xs := by
  intro Z Z₄ η L L₀ D C F
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hZ : 0 < Z := pow_pos (convexExpMass_pos hρ₀) 4
  have hZ₄ : 0 < Z₄ := pow_pos (convexExpMass_pos (by positivity)) 4
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have htot := StepB.fitted_total heq' hJ hfit
  have hNb := StepB.total_le_envelope hρ₀ hNbd hS.le
  have hEb := StepB.total_le_envelope hρ₀ heBound (by positivity)
  have hηsmall : η ≤ (1 + A) * gm ^ 2 := by
    dsimp only [η]
    nlinarith only [mul_le_mul_of_nonneg_right hKg (sq_nonneg gm),
      mul_le_mul_of_nonneg_right hag hgm.le]
  have hBν : |6 * ν ^ 2 * gm| ≤ 24 * gm := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν₀.le hν.2 2) hgm.le]
  have hWν : |ν ^ 4 * gm ^ 2| ≤ 16 * gm ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν₀.le hν.2 4) (sq_nonneg gm)]
  have hL : |L| ≤ L₀ * gm := by
    apply StepB.coefficient_bound hgm.le hp hinv hBν hWν hNb
      (R := D₀ * Z * (1 + A)) (by positivity) _ hgm₁ htot
    exact hEb.trans (by
      change D₀ * η * Z ≤ D₀ * Z * (1 + A) * gm ^ 2
      nlinarith only [mul_le_mul_of_nonneg_left hηsmall (show 0 ≤ D₀ * Z by positivity)])
  have hηC : η ≤ K' * (gm ^ 3 + a * gm) := by
    dsimp only [η]
    nlinarith only [mul_le_mul_of_nonneg_right hK'₁ (show 0 ≤ a * gm by positivity)]
  have hFbd xs : |F xs| ≤ D * η * env ρ 1 xs := by
    have hf := StepB.projected_entry (P' := P') heq' htot hp.ne' xs
    change F xs = _ at hf
    rw [hf]
    refine ((abs_add_le ..).trans (add_le_add_left (abs_sub _ _) _)).trans ?_
    have hex : |tensorTotal e / tensorTotal P| ≤ 81 * (D₀ * Z) * η := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      refine hEb.trans ?_
      calc
        _ = D₀ * Z * η := by ring
        _ ≤ D₀ * Z * η * (81 * tensorTotal P) :=
          le_mul_of_one_le_right (by positivity) hinv
        _ = _ := by ring
    rw [abs_mul, abs_mul]
    have hPterm := mul_le_mul hex (hPbd xs) (abs_nonneg _) (by positivity)
    have hΔterm := mul_le_mul hL (hdiff xs) (abs_nonneg _) (by positivity)
    have hδ' : gm * |u - ν| ≤ Δ * η := by
      dsimp only [η]
      nlinarith only [mul_le_mul_of_nonneg_left hδ hgm.le, show 0 ≤ Δ * (a * gm) by positivity]
    have hz := StepB.envelope_nonneg (ρ := ρ) xs
    dsimp only [D]
    nlinarith only [heBound xs, hPterm, hΔterm,
      mul_le_mul_of_nonneg_right hδ' (show 0 ≤ L₀ * U * env ρ 1 xs by positivity)]
  refine ⟨?_, ?_, hFbd⟩
  · have hh := StepB.coupling_error hu.1 hu.2 hν.1 hν.2 hp hinv htot
    refine hh.trans ?_
    change 81 * |tensorTotal e| + 16 * |u - ν| * |L| ≤ _
    have hgeom := mul_le_mul hδ hL (abs_nonneg _) (by positivity)
    have hη₃ : K' * gm ^ 3 ≤ K' * (gm ^ 3 + a * gm) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hK'.le
    have h2 := mul_le_mul_of_nonneg_left hηC (show 0 ≤ 81 * (D₀ * Z) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hη₃ (show 0 ≤ 16 * Δ * L₀ by positivity)
    dsimp only [C]
    nlinarith only [hEb, hgeom, h2, h3, show 0 ≤ D * Z₄ * K' * (gm ^ 3 + a * gm) by positivity]
  · have hf := StepB.norm_le_envelope hρ₀ hFbd (by positivity)
    refine hf.trans ?_
    change D * η * Z₄ ≤ _
    have hh := mul_le_mul_of_nonneg_left hηC (show 0 ≤ D * Z₄ by positivity)
    dsimp only [C]
    nlinarith only [hh, show 0 ≤ (81 * (D₀ * Z) + 16 * Δ * L₀) * K' * (gm ^ 3 + a * gm) by positivity]

private theorem estimates (h1 : OneStep.partA.Stmt) (h2 : InterpolatedStep.Stmt)
    (h3 : GaussianStepTerms.Stmt) (h4 : ReferenceTotals.partRef.Stmt) (h5 : StepKernels.Stmt)
    (h6 : GaussianReference.Stmt) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
    ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ K : ℝ, 0 < K → ∀ A : ℝ, 1 ≤ A →
      ∃ D > (0 : ℝ), ∀ᶠ K' in atTop, ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
      ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
        InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ρ, κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a H ν r gm →
        let N := levelSide Q b M (m + 1)
        let t := s.sched m
        let T := s.sched (m + 1)
        let H' := rgStep b N H
        let P := quarticProfile b (m + 1) N ν ((b : ℝ)^2 * t)
        let Nm := stepN b m N ν t
        StepDomain b N H ∧ 0 < tensorTotal P ∧
        (∃ u r' g', IsCoords b (m + 1) N θ T H' u r' g') ∧
        ∀ u r' g', IsCoords b (m + 1) N θ T H' u r' g' →
          let F := fun xs => coordF4 b (m + 1) N T H' u g' xs -
            contractJ b m N ν t (coordF4 b m (b * N) t H ν gm) xs -
            ν ^ 4 * gm ^ 2 * (Nm xs - tensorTotal Nm / tensorTotal P * P xs)
          (|g' - (gm - betaCoef b m N ν t * gm ^ 2)| ≤ C * (gm ^ 3 + a * gm)) ∧
          norm4 ρ F ≤ C * (gm ^ 3 + a * gm) ∧
          ∀ xs, |F xs| ≤ D * (K' * gm ^ 3 + a * gm) * env ρ 1 xs := by
  obtain ⟨α, hα, U, hU, hProfile⟩ := profile_move h6
  obtain ⟨_, _, B, hB, hRef⟩ := h6
  obtain ⟨_, _, _, _, hTot⟩ := h4
  filter_upwards [h1, h2] with ϱ ha hi
  filter_upwards [ha, hi] with κ ha hi
  filter_upwards [ha, hi] with δ ha hi
  filter_upwards [ha, hi] with Λ ha hi
  filter_upwards [ha, hi, h5, Ioc_mem_nhdsGT (half_pos hα)] with ρ ha hi hker hρ
  filter_upwards [ha, hi, eventually_ge_atTop (3 : ℕ)] with b ha hi hb
  intro _ ho
  obtain ⟨C₀, hC₀, ha⟩ := ha ho
  have hi := hi ho
  obtain ⟨_, _, S, hS, hker⟩ := hker b hb ho
  filter_upwards [ha, hi, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with θ ha hi hθ
  filter_upwards [ha, hi] with Λ' ha hi
  filter_upwards [ha, hi] with ς ha hi
  intro Q _ hQ K hK A hA
  obtain ⟨C₁, hC₁, ha⟩ := ha Q hQ
  obtain ⟨C_A, hCA, ha⟩ := ha K hK A hA
  let G := 2 * Real.exp (B / 2) * convexExpMass (2 * ρ)
  let Z := convexExpMass ρ ^ 4
  let Z₄ := convexExpMass (ρ / 4) ^ 4
  let Δ := 2 * C_A + C₀
  let D₀ := C_A * G + C₁ * Δ
  let L₀ := 24 + 81 * (16 * (S * Z) + D₀ * Z * (1 + A))
  let D := D₀ + 81 * (D₀ * Z) * S + L₀ * U * Δ
  have hρ₀ : 0 < ρ := hρ.1
  have hG : 0 < G := by dsimp [G]; exact mul_pos (by positivity) (convexExpMass_pos (by positivity))
  have hZ : 0 < Z := pow_pos (convexExpMass_pos hρ₀) 4
  have hZ₄ : 0 < Z₄ := pow_pos (convexExpMass_pos (by positivity)) 4
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [ha, eventually_ge_atTop (1 : ℝ)] with K' ha hK'₁
  obtain ⟨_, _, ha⟩ := ha
  have hK' : 0 < K' := zero_lt_one.trans_le hK'₁
  have hi := hi Q hQ K hK A hA K' hK'
  let C := (81 * (D₀ * Z) + 16 * Δ * L₀ + D * Z₄) * K'
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [ha, hi, Ioc_mem_nhdsGT (show 0 < 1 / (2 * K') by positivity)] with g ha hi hg
  intro M s m hm H ν r gm a ha₀ hag hw N t T H' P Nm
  have hWin := hw
  obtain ⟨_, _, hc, hrem, hgm, hgm_g, _, _⟩ := hw
  have hKg : K' * gm ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 2 * K' by positivity)).mp hg.2
    nlinarith only [hh, mul_le_mul_of_nonneg_left hgm_g hK'.le]
  have hgm₁ : gm ≤ 1 := (le_mul_of_one_le_left hgm.le hK'₁).trans hKg
  have hM : m + 1 ≤ M := (Nat.succ_le_of_lt hm).trans s.n_le
  have heN : Even N := hQ.2.2.1.mul_right _
  have hTt : T = (b : ℝ)^2 * t := s.sched_succ (NeZero.ne b) m
  obtain ⟨hT, ht⟩ := theta_bound s hm hθ.2
  have hiT : 1 ≤ T * (N : ℝ)^2 := s.one_le_sched_mul_sq hQ hM
  have hit : 1 ≤ t * ((b * N : ℕ) : ℝ)^2 := hc.1.2.1
  have hν := hc.2.1
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hTν := hTot b hb ho N heN (m + 1) ν hν T hT hiT
  have hPtot : tensorTotal P = ((1 + T * tau b (m + 1))⁻¹) ^ 4 := by
    simp only [P, ← hTt]
    exact hTν.2.2.2.2.2.2.1
  obtain ⟨hp, hinv⟩ := total_lower hT (tau_mem_Icc hb (m + 1))
  rw [← hPtot] at hp hinv
  have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, hc.1.1.2.trans hθ.2⟩
  have hinT := hTot b hb ho (b * N) (heN.mul_left _) m ν hν t ht1 hit
  have hmass : matrixTotal (refCov b m (b * N) ν t)⁻¹ ≠ 0 := by
    rw [hinT.2.2.2.1]
    have := ht.1
    have := (tau_mem_Icc hb m).1
    positivity
  obtain ⟨hdom, hE, _, _, _, hcoords, _, hmove⟩ := ha M s m hm H ν r gm a ha₀ hag hWin
  refine ⟨hdom.1, hp, ?_, ?_⟩
  · obtain ⟨⟨u, r', g'⟩, hc', _⟩ := hcoords
    exact ⟨u, r', g', hc'⟩
  intro u r' g' hc' F
  have hu := hc'.2.1
  have hquartic := (hker N heN m ν hν t ht hit).2.2.2.2.2.1
  have hPN (xs) : |Nm xs| + |P xs| ≤ S * env ρ 1 xs :=
    (hquartic xs).trans (mul_le_mul_of_nonneg_left (StepB.envelope_mono (by linarith) xs) hS.le)
  have hPbd xs := (le_add_of_nonneg_left (abs_nonneg (Nm xs))).trans (hPN xs)
  have hNbd xs := (le_add_of_nonneg_right (abs_nonneg (P xs))).trans (hPN xs)
  let P' := quarticProfile b (m + 1) N u T
  have hP' : tensorTotal P' = tensorTotal P := by
    rw [hPtot]
    exact (hTot b hb ho N heN (m + 1) u hu T hT hiT).2.2.2.2.2.2.1
  have hdiff xs : |P xs - P' xs| ≤ U * |u - ν| * env ρ 1 xs := by
    simpa only [P, P', ← hTt] using hProfile b hb ho N heN (m + 1) T hT ν hν u hu ρ ⟨hρ.1, by linarith only [hρ.2, hα]⟩ xs
  let E := fun z : TorusField N => H' z - refQuad b (m + 1) N ν ((b : ℝ)^2 * t) z -
    (∫ φ, stepV b m (b * N) ν t H φ ∂conditionalLaw b (refQuad b m (b * N) ν t) z) +
    1 / 2 * jointCumulant (conditionalLaw b (refQuad b m (b * N) ν t) z)
      ![quarticPart b m (b * N) ν t gm, quarticPart b m (b * N) ν t gm]
  let R := stepVr b m (b * N) ν t r gm H
  let η := K' * gm ^ 3 + a * gm
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hE4 : DerivBound (2 * ρ) 4 E (C_A * η) := hE 4 (by decide) (by decide)
  have hEc : ContDiff ℝ 4 E := hdom.2.2.2.2.1.of_le (by norm_num)
  have hCdiag (z : TorusSite N) : refCov b (m + 1) N ν T z z ≤ B := by
    have hbnd := ((hRef b hb ho).1 N heN (m + 1) ν hν T hT).2.2.2.2.2.2.2.1 hiT z z
    exact (le_abs_self _).trans (by simpa only [coercive_dist_self, add_zero, one_pow, div_one] using hbnd)
  have hET (xs : Fin 4 → TorusSite N) :
      Integrable (fun z => derivEntry 4 E z xs) (refLaw b (m + 1) N ν ((b : ℝ)^2 * t)) ∧
      |refAvgDeriv b (m + 1) N ν T 4 E xs| ≤ C_A * η * G * env (2 * ρ) 1 xs := by
    rw [← hTt]
    exact StepB.stepB_refAvgDeriv_le (show 0 < 2 * ρ by positivity)
      hTν.1 hCdiag (mul_nonneg hCA.le hη) hEc hE4 xs
  have hH8 := hc.1.2.2.1
  have hR8 : DerivBound ρ 8 R (K' * gm ^ 2) := by
    intro z xs
    change |derivEntry 8 (stepVr b m (b * N) ν t r gm H) z xs| ≤ _
    rw [StepB.residual_entry (by decide) (by decide) hH8, StepB.quartic_entry_high (by decide), sub_zero]
    exact hrem.2.2.2.2 z xs
  have hRg := StepB.growth_through_of_top hρ₀.le (by positivity) (StepB.residual_smooth hH8) hR8
  have hRg4 : HasExpGrowthDerivsThrough 4 R :=
    ⟨hRg.1.of_le (by norm_num), fun j hj => hRg.2 j (hj.trans (by decide))⟩
  obtain ⟨hRi, hRs, _, hRread⟩ := (hi M s m hm H ν r gm a ha₀ hag hWin).2.2.2 4 R hRg4
  have hμ : interpEnergy b m (b * levelSide Q b M (m + 1)) ν (s.sched m) H 0 =
      refQuad b m (b * levelSide Q b M (m + 1)) ν (s.sched m) := by
    funext z
    simp only [interpEnergy, zero_mul, add_zero]
  dsimp only at hRi hRs hRread
  simp only [hμ] at hRi hRs hRread
  obtain ⟨hWd, hMmean, hQmean, _, _, ⟨pW, _, hpW⟩, _, hW4, _, _, _⟩ :=
    h3 b hb ho N heN m ν hν t ht hit r gm
  have hiComponents (z : TorusField N) :
      let μ := conditionalLaw b (refQuad b m (b * N) ν t) z
      Integrable (fun φ => ν * r * massQuad b m (b * N) ν t φ) μ ∧
      Integrable (quarticPart b m (b * N) ν t gm) μ ∧ Integrable R μ := by
    intro μ
    have hh := (hWd.2.2.1 z).2.2
    have hmass : Integrable (massQuad b m (b * N) ν t) μ := by
      simpa only [prod_singleton, Matrix.cons_val_zero] using hh {0}
    have hquart : Integrable (quarticPart b m (b * N) ν t gm) μ := by
      simpa only [prod_singleton, Matrix.cons_val_one, Matrix.cons_val_zero] using hh {1}
    exact ⟨hmass.const_mul _, hquart, hRi z⟩
  have heq := StepB.expand_four (b := b) (m := m) (N := N) (t := t) (ν := ν) (r := r) (gm := gm) hH8 hiComponents hMmean hQmean ⟨pW, hpW⟩
    (contDiff_infty.mp hRs 4) hEc
    (fun xs => (hRread xs).2)
    (fun xs => ⟨hWd.2.2.2.2.2.1 xs, hW4 xs⟩)
    (fun xs => (hET xs).1) hc.2.2.1
  have hdt := hmove u r' g' hc'
  have hδ : |u - ν| ≤ Δ * K' * gm ^ 2 := by
    have h1' : K' * gm ^ 3 ≤ gm ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hKg (sq_nonneg gm)]
    have h2' : t ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht1.1.le ht1.2 2
    refine hdt.1.trans ?_
    dsimp only [Δ]
    nlinarith only [mul_le_mul_of_nonneg_left h1' hCA.le,
      mul_le_mul_of_nonneg_right h2' (show 0 ≤ C₀ * K' * gm ^ 2 by positivity),
      mul_le_mul_of_nonneg_right hK'₁ (show 0 ≤ 2 * C_A * gm ^ 2 by positivity)]
  let H₄ := refAvgDeriv b (m + 1) N u T 4 H'
  let J := contractJ b m N ν t (coordF4 b m (b * N) t H ν gm)
  let L := 6 * u ^ 2 * g'
  let e := fun xs => H₄ xs - refAvgDeriv b (m + 1) N ν T 4 H' xs + refAvgDeriv b (m + 1) N ν T 4 E xs
  have heq' xs : H₄ xs = 6 * ν ^ 2 * gm * P xs + J xs + ν ^ 4 * gm ^ 2 * Nm xs + e xs := by
    have he : refAvgDeriv b (m + 1) N ν ((b : ℝ)^2 * t) 4 H' xs =
        6 * ν ^ 2 * gm * P xs + J xs + ν ^ 4 * gm ^ 2 * Nm xs +
          refAvgDeriv b (m + 1) N ν ((b : ℝ)^2 * t) 4 E xs := heq xs
    have heT : refAvgDeriv b (m + 1) N ν T 4 H' xs =
        6 * ν ^ 2 * gm * P xs + J xs + ν ^ 4 * gm ^ 2 * Nm xs +
          refAvgDeriv b (m + 1) N ν T 4 E xs := by
      rwa [hTt]
    dsimp only [e]
    linarith only [heT]
  have heBound xs : |e xs| ≤ D₀ * η * env ρ 1 xs := by
    have hEbd := (hET xs).2
    have hmove₄ := hdt.2.2.2.1 xs
    change |H₄ xs - refAvgDeriv b (m + 1) N ν T 4 H' xs| ≤ _ at hmove₄
    have hsm : gm ^ 2 * |u - ν| ≤ Δ * gm ^ 3 := by
      have hh := mul_le_mul_of_nonneg_left hδ (sq_nonneg gm)
      nlinarith only [hh, mul_le_mul_of_nonneg_right hKg (show 0 ≤ Δ * gm ^ 3 by positivity)]
    have hsm' : C₁ * K' * gm ^ 2 * |u - ν| ≤ C₁ * Δ * η := by
      dsimp only [η]
      nlinarith only [mul_le_mul_of_nonneg_left hsm (show 0 ≤ C₁ * K' by positivity),
        show 0 ≤ C₁ * Δ * (a * gm) by positivity]
    have he₂ : |e xs| ≤ D₀ * η * env (2 * ρ) 1 xs := by
      dsimp only [e]
      refine (abs_add_le ..).trans ((add_le_add hmove₄ hEbd).trans ?_)
      dsimp only [D₀, G]
      nlinarith only [mul_le_mul_of_nonneg_right hsm' (StepB.envelope_nonneg (ρ := 2 * ρ) xs)]
    exact le_trans he₂ (mul_le_mul_of_nonneg_left (StepB.envelope_mono (by linarith) xs) (by positivity))
  have hJ : tensorTotal J = 0 := by
    obtain ⟨hF₄, hF₄₀⟩ := StepB.stepB_coordF4_properties hc hdom.2.1
    exact StepB.contract_total_zero ho hν₀ ht.1 hmass hF₄ hF₄₀
  have hfit : L * tensorTotal P = tensorTotal H₄ := hP' ▸ hc'.2.2.2.2.2.2
  exact errors_of_total hρ₀ hD₀ hΔ hU hS hA hK'₁ hK' hgm hgm₁ hKg ha₀ hag
    hν hu hδ hp hinv hPbd hNbd hdiff heBound heq' hJ hfit

/-- Proposition 8.11, with the quartic error constant chosen before the window size. -/
public theorem quarticStep_of (h1 : OneStep.partA.Stmt) (h2 : InterpolatedStep.Stmt)
    (h3 : GaussianStepTerms.Stmt) (h4 : ReferenceTotals.partRef.Stmt) (h5 : StepKernels.Stmt)
    (h6 : GaussianReference.Stmt) : QuarticStep.Stmt := by
  have h := estimates h1 h2 h3 h4 h5 h6
  filter_upwards [h] with ϱ h
  filter_upwards [h] with κ h
  filter_upwards [h] with δ h
  filter_upwards [h] with Λ h
  filter_upwards [h] with ρ h
  filter_upwards [h] with b h
  intro _ ho
  have h := h ho
  filter_upwards [h] with θ h
  filter_upwards [h] with Λ' h
  filter_upwards [h] with ς h
  intro Q _ hQ K hK A hA
  obtain ⟨D, hD, h⟩ := h Q hQ K hK A hA
  refine ⟨D, hD, ?_⟩
  filter_upwards [h] with K' h
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with g h
  intro M s m hm H ν r gm a ha hag hw
  obtain ⟨hd, hp, hex, h⟩ := h M s m hm H ν r gm a ha hag hw
  exact ⟨hd, hp, hex, fun u r' g' hc => (h u r' g' hc).2⟩

/-- Theorem 8.10(b), obtained from the averaged quartic total. -/
public theorem oneStepPartB_of (h1 : OneStep.partA.Stmt) (h2 : InterpolatedStep.Stmt)
    (h3 : GaussianStepTerms.Stmt) (h4 : ReferenceTotals.partRef.Stmt) (h5 : StepKernels.Stmt)
    (h6 : GaussianReference.Stmt) : OneStep.partB.Stmt := by
  have h := estimates h1 h2 h3 h4 h5 h6
  filter_upwards [h] with ϱ h
  filter_upwards [h] with κ h
  filter_upwards [h] with δ h
  filter_upwards [h] with Λ h
  filter_upwards [h] with ρ h
  filter_upwards [h] with b h
  intro _ ho
  have h := h ho
  filter_upwards [h] with θ h
  filter_upwards [h] with Λ' h
  filter_upwards [h] with ς h
  intro Q _ hQ K hK A hA
  obtain ⟨_, _, h⟩ := h Q hQ K hK A hA
  filter_upwards [h] with K' h
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with g h
  intro M s m hm H ν r gm a ha hag hw
  obtain ⟨hd, hp, _, h⟩ := h M s m hm H ν r gm a ha hag hw
  exact ⟨hd, hp, fun u r' g' hc => (h u r' g' hc).1⟩

end Phi44.Proofs
