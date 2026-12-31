module

public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8b.BareMassStep
import Phi44.Proofs.S8b.Shoot.StopGeometry
import Mathlib.Tactic.Linarith

/-! Apply the step and bare-mass step to the same coordinate family.
All output energies are on their physical sides. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology ContDiff

private theorem shooting_window_transport {b m N P : ℕ} [NeZero b] [NeZero N] [NeZero P]
    (he : N = P) {H : TorusField N → ℝ} {cst : AdmConstants} {t K K' g a ν r G : ℝ} :
    InWindow b m N cst t K K' g a H ν r G ↔
      InWindow b m P cst t K K' g a (transportEnergy he H) ν r G := by
  subst P
  rfl

private theorem shooting_derivative_transport {b m N P : ℕ} [NeZero b] [NeZero N] [NeZero P]
    (he : N = P) {H : ℝ → TorusField N → ℝ} {ϱ' ν t l ε : ℝ} :
    DerivRemainderLE b m N ϱ' ν t (bareDeriv b m H l) ε ↔
      DerivRemainderLE b m P ϱ' ν t (bareDeriv b m (fun s => transportEnergy he (H s)) l) ε := by
  subst P
  rfl

/-- The consequences of the two one-step results used by shooting, at
fixed constants and for a fixed bare coupling. -/
@[expose] public def ShootingStepAt (b Q : ℕ) [NeZero b] [NeZero Q] (cst : AdmConstants)
    (K A K' g Cmass C₂ D : ℝ) : Prop :=
  ∀ (M : ℕ) (s : Stop b cst.θ M) (m : ℕ), m < s.n →
  ∀ (a α β : ℝ), 0 ≤ a → -1 ≤ α → α < β → β ≤ 1 →
  ∀ ν r G : ℝ → ℝ,
    (∀ l ∈ Ioo α β, a ≤ A * G l ∧
      InWindow b m (levelSide Q b M m) cst (s.sched m) K K' g a
        (flowEnergy b Q M l g m) (ν l) (r l) (G l)) →
    ∃ ν' r' G' : ℝ → ℝ,
      ContDiffOn ℝ 1 ν' (Ioo α β) ∧ ContDiffOn ℝ 1 r' (Ioo α β) ∧ ContDiffOn ℝ 1 G' (Ioo α β) ∧
      ∀ l ∈ Ioo α β,
        let H := fun s => flowEnergy b Q M s g m
        let H' := fun s => flowEnergy b Q M s g (m + 1)
        let N' := levelSide Q b M (m + 1)
        let βₘ := betaCoef b m N' (ν l) (s.sched m)
        let z := zCoord b m ν r l
        let z' := zCoord b (m + 1) ν' r' l
        (∃! c : ℝ × ℝ × ℝ, IsCoords b (m + 1) N' cst.θ (s.sched (m + 1)) (H' l) c.1 c.2.1 c.2.2) ∧
        IsCoords b (m + 1) N' cst.θ (s.sched (m + 1)) (H' l) (ν' l) (r' l) (G' l) ∧
        IsAdmissible cst b (m + 1) N' (K * √(G' l)) (H' l) ∧
        RemainderLE b (m + 1) N' cst.ϱ' cst.θ (s.sched (m + 1)) (H' l) (ν' l) (r' l) (G' l) (K' * G' l ^ 2) ∧
        (∀ φ, DifferentiableAt ℝ (fun s => H' s φ) l) ∧
        |r' l - (b : ℝ) ^ 2 * r l| ≤ Cmass * (G l ^ 2 + a * G l) ∧
        |ν' l - ν l| ≤ D * G l ^ 2 ∧
        |G' l - (G l - βₘ * G l ^ 2)| ≤ D * (G l ^ 3 + a * G l) ∧
        (∀ ε : ℝ, DerivRemainderLE b (m + 1) N' cst.ϱ' (ν' l) (s.sched (m + 1))
            (bareDeriv b (m + 1) H' l) ε →
          ((b : ℝ) ^ (m + 1))⁻¹ ^ 2 * |deriv ν' l| ≤ D * ε) ∧
        (0 < z →
          DerivRemainderLE b m (levelSide Q b M m) cst.ϱ' (ν l) (s.sched m)
            (bareDeriv b m H l) (K' * G l * z) →
          |z' / z - (1 - βₘ * G l / 3)| ≤ D * (G l ^ 2 + a) ∧
          DerivRemainderLE b (m + 1) N' cst.ϱ' (ν' l) (s.sched (m + 1))
            (bareDeriv b (m + 1) H' l) ((K' * G l * z) / 2 + C₂ * G l * z))

/-- The two step hypotheses provide a common uniform rule. The wall
increment and derivative remainder constants are chosen before the
window threshold. -/
public theorem shooting_step_application (hstep : OneStep.Stmt) (hbare : BareMassStep.Stmt) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
    ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
    ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ᶠ K in atTop, 0 < K ∧ ∀ A ≥ (1 : ℝ), ∃ Cmass > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ᶠ K' in atTop, 0 ≤ K' ∧ ∃ D > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ShootingStepAt b Q ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ K A K' g Cmass C₂ D := by
  obtain ⟨ha, hb, hc⟩ := hstep
  filter_upwards [ha, hb, hc, hbare] with ϱ ha hb hc hd
  filter_upwards [ha, hb, hc, hd] with κ ha hb hc hd
  filter_upwards [ha, hb, hc, hd] with δ ha hb hc hd
  filter_upwards [ha, hb, hc, hd] with Λ ha hb hc hd
  filter_upwards [ha, hb, hc, hd] with ϱ' ha hb hc hd
  filter_upwards [ha, hb, hc, hd] with b ha hb hc hd
  intro _ hodd
  obtain ⟨CA₀, hCA₀, ha⟩ := ha hodd
  have hb' := hb hodd
  have hc' := hc hodd
  have hd' := hd hodd
  filter_upwards [ha, hb', hc', hd'] with θ ha hb hc hd
  filter_upwards [ha, hb, hc, hd] with Λ' ha hb hc hd
  filter_upwards [ha, hb, hc, hd] with ς ha hb hc hd
  intro Q _ hQ
  obtain ⟨CA₁, hCA₁, ha⟩ := ha Q hQ
  have hb := hb Q hQ
  filter_upwards [hc Q hQ, hd Q hQ, eventually_gt_atTop (0 : ℝ)] with K hc hd hK
  refine ⟨hK, fun A hA => ?_⟩
  obtain ⟨CA, hCA, ha⟩ := ha K hK A hA
  obtain ⟨CM, hCM, hc⟩ := hc A hA
  obtain ⟨CE, hCE, hd⟩ := hd A hA
  refine ⟨CM, hCM, CE, hCE, ?_⟩
  filter_upwards [ha, hb K hK A hA, hc, hd, eventually_ge_atTop (0 : ℝ)] with K' ha hb hc hd hK'
  obtain ⟨CAt, hCAt, ha⟩ := ha
  obtain ⟨CB, hCB, hb⟩ := hb
  obtain ⟨CD, hCD, hd⟩ := hd
  let D := CA * (1 + K') + CA₀ * K' * θ ^ 2 + CB + CD
  have hD₁ : CA * (1 + K') + CA₀ * K' * θ ^ 2 ≥ 0 := by positivity
  have hD : 0 < D := by dsimp [D]; linarith only [hD₁, hCB, hCD]
  have hDB : CB ≤ D := by dsimp [D]; linarith only [hD₁, hCD]
  have hDD : CD ≤ D := by dsimp [D]; linarith only [hD₁, hCB]
  refine ⟨hK', D, hD, ?_⟩
  filter_upwards [ha, hb, hc, hd,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with g ha hb hc hd hg₁
  intro M s m hm a α β ha₀ hα hαβ hβ ν r G hwin
  have hmM : m + 1 ≤ M := hm.trans_le s.n_le
  have he := levelSide_succ Q b M m hmM
  let cst : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
  have hsWin (l : ℝ) (hl : l ∈ Ioo α β) :
      a ≤ A * G l ∧ InWindow b m (b * levelSide Q b M (m + 1)) cst (s.sched m) K K' g a
        (stepEnergy b Q M l g m) (ν l) (r l) (G l) := by
    refine ⟨(hwin l hl).1, ?_⟩
    rw [stepEnergy_eq b Q M l g m hmM]
    exact (shooting_window_transport he).mp (hwin l hl).2
  obtain ⟨_, _, _, ν', r', G', hν', hr', hG', hco', hbare'⟩ :=
    hd M s m hm a ha₀ α β hα hαβ hβ ν r G hsWin
  refine ⟨ν', r', G', hν', hr', hG', fun l hl => ?_⟩
  have hw := (hsWin l hl).2
  have hallow := (hsWin l hl).1
  let H := stepEnergy b Q M l g m
  have hnext := flowEnergy_succ b Q M l g m hmM
  have hco : IsCoords b (m + 1) (levelSide Q b M (m + 1)) θ (s.sched (m + 1))
      (rgStep b (levelSide Q b M (m + 1)) H) (ν' l) (r' l) (G' l) := hnext ▸ hco' l hl
  obtain ⟨_, _, _, _, _, hun, _, hνest⟩ := ha M s m hm H (ν l) (r l) (G l) a ha₀ hallow hw
  obtain ⟨hrmass, hrem, hadm⟩ := (hc M s m hm H (ν l) (r l) (G l) a ha₀ hallow hw).2
    (ν' l) (r' l) (G' l) hco
  have hGest := (hb M s m hm H (ν l) (r l) (G l) a ha₀ hallow hw).2.2 (ν' l) (r' l) (G' l) hco
  obtain ⟨hνinc, _⟩ := hνest (ν' l) (r' l) (G' l) hco
  obtain ⟨_, hdiff, _, _, _, hder, hrat⟩ := hbare' l hl
  have hG₀ : 0 < G l := hw.2.2.2.2.1
  have hG₁ : G l ≤ 1 := hw.2.2.2.2.2.1.trans (by linarith only [hg₁])
  have ht := shooting_sched_mem s hm.le
  have htsq : (s.sched m) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
  have hνbound : |ν' l - ν l| ≤ D * G l ^ 2 := by
    refine hνinc.trans ?_
    have hcube := mul_le_mul_of_nonneg_left hG₁ (sq_nonneg (G l))
    have hh := mul_le_mul_of_nonneg_left hcube hK'
    have hh' := mul_le_mul_of_nonneg_left hh hCA.le
    have hh'' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htsq (mul_nonneg hCA₀.le hK')) (sq_nonneg (G l))
    dsimp [D]
    nlinarith only [hh', hh'', mul_nonneg hCB.le (sq_nonneg (G l)), mul_nonneg hCD.le (sq_nonneg (G l))]
  dsimp only [H] at hun hadm hrem
  rw [← hnext] at hun hadm hrem
  refine ⟨hun, hco' l hl, hadm, hrem, hdiff, hrmass, hνbound,
    hGest.trans (mul_le_mul_of_nonneg_right hDB (by positivity)), ?_, ?_⟩
  · intro ε hε
    have hε₀ : 0 ≤ ε := by
      have hh := hε.2.2.2.2.2.2.1 0
      refine le_trans ?_ hh
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    exact (hder ε hε).1.trans (mul_le_mul_of_nonneg_right hDD hε₀)
  · intro hz hR
    have hRT := (shooting_derivative_transport he).mp hR
    have hRT' : DerivRemainderLE b m (b * levelSide Q b M (m + 1)) ϱ' (ν l) (s.sched m)
        (bareDeriv b m (fun s => stepEnergy b Q M s g m) l)
        (K' * G l * zCoord b m ν r l) := by
      simpa only [stepEnergy_eq b Q M _ g m hmM] using hRT
    obtain ⟨hZ, hR'⟩ := hrat hz hRT'
    exact ⟨hZ.trans (mul_le_mul_of_nonneg_right hDD (by positivity)), hR' _ hRT'⟩

end Phi44.Proofs
