module

public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Defs.S9.TunedFlow
import Phi44.Statements.S9.CriticalFlow
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coupling recursion on arbitrary stops

At a stop, the tuned window has allowance zero. The quartic expansion and
coefficient estimates give a single recurrence uniform in the depth and
terminal mass, as used in Proposition 1.1 at line 3004.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

private theorem chi_transport_window {b m N P : ℕ} [NeZero b] [NeZero N] [NeZero P] (e : N = P)
    {H : TorusField N → ℝ} {cst : AdmConstants} {t K W g a ν r x : ℝ}
    (h : InWindow b m N cst t K W g a H ν r x) :
    InWindow b m P cst t K W g a (transportEnergy e H) ν r x := by
  subst P
  have he : transportEnergy rfl H = H := by
    funext φ
    congr 1
  rwa [he]

/-- The bare mass and neighborhood coordinates of one stop. Several estimates
use their values at the bare mass, while the tangent uses their derivatives. -/
public structure ChiStopCoordinates (D : TunedSetup) (g c C : ℝ) {M : ℕ} (s : Stop D.b D.θ M) where
  mass : ℝ
  isStop : IsStopMass D.b D.Q M D.θ g s.n s.θ' D.Cbar D.K' mass
  domain : Set ℝ
  near_mass : domain ∈ 𝓝 mass
  stiffness : ℕ → ℝ → ℝ
  remainder : ℕ → ℝ → ℝ
  coupling : ℕ → ℝ → ℝ
  coords : IsFlowCoords D.b D.Q M D.θ g s.sched s.n domain stiffness remainder coupling
  initial_derivative : |zCoord D.b 0 (stiffness 0) (remainder 0) mass - 1| ≤
    C * (g + s.θ' / (D.ell s.n) ^ 2)
  initial_coupling : |coupling 0 mass - g| ≤ C * g * (g + s.θ' / (D.ell s.n) ^ 2)
  bounds : ∀ m ≤ s.n,
    c / (g⁻¹ + m) ≤ coupling m mass ∧ coupling m mass ≤ C / (g⁻¹ + m) ∧
    |stiffness m mass - 1| ≤ 1 / 4
  step : ∀ m < s.n, let x := coupling m mass
    |coupling (m + 1) mass - (x - (9 * Real.log D.b / (8 * Real.pi ^ 2)) * x ^ 2)| ≤
      C * (x ^ 3 + ((D.ell m) ^ (-c) + (D.ell m / D.ell s.n) ^ c) * x ^ 2)

/-- The normalized derivative `ẑ_m` used in the stop comparisons. -/
@[expose] public noncomputable def ChiStopCoordinates.normalizedDerivative
    {D : TunedSetup} {g c C : ℝ} {M : ℕ} {s : Stop D.b D.θ M}
    (T : ChiStopCoordinates D g c C s) (m : ℕ) : ℝ :=
  zCoord D.b m (T.stiffness m) (T.remainder m) T.mass / (T.coupling m T.mass) ^ (1 / 3 : ℝ)

/-- At every stop there are neighborhood coordinates satisfying the uniform
coupling recursion and the initial derivative estimate. -/
public theorem chi_stop_recursion_of (hTune : TunedMass.Stmt) (hStep : OneStep.Stmt)
    (hCoef : FlowCoefficients.Stmt) :
    TunedSetup.Eventually fun D => 3 ≤ D.b ∧ ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (M : ℕ) (s : Stop D.b D.θ M),
        (∃! mass, IsStopMass D.b D.Q M D.θ g s.n s.θ' D.Cbar D.K' mass) ∧
        Nonempty (ChiStopCoordinates D g c C s) := by
  have hB := hStep.2.1
  unfold TunedMass.Stmt at hTune
  unfold OneStep.partB.Stmt at hB
  unfold FlowCoefficients.Stmt at hCoef
  obtain ⟨ϱ, hTune, hB⟩ := (hTune.and hB).exists
  unfold TunedSetup.Eventually
  filter_upwards [hTune, hB] with κ hTune hB
  obtain ⟨δ, hTune, hB⟩ := (hTune.and hB).exists
  obtain ⟨Λ, hTune, hB⟩ := (hTune.and hB).exists
  obtain ⟨ϱ', hTune, hB, hCoef⟩ := (hTune.and (hB.and hCoef)).exists
  filter_upwards [hTune, hB, hCoef, eventually_ge_atTop (3 : ℕ)] with b hTune hB hCoef hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hTune hodd, hB hodd, hCoef hodd] with θ hTune hB hCoef
  obtain ⟨Λ', hTune, hB⟩ := (hTune.and hB).exists
  obtain ⟨ς, hTune, hB⟩ := (hTune.and hB).exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K, hTune, hK⟩ := ((hTune Q hratio).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨ct, hct, Ct, hCt, hTune⟩ := hTune
  obtain ⟨cc, hcc, Cc, hCc, hCoef⟩ := hCoef Q hratio
  have hB := hB Q hratio K hK 1 le_rfl
  have hw : Tendsto (fun W : ℝ => Ct * W) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hCt).2 tendsto_id
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune, hw.eventually hB] with W hTune hB
  obtain ⟨Cb, hCb, hB⟩ := hB
  let c := min ct cc
  let C := Ct + Cb + Cc
  have hc : 0 < c := lt_min hct hcc
  have hC : 0 < C := by dsimp [C]; positivity
  have hCtC : Ct ≤ C := le_add_of_nonneg_right (by positivity : 0 ≤ Cb + Cc) |>.trans_eq
    (by dsimp only [C]; ring)
  have hCbC : Cb ≤ C := by dsimp only [C]; linarith only [hCt, hCc]
  have hCcC : Cc ≤ C := by dsimp only [C]; linarith only [hCt, hCb]
  refine ⟨hb, c, hc, C, hC, ?_⟩
  filter_upwards [hTune, hB, self_mem_nhdsWithin] with g hTune hB hg
  have hg₀ : 0 < g := hg
  intro M s
  refine ⟨(hTune M s).1, ?_⟩
  obtain ⟨mass, hmass⟩ := (hTune M s).1.exists
  obtain ⟨α, β, hα, hβ, hUniq, hInfo⟩ := (hTune M s).2 mass hmass
  obtain ⟨ν, rem, gm, hCoords⟩ := hUniq.exists_isFlowCoords
  have hl : mass ∈ Set.Ioo α β := ⟨hα, hβ⟩
  have hi := hInfo ν rem gm hCoords
  have hwin (j : ℕ) (hj : j ≤ s.n) := (hi.1 j hj).2.2.2 mass hl
  have hpos : 0 ≤ g + s.θ' / ((b : ℝ) ^ s.n) ^ 2 :=
    add_nonneg hg₀.le (div_nonneg s.θ'_pos.le (sq_nonneg _))
  refine ⟨⟨mass, hmass, Set.Ioo α β, Ioo_mem_nhds hα hβ, ν, rem, gm, hCoords,
    hi.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCtC hpos),
    hi.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtC hg₀.le) hpos),
    ?_, ?_⟩⟩
  · intro j hj
    have hgden : 0 ≤ g⁻¹ + (j : ℝ) := by positivity
    obtain ⟨_, _, _, hlo, hhi, _⟩ := hi.2.2.2.2 j hj
    exact ⟨(div_le_div_of_nonneg_right (min_le_left _ _) hgden).trans hlo,
      hhi.trans (div_le_div_of_nonneg_right hCtC hgden), (hwin j hj).2.2.2.2.2.2.1⟩
  · intro m hm
    let N := levelSide Q b M (m + 1)
    let H := stepEnergy b Q M mass g m
    let x := gm m mass
    let v := ν m mass
    let t := s.sched m
    have hmn : m + 1 ≤ s.n := hm
    have hmM : m + 1 ≤ M := hmn.trans s.n_le
    have hW := chi_transport_window (levelSide_succ Q b M m hmM) (hwin m hm.le)
    rw [← stepEnergy_eq _ _ _ _ _ _ hmM] at hW
    have hx : 0 < x := hW.2.2.2.2.1
    have hv : v ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
      have hh := abs_le.mp hW.2.2.2.2.2.2.1
      constructor <;> linarith only [hh.1, hh.2]
    have hnext : IsCoords b (m + 1) N θ (s.sched (m + 1)) (rgStep b N H)
        (ν (m + 1) mass) (rem (m + 1) mass) (gm (m + 1) mass) := by
      rw [← flowEnergy_succ b Q M mass g m hmM]
      exact hCoords (m + 1) hmn _ hl
    have hgstep := (hB M s m hm H v _ x 0 le_rfl (by simpa only [one_mul] using hx.le) hW).2.2 _ _ _ hnext
    simp only [zero_mul, add_zero] at hgstep
    let p : ℝ := (b : ℝ) ^ m
    let q : ℝ := (b : ℝ) ^ s.n
    let e := p ^ (-c) + (p / q) ^ c
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hp : 1 ≤ p := one_le_pow₀ hb₁
    have hq : 0 < q := by positivity
    have hpq : p / q ≤ 1 := (div_le_one hq).2 (pow_le_pow_right₀ hb₁ hm.le)
    have he : p ^ (-cc) + (p / q) ^ cc ≤ e :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg (min_le_right ct cc)))
        (Real.rpow_le_rpow_of_exponent_ge (by positivity) hpq (min_le_right ct cc))
    have hco := ((hCoef M s m hm).1 v hv).2.2.2
    have hco' : |betaCoef b m N v t - (9 * Real.log b / (8 * Real.pi ^ 2))| ≤ Cc * e :=
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hco).trans (mul_le_mul_of_nonneg_left he hCc.le)
    change |gm (m + 1) mass - (x - (9 * Real.log b / (8 * Real.pi ^ 2)) * x ^ 2)| ≤ C * (x ^ 3 + e * x ^ 2)
    have heq : gm (m + 1) mass - (x - (9 * Real.log b / (8 * Real.pi ^ 2)) * x ^ 2) =
        (gm (m + 1) mass - (x - betaCoef b m N v t * x ^ 2)) -
          (betaCoef b m N v t - (9 * Real.log b / (8 * Real.pi ^ 2))) * x ^ 2 := by ring
    rw [heq]
    have hh := (abs_sub _ _).trans (add_le_add hgstep (show
        |(betaCoef b m N v t - (9 * Real.log b / (8 * Real.pi ^ 2))) * x ^ 2| ≤ Cc * e * x ^ 2 by
          rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
          exact mul_le_mul_of_nonneg_right hco' (sq_nonneg x)))
    refine hh.trans ?_
    have he₀ : 0 ≤ e := by dsimp only [e, p, q]; positivity
    linarith only [mul_le_mul_of_nonneg_right hCbC (pow_nonneg hx.le 3),
      mul_le_mul_of_nonneg_right hCcC (mul_nonneg he₀ (sq_nonneg x))]

end Phi44.Proofs
