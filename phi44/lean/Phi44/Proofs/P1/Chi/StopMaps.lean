module

public import Phi44.Proofs.P1.Chi.StopRecursion
public import Phi44.Statements.S8b.MovingStop
import Mathlib.Tactic.Linarith

/-!
# Stop maps and their neighborhood coordinates

A stop map is assembled from the unique masses of Theorem 8.15. Its
derivative and endpoint jumps are supplied by Proposition 8.16
(paper lines 2358–2368), including the matching endpoint at the tuned mass.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- The interval of terminal masses (paper line 398). -/
@[expose] public def chi_last_masses (D : TunedSetup) : Set ℝ :=
  Set.Icc (D.θ / (D.b : ℝ) ^ 2) D.θ

/-- The stop mass as a function of its terminal mass. Its extension outside
the terminal-mass interval is immaterial to the within derivative. -/
@[expose] public noncomputable def chi_stop_map {D : TunedSetup} {g c C : ℝ}
    (T : ∀ M : ℕ, ∀ s : Stop D.b D.θ M, ChiStopCoordinates D g c C s)
    (hb : 3 ≤ D.b) (ho : Odd D.b) (hθ : 0 < D.θ) (M n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ n ∧ n ≤ M ∧ x ∈ chi_last_masses D then
    (T M ⟨n, x, hb, ho, hθ, h.1, h.2.1, h.2.2.1, h.2.2.2⟩).mass else 0

/-- Evaluation at a valid stop recovers its bare mass. -/
public theorem chi_stop_map_eq {D : TunedSetup} {g c C : ℝ}
    (T : ∀ M : ℕ, ∀ s : Stop D.b D.θ M, ChiStopCoordinates D g c C s)
    (hb : 3 ≤ D.b) (ho : Odd D.b) (hθ : 0 < D.θ) {M : ℕ} (s : Stop D.b D.θ M) :
    chi_stop_map T hb ho hθ M s.n s.θ' = (T M s).mass := by
  rw [chi_stop_map, dite_eq_left ⟨s.one_le_n, s.n_le, s.lower, s.upper⟩]

/-- Matched terminal interval and the large-depth reference mass. -/
public theorem chi_tuned_mass_is_tuned {D : TunedSetup} {g c C : ℝ}
    (T : ∀ M : ℕ, ∀ s : Stop D.b D.θ M, ChiStopCoordinates D g c C s)
    (hb : 3 ≤ D.b) (ho : Odd D.b) (hθ : 0 < D.θ) {M : ℕ} (hM : 1 ≤ M) :
    IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (chi_stop_map T hb ho hθ M M D.θ) := by
  let s := Stop.last D.b D.θ M hM hb ho hθ
  exact (chi_stop_map_eq T hb ho hθ s).symm ▸ (T M s).isStop

/-- The finite stop maps and their neighborhood tangent estimates for a
single setup and bare coupling. -/
public structure ChiRegularStops (D : TunedSetup) (g c C E : ℝ) where
  three_le_b : 3 ≤ D.b
  odd_b : Odd D.b
  theta_pos : 0 < D.θ
  coords : ∀ M : ℕ, ∀ s : Stop D.b D.θ M, ChiStopCoordinates D g c C s
  regular : ∀ M n, 1 ≤ n → n ≤ M →
    ContDiffOn ℝ 1 (chi_stop_map coords three_le_b odd_b theta_pos M n) (chi_last_masses D)
  tangent : ∀ M (s : Stop D.b D.θ M),
    let Qs := coords M s
    |derivWithin (chi_stop_map coords three_le_b odd_b theta_pos M s.n) (chi_last_masses D) s.θ' *
        ((D.ell s.n) ^ 2 * zCoord D.b s.n (Qs.stiffness s.n) (Qs.remainder s.n) Qs.mass) - 1|
      ≤ E * Qs.coupling s.n Qs.mass
  ratio : ∀ M (s : Stop D.b D.θ M) i, i ≤ s.n →
    let Qs := coords M s
    |Qs.normalizedDerivative s.n / Qs.normalizedDerivative i - 1| ≤ E * Qs.coupling i Qs.mass
  mass_difference : ∀ M (s : Stop D.b D.θ M),
    |(coords M s).mass - chi_stop_map coords three_le_b odd_b theta_pos M M D.θ| ≤
      E * ((D.ell s.n) ^ 2)⁻¹ * (1 + g * s.n) ^ (1 / 3 : ℝ)
  mass_bound : ∀ M (s : Stop D.b D.θ M),
    |(coords M s).mass - -(3 * g * latticeGreen 0)| ≤ E * (g ^ 2 + ((D.ell s.n) ^ 2)⁻¹)
  jump : ∀ M (s : Stop D.b D.θ M), s.n < M →
    |chi_stop_map coords three_le_b odd_b theta_pos M s.n (D.θ / (D.b : ℝ) ^ 2) -
      chi_stop_map coords three_le_b odd_b theta_pos M (s.n + 1) D.θ| ≤
      E * ((D.ell s.n) ^ 2)⁻¹ * ((g⁻¹ + s.n) ^ 2)⁻¹ * (1 + g * s.n) ^ (1 / 3 : ℝ)

/-- The bare mass map of the regular stops. -/
@[expose] public noncomputable def ChiRegularStops.mass {D : TunedSetup} {g c C E : ℝ}
    (R : ChiRegularStops D g c C E) : ℕ → ℕ → ℝ → ℝ :=
  chi_stop_map R.coords R.three_le_b R.odd_b R.theta_pos

/-- The moving-stop theorem, applied to the masses supplied by the
finite-stop recursion. -/
public theorem chi_stop_maps_of (hR : TunedMass.Stmt) (hS : OneStep.Stmt)
    (hC : FlowCoefficients.Stmt) (hMo : MovingStop.Stmt) :
    TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ E > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), Nonempty (ChiRegularStops D g c C E) := by
  classical
  have hRe := chi_stop_recursion_of hR hS hC
  unfold TunedSetup.Eventually at hRe ⊢
  unfold MovingStop.Stmt at hMo
  filter_upwards [hRe] with κ hRe
  filter_upwards [hRe, hMo] with b hRe hMo
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hRe bpos hodd, hMo hodd] with θ hRe hMo
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hRe Q Qpos hratio, hMo Q hratio] with Cbar hRe hMo
  filter_upwards [hRe, hMo] with W hRe hMo
  obtain ⟨hb, c, hc, C, hC, hRe⟩ := hRe
  obtain ⟨E, hE, hMo⟩ := hMo
  refine ⟨c, hc, C, hC, E, hE, ?_⟩
  filter_upwards [hRe, hMo] with g hRe hMo
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, W, bpos, Qpos⟩
  let T (M : ℕ) (s : Stop D.b D.θ M) := Classical.choice (hRe M s).2
  let F := chi_stop_map T hb hodd hratio.1
  have hF (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) (x : ℝ)
      (hx : x ∈ chi_last_masses D) : IsStopMass b Q M θ g n x Cbar W (F M n x) := by
    let s : Stop D.b D.θ M := ⟨n, x, hb, hodd, hratio.1, hn, hnM, hx.1, hx.2⟩
    have he : F M n x = (T M s).mass := chi_stop_map_eq T hb hodd hratio.1 s
    rw [he]
    exact (T M s).isStop
  have hMov (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) :=
    hMo M n hn hnM (F M n) (hF M n hn hnM) (F M M θ)
      (chi_tuned_mass_is_tuned T hb hodd hratio.1 (hn.trans hnM))
  have hEst (M : ℕ) (s : Stop D.b D.θ M) :=
    hMov M s.n s.one_le_n s.n_le
  have hAt (M : ℕ) (s : Stop D.b D.θ M) :=
    (hEst M s).2.1 s.θ' (show s.θ' ∈ chi_last_masses D from ⟨s.lower, s.upper⟩)
  have eMass (M : ℕ) (s : Stop D.b D.θ M) : F M s.n s.θ' = (T M s).mass :=
    chi_stop_map_eq T hb hodd hratio.1 s
  have hTan (M : ℕ) (s : Stop D.b D.θ M) := by
    have hh := hAt M s
    rw [eMass M s] at hh
    let Qs := T M s
    exact hh.1 Qs.domain Qs.near_mass Qs.stiffness Qs.remainder Qs.coupling Qs.coords
  refine ⟨⟨hb, hodd, hratio.1, T, fun M n hn hnM => (hMov M n hn hnM).1,
    fun M s => (hTan M s).1, ?_, ?_, ?_, ?_⟩⟩
  · intro M s i hi
    let Qs := T M s
    change |Qs.normalizedDerivative s.n / Qs.normalizedDerivative i - 1| ≤ _
    have eNorm : Qs.normalizedDerivative s.n / Qs.normalizedDerivative i =
        zCoord b s.n (Qs.stiffness s.n) (Qs.remainder s.n) Qs.mass * Qs.coupling i Qs.mass ^ (1 / 3 : ℝ) /
          (zCoord b i (Qs.stiffness i) (Qs.remainder i) Qs.mass * Qs.coupling s.n Qs.mass ^ (1 / 3 : ℝ)) := by
      unfold ChiStopCoordinates.normalizedDerivative
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div, mul_comm
        (Qs.coupling s.n Qs.mass ^ (1 / 3 : ℝ))]
    rw [eNorm]
    exact (hTan M s).2 i hi
  · intro M s
    rw [← eMass M s]
    exact (hAt M s).2.1
  · intro M s
    rw [← eMass M s]
    exact (hAt M s).2.2
  · intro M s hlt
    have hend : θ / (b : ℝ) ^ 2 ≤ θ := s.lower.trans s.upper
    exact (hEst M s).2.2 hlt _ _
      (hF M s.n s.one_le_n s.n_le _ ⟨le_rfl, hend⟩)
      (hF M (s.n + 1) (by omega) hlt _ ⟨hend, le_rfl⟩)

end Phi44.Proofs
