module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.S8b.Waves

/-!
# Two tuned tori at the same levels, and the lattice form of `I` (paper, Section 11.2, lines 3579–3603)

The tuned tori are those of one `T : TunedFlow D g` (`Defs/S9/TunedFlow.lean`): the tuned torus of depth
`M` (`𝖠`) has the side `L = Q b^M`, the tuned mass `λ_M = T.lam M`, the energies `H_i = flowEnergy b Q M λ_M g i`, the laws
`T.law M i` of `φ_i`, the coordinates `ν_i = T.nu M i`, `g_i = T.coup M i` and the schedule `t_i = schedAt b M θ i`. The tuned
torus `𝖡` of depth `M - 1` has the side `L/b`; "its level `i - 1` lives on the torus of side `L/ℓ_i`, as `φ_i` does, and has
the scheduled mass `t_i`; we call this level `i` of `𝖡`" (line 3600). Primes mark its objects. Its tuned mass, energies and
coordinates are those of the same `T` at depth `M - 1` (one family of tuned tori, line 445), and
`schedAt b (M - 1) θ (i - 1) = schedAt b M θ i`.

* `prime_side_eq`: `levelSide Q b (M - 1) (i - 1) = levelSide Q b M i` for `i ≥ 1`.
* `primeEnergy T M i = H_i^𝖡`: the energy at level `i - 1` of the tuned torus of depth `M - 1`, on the torus at level `i` of
  `𝖠` (`transportEnergy`).
* `primeNu T M i = ν_i' = ν_{i-1}^{(M-1)}`, `primeG T M i = g_i' = g_{i-1}^{(M-1)}` (line 3631).
* `twoToriQ T M i = 𝗊_i = ν_i²g_i - ν_i'²g_i'` (line 3602).
* `latticeBlockIntegral b m N ν t = I_m = ∑_x (J_{0,m}C_m)(x, 0)⁴` (e.Am, line 3590), with `J_{0,m} = condMean b 0 m N ν t` and
  `C_m = refCov b m N ν t`; the paper evaluates it at `ν = ν_m^{(M)}`, `t = t_m`.

The fields of `T` at depth `M - 1` are constrained only for `M - 1 ≥ 1` (`TunedFlow.isTunedMass`); every statement that reads
the primed objects takes `M ≥ M₀` with `M₀` existential, and states `2m + 1 < M`.
-/

@[expose] public noncomputable section

namespace Phi44

theorem prime_side_eq (Q b M i : ℕ) (hi : 1 ≤ i) : levelSide Q b (M - 1) (i - 1) = levelSide Q b M i := by
  unfold levelSide
  rw [show M - 1 - (i - 1) = M - i by omega]

/-- `H_i^𝖡`: the energy at level `i - 1` of the tuned torus of depth `M - 1`, read on the torus at level `i` of the tuned torus
of depth `M` (paper, line 3600); junk for `i = 0`. -/
def primeEnergy {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M i : ℕ) : TorusField (levelSide D.Q D.b M i) → ℝ :=
  if hi : 1 ≤ i then
    transportEnergy (prime_side_eq D.Q D.b M i hi) (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (i - 1))
  else fun _ => 0

/-- `ν_i' = ν_{i-1}^{(M-1)}` (paper, line 3631). -/
def primeNu {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M i : ℕ) : ℝ := T.nu (M - 1) (i - 1)

/-- `g_i' = g_{i-1}^{(M-1)}` (paper, line 3631). -/
def primeG {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M i : ℕ) : ℝ := T.coup (M - 1) (i - 1)

/-- `𝗊_i = ν_i²g_i - ν_i'²g_i'` (paper, line 3602). -/
def twoToriQ {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M i : ℕ) : ℝ :=
  T.nu M i ^ 2 * T.coup M i - primeNu T M i ^ 2 * primeG T M i

/-- `I_m = ∑_x (J_{0,m}C_m)(x, 0)⁴` (e.Am, paper line 3590) at the stiffness `ν` and the mass `t`, on the torus whose level
`m` has side `N`. -/
def latticeBlockIntegral (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ) : ℝ :=
  ∑ x, ((condMean b 0 m N ν t * refCov b m N ν t) x 0) ^ 4

end Phi44
