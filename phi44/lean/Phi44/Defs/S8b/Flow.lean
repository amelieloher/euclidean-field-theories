module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S7.FirstEnergy

/-!
# The energies of the flow, their coordinates, the stop masses and the tuned mass (paper, Sections 3 and 8.3–8.4)

The torus of depth `M` has side `L = Q b^M` and its level `m` the side `levelSide Q b M m = Q b^{M-m}`.

* `transportEnergy h H`: an energy on the torus of side `N` read on the torus of side `N'`, for `h : N = N'`.
* `flowEnergy b Q M λ g m = H_m`: `H_0 = firstEnergy` (the energy of `φ_0`, paper line 901, Proposition 7.5) and
  `H_{m+1} = rgStep b (levelSide (m+1)) H_m` (`e.Rmap`, line 284), with `H_m` transported to the side
  `b * levelSide (m+1) = levelSide m`. For `m > M` the value is junk (`0`); the paper never uses it. The additive constant
  is the one of `rgStep`; the paper defines `H_m` up to a constant and uses only its derivatives in the field, and the
  derivative `∂_λ H_m` only through its derivatives in the field (line 2187). `rgStep` is a literal formula (junk `0` where an
  integral diverges, `Defs/S7/Energy.lean`); `H_{m+1}` is the paper's energy where `StepDomain` holds for
  `H_m`, which `FlowDomain.Stmt` (`Statements/Background/FlowDomain.lean`) asserts at every bare mass, every `g > 0` and every
  `m < M`. Every statement of `S8b` about the flow is read with it.
* `stepEnergy b Q M λ g m = H_m` on the side `b * levelSide (m+1)`, the type of `rgStep` and of `t.step`.
* `schedAt b n θ' m = θ' b^{2(m-n)}`, the schedule of the stop `(n, θ')` (equal to `Stop.sched`).
* `IsFlowCoords … t n S ν r gm`: the functions `ν r gm : ℕ → ℝ → ℝ` are coordinates of `H_m(λ)` with mass `t m`
  (Definition 8.1) for all `m ≤ n`, `λ ∈ S`; `UniqueFlowCoords … t n S`: these coordinates exist and are unique. Ruling D7:
  no coordinate, mass or other object characterized by a property is *defined* by choice; statements quantify over all
  objects with the property and assert existence (and uniqueness) where the paper does.
* `couplingScale g m = u_m = (g⁻¹ + m)⁻¹` (line 2254).
* `WallSet … = I_j` (`e.walls`, lines 2256–2260): the `λ` with `|λ - t_0/(1 - t_0/64)| ≤ C̄g` at which, for `m ≤ j`, `H_m`
  has coordinates with mass `t_m` and `-a_m - K'u_m² ≤ r_m ≤ K'u_m²`, where `a_m = A u_i b^{2(m-i)}`.
* `IsStopMass … λ`: `λ` is the mass `λ⁺_{n,M}(θ')` of Theorem 8.15 (line 2328): `λ ∈ I_n` with `A = 0`, `i = n`, and
  `r_n = 0`. `IsTunedMass … λ`: `λ = λ_M = λ⁺_{M,M}(θ)` (line 2356). Theorem 8.15 asserts `∃!`.
* `IsBelowMass … λ`: the mass `λ⁻_{n,M}` of Proposition 8.18 (line 2450): the point of `I_n` for the stop
  `(M, θ)`, `i = n`, at which `r_n = -A u_n`.

Reading of "has coordinates … and `r_m`" in `I_j` and in Theorem 8.15. The paper's coordinates are unique wherever it uses them
(Lemma 8.4); the predicates below ask for *some* coordinates with the property. Where coordinates are unique (which the
statements assert) this is the paper's condition; elsewhere it is weaker, so the uniqueness claims of Theorem 8.15 and Lemma
8.14 become (slightly) stronger, never weaker.

The constants `C̄` (the band) and `K'` (the walls) are explicit arguments of the predicates: they are parameters of every
statement that uses these masses (rule 3), quantified as `∀ᶠ C̄ in atTop, ∀ᶠ K' in atTop` (report, decision D-S8b-1).
-/

@[expose] public section

namespace Phi44

/-- An energy on the torus of side `N` read on the torus of side `N'`, for `N = N'`. -/
def transportEnergy {N N' : ℕ} (h : N = N') (H : TorusField N → ℝ) : TorusField N' → ℝ :=
  fun φ => H (φ ∘ siteCast h)

/-- The side at level `m` is `b` times the side at level `m + 1` if `m < M`. -/
theorem levelSide_succ (Q b M m : ℕ) (h : m + 1 ≤ M) : levelSide Q b M m = b * levelSide Q b M (m + 1) := by
  unfold levelSide
  obtain ⟨k, hk⟩ : ∃ k, M - m = k + 1 := ⟨M - (m + 1), by omega⟩
  rw [hk, show M - (m + 1) = k by omega, pow_succ]
  ring

variable (b Q M : ℕ) [NeZero b] [NeZero Q]

/-- The energy `H_m` of the observation `φ_m` of the torus of depth `M` (side `L = Q b^M`), at the bare mass `mass` and the
coupling `g`: `H_0 = firstEnergy` (paper line 901) and `H_{m+1} = rgStep H_m` (`e.Rmap`, line 284). Junk `0` for `m > M`. A literal
formula; it is the paper's `H_m` where every earlier step is in `StepDomain` (`FlowDomain.Stmt`). -/
noncomputable def flowEnergy (mass g : ℝ) : (m : ℕ) → TorusField (levelSide Q b M m) → ℝ
  | 0 => firstEnergy (levelSide Q b M 0) mass g
  | m + 1 =>
    if h : m + 1 ≤ M then
      rgStep b (levelSide Q b M (m + 1)) (transportEnergy (levelSide_succ Q b M m h) (flowEnergy mass g m))
    else fun _ => 0

/-- `H_m` on the side `b * levelSide (m + 1)`, the type of one step (`rgStep`, `t.step`); junk `0` if `m ≥ M`. -/
noncomputable def stepEnergy (mass g : ℝ) (m : ℕ) : TorusField (b * levelSide Q b M (m + 1)) → ℝ :=
  if h : m + 1 ≤ M then transportEnergy (levelSide_succ Q b M m h) (flowEnergy b Q M mass g m) else fun _ => 0

/-- One step of the flow: `H_{m+1} = rgStep H_m` with `H_m` on the side of the step. -/
theorem flowEnergy_succ (mass g : ℝ) (m : ℕ) (h : m + 1 ≤ M) :
    flowEnergy b Q M mass g (m + 1) = rgStep b (levelSide Q b M (m + 1)) (stepEnergy b Q M mass g m) := by
  simp [flowEnergy, stepEnergy, h]

/-- The schedule `t_m = θ' b^{2(m-n)}` of the stop `(n, θ')` (paper lines 398, 1673). -/
noncomputable def schedAt (n : ℕ) (θ' : ℝ) (m : ℕ) : ℝ := θ' * (b : ℝ) ^ (2 * ((m : ℤ) - n))

omit [NeZero b] in
theorem Stop.sched_eq {θ : ℝ} {M : ℕ} (s : Stop b θ M) (m : ℕ) : s.sched m = schedAt b s.n s.θ' m := rfl

/-- `ν, r, gm` (functions of the level `m` and of the bare mass `λ`) are coordinates of the flow: for every level `m ≤ n` and
every `λ ∈ S`, `(ν m λ, r m λ, gm m λ)` are coordinates (Definition 8.1) of `H_m(λ)` with the mass `t m`.

Ruling D7: the coordinates are never chosen. Statements quantify over every family with this property, and assert the
existence and uniqueness (`UniqueFlowCoords`) where the paper does; `UniqueFlowCoords.exists_isFlowCoords` and
`IsFlowCoords.eq_of_unique` connect the two. -/
def IsFlowCoords (θ g : ℝ) (t : ℕ → ℝ) (n : ℕ) (S : Set ℝ) (ν r gm : ℕ → ℝ → ℝ) : Prop :=
  ∀ m ≤ n, ∀ mass ∈ S,
    IsCoords b m (levelSide Q b M m) θ (t m) (flowEnergy b Q M mass g m) (ν m mass) (r m mass) (gm m mass)

/-- For every level `m ≤ n` and every bare mass `λ ∈ S`, `H_m(λ)` has exactly one triple of coordinates with the mass `t m`. -/
def UniqueFlowCoords (θ g : ℝ) (t : ℕ → ℝ) (n : ℕ) (S : Set ℝ) : Prop :=
  ∀ m ≤ n, ∀ mass ∈ S,
    ∃! co : ℝ × ℝ × ℝ, IsCoords b m (levelSide Q b M m) θ (t m) (flowEnergy b Q M mass g m) co.1 co.2.1 co.2.2

/-- `u_m = (g⁻¹ + m)⁻¹` (paper line 2254). -/
noncomputable def couplingScale (g : ℝ) (m : ℕ) : ℝ := (g⁻¹ + m)⁻¹

/-- The centre `t/(1 - t/64)` of the band of bare masses for the mass `t = t_0` at level `0` (lines 2256, 2331). -/
noncomputable def bandCentre (t : ℝ) : ℝ := t / (1 - t / 64)

/-- The set `I_j` (`e.walls`, paper lines 2254–2260) for the stop `(n, θ')` (schedule `t_m = schedAt b n θ' m`), the level `i`,
the constants `A ≥ 0`, `C̄ > 0`, `K'`: the bare masses `λ` with `|λ - t_0/(1 - t_0/64)| ≤ C̄g` such that for `0 ≤ m ≤ j` the energy
`H_m` has coordinates with mass `t_m` and `-a_m - K'u_m² ≤ r_m ≤ K'u_m²`, with the allowance `a_m = A u_i b^{2(m-i)}`. -/
def WallSet (θ g : ℝ) (n : ℕ) (θ' : ℝ) (i : ℕ) (A Cbar K' : ℝ) (j : ℕ) : Set ℝ :=
  {mass | |mass - bandCentre (schedAt b n θ' 0)| ≤ Cbar * g ∧
    ∀ m ≤ j, ∃ ν r gm, IsCoords b m (levelSide Q b M m) θ (schedAt b n θ' m) (flowEnergy b Q M mass g m) ν r gm ∧
      -(A * couplingScale g i * (b : ℝ) ^ (2 * ((m : ℤ) - i))) - K' * couplingScale g m ^ 2 ≤ r ∧
      r ≤ K' * couplingScale g m ^ 2}

/-- `λ` is the mass `λ⁺_{n,M}(θ')` of Theorem 8.15 (paper line 2328) with the band constant `C̄` and the walls `K'`: it lies in
`I_n` with `A = 0` and `i = n` (`|r_m| ≤ K'(g⁻¹ + m)⁻²` for `m ≤ n`), and `r_n = 0`. -/
def IsStopMass (θ g : ℝ) (n : ℕ) (θ' Cbar K' mass : ℝ) : Prop :=
  mass ∈ WallSet b Q M θ g n θ' n 0 Cbar K' n ∧
    ∃ ν gm, IsCoords b n (levelSide Q b M n) θ θ' (flowEnergy b Q M mass g n) ν 0 gm

/-- `λ` is the tuned mass `λ_M = λ⁺_{M,M}(θ)` of the torus of depth `M` (paper line 2356). -/
def IsTunedMass (θ g Cbar K' mass : ℝ) : Prop := IsStopMass b Q M θ g M θ Cbar K' mass

/-- `λ` is the mass `λ⁻_{n,M}` of Proposition 8.18 (paper lines 2450, 2463): for the stop `(M, θ)` and `i = n`, `λ ∈ I_n` and
`r_n = -A u_n`. -/
def IsBelowMass (θ g : ℝ) (n : ℕ) (A Cbar K' mass : ℝ) : Prop :=
  mass ∈ WallSet b Q M θ g M θ n A Cbar K' n ∧
    ∃ ν gm, IsCoords b n (levelSide Q b M n) θ (schedAt b M θ n) (flowEnergy b Q M mass g n) ν
      (-(A * couplingScale g n)) gm

/-- `H_m` on the side of the step is `H_m` transported (by definition). -/
theorem stepEnergy_eq (mass g : ℝ) (m : ℕ) (h : m + 1 ≤ M) :
    stepEnergy b Q M mass g m = transportEnergy (levelSide_succ Q b M m h) (flowEnergy b Q M mass g m) := by
  simp [stepEnergy, h]

/-- Any property of energies is invariant under the transport between tori of equal sides; with `stepEnergy_eq` this moves
the coordinates, the window, admissibility, … between the side `levelSide m` and the side `b * levelSide (m + 1)`. -/
theorem transportEnergy_iff {N N' : ℕ} (h : N = N') (P : (k : ℕ) → (TorusField k → ℝ) → Prop)
    (H : TorusField N → ℝ) : P N H ↔ P N' (transportEnergy h H) := by
  subst h
  rfl

/-- If the coordinates are unique on `S`, a family of coordinates exists (the choice is made in this proof, not in a
definition). -/
theorem UniqueFlowCoords.exists_isFlowCoords {θ g : ℝ} {t : ℕ → ℝ} {n : ℕ} {S : Set ℝ}
    (h : UniqueFlowCoords b Q M θ g t n S) : ∃ ν r gm : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g t n S ν r gm := by
  classical
  let co : ℕ → ℝ → ℝ × ℝ × ℝ := fun m mass =>
    if hm : m ≤ n ∧ mass ∈ S then (h m hm.1 mass hm.2).exists.choose else 0
  refine ⟨fun m l => (co m l).1, fun m l => (co m l).2.1, fun m l => (co m l).2.2, fun m hm mass hs => ?_⟩
  simp only [co, hm, hs, and_self, dite_true]
  exact (h m hm mass hs).exists.choose_spec

/-- Two families of coordinates agree on `S` when the coordinates are unique there. -/
theorem IsFlowCoords.eq_of_unique {θ g : ℝ} {t : ℕ → ℝ} {n : ℕ} {S : Set ℝ} {ν r gm ν' r' gm' : ℕ → ℝ → ℝ}
    (h : UniqueFlowCoords b Q M θ g t n S) (h₁ : IsFlowCoords b Q M θ g t n S ν r gm)
    (h₂ : IsFlowCoords b Q M θ g t n S ν' r' gm') {m : ℕ} (hm : m ≤ n) {mass : ℝ} (hs : mass ∈ S) :
    (ν m mass, r m mass, gm m mass) = (ν' m mass, r' m mass, gm' m mass) :=
  (h m hm mass hs).unique (h₁ m hm mass hs) (h₂ m hm mass hs)

end Phi44
