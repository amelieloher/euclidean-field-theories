module

public import SigmaModel.Defs.Screen.Box
public import SigmaModel.Statements.Bg.Forms.Fibred
public import SigmaModel.Statements.Bg.Forms.Mixed
public import SigmaModel.Statements.Bg.Complex.Wave

/-!
# Finite-box estimates at varying speeds
e.scr.fix, e.scr.slow, e.scr.small, l.scr.wave.
L5810–L5848 and L5972–L5988. The common score and localisation estimates are in FormCalc.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENat

namespace SigmaModel

open FormCalc Bg

/-- e.scr.fix, L5820–L5822. Uses Bg.FibreDual.Stmt, Bg.SmoothFormFix.Stmt and
Bg.CondTower.Stmt. Smooth tests are dense in the integrated graph with only the derivatives
in I. Finite-volume compactness and Bg.FibreMeasurable.Stmt give integrability. -/
def ScreenFixDual.Stmt : Prop :=
  ∀ (n t w : ℕ) (β h εloc : ℝ) (X E : Finset (Site t w)),
    3 ≤ n → 0 < β → 1 ≤ h → 0 < εloc → εloc < 1 → E ⊆ X →
    ∀ (η : Config (Site t w) n) (J G : Config (Site t w) n → ℝ),
      Continuous J → (∀ q, 0 ≤ J q) → Continuous G →
      (∀ q q', Set.EqOn q q' E → J q = J q') →
      let I := X \ E
      let f := fun q : Config X n => J (glue X q η) *
        screenScalarInverse β I (glue X q η) (fun _ => 1) G (fun _ => h)
      let ν := screenWeightedLaw β X η J
      let s₀ := fun x : X => if (x : Site t w) ∈ E then 0 else h / √β
      Integrable f (condLaw β X η) ∧
      IsLUB (Set.range fun a : Smooth ℝ X n 0 =>
        fibreDual ν s₀ (fun q => funArr (G (glue X q η))) a) (∫ q, f q ∂condLaw β X η)

/-- e.scr.fix, L5816–L5825. Uses ScreenFixDual.Stmt, Bg.MinPairResidual.Stmt and
ScreenSpeed.Stmt. Compare the scalar dual functional at each smooth test before passing
to the limit and taking the supremum. -/
def ScreenFix.Stmt : Prop :=
  ∀ (n t w : ℕ) (β h εloc : ℝ) (X E : Finset (Site t w)),
    3 ≤ n → 0 < β → 1 ≤ h → 0 < εloc → εloc < 1 → E ⊆ X →
    ∀ (η : Config (Site t w) n) (J G : Config (Site t w) n → ℝ),
      Continuous J → (∀ q, 0 ≤ J q) → Continuous G →
      (∀ q q', Set.EqOn q q' E → J q = J q') →
      let I := X \ E
      let f := fun q : Config X n => J (glue X q η) *
        screenScalarInverse β I (glue X q η) (fun _ => 1) G (fun _ => h)
      (∫ q, f q ∂condLaw β X η) ≤
        liminf (fun ε => screenScalarInverse β X η J G (screenSpeed h ε εloc E)) (𝓝[>] 0)

/-- e.scr.slow, first inequality, L5827–L5833. Uses Bg.LocalisationPair.Stmt and
the pair normal equations. Valid on any finite label set with bond degree at most four.
The second inequality of L5833 is FormCalc.CostSubWeighted.Stmt and FormCalc.SpeedScale.Stmt.
Smoothness is in IsScoreData; all energies are those of a square-integrable pair. -/
def ScreenSlowEnergy.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (β : ℝ)
      (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι)
      (s : ι → ℝ), IsScoreData β c g K P (fun _ => 0) s →
    (∀ x, ∑ y, c x y ≤ 4) →
    (∀ x y, c x y ≠ 0 → |s x - s y| ≤ 1 / 100) →
    (∀ x ∈ P, ∀ y ∈ P, s x = s y) →
    ∀ (a : Fin n × Fin n) (D : Finset ι) (m : ℝ), a ∈ planes n → 0 < m →
      (∀ x ∈ D, s x ≤ m ∧ ∀ y, c x y ≠ 0 → s y ≤ m) →
      let V := screenRotation (scoreLaw β c g K) β s D (planeGen a.1 a.2)
      screenLabelEnergy β s V Finset.univ ≤ C * m ^ 2 * minCost (fun x => s x / √β) V

/-- e.scr.small, L5835–L5848. Uses Bg.LocalisationPair.Stmt, the pair equations
and the score identity. The bounds on c and g hold for the original nearest-neighbour box.
This uses the unnormalised mass of the weighted law. For all β > 0, handle the diagonal
two-form term at L5844 using adjunction at the single source site. Since Vₓ depends only
on qₓ, its pairing with φₓ² δ_w T is the pairing of φₓ² wₓ dₓ Vₓ with the diagonal
component of T. Substitute δ_w T = V - Y and apply Young's inequality using
φₓ |Vₓ| ≤ 3√β. -/
def ScreenSmallEnergy.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (β : ℝ)
      (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι)
      (s : ι → ℝ), IsScoreData β c g K P (fun _ => 0) s →
    (∀ x, ∑ y, c x y ≤ 4 ∧ ‖g x‖ ≤ 4) →
    (∀ x y, c x y ≠ 0 → |s x - s y| ≤ 1 / 100) →
    (∀ x ∈ P, s x < 1 ∧ ∀ y ∈ P, s y = s x) →
    ∀ a ∈ planes n,
      let D := Finset.univ.filter fun x => s x < 1
      let ν := scoreLaw β c g K
      let V := screenRotation ν β s D (planeGen a.1 a.2)
      (∑ x, (s x * (1 + s x)) ^ 2 * labelCost (fun y => s y / √β) V x) ≤
        C * β * D.card * (ν Set.univ).toReal

/-- l.scr.wave, the one-layer Duhamel estimate, L5983–L5987. Uses Bg.SiteSplit.Stmt,
Bg.SiteCutoff.Stmt, Bg.FormCore.Stmt, Bg.WaveCompress.Stmt and Bg.WaveBound.Stmt.
The layer restriction is the orthogonal
projection on its site labels, hence continuous and contractive. -/
def ScreenWaveLayer.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (β h : ℝ), 3 ≤ n → 0 < β → 1 ≤ h →
    ∀ (c : ι → ι → ℝ) (g : ι → Amb n), (∀ x y, c x y = c y x ∧ 0 ≤ c x y) →
    (∀ x, ∑ y, c x y ≤ 4) → ∀ ρ : ι → ℕ∞,
    (∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1) →
    let ν := expLaw (pairPotential β c g)
    ∀ (x v F : FormSp ℂ ν 1) (Z : ℝ → FormSp ℂ ν 1),
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) x x →
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) v v →
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) F F →
      IsWave (hodgeGraph ℂ ν (fun _ => h / √β) 0) x v (fun _ => F) Z →
      ∀ j : ℕ, ∃ V : ℝ → FormSp ℂ ν 1, Continuous V ∧
        (∀ t, IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0) (Z t) (V t)) ∧
        (∀ t, ‖V t‖ ≤ ‖Z t‖) ∧
        ∀ (t : ℝ) (V' : FormSp ℂ ν 1),
          IsLabelMul (fun l => if ((j + 1 : ℕ) : ℕ∞) ≤ ρ (l 0) then 1 else 0) (Z t) V' →
          ‖V'‖ ≤ 4 * h ^ 2 * |∫ u in (0 : ℝ)..t, |t - u| * ‖V u‖|

/-- l.scr.wave, L5974–L5987 and L7423–L7427. Uses ScreenWaveLayer.Stmt and an integral of powers.
A radial layer may be infinite on a component with no source. The estimate holds in both time
directions.
Continuity of the wave on compact intervals makes the time supremum finite. -/
def ScreenWave.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (β h : ℝ), 3 ≤ n → 0 < β → 1 ≤ h →
    ∀ (c : ι → ι → ℝ) (g : ι → Amb n), (∀ x y, c x y = c y x ∧ 0 ≤ c x y) →
    (∀ x, ∑ y, c x y ≤ 4) → ∀ ρ : ι → ℕ∞,
    (∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1) →
    let ν := expLaw (pairPotential β c g)
    ∀ (x v F : FormSp ℂ ν 1) (Z : ℝ → FormSp ℂ ν 1),
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) x x →
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) v v →
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) F F →
      IsWave (hodgeGraph ℂ ν (fun _ => h / √β) 0) x v (fun _ => F) Z →
      ∀ (j : ℕ) (t : ℝ) (V : FormSp ℂ ν 1),
        IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0) (Z t) V →
        ‖V‖ ≤ (4 * h ^ 2) ^ j * |t| ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) *
          sSup ((fun u => ‖Z u‖) '' Set.uIcc 0 t)

end SigmaModel

