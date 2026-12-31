module

public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.Gradient

/-!
# The squares and profiles for a spin wave

x.s1213.scales (L5479–L5504, L5566–L5576), l.mob.trials/i–iv (L5507–L5560).
The conditional response uses `responseMin`. Profiles have counting norms and
the trial rotation is projected onto the closed span of gradients.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace SigmaModel

noncomputable section

/-- The first box level with side at least `r * B(r)^(1/3)`. -/
def mobWaveBoxLevel (L : ℕ) (r B : ℝ) : ℕ :=
  ⌈Real.logb L (r * B ^ (1 / 3 : ℝ))⌉₊

/-- The intermediate level, using the stiffness at the wave box. -/
def mobWaveMiddleLevel (L : ℕ) (r B : ℝ) : ℕ :=
  ⌊Real.logb L (r * B ^ (-2 : ℝ))⌋₊

/-- The fine trial level, with scalar accuracy four fixed before choosing the gap exponent. -/
def mobWaveFineLevel (L i : ℕ) (B gapExponent : ℝ) : ℕ :=
  ⌊Real.logb L ((L : ℝ) ^ i * B ^ (-gapExponent))⌋₊

/-- Relates the three scales and fixes the geometry of each trial box. The densities are in
`RegularSetup`. -/
def MobTrialWindow (n L m : ℕ) (H β r D₂ Bᵣ Pper : ℝ) (B : ℕ → ℝ) (R J i k : ℕ) : Prop :=
  IsFullWeakPeriod n L m H β R ∧ IsRemaining n β r Bᵣ ∧ 1 < B J ∧ 0 < D₂ ∧
    J = mobWaveBoxLevel L r Bᵣ ∧ i = mobWaveMiddleLevel L r (B J) ∧
    k = mobWaveFineLevel L i (B J) D₂ ∧ k ≤ i ∧ i ≤ J ∧
    MobRectWindow L (gridTop n L H β) J R R (B J) Pper

/-- Unit counting norm wave on an embedded square; the formula is global for valid momenta. -/
def mobWaveProfile {R : ℕ} [NeZero R] (k : Site R R) (s : ℕ) (x : Site R R) : ℂ :=
  (s : ℂ)⁻¹ * ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)

/-- Smooth product cutoff on the square, set to zero on the exterior. -/
def mobWaveCutoff {R : ℕ} [NeZero R] (ζ : ℝ → ℝ) (a : Site R R) (s : ℕ) (r : ℝ)
    (x : Site R R) : ℝ :=
  if x ∈ square a s then
    let u := ((x - a).1.val : ℝ) + 1
    let v := ((x - a).2.val : ℝ) + 1
    ζ (u / r) * ζ ((s + 1 - u) / r) * ζ (v / r) * ζ ((s + 1 - v) / r)
  else 0

/-- The positive nearest-neighbour Laplacian. Its profile may already be zero extended. -/
def mobWaveLaplacian {R : ℕ} (g : Site R R → ℂ) (x : Site R R) : ℂ :=
  ∑ i : Fin 2, (2 * g x - g (x + step R R i) - g (x - step R R i))

/-- Side-`s` profile means on a square with corner `a`. -/
def mobProfileMean {R : ℕ} (c : Site R R → ℂ) (a : Site R R) (s : ℕ) : ℂ :=
  mobAverage a 1 s c

/-- The wave test `X(c)` on the conditional box. -/
def mobTrialWave {R n : ℕ} (Q : Finset (Site R R)) (c : Site R R → ℂ)
    (q : Config Q n) : ℂ :=
  ∑ x : Q, c x * (firstCoord (q x : Amb n) : ℂ)

/-- The first-coordinate rotation with the exterior direction in L5498. -/
def mobTrialRotation {n : ℕ} (e : Amb n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (WithLp.toLp 2 fun i : Fin n => if i.val = 0 then (1 : ℝ) else 0) e -
    Matrix.vecMulVec e (WithLp.toLp 2 fun i : Fin n => if i.val = 0 then (1 : ℝ) else 0)

/-- `F(c)` on a legal box with `d` fine cells per axis. The zero extension of
ambient vectors is read only inside the box when its side is `L^k * d`. -/
def mobTrialDirection {R n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ)
    (k d : ℕ) (sOverA : ℝ) (a : Site R R) (Q : Finset (Site R R))
    (c : Site R R → ℂ) (q : Q → Amb n) : ℂ :=
  let s := L ^ k
  let get := fun x => if h : x ∈ Q then q ⟨x, h⟩ else 0
  (sOverA : ℂ) * ∑ o : MobOffset d,
    let a' := a + (((s * o.1.val : ℕ) : ZMod R), ((s * o.2.val : ℕ) : ZMod R))
    let y := mobDirection (L := L) ρ c₀ B k (fun x => get (mobSite a' x))
    (s : ℂ) ^ 2 * mobProfileMean c a' s * (firstCoord y : ℂ)

/-- Project onto the closure of the range of the conditional exterior derivative in degree zero. -/
def mobProjectGradient {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n))
    (U : FormCalc.FormSp ℂ ν 1) : FormCalc.FormSp ℂ ν 1 :=
  let G := FormCalc.extGraph ℂ ν (fun _ => 1) 0
  let E := (G.map (WithLp.sndL 2 ℂ _ _).toLinearMap).topologicalClosure
  letI : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  (E.orthogonalProjectionOnto U : FormCalc.FormSp ℂ ν 1)

/-- The projected conditional rotation `V(c)` from L5502. -/
def mobTrialProjected {R n : ℕ} (β t : ℝ) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (c : Site R R → ℂ) :
    FormCalc.FormSp ℂ (condLaw β Q η) 1 :=
  ((Real.sqrt t)⁻¹ : ℂ) • mobProjectGradient (condLaw β Q η)
    (FormCalc.boxCls β Q (FormCalc.rotArr c fun _ => A) η)

/-- Tangential gradient as a one-form class, in the frame of the form calculus. -/
def mobTrialGradient {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n))
    (F : (ι → Amb n) → ℂ) : FormCalc.FormSp ℂ ν 1 :=
  FormCalc.cls ν fun q I => fderiv ℝ F (ambient q) (FormCalc.frame q (I 0))

/-- A deterministic bound on the profile and its internal edge differences. -/
def MobProfileBound {R : ℕ} (Q : Finset (Site R R)) (r C s : ℝ)
    (f : Site R R → ℂ) : Prop :=
  (∀ x ∈ Q, s * ‖f x‖ ≤ C) ∧
  ∀ x ∈ Q, ∀ i : Fin 2, x + step R R i ∈ Q →
    s * r * ‖f (x + step R R i) - f x‖ ≤ C

end

end SigmaModel
