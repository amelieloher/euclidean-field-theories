module

public import SigmaModel.Proofs.Compact.Minimum.Array
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Compact.Minimum.Graph
public import SigmaModel.Defs.Geom.Implicit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar joint energy and force for CompactMinimum, P2:L997–1002, L1049–1053.

The graph uses the projection of an ambient variable onto the moving tangent
plane. A quadratic term in its normal component gives a nondegenerate
ambient equation with the same tangent minima.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

abbrev FineArray (g : Grid) (n : ℕ) := g.X × Fin n → ℝ
abbrev CoarseArray (g : Grid) (n : ℕ) := g.Y × Fin n → ℝ
abbrev JointArray (g : Grid) (n : ℕ) := FineArray g n × CoarseArray g n

variable {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)

@[expose] def inputSpin (p : CoarseArray g n) (Y : g.Y) : Amb n :=
  hat (ambientArray p Y)

@[expose] def predicted (p : CoarseArray g n) (x : g.X) : Amb n :=
  ∑ Y, g.P φ K x Y • inputSpin g p Y

@[expose] def pole (p : CoarseArray g n) (x : g.X) : Amb n :=
  hat (predicted g φ K p x)

@[expose] def tangentPart (u : JointArray g n) (x : g.X) : Amb n :=
  ambientArray u.1 x - inner ℝ (pole g φ K u.2 x) (ambientArray u.1 x) •
    pole g φ K u.2 x

@[expose] def graphRead (u : JointArray g n) (x : g.X) : Amb n :=
  Real.sqrt (1 - ‖tangentPart g φ K u x‖ ^ 2) • pole g φ K u.2 x +
    tangentPart g φ K u x

@[expose] def blockRead (u : JointArray g n) (Y : g.Y) : Amb n :=
  ∑ x, g.Q φ Y x • graphRead g φ K u x

@[expose] def areaTerm (b : ℝ) (u : JointArray g n) (x : g.X) : ℝ :=
  Real.log (1 - ‖tangentPart g φ K u x‖ ^ 2) / (2 * b)

@[expose] def normalTerm (u : JointArray g n) (x : g.X) : ℝ :=
  (inner ℝ (pole g φ K u.2 x) (ambientArray u.1 x)) ^ 2 / 2

@[expose] def observationTerm (u : JointArray g n) (Y : g.Y) : ℝ :=
  ‖inputSpin g u.2 Y - hat (blockRead g φ K u Y)‖ ^ 2 / 2

@[expose] def jointEnergy (U : Config g.X n → ℝ) (b : ℝ) (u : JointArray g n) : ℝ :=
  normalizedExtension U (graphRead g φ K u) +
    (∑ Y, observationTerm g φ K u Y) +
    (∑ x, areaTerm g φ K b u x) +
    (∑ x, normalTerm g φ K u x)

/-- The force is the derivative of the joint energy in the scalar unknowns. -/
@[expose] def jointForce (U : Config g.X n → ℝ) (b : ℝ) (u : JointArray g n) :
    FineArray g n := fun i =>
  fderiv ℝ (jointEnergy g φ K U b) u (Pi.single i 1, 0)

theorem inputSpin_eq (p : CoarseArray g n) (V : Config g.Y n)
    (hV : ∀ Y, inputSpin g p Y = (V Y : Amb n)) (x : g.X) :
    predicted g φ K p x = g.predict φ K V x := by
  simp [predicted, Grid.predict, hV]

theorem pole_eq (p : CoarseArray g n) (V : Config g.Y n)
    (hV : ∀ Y, inputSpin g p Y = (V Y : Amb n)) (x : g.X) :
    pole g φ K p x = g.T φ K V x := by
  rw [pole, inputSpin_eq g φ K p V hV, Grid.T]

theorem tangentPart_eq (u : JointArray g n) (T : Config g.X n)
    (hT : ∀ x, pole g φ K u.2 x = (T x : Amb n)) (x : g.X) :
    tangentPart g φ K u x = (tangentArray T u.1 x : Amb n) := by
  rw [tangentPart, hT, tangentArray_apply, SpinOutput.project_coe, Bg.spinProj]

theorem graphRead_eq (u : JointArray g n) (T : Config g.X n)
    (hT : ∀ x, pole g φ K u.2 x = (T x : Amb n)) (x : g.X) :
    graphRead g φ K u x = movingChart (tangentArray T u.1) x := by
  simp [graphRead, tangentPart_eq g φ K u T hT, hT, movingChart, Bg.spinGraphChart]

theorem jointEnergy_eq (U : Config g.X n → ℝ) (b : ℝ)
    (u : JointArray g n) (V : Config g.Y n) (T : Config g.X n)
    (hV : ∀ Y, inputSpin g u.2 Y = (V Y : Amb n))
    (hT : ∀ x, pole g φ K u.2 x = (T x : Amb n))
    (q : Config g.X n) (hq : ∀ x, (q x : Amb n) = movingChart (tangentArray T u.1) x) :
    jointEnergy g φ K U b u =
      g.W φ b U V (tangentArray T u.1) + ∑ x, normalTerm g φ K u x := by
  have hread : graphRead g φ K u = fun x => (q x : Amb n) :=
    funext fun x => (graphRead_eq g φ K u T hT x).trans (hq x).symm
  have hmove : movingChart (tangentArray T u.1) = fun x => (q x : Amb n) :=
    funext fun x => (hq x).symm
  rw [jointEnergy, Grid.W, hread, hmove, normalizedExtension_coe, normalizedExtension_coe]
  have hobs : (∑ Y, observationTerm g φ K u Y) = g.Wzero φ q V := by
    simp [observationTerm, hV, blockRead, Grid.Wzero, Grid.noiseChord, Grid.mean,
      show ∀ x, graphRead g φ K u x = (q x : Amb n) from congrFun hread]
  rw [hobs]
  simp only [areaTerm, tangentPart_eq g φ K u T hT, Finset.sum_div]
  rfl

theorem inputSpin_smooth (p : CoarseArray g n) (Y : g.Y) (hp : ambientArray p Y ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => inputSpin g p Y) p := by
  exact (hat_contDiffAt hp).comp p
    (((ContinuousLinearMap.proj Y).comp ambientArray).contDiff.contDiffAt)

theorem predicted_smooth (p : CoarseArray g n) (hp : ∀ Y, ambientArray p Y ≠ 0)
    (x : g.X) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => predicted g φ K p x) p := by
  unfold predicted
  exact ContDiffAt.sum fun Y _ => (inputSpin_smooth g p Y (hp Y)).const_smul _

theorem pole_smooth (p : CoarseArray g n) (hp : ∀ Y, ambientArray p Y ≠ 0)
    (x : g.X) (hx : predicted g φ K p x ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => pole g φ K p x) p :=
  (hat_contDiffAt hx).comp p (predicted_smooth g φ K p hp x)

theorem tangentPart_smooth (u : JointArray g n) (hp : ∀ Y, ambientArray u.2 Y ≠ 0)
    (x : g.X) (hx : predicted g φ K u.2 x ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => tangentPart g φ K u x) u := by
  have ht := (pole_smooth g φ K u.2 hp x hx).comp u contDiff_snd.contDiffAt
  have hz : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u : JointArray g n => ambientArray u.1 x) u :=
    (((ContinuousLinearMap.proj x).comp ambientArray).contDiff.contDiffAt).comp u
      contDiff_fst.contDiffAt
  unfold tangentPart
  exact hz.sub ((ht.inner ℝ hz).smul ht)

theorem graphRead_smooth (u : JointArray g n)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0) (x : g.X)
    (hx : predicted g φ K u.2 x ≠ 0) (hz : ‖tangentPart g φ K u x‖ < 1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => graphRead g φ K u x) u := by
  have ht := tangentPart_smooth g φ K u hp x hx
  have he : 0 < 1 - ‖tangentPart g φ K u x‖ ^ 2 := by
    nlinarith [norm_nonneg (tangentPart g φ K u x)]
  unfold graphRead
  exact (((contDiffAt_const.sub (ht.norm_sq (𝕜 := ℝ))).sqrt he.ne').smul
    ((pole_smooth g φ K u.2 hp x hx).comp u contDiff_snd.contDiffAt)).add ht


theorem blockRead_smooth (u : JointArray g n)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0) (hpred : ∀ x, predicted g φ K u.2 x ≠ 0)
    (hz : ∀ x, ‖tangentPart g φ K u x‖ < 1) (Y : g.Y) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => blockRead g φ K u Y) u := by
  unfold blockRead
  exact ContDiffAt.sum fun x _ => (graphRead_smooth g φ K u hp x
    (hpred x) (hz x)).const_smul _

theorem observationTerm_smooth (u : JointArray g n)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0) (hpred : ∀ x, predicted g φ K u.2 x ≠ 0)
    (hz : ∀ x, ‖tangentPart g φ K u x‖ < 1) (Y : g.Y) (hm : blockRead g φ K u Y ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => observationTerm g φ K u Y) u := by
  have hb : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u => hat (blockRead g φ K u Y)) u :=
    ContDiffAt.comp (g := hat) u (hat_contDiffAt hm)
      (blockRead_smooth g φ K u hp hpred hz Y)
  have hi : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : JointArray g n =>
      inputSpin g u.2 Y) u :=
    (inputSpin_smooth g u.2 Y (hp Y)).comp u contDiff_snd.contDiffAt
  unfold observationTerm
  exact ((hi.sub hb).norm_sq (𝕜 := ℝ)).div_const 2

theorem areaTerm_smooth (b : ℝ) (u : JointArray g n)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0) (x : g.X)
    (hpred : predicted g φ K u.2 x ≠ 0) (hz : ‖tangentPart g φ K u x‖ < 1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => areaTerm g φ K b u x) u := by
  have hpos : 0 < 1 - ‖tangentPart g φ K u x‖ ^ 2 := by
    nlinarith [norm_nonneg (tangentPart g φ K u x)]
  unfold areaTerm
  exact ((contDiffAt_const.sub ((tangentPart_smooth g φ K u hp x
    hpred).norm_sq (𝕜 := ℝ))).log hpos.ne').div_const _

theorem normalTerm_smooth (u : JointArray g n)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0) (x : g.X) (hx : predicted g φ K u.2 x ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => normalTerm g φ K u x) u := by
  have ht : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u : JointArray g n => pole g φ K u.2 x) u :=
    (pole_smooth g φ K u.2 hp x hx).comp u contDiff_snd.contDiffAt
  have hz : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u : JointArray g n => ambientArray u.1 x) u :=
    (((ContinuousLinearMap.proj x).comp ambientArray).contDiff.contDiffAt).comp u
      contDiff_fst.contDiffAt
  unfold normalTerm
  exact ((ht.inner ℝ hz).pow 2).div_const 2

theorem jointEnergy_smooth (U : Config g.X n → ℝ) (b τ : ℝ)
    (hU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizedExtension U)
      (ambientChart (chart τ)))
    (u : JointArray g n) (hp : ∀ Y, ambientArray u.2 Y ≠ 0)
    (hpred : ∀ x, predicted g φ K u.2 x ≠ 0)
    (hz : ∀ x, ‖tangentPart g φ K u x‖ < 1)
    (hq : graphRead g φ K u ∈ ambientChart (chart τ))
    (hm : ∀ Y, blockRead g φ K u Y ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jointEnergy g φ K U b) u := by
  have hqSmooth : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (graphRead g φ K) u :=
    contDiffAt_pi.mpr fun x => graphRead_smooth g φ K u hp x (hpred x) (hz x)
  have hreg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u => normalizedExtension U (graphRead g φ K u)) u :=
    ((hU _ hq).contDiffAt ((isOpen_ambientChart (isOpen_chart τ)).mem_nhds hq)).comp u hqSmooth
  have hobs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u => ∑ Y, observationTerm g φ K u Y) u :=
    ContDiffAt.sum fun Y _ => observationTerm_smooth g φ K u hp hpred hz Y (hm Y)
  have ha : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ∑ x, areaTerm g φ K b u x) u :=
    ContDiffAt.sum fun x _ => areaTerm_smooth g φ K b u hp x (hpred x) (hz x)
  have hn : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ∑ x, normalTerm g φ K u x) u :=
    ContDiffAt.sum fun x _ => normalTerm_smooth g φ K u hp x (hpred x)
  exact ((hreg.add hobs).add ha).add hn

end

end SigmaModel.CompactMinimumTools

