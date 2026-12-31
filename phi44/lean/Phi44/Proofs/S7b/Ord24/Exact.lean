module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S7b.Ord24.CumulantExpansion
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Mathlib.Tactic.Ring

/-!
# The mode-shift identity e.exact

Paper lines 1417–1428. The affine term in the shifted image drops out
in orders at least two. The remaining endpoint difference on the odd
path is the integral of a cumulant with one additional factor.
-/

open MeasureTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]
private theorem linear_vanish {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) :
    ∀ k, iteratedFDeriv ℝ (k + 2) L = 0 := by
  have hconst : iteratedFDeriv ℝ 1 L = fun _ =>
      (continuousMultilinearCurryFin1 ℝ E ℝ).symm L := by
    funext x
    ext v
    simp [iteratedFDeriv_one_apply]
  have next {k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
      (h : iteratedFDeriv ℝ k L = fun _ => A) : iteratedFDeriv ℝ (k + 1) L = 0 := by
    have hz : fderiv ℝ (fun _ : E => A) = 0 := fderiv_const A
    rw [iteratedFDeriv_succ_eq_comp_left, h, hz]
    funext x
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm.toLinearEquiv.map_zero
  intro k
  induction k with
  | zero => exact next _ hconst
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega]
    exact next 0 ih


/-- The non-affine parts of two smooth images related by the shift
have equal derivatives in every order at least two. -/
public theorem shiftedEntry {G P : TorusField N → ℝ} (hP : ContDiff ℝ ∞ P)
    (p : TorusField N) (L : TorusField N →L[ℝ] ℝ) (a : ℝ)
    (hshift : ∀ z, G (p + z) = -L z + P z + a)
    {k : ℕ} (hk : 2 ≤ k) (z : TorusField N) (ys : Fin k → TorusSite N) :
    derivEntry k G (p + z) ys = derivEntry k P z ys := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have he : (fun z => G (p + z)) = fun z => ((-L) z + P z) + a := funext hshift
  have hC : ContDiff ℝ (j + 2 : ℕ) ((-L : TorusField N →L[ℝ] ℝ) : TorusField N → ℝ) :=
    ContinuousLinearMap.contDiff _
  have hP' : ContDiff ℝ (j + 2 : ℕ) P := hP.of_le (by simp)
  have hz : iteratedFDeriv ℝ (j + 2) (-L : TorusField N →L[ℝ] ℝ) z = 0 :=
    congrFun (linear_vanish (-L) j) z
  unfold derivEntry
  rw [← iteratedFDeriv_comp_add_left (j + 2) p z, he,
    fun_iteratedFDeriv_add_apply (hC.add hP').contDiffAt contDiffAt_const,
    fun_iteratedFDeriv_add_apply hC.contDiffAt hP'.contDiffAt]
  simp only [hz, zero_add, iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]

/-- At the mode, e.exact writes the difference of image derivatives as
the even endpoint difference plus an integral along `s ↦ H_{s,1}`. -/
public theorem exactImageDifference (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    (hparam : JointCumulant.DerivParameter.Stmt)
    {K : AdmConstants} {m : ℕ} {ε : ℝ} {H : TorusField (b * N) → ℝ}
    (hH : IsStepAdmissible K b m (b * N) ε H) (p : TorusField N)
    (φ : TorusField (b * N)) (hφ : IsMode b H p φ)
    {c : ℝ} (hc : 0 < c)
    (hbase : HasBoundedHigherDerivs H) (hco : ∀ z', HessianGE c (conditionalPotential b H z'))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, HasBoundedHigherDerivs (shiftedEnergy H φ s 1) ∧
      ∀ z', HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) z'))
    {k : ℕ} (hk : 2 ≤ k) (ys : Fin k → TorusSite N) :
    let V := fun s => shiftedEnergy H φ s 1
    let Ω := fun i z => (blockAvg b N *ᵥ z) (ys i)
    derivEntry k (rgStep b N H) p ys - derivEntry k (rgStep b N H) 0 ys =
      derivEntry k (rgStep b N (V 0)) 0 ys - derivEntry k (rgStep b N H) 0 ys +
        ∫ s in (0 : ℝ)..1, jointCumulant (conditionalLaw b (V s) 0) (Fin.cons (oddIncrement H φ) Ω) := by
  let V := fun s => shiftedEnergy H φ s 1
  let Ω := fun i z => (blockAvg b N *ᵥ z) (ys i)
  let O := oddIncrement H φ
  have I₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h₀ := hs 0 I₀
  have h₁ := hs 1 I₁
  have hp := himage b N (V 1) c hc h₁.1 h₁.2
  have hz := himage b N (V 0) c hc h₀.1 h₀.2
  have hb := himage b N H c hc hbase hco
  obtain ⟨a, ha⟩ := (hmode K b N m ε H hH hb.1 p φ hφ).2.2.2.1
  let d := blockAvg b N *ᵥ φ - p
  let L : TorusField N →L[ℝ] ℝ := ∑ x, d x • ContinuousLinearMap.proj x
  have hL (x : TorusField N) : L x = d ⬝ᵥ x := by simp [L, dotProduct]
  have hsh := shiftedEntry hp.2.1 p L a (fun z => by simpa only [hL, d, V] using (ha z).1) hk 0 ys
  simp only [add_zero] at hsh
  have hO : HasBoundedHigherDerivs O := by
    have hh := ordFive_bounded_affine h₀.1 h₁.1 (-1)
    convert hh using 1
    funext z
    unfold O shiftedEnergy
    ring
  have hV (s : ℝ) : conditionalPotential b (V s) 0 =
      fun z => conditionalPotential b (V 0) 0 z + s * O z := by
    funext z
    unfold conditionalPotential V shiftedEnergy O
    ring
  have hin := (cumulantExpansion hparam (ordFive_potential_hessian h₀.1.contDiff (0 : TorusField N)).1 hO hc
    (a := 0) (b := 1) (fun s ht => hV s ▸ (hs s (by rwa [← uIcc_of_le zero_le_one])).2 0)
    (by omega : 1 ≤ k) Ω (fun i => ordFive_observation_growth (b := b) (ys i))).1
  let μ := fun t => gibbsLaw (fun z => conditionalPotential b (V 0) 0 z + t * O z)
  change jointCumulant (μ 1) Ω - jointCumulant (μ 0) Ω =
    -(∫ s in (0 : ℝ)..1, jointCumulant (μ s) (Fin.cons O Ω)) at hin
  have hμ (t : ℝ) : μ t = conditionalLaw b (V t) 0 := by
    unfold μ conditionalLaw
    rw [hV t]
  simp only [hμ] at hin
  change jointCumulant (conditionalLaw b (V 1) 0) Ω - jointCumulant (conditionalLaw b (V 0) 0) Ω =
    -(∫ s in (0 : ℝ)..1, jointCumulant (conditionalLaw b (V s) 0) (Fin.cons O Ω)) at hin
  change derivEntry k (rgStep b N H) p ys - derivEntry k (rgStep b N H) 0 ys =
    derivEntry k (rgStep b N (V 0)) 0 ys - derivEntry k (rgStep b N H) 0 ys +
      ∫ s in (0 : ℝ)..1, jointCumulant (conditionalLaw b (V s) 0) (Fin.cons O Ω)
  rw [hsh, (hp.2.2.2 k hk 0 ys).2, (hz.2.2.2 k hk 0 ys).2]
  linarith only [hin]

end Phi44.Proofs.Ord24
