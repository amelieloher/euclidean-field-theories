module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiating the integrated cumulant

The integral of the third cumulant in paper line 1878 is differentiated
in the coarse field for the error bound at line 2038.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]

private theorem stepA_hasDerivAt_coordinate {k : ℕ} {F : TorusField N → ℝ}
    (hF : ContDiff ℝ (k + 1 : ℕ) F) (φ : TorusField N) (y : TorusSite N)
    (xs : Fin k → TorusSite N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => derivEntry k F (φ + t • Pi.single y 1) xs)
      (derivEntry (k + 1) F (φ + s • Pi.single y 1) (Fin.cons y xs)) s := by
  let v : TorusField N := Pi.single y 1
  let q : Fin k → TorusField N := fun i => Pi.single (xs i) 1
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ q
  have hline : HasDerivAt (fun t : ℝ => φ + t • v) v s := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id s).smul_const v |>.const_add φ
  have hd := (hF.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
    (φ + s • v)).hasFDerivAt
  have hcomp := L.hasFDerivAt.comp_hasDerivAt s (hd.comp_hasDerivAt s hline)
  change HasDerivAt (fun t => derivEntry k F (φ + t • v) xs)
    ((fderiv ℝ (iteratedFDeriv ℝ k F) (φ + s • v) v) q) s at hcomp
  rw [fderiv_iteratedFDeriv] at hcomp
  have he : Fin.cons v q = (fun i => (Pi.single ((Fin.cons (α := fun _ => TorusSite N) y xs) i) 1 : TorusField N)) := by
    funext i
    exact Fin.cases (by rfl) (fun _ => by rfl) i
  change HasDerivAt (fun t => derivEntry k F (φ + t • v) xs)
    (((iteratedFDeriv ℝ (k + 1) F (φ + s • v)).curryLeft v) q) s at hcomp
  rw [show ((iteratedFDeriv ℝ (k + 1) F (φ + s • v)).curryLeft v) q =
      iteratedFDeriv ℝ (k + 1) F (φ + s • v) (Fin.cons v q) from rfl, he] at hcomp
  exact hcomp

/-- Differentiation commutes with the integral entry by entry. Local
bounds on the positive-order jets suffice, since integrability is already
given for the values of the parameterized integrand. -/
public theorem stepA_integral_derivEntry {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω → TorusField N → ℝ) (G : TorusField N → ℝ)
    (hF : ∀ u, ContDiff ℝ n (F u)) (hG : ContDiff ℝ n G)
    (hI : ∀ φ, Integrable (fun u => F u φ) μ)
    (hGval : ∀ φ, G φ = ∫ u, F u φ ∂μ)
    (hbound : ∀ k, 1 ≤ k → k ≤ n → ∀ φ (y : TorusSite N) (xs : Fin k → TorusSite N),
      ∃ B : ℝ, ∀ u (s : ℝ), |s| < 1 → |derivEntry k (F u) (φ + s • Pi.single y 1) xs| ≤ B) :
    ∀ k ≤ n, ∀ φ (xs : Fin k → TorusSite N),
      Integrable (fun u => derivEntry k (F u) φ xs) μ ∧
      derivEntry k G φ xs = ∫ u, derivEntry k (F u) φ xs ∂μ := by
  intro k
  induction k with
  | zero =>
    intro _ φ xs
    simpa only [derivEntry, iteratedFDeriv_zero_apply] using And.intro (hI φ) (hGval φ)
  | succ k ih =>
    intro hk φ xs
    let y := xs 0
    let zs := Fin.tail xs
    let v : TorusField N := Pi.single y 1
    have hxs : Fin.cons y zs = xs := Fin.cons_self_tail xs
    let f (s : ℝ) (u : Ω) := derivEntry k (F u) (φ + s • v) zs
    let f' (s : ℝ) (u : Ω) := derivEntry (k + 1) (F u) (φ + s • v) xs
    have hd (u : Ω) (s : ℝ) : HasDerivAt (fun t => f t u) (f' s u) s := by
      simpa only [f, f', v, hxs] using stepA_hasDerivAt_coordinate ((hF u).of_le (by exact_mod_cast hk)) φ y zs s
    have hf (s : ℝ) : Integrable (f s) μ := (ih (Nat.le_of_succ_le hk) (φ + s • v) zs).1
    have hmeas : AEStronglyMeasurable (f' 0) μ := by
      apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
        (f := fun s u => slope (fun t => f t u) 0 s)
      · intro s
        rw [show (fun u => slope (fun t => f t u) 0 s) = s⁻¹ • (f s - f 0) by
          funext u
          simp only [slope, sub_zero, smul_eq_mul, Pi.smul_apply, Pi.sub_apply, vsub_eq_sub]]
        exact (((hf s).sub (hf 0)).aestronglyMeasurable.const_smul s⁻¹)
      · exact Eventually.of_forall fun u => (hd u 0).tendsto_slope
    obtain ⟨B, hB⟩ := hbound (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk φ y xs
    have hnb : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    obtain ⟨hi, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnb
      (Eventually.of_forall fun s => (hf s).aestronglyMeasurable) (hf 0) hmeas
      (Eventually.of_forall fun u s hs => by
        simpa only [f', v, Real.norm_eq_abs] using hB u s (abs_lt.mpr hs))
      (integrable_const B) (Eventually.of_forall fun u s _ => hd u s)
    have hfun : (fun s : ℝ => ∫ u, f s u ∂μ) = fun s => derivEntry k G (φ + s • v) zs :=
      funext fun s => (ih (Nat.le_of_succ_le hk) (φ + s • v) zs).2.symm
    rw [hfun] at hder
    have hGder := stepA_hasDerivAt_coordinate (hG.of_le (by exact_mod_cast hk)) φ y zs 0
    exact ⟨by simpa only [f', zero_smul, add_zero] using hi,
      by simpa only [f', zero_smul, add_zero, hxs] using hGder.unique hder⟩

end Phi44.Proofs
