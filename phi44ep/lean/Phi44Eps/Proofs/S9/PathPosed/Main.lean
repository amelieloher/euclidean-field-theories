module

public import Phi44Eps.Statements.S9.BackwardPath
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Phi44Eps.Proofs.S9.PathPosed.Means
import Phi44Eps.Proofs.S9.PathPosed.Systems

/-!
# The backward path is well posed

In both situations of Section 9 the drift is a sum over one or two lattices (`Drift.lean`), so the equation e.src.path has exactly one solution of at most linear growth, and it is differentiable in the initial value
(`paper/phi44eps.tex`, line 3188).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

open PathPosed

/-- **The backward path is well posed** (`paper/phi44eps.tex`, line 3188). -/
theorem backwardPathWellPosed : Phi44Eps.BackwardPathWellPosed.Stmt := by
  intro ε hε R₀ R hR₀ hR
  have hR' : 0 < R := hR₀.trans_le hR
  constructor
  · intro N g lam O hN hg hχ
    choose G hG using fun i => exists_isMeanFamily hε (hg i) (hN i) hR₀ hR (hχ i)
    obtain ⟨C, hC, hq⟩ := exists_cutDensity_le ε hR₀ hR
    have hO (i : Fin 2) (x : Space) (z : Site) : 1 / R * ‖x - O i (scaledSite (N i) z)‖ = 1 / R * (N i)⁻¹ * ‖N i • (O i).symm x - siteToSpace z‖ := by
      have h1 : x - O i (scaledSite (N i) z) = O i ((N i)⁻¹ • (N i • (O i).symm x - siteToSpace z)) := by
        rw [smul_sub, inv_smul_smul₀ (hN i).ne', map_sub, LinearIsometryEquiv.apply_symm_apply, scaledSite]
      rw [h1, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hN i).le), mul_assoc]
    refine isWellPosed_of_sum (twoLawBackwardSystem ε N g lam O) hR (ρ := fun j => O j.1 (scaledSite (N j.1) j.2)) (κ := fun i => N i ^ (-((3 + alphaExp ε) / 2)))
      (q := fun u x j => cutDensity ε u (x - O j.1 (scaledSite (N j.1) j.2)) / 2 / u)
      (isDriftData_of_exp (pos := fun x => x) hG (E := fun i => (N i)⁻¹) (fun i => inv_nonneg.2 (hN i).le) (fun i y => ?_) hC (s := fun i => 1 / R * (N i)⁻¹)
        (fun i => by have := hN i; positivity) (η := fun i x => N i • (O i).symm x) (C := N) (fun i => (hN i).le) (fun i x => ?_) (fun u hu x i z => ?_) fun x j => ?_)
      (fun u h x => ?_) fun u h v x => ?_
    · rw [LinearIsometryEquiv.norm_map, scaledSite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hN i).le)]
      rfl
    · rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (hN i).le]
    · refine (hq u hu _).trans_eq ?_
      rw [hO]
    · exact continuousOn_cutDensity ε hR₀ _
    · change (∑ i, _) / 2 / u = ∑ i, _
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← tsum_div_const, ← tsum_div_const]
      refine tsum_congr fun z => ?_
      have h1 : unitSource ε (N i) (h ∘ O i) = lawSource (fun j : Fin 2 × Site => O j.1 (scaledSite (N j.1) j.2)) (fun i => N i ^ (-((3 + alphaExp ε) / 2))) i h := rfl
      rw [h1]
      ring
    · change (∑ i, _) / 2 / u = ∑ i, _
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← tsum_div_const, ← tsum_div_const]
      refine tsum_congr fun p => ?_
      have h1 (h : Space → ℝ) :
          unitSource ε (N i) (h ∘ O i) = lawSource (fun j : Fin 2 × Site => O j.1 (scaledSite (N j.1) j.2)) (fun i => N i ^ (-((3 + alphaExp ε) / 2))) i h := rfl
      rw [h1, h1]
      ring
  · intro g lam hg hχ
    obtain ⟨G, hG⟩ := exists_isMeanFamily hε hg one_pos hR₀ hR (by simpa only [one_mul] using hχ)
    obtain ⟨C, hC, hq⟩ := exists_flowKernel_le ε hR₀ hR
    have hsrc (h : Field) : lawSource (fun j : Unit × Site => j.2) (fun _ => (1 : ℝ)) () h = h := by
      funext y
      simp [lawSource]
    have hpos (x : Site) : ‖siteToSpace x‖ ≤ 1 * ‖siteToSpace x‖ := (one_mul _).ge
    have H := isDriftData_of_exp (I := Unit) (pos := siteToSpace) (ρ := fun j => j.2) (q := fun u x j => flowKernel ε u (x - j.2) / u) (fun _ => hG) (E := fun _ => 1)
      (fun _ => zero_le_one) (fun _ y => hpos y) hC (s := fun _ => 1 / (R + 1)) (fun _ => by positivity) (η := fun _ => siteToSpace) (C := fun _ => 1) (fun _ => zero_le_one)
      (fun _ x => hpos x) (fun u hu x _ z => by rw [← siteToSpace_sub]; exact hq u hu _) fun x j => continuousOn_flowKernel ε hR₀ _
    refine isWellPosed_of_sum (latticeBackwardSystem ε g lam) hR (κ := fun _ => 1) H (fun u h x => ?_) fun u h v x => ?_
    · change (∑' y, flowKernel ε u (x - y) * fieldMean (cutLaw ε g lam u h) y) / u = ∑ i : Unit, _
      rw [Finset.univ_unique, Finset.sum_singleton, ← tsum_div_const]
      refine tsum_congr fun y => ?_
      rw [show (default : Unit) = () from rfl, hsrc, one_mul]
      dsimp only
      rw [one_mul]
      ring
    · change (∑' p : Site × Site, flowKernel ε u (x - p.1) * fieldCov (cutLaw ε g lam u h) p.1 p.2 * v p.2) / u = ∑ i : Unit, _
      rw [Finset.univ_unique, Finset.sum_singleton, ← tsum_div_const]
      refine tsum_congr fun p => ?_
      rw [show (default : Unit) = () from rfl, hsrc, hsrc, one_mul]
      dsimp only
      rw [one_mul]
      ring

end Phi44Eps.Proofs
