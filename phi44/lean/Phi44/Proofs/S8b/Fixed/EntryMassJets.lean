module

public import Phi44.Defs.S8b.Flow
public import Phi44.Proofs.S8b.Fixed.SiteMassJets
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.S8b.Shoot.SiteMass
import Phi44.Proofs.S8b.Shoot.SiteParameter
import Phi44.Proofs.S7.Entry.Diagonal
import Phi44.Proofs.S7.Entry.Jets

/-! The diagonal field derivative envelopes for the two bare-mass
derivatives of the first observation energy, paper line 2415. -/

open Filter MeasureTheory Finset Set
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Fixed

private theorem fixed_site_sum_deriv {N : ℕ} [NeZero N] {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : TorusField N) (Y : Fin k → TorusField N) :
    iteratedFDeriv ℝ k (fun y => ∑ i, f (y i)) x Y =
      ∑ i, iteratedDeriv k f (x i) * ∏ j, Y j i := by
  let L (i : TorusSite N) : TorusField N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hc (i : TorusSite N) : ContDiff ℝ k (f ∘ L i) :=
    (hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp (L i).contDiff
  change (iteratedFDeriv ℝ k (fun y => ∑ i, (f ∘ L i) y) x) Y = _
  rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ) (f := fun i => f ∘ L i)
    (fun i _ => (hc i).contDiffAt), _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [(L i).iteratedFDeriv_comp_right (hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞)) x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, mul_comm]
  rfl

private theorem site_sum_mass_envelope {N : ℕ} [NeZero N] {f : ℝ → ℝ} {k : ℕ} {r B : ℝ}
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (hb : ∀ u, |iteratedDeriv k f u| ≤ B * Real.exp |u|) :
    DerivBound r k (fun φ : TorusField N => ∑ x, f (φ x)) B := by
  intro φ ys
  rw [derivEntry, fixed_site_sum_deriv hf]
  let w (x : TorusSite N) := Real.exp |φ x|
  refine (Entry.diagonalJet_bound r w (fun x => iteratedDeriv k f (φ x))
    (fun _ => Real.exp_nonneg _) hB (fun x => hb (φ x)) ys).trans ?_
  apply mul_le_mul_of_nonneg_left _ hB
  unfold env envGrowth
  refine sum_le_sum fun x _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [mul_comm (w x)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have he := single_le_sum (f := fun z => Real.exp (-r * torusDist x z + |φ z|))
    (fun _ _ => Real.exp_nonneg _) (mem_univ x)
  simpa [w, torusDist, cdist] using he

private theorem entry_mass_eq_site_sum {N : ℕ} [NeZero N] {mass g : ℝ}
    (hm : mass ∈ Ioo (-1 : ℝ) 1) (hg : 0 ≤ g) (φ : TorusField N) :
    deriv (fun l => firstEnergy N l g φ) mass =
      ∑ x, deriv (fun l => singleSitePotential l g (φ x)) mass := by
  have hd x := (shooting_site_mass_deriv hm hg (φ x)).differentiableAt.hasDerivAt
  have hh := HasDerivAt.fun_sum (u := univ) (fun x _ => hd x)
  exact (hh.const_add (1 / 2 * φ ⬝ᵥ ((-laplacian N * (smoothing N)⁻¹) *ᵥ φ))).deriv

private theorem site_mass_differentiable
    (h : JointCumulant.hasDerivWithinAt_family.Stmt) {mass g : ℝ}
    (hmass : mass ∈ Ioo (-1 : ℝ) 1) (hg : 0 ≤ g) (u : ℝ) :
    DifferentiableAt ℝ (fun m => deriv (fun l => singleSitePotential l g u) m) mass := by
  have hh := (shooting_site_mass_cumulant_deriv h (Ioo_subset_Icc_self hmass) hg
    (u := u) (l := 1) le_rfl (fun _ => 1 / 2) (fun _ => 2)).2.hasDerivAt
      (Icc_mem_nhds hmass.1 hmass.2)
  rw [show (fun m => jointCumulant (singleSiteFirstPosterior m g u)
      (fun _ : Fin 1 => fun s => (1 / 2) * s ^ 2)) =
      (fun m => ∫ s, (1 / 2) * s ^ 2 ∂singleSiteFirstPosterior m g u) from
        funext fun _ => jointCumulant_fin_one ..] at hh
  exact (hh.congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmass) fun l hl =>
      (shooting_site_mass_deriv hl hg u).deriv)).differentiableAt

/-- Both bare-mass derivatives of the first observation energy satisfy the
unit-growth envelope uniformly in the torus side. -/
public theorem entry_mass_jets
    (hs : FirstObservationPosterior.site.Stmt)
    (h : JointCumulant.hasDerivWithinAt_family.Stmt) (k : ℕ) (hk : 1 ≤ k) :
    ∃ B ≥ 0, ∀ {N : ℕ} [NeZero N] {mass g : ℝ}, mass ∈ Ioo (-1 : ℝ) 1 → 0 < g → g ≤ 1 →
      ∀ r : ℝ,
      DerivBound r k (fun φ => deriv (fun l => firstEnergy N l g φ) mass) B ∧
        DerivBound r k (fun φ => deriv (fun l => deriv (fun a => firstEnergy N a g φ) l) mass) B := by
  obtain ⟨B, hB, hsite⟩ := site_mass_jets hs h k hk
  refine ⟨B, hB, ?_⟩
  intro N _ mass g hm hg hg₁ r
  let D₁ := fun u => deriv (fun l => singleSitePotential l g u) mass
  let D₂ := fun u => deriv (fun l => deriv (fun a => singleSitePotential a g u) l) mass
  have hD₁ : (fun φ => deriv (fun l => firstEnergy N l g φ) mass) =
      fun φ => ∑ x, D₁ (φ x) := funext (entry_mass_eq_site_sum hm hg.le)
  have hD₂ : (fun φ => deriv (fun l => deriv (fun a => firstEnergy N a g φ) l) mass) =
      fun φ => ∑ x, D₂ (φ x) := by
    funext φ
    have he : (fun l => deriv (fun a => firstEnergy N a g φ) l) =ᶠ[𝓝 mass]
        (fun l => ∑ x, deriv (fun a => singleSitePotential a g (φ x)) l) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hm) fun l hl => entry_mass_eq_site_sum hl hg.le φ
    rw [he.deriv_eq]
    exact (HasDerivAt.fun_sum (u := univ) (fun x _ =>
      (site_mass_differentiable h hm hg.le (φ x)).hasDerivAt)).deriv
  obtain ⟨hs₁, hs₂, hd⟩ := hsite hm hg hg₁
  rw [hD₁, hD₂]
  exact ⟨site_sum_mass_envelope hs₁ hB (fun u => (hd u).1),
    site_sum_mass_envelope hs₂ hB (fun u => (hd u).2)⟩

end Phi44.Proofs.Fixed
