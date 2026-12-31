module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.S8b.Shoot.SiteMass
import Phi44.Proofs.S8b.Shoot.SiteTaylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The one-site mass derivatives at level zero, paper line 2415.
Each observed-field derivative inserts a linear spin factor. -/

open Finset MeasureTheory Set
open scoped ContDiff Topology

namespace Phi44.Proofs.Fixed

private def prepend {α : Type*} {l : ℕ} (a : α) (f : Fin l → α) :
    (k : ℕ) → Fin (l + k) → α
  | 0 => f
  | k + 1 => Fin.cons a (prepend a f k)

private theorem iteratedDeriv_siteCumulant
    (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass g : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g)
    {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℝ) (d : Fin l → ℕ) (k : ℕ) :
    iteratedDeriv k (fun u => jointCumulant (singleSiteFirstPosterior mass g u)
      (fun i s => c i * s ^ d i)) =
    fun u => (-1) ^ k * jointCumulant (singleSiteFirstPosterior mass g u)
      (fun i s => prepend (-64) c k i * s ^ prepend 1 d k i) := by
  induction k with
  | zero => simp [prepend]
  | succ k ih =>
    funext u
    rw [iteratedDeriv_succ, ih]
    have hd := (shooting_site_field_cumulant_deriv h hmass hg (u := u)
      (show 1 ≤ l + k by omega) (prepend (-64) c k) (prepend 1 d k)).2
    have he : Fin.cons (fun s : ℝ => -64 * s)
        (fun i s => prepend (-64) c k i * s ^ prepend 1 d k i) =
        fun i s => prepend (-64) c (k + 1) i * s ^ prepend 1 d (k + 1) i := by
      funext i s
      refine Fin.cases ?_ (fun _ => ?_) i
      · simp only [prepend, Fin.cons_zero, pow_one]
      · rfl
    rw [he] at hd
    rw [(hd.const_mul ((-1 : ℝ) ^ k)).deriv, pow_succ]
    ring

private theorem prepend_degree {l : ℕ} (d : Fin l → ℕ) (k : ℕ) :
    (∑ i, if prepend 1 d k i = 1 then 0 else prepend 1 d k i) =
      ∑ i, if d i = 1 then 0 else d i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (∑ i : Fin ((l + k) + 1), if Fin.cons (α := fun _ => ℕ) 1 (prepend 1 d k) i = 1 then 0
      else Fin.cons (α := fun _ => ℕ) 1 (prepend 1 d k) i) = _
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, ite_true, zero_add] using ih

private theorem siteCumulant_smooth
    (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass g : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g)
    {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℝ) (d : Fin l → ℕ) :
    ContDiff ℝ ∞ (fun u => jointCumulant (singleSiteFirstPosterior mass g u)
      (fun i s => c i * s ^ d i)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _ u
  rw [iteratedDeriv_siteCumulant h hmass hg hl c d k]
  exact ((shooting_site_field_cumulant_deriv h hmass hg (u := u)
    (show 1 ≤ l + k by omega) (prepend (-64) c k) (prepend 1 d k)).2.const_mul _).differentiableAt

private theorem siteCumulant_bound
    (hs : FirstObservationPosterior.site.Stmt)
    (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℝ) (d : Fin l → ℕ)
    (hd : (∑ i, if d i = 1 then 0 else d i) ≤ 4) (k : ℕ) (hk : 1 ≤ k) :
    ∃ B ≥ 0, ∀ {mass g : ℝ}, -1 ≤ mass → 0 < g → g ≤ 1 → ∀ u : ℝ,
      |iteratedDeriv k (fun v => jointCumulant (singleSiteFirstPosterior mass g v)
        (fun i s => c i * s ^ d i)) u| ≤ B * Real.exp |u| := by
  obtain ⟨B, hB, hB'⟩ := shooting_site_cumulant_monomial_bound (l + k)
    (by omega) (prepend (-64) c k) (prepend 1 d k)
  refine ⟨B * (16 * (1 + (4 : ℕ).factorial)), by positivity, ?_⟩
  intro mass g hmass hg hg₁ u
  let L : ℕ := 1
  let f : TorusField L := fun _ => u
  have hμ : IsProbabilityMeasure (singleSiteFirstPosterior mass g u) := by
    unfold singleSiteFirstPosterior
    exact MeasureTheory.isProbabilityMeasure_tilted
      (hs.1 L mass g hg f 0).1
  rw [iteratedDeriv_siteCumulant h hmass hg.le hl c d k, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  have hb := hB' (mass := mass) (g := g) (u := u) hg hg₁ hmass
  rw [prepend_degree] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg u)) hd) hB).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have he := (div_le_iff₀ (show (0 : ℝ) < (4 : ℕ).factorial by positivity)).mp
    (Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 4)
  have he₁ := Real.one_le_exp (abs_nonneg u)
  have hu : (1 + |u|) ^ 4 ≤ 16 * (1 + |u| ^ 4) := by
    rcases le_total |u| 1 with h | h
    · have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |u|) (show 1 + |u| ≤ 2 by linarith) 4
      nlinarith only [hp, pow_nonneg (abs_nonneg u) 4]
    · have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |u|) (show 1 + |u| ≤ 2 * |u| by linarith) 4
      rw [mul_pow] at hp
      nlinarith only [hp]
  exact hu.trans (by nlinarith only [he, he₁])

private theorem hasDerivAt_site_mean
    (h : JointCumulant.hasDerivWithinAt_family.Stmt) {mass g : ℝ}
    (hmass : mass ∈ Ioo (-1 : ℝ) 1) (hg : 0 ≤ g) (u : ℝ) :
    HasDerivAt (fun m => ∫ s, (1 / 2) * s ^ 2 ∂singleSiteFirstPosterior m g u)
      (-jointCumulant (singleSiteFirstPosterior mass g u) (fun _ : Fin 2 => fun s => (1 / 2) * s ^ 2)) mass := by
  have he : Fin.cons (fun s : ℝ => (1 / 2) * s ^ 2) (fun _ : Fin 1 => fun s => (1 / 2) * s ^ 2) =
      fun _ : Fin 2 => fun s => (1 / 2) * s ^ 2 := by
    funext i
    fin_cases i <;> rfl
  have hh := (shooting_site_mass_cumulant_deriv h (Ioo_subset_Icc_self hmass) hg
    (u := u) (l := 1) le_rfl (fun _ => 1 / 2) (fun _ => 2)).2.hasDerivAt
      (Icc_mem_nhds hmass.1 hmass.2)
  simpa only [he, jointCumulant_fin_one] using hh

/-- The first and second unscaled mass derivatives at a site have smooth
field dependence, and each positive-order field derivative is bounded by
a constant times the unit exponential weight. -/
public theorem site_mass_jets
    (hs : FirstObservationPosterior.site.Stmt)
    (h : JointCumulant.hasDerivWithinAt_family.Stmt) (k : ℕ) (hk : 1 ≤ k) :
    ∃ B ≥ 0, ∀ {mass g : ℝ}, mass ∈ Ioo (-1 : ℝ) 1 → 0 < g → g ≤ 1 →
      let D₁ := fun u => deriv (fun l => singleSitePotential l g u) mass
      let D₂ := fun u => deriv (fun l => deriv (fun a => singleSitePotential a g u) l) mass
      ContDiff ℝ ∞ D₁ ∧ ContDiff ℝ ∞ D₂ ∧
        ∀ u : ℝ, |iteratedDeriv k D₁ u| ≤ B * Real.exp |u| ∧
          |iteratedDeriv k D₂ u| ≤ B * Real.exp |u| := by
  obtain ⟨B₁, hB₁, hb₁⟩ := siteCumulant_bound hs h (l := 1) le_rfl
    (fun _ => 1 / 2) (fun _ => 2) (by simp) k hk
  obtain ⟨B₂, hB₂, hb₂⟩ := siteCumulant_bound hs h (l := 2) (by decide)
    (fun _ => 1 / 2) (fun _ => 2) (by simp) k hk
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), ?_⟩
  intro mass g hm hg hg₁
  let F₁ (u : ℝ) := jointCumulant (singleSiteFirstPosterior mass g u)
    (fun _ : Fin 1 => fun s => (1 / 2) * s ^ 2)
  let F₂ (u : ℝ) := jointCumulant (singleSiteFirstPosterior mass g u)
    (fun _ : Fin 2 => fun s => (1 / 2) * s ^ 2)
  have h₁ (u : ℝ) : deriv (fun l => singleSitePotential l g u) mass = F₁ u := by
    dsimp only [F₁]
    rw [jointCumulant_fin_one]
    exact (shooting_site_mass_deriv hm hg.le u).deriv
  have h₂ (u : ℝ) : deriv (fun l => deriv (fun a => singleSitePotential a g u) l) mass = -F₂ u := by
    have he : (fun l => deriv (fun a => singleSitePotential a g u) l) =ᶠ[𝓝 mass]
        (fun l => ∫ s, (1 / 2) * s ^ 2 ∂singleSiteFirstPosterior l g u) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hm) fun l hl => (shooting_site_mass_deriv hl hg.le u).deriv
    exact he.deriv_eq.trans (hasDerivAt_site_mean h hm hg.le u).deriv
  have hs₁ : ContDiff ℝ ∞ F₁ := siteCumulant_smooth h hm.1.le hg.le le_rfl _ _
  have hs₂ : ContDiff ℝ ∞ F₂ := siteCumulant_smooth h hm.1.le hg.le (by decide) _ _
  dsimp only
  rw [funext h₁, funext h₂]
  refine ⟨hs₁, hs₂.neg, fun u => ⟨?_, ?_⟩⟩
  · exact (hb₁ hm.1.le hg hg₁ u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · rw [iteratedDeriv_fun_neg, abs_neg]
    exact (hb₂ hm.1.le hg hg₁ u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

end Phi44.Proofs.Fixed
