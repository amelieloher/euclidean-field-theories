module

public import Phi44Eps.Proofs.S10.LateLaw.Rotate
import Mathlib.LinearAlgebra.Multilinear.Basic
import Phi44Eps.Proofs.S9.Amplitude.Forms

/-!
# The forms of a function of the source on the lattice

Paper `paper/phi44eps.tex`, lines 3094–3111 and 3452–3460. A derivative of a function of the source on `ℤ³` in units of `R` reads a test function with compact support only at finitely many sites, and it is linear in each test
function. So it is a polynomial in finitely many values of the tests. Hence it is homogeneous in the tests, it changes continuously if the tests are translated, and the integrand of its norm is measurable.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LateFixed

variable {l : ℕ} {ε R : ℝ}

/-! ### Sources and tests on the lattice -/

private theorem isSource_unitSource (hR : 1 ≤ R) {h : Space → ℝ} (hh : IsC2Source h) : IsSource (unitSource ε R h) := by
  have hR0 : 0 < R := by linarith
  have hν : 0 < R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨-, a, ha⟩ := hh
  have h0 (z : Space) : |h z| ≤ a * (1 + ‖z‖) := by simpa only [coordDeriv, iteratedFDeriv_zero_apply] using ha 0 (by norm_num) Fin.elim0 z
  have ha0 : 0 ≤ a := by simpa using (abs_nonneg _).trans (h0 0)
  refine ⟨R ^ (-((3 + alphaExp ε) / 2)) * a, fun z => ?_⟩
  rw [unitSource, abs_mul, abs_of_pos hν, mul_assoc, pow_one]
  refine mul_le_mul_of_nonneg_left ((h0 _).trans (mul_le_mul_of_nonneg_left ?_ ha0)) hν.le
  have h1 : ‖scaledSite R z‖ ≤ siteNorm z := by
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)
  linarith

private theorem finite_near (hR : 0 < R) (B : ℝ) : {x : Site | ‖scaledSite R x‖ ≤ B}.Finite := by
  let L : ℤ := ⌈R * B⌉
  refine (Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc (-L) L)).subset fun x hx k => ?_
  have hc := (PiLp.norm_apply_le (scaledSite R x) k).trans hx
  change ‖R⁻¹ * (x k : ℝ)‖ ≤ B at hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)] at hc
  have h : |(x k : ℝ)| ≤ R * B := by rwa [inv_mul_le_iff₀ hR] at hc
  have h' := abs_le.mp (h.trans (Int.le_ceil (R * B)))
  exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩

/-! ### Expansion in the values of the tests -/

/-- The function on the lattice with given values on a finite set. -/
private noncomputable def extend (S : Finset Site) (f : S → ℝ) : Field := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else 0

private theorem extend_support (S : Finset Site) (f : S → ℝ) : (extend S f).support.Finite := S.finite_toSet.subset fun x hx => by
  by_contra h
  exact hx (dite_eq_right h)

/-- The derivative of order `l` as a multilinear map of the values on a finite set. -/
private noncomputable def jetMap {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) {h : Field} (hh : IsSource h) (S : Finset Site) : MultilinearMap ℝ (fun _ : Fin l => S → ℝ) ℝ where
  toFun f := T l h fun i => extend S (f i)
  map_update_add' {dec} f i u v := by
    have hu (w : S → ℝ) : (fun j => extend S (Function.update f i w j)) = Function.update (fun j => extend S (f j)) i (extend S w) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    have h1 := hT.linear l hl h hh (fun j => extend S (f j)) (fun j => extend_support S _) i (extend S u) (extend S v) 1 1 (extend_support S u) (extend_support S v)
    have h2 : extend S (u + v) = (1 : ℝ) • extend S u + (1 : ℝ) • extend S v := by
      funext x
      by_cases hx : x ∈ S <;> simp [extend, hx]
    obtain rfl : dec = instDecidableEqFin l := Subsingleton.elim _ _
    rw [hu, hu, hu, h2, h1, one_mul, one_mul]
  map_update_smul' {dec} f i c u := by
    have hu (w : S → ℝ) : (fun j => extend S (Function.update f i w j)) = Function.update (fun j => extend S (f j)) i (extend S w) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    have h1 := hT.linear l hl h hh (fun j => extend S (f j)) (fun j => extend_support S _) i (extend S u) (extend S u) c 0 (extend_support S u) (extend_support S u)
    have h2 : extend S (c • u) = c • extend S u + (0 : ℝ) • extend S u := by
      funext x
      by_cases hx : x ∈ S <;> simp [extend, hx]
    obtain rfl : dec = instDecidableEqFin l := Subsingleton.elim _ _
    rw [hu, hu, h2, h1, zero_mul, add_zero, smul_eq_mul]

private theorem jetMap_continuous {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) {h : Field} (hh : IsSource h) (S : Finset Site) : Continuous (jetMap hT hl hh S) := by
  have he (f : Fin l → S → ℝ) : jetMap hT hl hh S f = ∑ r : Fin l → S, (∏ i, f i (r i)) * jetMap hT hl hh S fun i => Pi.single (r i) 1 := by
    have h1 : f = fun i => ∑ j : S, f i j • (Pi.single j 1 : S → ℝ) := by
      funext i
      exact pi_eq_sum_univ' (f i)
    conv_lhs => rw [h1]
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rw [show ⇑(jetMap hT hl hh S) = _ from funext he]
  fun_prop

/-- The values of a test on the lattice. -/
private theorem jetForm_eq {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) {h : Space → ℝ} (hh : IsSource (unitSource ε R h)) (S : Finset Site) {q : Fin l → Space → ℝ}
    (hq : ∀ i, ∀ x : Site, x ∉ S → q i (scaledSite R x) = 0) : jetForm ε R T l h q = jetMap hT hl hh S fun i x => unitSource ε R (q i) x.1 := by
  change T l (unitSource ε R h) (fun i => unitSource ε R (q i)) = T l (unitSource ε R h) fun i => extend S fun x => unitSource ε R (q i) x.1
  congr 1
  funext i x
  by_cases hx : x ∈ S
  · rw [extend, dite_eq_left hx]
  · rw [extend, dite_eq_right hx, unitSource, hq i x hx, mul_zero]

private theorem exists_sites (hR : 0 < R) {q : Fin l → Space → ℝ} (hq : ∀ i, HasCompactSupport (q i)) (A : ℝ) :
    ∃ S : Finset Site, ∀ v : Fin l → Space, ‖v‖ ≤ A → ∀ i, ∀ x : Site, x ∉ S → q i (scaledSite R x - v i) = 0 := by
  have hb (i : Fin l) : ∃ B, ∀ z ∈ tsupport (q i), ‖z‖ ≤ B := (hq i).isCompact.isBounded.exists_norm_le
  choose B hB using hb
  have hf := finite_near hR ((∑ i, |B i|) + A)
  refine ⟨hf.toFinset, fun v hv i x hx => ?_⟩
  by_contra h
  refine hx (hf.mem_toFinset.2 ?_)
  have h1 := hB i _ (subset_tsupport _ h)
  have h2 : B i ≤ ∑ i, |B i| := (le_abs_self _).trans (single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have h3 := (norm_le_pi_norm v i).trans hv
  have h4 : ‖scaledSite R x‖ ≤ ‖scaledSite R x - v i‖ + ‖v i‖ := by simpa using norm_add_le (scaledSite R x - v i) (v i)
  exact h4.trans (add_le_add (h1.trans h2) h3)

/-! ### The two properties -/

theorem jetForm_homogeneous {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) (hR : 1 ≤ R) : IsHomogeneousForm (jetForm ε R T l) := fun h hh q hq c => by
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨S, hS⟩ := exists_sites hR0 (fun i => (hq i).2) 0
  have hS' (i : Fin l) (x : Site) (hx : x ∉ S) : q i (scaledSite R x) = 0 := by simpa using hS 0 (by simp) i x hx
  have hs := isSource_unitSource (ε := ε) hR hh
  rw [jetForm_eq hT hl hs S hS', jetForm_eq hT hl hs S fun i x hx => by rw [hS' i x hx, mul_zero]]
  have h1 : (fun (i : Fin l) (x : S) => unitSource ε R (fun z => c * q i z) x.1) = fun i => c • fun x : S => unitSource ε R (q i) x.1 := by
    funext i x
    simp only [unitSource, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, MultilinearMap.map_smul_univ, prod_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem jetForm_measurable {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) (hR : 1 ≤ R) : Measurable (formSup (jetForm ε R T l)) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  refine LowerSemicontinuous.measurable (formSupMeasurable l _ fun h hh q hq => ?_)
  have hs := isSource_unitSource (ε := ε) hR hh
  rw [continuous_iff_continuousAt]
  intro v₀
  obtain ⟨S, hS⟩ := exists_sites hR0 (fun i => (hq i).2) (‖v₀‖ + 1)
  have hc : Continuous fun v : Fin l → Space => jetMap hT hl hs S fun i x => unitSource ε R (fun z => q i (z - v i)) x.1 := by
    refine (jetMap_continuous hT hl hs S).comp (continuous_pi fun i => continuous_pi fun x => ?_)
    exact continuous_const.mul ((hq i).1.continuous.comp (continuous_const.sub (continuous_apply i)))
  refine hc.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds v₀ one_pos] with v hv
  refine (jetForm_eq hT hl hs S (hS v ?_)).symm
  have h1 : ‖v - v₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hv
  have h2 : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (v - v₀) v₀
  linarith

end Phi44Eps.Proofs.LateFixed
