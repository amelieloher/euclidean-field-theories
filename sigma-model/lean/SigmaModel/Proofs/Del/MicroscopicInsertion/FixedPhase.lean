module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Proofs.Del.MicroscopicInsertion.Box
public import SigmaModel.Proofs.Del.MicroscopicInsertion.Measure
import SigmaModel.Proofs.Del.MicroscopicInsertion.Speed
import SigmaModel.Proofs.Del.MicroscopicInsertion.PathCost

/-! Integrating one microscopic insertion at a fixed phase and sign, P2:L3997–4000. -/

public section

namespace SigmaModel.DelMicroscopicInsertion

open Del Compact Grad MeasureTheory Set DelInsertionImage
open scoped ENNReal

noncomputable section

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
private theorem measurable_fixed {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) {r : ℝ} (hr : 0 < r)
    (s : ℝ) (p base : Site R R) (v : Sph 2) (sign : Fin 2) :
    Measurable (fun z : ℝ × Spins R 3 =>
      insertionMap ψ r (z.1 * s) frame p base v sign z.2) := by
  let F (z : ℝ × (Spins R 3 × Sph 2)) :=
    insertionMap ψ r (z.1 * s) frame p base z.2.2 sign z.2.1
  have hF : Measurable F := measurable_path hψ hr hf s p base sign
  let T (z : ℝ × Spins R 3) := (z.1, (z.2, v))
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  change Measurable (F ∘ T)
  exact hF.comp hT

theorem fixed_phase_cost {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) {D s : ℝ}
    (hbox : Box R D s)
    {β δ : ℝ} (hβ : 0 ≤ β) (f : Spins R 3 → ℂ)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart Set.univ))
    (p : Site R R) (v : Sph 2) (sign : Fin 2) (M : ℝ) (hM : 0 ≤ M)
    (γ : ℝ → Spins R 3 → Spins R 3)
    (hγ : γ = fun u => insertionMap ψ (D * s) (u * s) frame p (baseSite D s p) v sign)
    (hspeed : ∀ q u, u ∈ Icc (0 : ℝ) 1 → ∀ w ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖(γ u q x : Amb 3) - (γ w q x : Amb 3)‖ ≤ M * |u - w|)
    (harea : ∀ u ∈ Ioc (0 : ℝ) 1,
      (productUnif (Site R R) 3).map (γ u) = productUnif (Site R R) 3)
    (hcost : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ q ∈ insertionEvent D s p,
      torusEnergy 1 (γ u q) ≤ torusEnergy 1 q + δ) :
    ∫⁻ q in insertionEvent D s p, ENNReal.ofReal (‖f (γ 1 q) - f q‖^2) ∂torusLaw β R R 3 ≤
      ENNReal.ofReal ((11 * (D * s))^2 * M^2 * Real.exp (δ * β)) *
        ∫⁻ q, ENNReal.ofReal (∑ x ∈ testSquare D s p, complexSiteSq f q x)
          ∂torusLaw β R R 3 := by
  classical
  let μ := torusLaw β R R 3
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by decide) β R R
  let P := Finset.univ.filter fun x => InBox p (boxWidth D s) x
  have hr : 0 < D * s := by linarith [hbox.radius_one]
  have hm : Measurable (Function.uncurry γ) := by
    rw [hγ]
    exact measurable_fixed hψ hf hr s p (baseSite D s p) v sign
  have hstart (q : Spins R 3) : γ 0 q = q := by
    funext x
    rw [hγ]
    exact insertion_fixed hψ hr hf _ p (baseSite D s p) x v sign q (Or.inl (zero_mul _))
  have hfixed (q : Spins R 3) (x : Site R R) (hx : x ∉ P) (u : ℝ) :
      γ u q x = q x := by
    have hx' : 2 * (D * s) ≤ ‖faceOffset p x‖ := by
      by_contra! h
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        inBox_of_norm_le h.le (by linarith [hbox.wide, hbox.radius_one])⟩)
    rw [hγ]
    exact insertion_fixed hψ hr hf _ p (baseSite D s p) x v sign q (Or.inr hx')
  have hdom u (hu : u ∈ Ioc (0 : ℝ) 1) :
      (μ.restrict (insertionEvent D s p)).map (γ u) ≤ ENNReal.ofReal (Real.exp (δ * β)) • μ := by
    have hsec : Measurable (fun q : Spins R 3 => (u, q)) :=
      measurable_const.prodMk measurable_id
    have hγu : Measurable (γ u) := by
      change Measurable (Function.uncurry γ ∘ (fun q : Spins R 3 => (u, q)))
      exact hm.comp hsec
    exact map_path_le hβ hγu (harea u hu) (hcost u hu)
  have hsm (q : Spins R 3) (x : Site R R) :
      ContDiff ℝ (⊤ : ℕ∞) (fun u => (γ u q x : Amb 3)) := by
    rw [hγ]
    exact coord_smooth hψ hr hf s p (baseSite D s p) x v sign q
  have h := lintegral_path_cost isOpen_univ hfs (μ.restrict (insertionEvent D s p)) P M hM γ hm
    (fun _ _ _ => Set.mem_univ _) hsm
    (fun q x hx u _ => (hfixed q x hx u).trans (congrFun (hstart q).symm x)) hspeed μ _ hdom
  simp only [hstart] at h
  refine h.trans ?_
  have hP : P ⊆ testSquare D s p := fun x hx => hbox.mem_test (Finset.mem_filter.mp hx).2
  have hcard : (P.card : ℝ) ≤ (11 * (D * s)) ^ 2 := by
    refine (card_le_of_inBox hbox.width_nonneg P (fun x hx => (Finset.mem_filter.mp hx).2)).trans ?_
    have hn : (0 : ℝ) ≤ (boxWidth D s : ℝ) := by exact_mod_cast hbox.width_nonneg
    apply pow_le_pow_left₀ (by positivity)
    linarith [hbox.narrow, hbox.radius_one]
  rw [ENNReal.ofReal_mul (p := (11 * (D * s))^2 * M^2) (by positivity), mul_assoc]
  apply mul_le_mul'
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
  · apply mul_le_mul_right
    apply lintegral_mono
    intro q
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg hP
      (fun x _ _ => GradPrefixPathCost.complexSiteSq_nonneg f q x))

end

end SigmaModel.DelMicroscopicInsertion
