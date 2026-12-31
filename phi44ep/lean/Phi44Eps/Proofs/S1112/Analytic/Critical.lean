module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.S5.FiniteSet.Uniform
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.ReflectionPositivity.Lattice
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S6.Monotone.Axes

/-!
# The critical two-point function: symmetries, reflection positivity, and its size

Paper `paper/phi44eps.tex`, lines 1065–1073 and 4117–4141. `G_∞(y'-ϑy) = E[φ(ϑy)φ(y')]` is symmetric in `y, y'`, and its form on the functions with finite support in the closed half-space is
nonnegative (`sum_reflect_nonneg`). `G_∞(u) ≤ C l^{α-3}` if `|u|_∞ ≥ l ≥ 1` (`exists_twoPoint_le`): from the monotonicity of Lemma 6.8 and the sum in Lemma 5.9(ii), so uniformly in `g`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.LatticeAnalytic

variable {ε : ℝ} {g : ℝ≥0∞}

private theorem critical_param (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : IsFerroParam g (-criticalMass ε g) :=
  (susceptibilityThresholdDivergence ε hε g hg).1

private theorem cutInteraction_eq (lam : ℝ) : cutInteraction ε lam ⊤ = interactionKernel ε lam 0 := by simp [cutInteraction, cutKernelTop]

private theorem critical_kernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : IsInteractionKernel (interactionKernel ε (criticalMass ε g) 0) := by
  rw [← cutInteraction_eq]
  exact ((interactionIncreases ε hε _).1 ⊤ ENNReal.zero_lt_top).1

private theorem critical_moments (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : HasExpMoments (criticalLaw ε g) :=
  (FreeState.freeState_limit (critical_param hε hg) (critical_kernel hε) (h := 0) (H := 0) (fun _ => le_rfl) fun _ => le_rfl).2.1

theorem pairMoment_critical (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (x y : Site) : pairMoment (criticalLaw ε g) x y = twoPoint (criticalLaw ε g) (y - x) :=
  Sources.pairMoment_freeState_eq (critical_param hε hg) (critical_kernel hε) x y

theorem twoPoint_critical_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (x : Site) : 0 ≤ twoPoint (criticalLaw ε g) x :=
  Sources.pairMoment_freeState_nonneg (critical_param hε hg) (critical_kernel hε) 0 x

theorem twoPoint_critical_le_zero (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (x : Site) : twoPoint (criticalLaw ε g) x ≤ twoPoint (criticalLaw ε g) 0 := by
  obtain ⟨C, hC⟩ := twoPointMonotone
  exact (hC ε hε.1 hε.2 g hg (criticalMass ε g) (fun h => neg_pos.1 ((critical_param hε hg).2 h)) 0 (Or.inl rfl)).2.1 0 x fun i => by simp

/-! ### Reflections -/

private theorem mirror_sub (P : MirrorPlane) : ∃ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ), ∀ x y : Site, P.reflect x - P.reflect y = signedPermutation σ s (x - y) := by
  rcases P with (⟨i, m⟩ | ⟨i, j, hij, m⟩) | ⟨i, j, hij, m⟩
  · refine ⟨1, fun k => if k = i then -1 else 1, fun x y => funext fun k => ?_⟩
    by_cases h : k = i <;> simp [MirrorPlane.reflect, LatticePlane.reflect, signedPermutation, h]
  · refine ⟨Equiv.swap i j, 1, fun x y => funext fun k => ?_⟩
    simp only [MirrorPlane.reflect, LatticePlane.reflect, signedPermutation, Pi.sub_apply, Pi.one_apply, Units.val_one, one_mul, Equiv.swap_apply_def]
    split_ifs <;> ring
  · refine ⟨Equiv.swap i j, fun k => if k = i ∨ k = j then -1 else 1, fun x y => funext fun k => ?_⟩
    simp only [MirrorPlane.reflect, signedPermutation, Pi.sub_apply, Equiv.swap_apply_def]
    by_cases h : k = i
    · simp [h]
    by_cases h' : k = j
    · simp [h', hij.symm]
    · simp [h, h']

/-- `E[φ(ϑx)φ(ϑy)] = E[φ(x)φ(y)]`. -/
theorem pairMoment_reflect (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (P : MirrorPlane) (x y : Site) :
    pairMoment (criticalLaw ε g) (P.reflect x) (P.reflect y) = pairMoment (criticalLaw ε g) x y := by
  obtain ⟨σ, s, h⟩ := mirror_sub P
  let e : Site ≃ Site := ⟨P.reflect, P.reflect, P.reflect_reflect, P.reflect_reflect⟩
  have hinv := FreeInequalities.freeState_map_equiv (critical_param hε hg) (critical_kernel (g := g) hε) (le_refl (0 : ℝ)) e fun u v => by
    change interactionKernel ε _ 0 (P.reflect u - P.reflect v) = _
    rw [h, ← cutInteraction_eq, ((interactionIncreases ε hε _).1 ⊤ ENNReal.zero_lt_top).2.2]
  have hm : Measurable fun (φ : Field) x => φ (e x) := by fun_prop
  have hlaw : (criticalLaw ε g).map (fun φ x => φ (e x)) = criticalLaw ε g := hinv
  conv_rhs => rw [pairMoment, ← hlaw, integral_map hm.aemeasurable (by fun_prop : Measurable fun φ : Field => φ x * φ y).aestronglyMeasurable]
  rfl

/-- **Reflection positivity** for linear functions of the spins in the closed half-space (line 4117). -/
theorem sum_reflect_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (P : MirrorPlane) {H : Type} (f : H → Site) (hf : ∀ y, 0 ≤ P.height (f y))
    (s : Finset H) (a : H → ℝ) : 0 ≤ ∑ y ∈ s, ∑ y' ∈ s, a y * (a y' * twoPoint (criticalLaw ε g) (f y' - P.reflect (f y))) := by
  have hμ := critical_moments hε hg
  have hmem (x : Site) : MemLp (fun φ : Field => φ x) 2 (criticalLaw ε g) := by
    simpa using FreeInequalities.memLp_prod hμ ({()} : Finset Unit) fun _ => x
  have hint (x y : Site) : Integrable (fun φ : Field => φ x * φ y) (criticalLaw ε g) := (hmem x).integrable_mul (hmem y)
  let F : Field → ℝ := fun φ => ∑ y ∈ s, a y * φ (f y)
  have hF : Measurable F := by fun_prop
  have hdep : DependsOnHalfSpace P F := fun φ φ' h => sum_congr rfl fun y _ => by rw [h _ (hf y)]
  have h := ((reflectionPositivity ε hε g (criticalMass ε g) (critical_param hε hg) P F hF hdep).2.2 (memLp_finsetSum _ fun y _ => (hmem (f y)).const_mul (a y))).2
  refine h.trans_eq ?_
  have e (φ : Field) : F φ * F (fun x => φ (P.reflect x)) = ∑ y ∈ s, ∑ y' ∈ s, a y * (a y' * (φ (P.reflect (f y)) * φ (f y'))) := by
    simp only [F]
    rw [mul_comm, sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring
  simp only [e]
  change ∫ φ, ∑ y ∈ s, ∑ y' ∈ s, a y * (a y' * (φ (P.reflect (f y)) * φ (f y'))) ∂criticalLaw ε g = _
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ => ((hint _ _).const_mul _).const_mul _]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun y' _ => ((hint _ _).const_mul _).const_mul _]
  refine sum_congr rfl fun y' _ => ?_
  rw [integral_const_mul, integral_const_mul, ← pairMoment_critical hε hg]
  rfl

/-! ### The size of the two-point function -/

/-- `G_∞(u) ≤ C l^{α-3}` if `|u|_∞ ≥ l ≥ 1`, with an absolute constant. -/
theorem exists_twoPoint_le : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → ∀ (l : ℕ) (u : Site), 1 ≤ l → (l : ℝ) ≤ siteSupNorm u →
    twoPoint (criticalLaw ε g) u ≤ C * (l : ℝ) ^ (alphaExp ε - 3) := by
  obtain ⟨C₁, h₁⟩ := twoPointMonotone
  obtain ⟨C₂, h₂⟩ := infraredBoundLattice
  refine ⟨|C₁| * (|C₂| * 9) + 1, by positivity, fun ε hε g hg l u hl hu => ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hG := twoPoint_critical_nonneg hε hg
  have hgb := critical_param hε hg
  have h3 := (h₁ ε hε.1 hε.2 g hg (criticalMass ε g) (fun h => neg_pos.1 (hgb.2 h)) 0 (Or.inl rfl)).2.2.2 l u hl hu
  have h4 := ((h₂ ε hε g (criticalMass ε g) hgb (Or.inl le_rfl)).2.2 ⊤ (3 * l) ENNReal.zero_lt_top (by linarith)).2
  rw [cutLawTop_top] at h4
  change twoPoint (criticalLaw ε g) u ≤ C₁ / (l : ℝ) ^ 3 * ∑ y ∈ box l, twoPoint (criticalLaw ε g) y at h3
  change ∑' x : {x : Site // siteNorm x ≤ 3 * (l : ℝ)}, ENNReal.ofReal (twoPoint (criticalLaw ε g) x.1) ≤ _ at h4
  have hP : 0 ≤ (3 * (l : ℝ)) ^ alphaExp ε := by positivity
  have hsum : ∑ y ∈ box l, twoPoint (criticalLaw ε g) y ≤ |C₂| * (3 * l) ^ alphaExp ε := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => hG y]
    refine le_trans ?_ (h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C₂) hP)))
    rw [← Finset.tsum_subtype]
    exact ENNReal.tsum_mono_subtype (fun x => ENNReal.ofReal (twoPoint (criticalLaw ε g) x)) fun x hx => FiniteSet.siteNorm_le_of_mem_box hx
  have hα : alphaExp ε ≤ 2 := by unfold alphaExp; linarith [hε.2]
  have h9 : (3 * (l : ℝ)) ^ alphaExp ε ≤ 9 * (l : ℝ) ^ alphaExp ε := by
    rw [Real.mul_rpow (by norm_num) hl0.le]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hα).trans (le_of_eq (by norm_num))) (by positivity)
  have hpow : (l : ℝ) ^ alphaExp ε / (l : ℝ) ^ 3 = (l : ℝ) ^ (alphaExp ε - 3) := by
    rw [Real.rpow_sub hl0]
    norm_cast
  have hs0 : 0 ≤ ∑ y ∈ box l, twoPoint (criticalLaw ε g) y := sum_nonneg fun y _ => hG y
  calc twoPoint (criticalLaw ε g) u ≤ |C₁| / (l : ℝ) ^ 3 * ∑ y ∈ box l, twoPoint (criticalLaw ε g) y := h3.trans (by gcongr; exact le_abs_self _)
    _ ≤ |C₁| / (l : ℝ) ^ 3 * (|C₂| * (9 * (l : ℝ) ^ alphaExp ε)) := by gcongr; exact hsum.trans (by gcongr)
    _ = |C₁| * (|C₂| * 9) * ((l : ℝ) ^ alphaExp ε / (l : ℝ) ^ 3) := by ring
    _ ≤ _ := by
      rw [hpow]
      have : 0 ≤ (l : ℝ) ^ (alphaExp ε - 3) := by positivity
      linarith

end Phi44Eps.Proofs.LatticeAnalytic
