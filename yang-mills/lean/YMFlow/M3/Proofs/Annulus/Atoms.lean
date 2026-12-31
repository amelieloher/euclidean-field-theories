module

public import YMFlow.M3.Proofs.Annulus.Bd
public import YMFlow.M3.Proofs.Annulus.Cut
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# l.annulus, helper: the atoms of the derivative bounds (B:976-984)

* `Bd.of_compact`: a `C³` function on an open set containing a compact `K` has bounded derivatives of order at most
  three on an open `V ⊆ K` (`Bd V 1 C h`);
* `Bd.scale`: then `p ↦ c·h(p/R)` has `Bd (R·V) R⁻¹ (|c|C)` (the functions which scale: the continuum lines, the
  phases of the transports, the cutoffs; "smooth function of `x/R`");
* `thetaR`: the cutoff in the offsets of the two vertices, `θ_R(U,U') = χ(4·128²(|U|² + |U'|²)/R²)`, one for
  `|U|² + |U'|² ≤ (R/256)²`, zero unless `‖U‖, ‖U'‖ < R/64` (sup norms), with `‖Dᵠθ_R‖ ≤ C R^{-q}`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Bd

variable {O : Set E} {lam M : ℝ} {f h : E → ℝ}

lemma mono_lam (hf : Bd O lam M f) (hl : 0 ≤ lam) {lam' : ℝ} (h : lam ≤ lam') : Bd O lam' M f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, fun p hp q hq =>
    (hf.2.2.2 p hp q hq).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl h q) hf.2.1)⟩

/-- **Compactness**: bounded derivatives on an open subset of a compact set inside the set of smoothness. -/
lemma of_compact {O₁ K V : Set E} (hO₁ : IsOpen O₁) (hh : ContDiffOn ℝ 3 h O₁) (hK : IsCompact K) (hKO : K ⊆ O₁)
    (hV : IsOpen V) (hVK : V ⊆ K) : ∃ C, Bd V 1 C h := by
  have hb : ∀ q : ℕ, q ≤ 3 → ∃ C, ∀ p ∈ K, ‖iteratedFDeriv ℝ q h p‖ ≤ C := fun q hq => by
    have hc := hh.continuousOn_iteratedFDerivWithin (m := q) (by exact_mod_cast hq) hO₁.uniqueDiffOn
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKO)
    exact ⟨C, fun p hp => by rw [← iteratedFDerivWithin_of_isOpen q hO₁ (hKO hp)]; exact hC p hp⟩
  choose! C hC using hb
  refine ⟨max (max (C 0) (C 1)) (max (C 2) (C 3)) ⊔ 0, ⟨hV, le_sup_right, hh.mono (hVK.trans hKO), ?_⟩⟩
  intro p hp q hq
  rw [one_pow, mul_one]
  refine (hC q hq p (hVK hp)).trans (le_trans ?_ le_sup_left)
  interval_cases q <;> simp

/-- **Scaling**: `p ↦ c·h(p/R)` on `R·V`. -/
lemma scale {V : Set E} {C : ℝ} (hh : Bd V 1 C h) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    Bd {p | R⁻¹ • p ∈ V} R⁻¹ (|c| * C) (fun p => c * h (R⁻¹ • p)) := by
  set A : E →L[ℝ] E := R⁻¹ • ContinuousLinearMap.id ℝ E
  have hA : ‖A‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => by
    simp [A, norm_smul]; rw [abs_of_pos hR]
  have h1 := (hh.comp A).mono_lam (by positivity) (lam' := R⁻¹) (by rw [one_mul]; exact hA)
  exact h1.const_mul c

end Bd

/-! ## The cutoff in the offsets -/

section Theta

variable {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The sum of the squares of the coordinates of the offsets of the three slots of a vertex. -/
def osq (U : Fin 3 → Dir → ℝ) : ℝ := ∑ b, ∑ a, U b a ^ 2

lemma osq_nonneg (U : Fin 3 → Dir → ℝ) : 0 ≤ osq U := by unfold osq; positivity

lemma sq_le_osq (U : Fin 3 → Dir → ℝ) (b : Fin 3) (a : Dir) : U b a ^ 2 ≤ osq U := by
  unfold osq
  calc U b a ^ 2 ≤ ∑ a', U b a' ^ 2 :=
        Finset.single_le_sum (f := fun a' => U b a' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    _ ≤ ∑ b', ∑ a', U b' a' ^ 2 :=
        Finset.single_le_sum (f := fun b' => ∑ a', U b' a' ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)

lemma norm_sq_le_osq (U : Fin 3 → Dir → ℝ) : ‖U‖ ^ 2 ≤ osq U := by
  have h0 : 0 ≤ Real.sqrt (osq U) := Real.sqrt_nonneg _
  have : ‖U‖ ≤ Real.sqrt (osq U) := by
    refine (pi_norm_le_iff_of_nonneg h0).2 fun b => (pi_norm_le_iff_of_nonneg h0).2 fun a => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_le_osq U b a)
  calc ‖U‖ ^ 2 ≤ Real.sqrt (osq U) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = osq U := Real.sq_sqrt (osq_nonneg U)

lemma osq_smul (c : ℝ) (U : Fin 3 → Dir → ℝ) : osq (c • U) = c ^ 2 * osq U := by
  simp only [osq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma cd_osq : ContDiff ℝ ∞ osq := by unfold osq; fun_prop

/-- **The cutoff in the offsets** `θ_R(U,U') = χ(4·128²(|U|² + |U'|²)/R²)`. -/
def thetaR (χ : ℝ → ℝ) (R : ℝ) (U U' : Fin 3 → Dir → ℝ) : ℝ :=
  χ (4 * 128 ^ 2 * (osq U + osq U') / R ^ 2)

variable {χ : ℝ → ℝ} {R : ℝ}

lemma cd_thetaR (hχ : IsCutoff χ) (R : ℝ) :
    ContDiff ℝ ∞ (fun p : (Fin 3 → Dir → ℝ) × (Fin 3 → Dir → ℝ) => thetaR χ R p.1 p.2) := by
  unfold thetaR
  exact hχ.1.comp (((contDiff_const.mul ((cd_osq.comp contDiff_fst).add (cd_osq.comp contDiff_snd))).div_const _))

lemma thetaR_one (hχ : IsCutoff χ) (hR : 0 < R) {U U' : Fin 3 → Dir → ℝ}
    (h : osq U + osq U' ≤ (R / 256) ^ 2) : thetaR χ R U U' = 1 := by
  refine hχ.2.2.1 _ (by have := osq_nonneg U; have := osq_nonneg U'; positivity) ?_
  rw [div_le_one (by positivity)]
  have : (R / 256) ^ 2 = R ^ 2 / 256 ^ 2 := by ring
  rw [this, le_div_iff₀ (by positivity)] at h
  nlinarith [osq_nonneg U, osq_nonneg U']

lemma thetaR_zero (hχ : IsCutoff χ) (hR : 0 < R) {U U' : Fin 3 → Dir → ℝ}
    (h : R / 64 ≤ ‖U‖ ∨ R / 64 ≤ ‖U'‖) : thetaR χ R U U' = 0 := by
  refine hχ.2.2.2 _ ?_
  rw [le_div_iff₀ (by positivity)]
  have k : (R / 64) ^ 2 ≤ osq U + osq U' := by
    rcases h with h | h
    · nlinarith [norm_sq_le_osq U, osq_nonneg U', pow_le_pow_left₀ (by positivity) h 2]
    · nlinarith [norm_sq_le_osq U', osq_nonneg U, pow_le_pow_left₀ (by positivity) h 2]
  nlinarith

lemma thetaR_smul (χ : ℝ → ℝ) (hR : 0 < R) (U U' : Fin 3 → Dir → ℝ) :
    thetaR χ R (R • U) (R • U') = thetaR χ 1 U U' := by
  unfold thetaR
  rw [osq_smul, osq_smul]
  congr 1
  field_simp

end Theta

end YMFlow.M3.Proofs.Annulus
