module

public import SigmaModel.Proofs.Point.Positive.Graph
public import SigmaModel.Proofs.Point.Positive.Correlation

/-! # PointPositive, positivity of the equal-time correlation (L7811, L7848).

The phase expansion of survey §3.5 proves the torus inequality. The fixed plane
statement follows by weak convergence on the two-site marginal.
-/

public section

open MeasureTheory Filter Finset
open scoped InnerProductSpace ENNReal Topology

namespace SigmaModel

noncomputable section

namespace PointPositive

private theorem neg_torusEnergy_eq {n R : ℕ} [NeZero R] (β : ℝ)
    (q : Config (Site R R) n) :
    -torusEnergy β q =
      interaction (fun i : Fin 2 × Site R R => i.2)
        (fun i : Fin 2 × Site R R => i.2 + step R R i.1) (fun _ => β) q -
      ∑ _ : Fin 2, ∑ _ : Site R R, β := by
  have hbond (i : Fin 2) (x : Site R R) :
      -bondEnergy β q x i =
        β * inner ℝ (q x : Amb n) (q (x + step R R i) : Amb n) - β := by
    have h₁ : ‖(q x : Amb n)‖ = 1 := by simp
    have h₂ : ‖(q (x + step R R i) : Amb n)‖ = 1 := by simp
    unfold bondEnergy
    rw [norm_sub_sq_real, h₁, h₂]
    ring
  unfold torusEnergy energyOn interaction
  simp only [bondsMeeting_univ, Fintype.sum_prod_type, ← sum_neg_distrib, hbond,
    sum_sub_distrib]

private theorem torus_corr_nonneg {n R : ℕ} [NeZero R] (hn : 2 ≤ n) (β : ℝ)
    (hβ : 0 ≤ β) (l : ℕ) (x y : Site R R) :
    0 ≤ corrHarmonic (torusLaw β R R n) l 0 x y := by
  let s : Fin 2 × Site R R → Site R R := fun i => i.2
  let t : Fin 2 × Site R R → Site R R := fun i => i.2 + step R R i.1
  let M : ℝ := ∑ _ : Fin 2, ∑ _ : Site R R, β
  let F (q : Config (Site R R) n) :=
    inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q y : Amb n))
  have hpos := graph_harmonic_nonneg hn x y l s t (fun _ => β) (fun _ => hβ)
  rw [corrHarmonic_zero_eq_integral]
  change 0 ≤ ∫ q, F q ∂torusLaw β R R n
  have hm : Measurable (fun q : Config (Site R R) n =>
      ENNReal.ofReal (Real.exp (-torusEnergy β q))) := by
    exact ((continuous_energyOn β univ).neg.rexp.measurable).ennreal_ofReal
  rw [torusLaw, SigmaModel.normalize, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply smul_nonneg ENNReal.toReal_nonneg
  have he (q : Config (Site R R) n) :
      (ENNReal.ofReal (Real.exp (-torusEnergy β q))).toReal • F q =
        Real.exp (-M) * (Real.exp (interaction s t (fun _ => β) q) * F q) := by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, neg_torusEnergy_eq,
      sub_eq_add_neg, Real.exp_add]
    change Real.exp (interaction s t (fun _ => β) q) * Real.exp (-M) * F q = _
    ring
  simp_rw [he, integral_const_mul]
  exact mul_nonneg (Real.exp_pos _).le hpos

private theorem plane_corr_nonneg {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ]
    (hμ : IsPlaneLimit β μ) (l : ℕ) (x y : Site 0 0) :
    0 ≤ corrHarmonic μ l 0 x y := by
  classical
  let A : Finset (Site 0 0) := {x, y}
  let a : A := ⟨x, by simp [A]⟩
  let b : A := ⟨y, by simp [A]⟩
  let f (q : Config A n) := inner ℝ (harmonic l (q a : Amb n)) (harmonic l (q b : Amb n))
  have hf : Continuous f :=
    ((continuous_harmonic_sphere hn l).comp (continuous_apply a)).inner
      ((continuous_harmonic_sphere hn l).comp (continuous_apply b))
  let F : C(Config A n, ℝ) := ⟨f, hf⟩
  have ht := hμ A F
  rw [corrHarmonic_zero_eq_integral]
  apply ge_of_tendsto ht
  refine .of_forall fun R => ?_
  change 0 ≤ ∫ q : Config (Site (R + 3) (R + 3)) n,
    inner ℝ (harmonic l (q (toTorus (R + 3) x) : Amb n))
      (harmonic l (q (toTorus (R + 3) y) : Amb n)) ∂torusLaw β (R + 3) (R + 3) n
  rw [← corrHarmonic_zero_eq_integral]
  exact torus_corr_nonneg hn β hβ l _ _

end PointPositive

theorem PointPositive.proof : PointPositive.Stmt := by
  intro n hn a β ha hβ l hl R μ hprob hμ x y
  have hn' : 2 ≤ n := by omega
  cases hμ with
  | torus R h3 hR => exact PointPositive.torus_corr_nonneg hn' β hβ.le l x y
  | plane μ hμ => exact PointPositive.plane_corr_nonneg hn' β hβ.le μ hμ l x y

end

end SigmaModel
