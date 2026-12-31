module

public import YMFlow.M1.Proofs.PolyZero.Rows
public import YMFlow.M1.Proofs.PolyZero.Gam
public import YMFlow.M1.Proofs.PolyZero.FeBridge

/-!
# PolyZero, helper: the sums of `F_e` over the near and the far links
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}

theorem feBound_le (𝒴 : Finset (Pt (Torus (F.side (m + 1))))) (C : ℝ) (d : ℕ) (D ν : ℝ)
    (hlog : 0 < Real.log (F.βs m)) (e : Link (Torus (F.side m))) :
    feBound F m hm1 𝒴 C d D ν e ≤ max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
      Real.exp (-(ν * fineDist (F.side_succ hm1) 𝒴 e)) := by
  unfold feBound
  have h1 : 0 ≤ Real.log (F.βs m) ^ ((2 * D + 8) * (d : ℝ)) := Real.rpow_nonneg hlog.le _
  have h2 := Real.exp_pos (-(ν * (fineDist (F.side_succ hm1) 𝒴 e : ℝ)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1) h2.le

/-- `Σ_{e free} F_e ≤ max C 0 · x^p · 3 C₀(ν)`. -/
theorem sum_feBound_le (𝒴 : Finset (Pt (Torus (F.side (m + 1))))) (hne : 𝒴.Nonempty)
    (hcard : 𝒴.card ≤ 3) (C : ℝ) (d : ℕ) (D ν : ℝ) (hν : 0 < ν)
    (hlog : 0 < Real.log (F.βs m)) (s : Finset (FreeT K.b (F.side m))) :
    ∑ e ∈ s, feBound F m hm1 𝒴 C d D ν e.1 ≤
      max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) * (3 * cs ν) := by
  have hp : 0 ≤ max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * (d : ℝ)) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hlog.le _)
  calc ∑ e ∈ s, feBound F m hm1 𝒴 C d D ν e.1
      ≤ ∑ e ∈ s, max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
          Real.exp (-(ν * fineDist (F.side_succ hm1) 𝒴 e.1)) :=
        Finset.sum_le_sum fun e _ => feBound_le 𝒴 C d D ν hlog e.1
    _ ≤ ∑ e : FreeT K.b (F.side m), max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
          Real.exp (-(ν * fineDist (F.side_succ hm1) 𝒴 e.1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun e _ _ => mul_nonneg hp (Real.exp_pos _).le
    _ ≤ ∑ e : Link (Torus (F.side m)), max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
          Real.exp (-(ν * fineDist (F.side_succ hm1) 𝒴 e)) :=
        sum_free_le K.b (fun e => max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
          Real.exp (-(ν * fineDist (F.side_succ hm1) 𝒴 e)))
          fun e => mul_nonneg hp (Real.exp_pos _).le
    _ = max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
          ∑ e : Link (Torus (F.side m)), Real.exp (-ν * (fineDist (F.side_succ hm1) 𝒴 e : ℝ)) := by
        rw [Finset.mul_sum]
        simp only [neg_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_exp_fineDist (F.side_succ hm1) hne hcard hν) hp

/-- `Σ_{e far} F_e ≤ max C 0 · x^p · exp(-ν x^5/4) · 3 C₀(ν/2)`. -/
theorem far_sum (𝒴 : Finset (Pt (Torus (F.side (m + 1))))) (hne : 𝒴.Nonempty)
    (hcard : 𝒴.card ≤ 3) (o : Pt (Torus (F.side (m + 1)))) (C : ℝ) (d : ℕ) (D ν : ℝ)
    (hν : 0 < ν) (hlog : 0 < Real.log (F.βs m))
    (hρ : ∀ y ∈ 𝒴, (pdist y o : ℝ) ≤ Real.log (F.βs m) ^ 4)
    (hb : 2 * (K.b : ℝ) ≤ Real.log (F.βs m))
    (s : Finset (FreeT K.b (F.side m)))
    (hs : ∀ e ∈ s, Real.log (F.βs m) ^ 5 < (pdist e.1.1 (coarsePt (F.side_succ hm1) o) : ℝ)) :
    ∑ e ∈ s, feBound F m hm1 𝒴 C d D ν e.1 ≤
      max C 0 * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
        Real.exp (-(ν / 4) * Real.log (F.βs m) ^ 5) * (3 * cs (ν / 2)) := by
  set x := Real.log (F.βs m) with hx
  set c := max C 0 * x ^ ((2 * D + 8) * (d : ℝ)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hlog.le _)
  have hterm : ∀ e ∈ s, feBound F m hm1 𝒴 C d D ν e.1 ≤
      c * Real.exp (-(ν / 4) * x ^ 5) *
        Real.exp (-(ν / 2) * (fineDist (F.side_succ hm1) 𝒴 e.1 : ℝ)) := by
    intro e he
    have h1 := fineDist_far (F.side_succ hm1) hne o (x ^ 5) (x ^ 4) hρ e.1 (hs e he)
    have h2 : (K.b : ℝ) * x ^ 4 ≤ x ^ 5 / 2 := by
      have : (K.b : ℝ) * x ^ 4 ≤ x / 2 * x ^ 4 := by gcongr; linarith
      nlinarith [this]
    have h3 : x ^ 5 / 2 ≤ (fineDist (F.side_succ hm1) 𝒴 e.1 : ℝ) := by linarith
    have hexp : Real.exp (-(ν * (fineDist (F.side_succ hm1) 𝒴 e.1 : ℝ))) ≤
        Real.exp (-(ν / 4) * x ^ 5) * Real.exp (-(ν / 2) * (fineDist (F.side_succ hm1) 𝒴 e.1 : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc feBound F m hm1 𝒴 C d D ν e.1
        ≤ c * Real.exp (-(ν * (fineDist (F.side_succ hm1) 𝒴 e.1 : ℝ))) :=
          feBound_le 𝒴 C d D ν hlog e.1
      _ ≤ c * (Real.exp (-(ν / 4) * x ^ 5) *
          Real.exp (-(ν / 2) * (fineDist (F.side_succ hm1) 𝒴 e.1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp hc0
      _ = _ := by ring
  calc ∑ e ∈ s, feBound F m hm1 𝒴 C d D ν e.1
      ≤ ∑ e ∈ s, c * Real.exp (-(ν / 4) * x ^ 5) *
        Real.exp (-(ν / 2) * (fineDist (F.side_succ hm1) 𝒴 e.1 : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ e : FreeT K.b (F.side m), c * Real.exp (-(ν / 4) * x ^ 5) *
        Real.exp (-(ν / 2) * (fineDist (F.side_succ hm1) 𝒴 e.1 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun e _ _ => mul_nonneg (mul_nonneg hc0 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ ∑ e : Link (Torus (F.side m)), c * Real.exp (-(ν / 4) * x ^ 5) *
        Real.exp (-(ν / 2) * (fineDist (F.side_succ hm1) 𝒴 e : ℝ)) :=
        sum_free_le K.b (fun e => c * Real.exp (-(ν / 4) * x ^ 5) *
          Real.exp (-(ν / 2) * (fineDist (F.side_succ hm1) 𝒴 e : ℝ)))
          fun e => mul_nonneg (mul_nonneg hc0 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = c * Real.exp (-(ν / 4) * x ^ 5) *
        ∑ e : Link (Torus (F.side m)), Real.exp (-(ν / 2) * (fineDist (F.side_succ hm1) 𝒴 e : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ c * Real.exp (-(ν / 4) * x ^ 5) * (3 * cs (ν / 2)) :=
        mul_le_mul_of_nonneg_left (sum_exp_fineDist (F.side_succ hm1) hne hcard (half_pos hν))
          (mul_nonneg hc0 (Real.exp_pos _).le)

end YMFlow.M1.PolyZero
