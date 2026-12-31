module

public import SigmaModel.Proofs.Tools.SpinJet.Bilinear
public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates

/-! Jets of rotated spins and their fixed tangential and normal components (L1363–L1374).
Use relative spin bounds when a spin is close to a reference vector and the allowed
rotation generators are small, as in Exp/SquareNormal/Jets.
-/

public section

namespace SigmaModel.Tools

open Filter Set ObsJets NormedSpace
open scoped Topology

private theorem generator_bound {n m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (A : Fin m → Skew n) (hA : ∀ i, ‖matrixEnd n (A i)‖ ≤ u) :
    ‖parameterGenerator A 1‖ ≤ m * u := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [parameterGenerator_apply]
  simp only [mul_one]
  calc
    _ ≤ ∑ i, ‖z i • matrixEnd n (A i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖z‖ * u := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm z i) (hA i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem exp_eval_smooth {n : ℕ} (v : Amb n) (r : ℕ) :
    ContDiff ℝ r (fun A : SpinEnd n => exp A v) := by
  have he : ContDiff ℝ r (exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact (ContinuousLinearMap.apply ℝ (Amb n) v).contDiff.comp he

private theorem exp_eval_deriv_bound {n j : ℕ} (v : Sph n) :
    ‖iteratedFDeriv ℝ j (fun A : SpinEnd n => exp A v) 0‖ ≤
      ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖ := by
  let L := ContinuousLinearMap.apply ℝ (Amb n) (v : Amb n)
  have he : ContDiffAt ℝ j (exp : SpinEnd n → SpinEnd n) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : SpinEnd n)).contDiffAt
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    rw [one_mul]
    simpa [L] using A.le_opNorm (v : Amb n)
  exact (L.norm_iteratedFDeriv_comp_left he le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

private theorem rotate_eval {G : Type} {n m : ℕ} (A : Fin m → G → Skew n)
    (x : G) (V : Config G n) :
    (fun z => (rotateSpins A z V x : Amb n)) =
      (fun R : SpinEnd n => exp R (V x)) ∘ parameterGenerator (fun i => A i x) 1 := by
  funext z
  rw [rotateSpins_ambient]
  simp [parameterGenerator_apply]

/-- Every rotated spin is smooth in the rotation parameters. -/
theorem rotation_spin_smooth {G : Type} {n r m : ℕ} (A : Fin m → G → Skew n)
    (V : Config G n) (x : G) :
    ContDiff ℝ r (fun z => (rotateSpins A z V x : Amb n)) := by
  rw [rotate_eval A x V]
  exact (exp_eval_smooth (V x) r).comp (parameterGenerator (fun i => A i x) 1).contDiff

private theorem rotation_spin_positive_order {G : Type} {n m r : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hm : 0 < m) (hmr : m ≤ r)
    (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖) (V : Config G n) (x : G) :
    ‖iteratedFDeriv ℝ m (fun z => (rotateSpins A z V x : Amb n)) 0‖ ≤
      ((r : ℝ) + 1) ^ r * ‖iteratedFDeriv ℝ m (exp : SpinEnd n → SpinEnd n) 0‖ * u := by
  let L := parameterGenerator (fun i => A i x) 1
  have hL : ‖L‖ ≤ m * u := by
    apply generator_bound hu
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ hu
    intro v
    rw [matrixEnd_apply]
    exact hA i x v
  rw [rotate_eval A x V]
  have hs := (exp_eval_smooth (V x) m).contDiffAt (x := L 0)
  refine (Bg.ChartEstimates.normLinearCompAt L hs).trans ?_
  rw [map_zero]
  have hpow : ‖L‖ ^ m ≤ ((r : ℝ) + 1) ^ r * u := by
    calc
      _ ≤ ((m : ℝ) * u) ^ m := by gcongr
      _ = (m : ℝ) ^ m * u ^ m := mul_pow _ _ _
      _ ≤ _ := by
        have h₁ : (m : ℝ) ^ m ≤ ((r : ℝ) + 1) ^ r :=
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show m ≤ r + 1 by omega)) _).trans
            (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) hmr)
        have h₂ : u ^ m ≤ u := by
          simpa using pow_le_pow_of_le_one hu hu₁ (show 1 ≤ m by omega)
        exact mul_le_mul h₁ h₂ (pow_nonneg hu _) (by positivity)
  calc
    _ ≤ ‖iteratedFDeriv ℝ m (exp : SpinEnd n → SpinEnd n) 0‖ * (((r : ℝ) + 1) ^ r * u) :=
      mul_le_mul (exp_eval_deriv_bound (V x)) hpow (by positivity) (by positivity)
    _ = _ := by ring

/-- The jet of a relative spin is bounded by its chord and the size of the directions. -/
theorem relative_spin_bound (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) (V : Config G n) (x : G) (a : Amb n)
      (u B : ℝ), 0 ≤ u → u ≤ 1 → u ≤ B → ‖(V x : Amb n) - a‖ ≤ B →
      JetAt r u (fun v => (v x : Amb n) - a) V (C * B) := by
  classical
  let C : ℝ := 1 + ((r : ℝ) + 1) ^ r * ∑ j ∈ Finset.range (r + 1),
    ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro G V x a u B hu hu₁ huB ha
  refine ⟨fun m A => ((rotation_spin_smooth (r := r) A V x).sub
    contDiff_const).contDiffAt, ?_⟩
  intro m hm A hA
  let f := fun z : Fin m → ℝ => (rotateSpins A z V x : Amb n)
  have hB : 0 ≤ B := hu.trans huB
  by_cases hz : m = 0
  · subst m
    have h0 : f 0 = V x := by simp [f, rotateSpins_ambient]
    change ‖iteratedFDeriv ℝ 0 (fun z => f z - a) 0 _‖ ≤ _
    rw [iteratedFDeriv_zero_apply, h0]
    exact ha.trans (le_mul_of_one_le_left hB hC)
  · have hsm : ContDiffAt ℝ m f 0 := (rotation_spin_smooth A V x).contDiffAt
    have hc : (fun z : Fin m → ℝ => f z - a) = f - fun _ => a := rfl
    rw [hc, iteratedFDeriv_sub_apply hsm contDiffAt_const,
      show iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => a) 0 = 0 by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        simp [iteratedFDeriv_succ_const], sub_zero]
    have hprod : (∏ i : Fin m, ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
      calc
        _ ≤ ∏ _i : Fin m, (1 : ℝ) := by
          gcongr with i
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
            by_cases h : k = i <;> simp [h]
        _ = 1 := by simp
    refine ((iteratedFDeriv ℝ m f 0).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hprod).trans ?_)
    have h := rotation_spin_positive_order hu hu₁ (Nat.pos_of_ne_zero hz) hm A hA V x
    have hs : ‖iteratedFDeriv ℝ m (exp : SpinEnd n → SpinEnd n) 0‖ ≤
        ∑ j ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖ :=
      Finset.single_le_sum
        (f := fun j => ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    refine h.trans ?_
    calc
      _ ≤ ((r : ℝ) + 1) ^ r * (∑ j ∈ Finset.range (r + 1),
          ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖) * B := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB

/-- The normal part of a chord of unit vectors is quadratic. -/
theorem unit_normal_identity {n : ℕ} (e v : Sph n) :
    inner ℝ (e : Amb n) ((v : Amb n) - e) =
      (-1 / 2 : ℝ) * inner ℝ ((v : Amb n) - e) ((v : Amb n) - e) := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  have hv : inner ℝ (v : Amb n) (v : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  rw [inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (v : Amb n) (e : Amb n), he, hv]
  ring

/-- A uniformly bounded jet of an individual spin, for rotation scale at most one. -/
theorem spin_jet_bound (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) (V : Config G n) (x : G) (u : ℝ),
      0 ≤ u → u ≤ 1 → JetAt r u (fun v => (v x : Amb n)) V C := by
  obtain ⟨C, hC, h⟩ := relative_spin_bound n r
  refine ⟨C, hC, fun G V x u hu hu₁ => ?_⟩
  simpa using h G V x 0 u 1 hu hu₁ hu₁ (by simp)

end SigmaModel.Tools
