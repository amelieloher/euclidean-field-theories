module

public import SigmaModel.Proofs.Drift.FiniteCoarse.Energy
import all SigmaModel.Proofs.Drift.FiniteCoarse.Energy
public import SigmaModel.Proofs.Drift.Finite.PartitionJets
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-! # Even chart jets for DriftFiniteCoarseLaplace, L2188–2192 and L2458–2462. -/

public section

open Filter Finset
open scoped Topology

namespace SigmaModel.DriftFiniteCoarseAux

noncomputable section

/-- The coefficient of a radius power after substituting the squared radius. -/
theorem square_time_jet (f : ℝ → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (k : ℕ) :
    iteratedDeriv (2 * k) (fun g => f (g ^ 2)) 0 / ((2 * k).factorial : ℝ) =
      driftFiniteCoeff k f := by
  induction k generalizing f with
  | zero => simp [driftFiniteCoeff, iteratedDeriv_zero]
  | succ k ih =>
    have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv f) := hf.deriv' (n := ↑(⊤ : ℕ∞))
    let q (g : ℝ) := deriv f (g ^ 2)
    have hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q := hd.comp (contDiff_id.pow 2)
    have hder : deriv (fun g => f (g ^ 2)) = fun g => 2 * (g * q g) := by
      funext g
      have h := ((hf.differentiable (by simp) (g ^ 2)).hasDerivAt.comp g
        (hasDerivAt_pow 2 g)).deriv
      change deriv (fun g => f (g ^ 2)) g = _ at h
      rw [h]
      simp only [q]
      ring
    rw [show 2 * (k+1) = (2*k+1)+1 by omega, iteratedDeriv_succ', hder,
      iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_fun_mul (show ContDiffAt ℝ (2*k+1 : ℕ) (fun g : ℝ => g) 0 from contDiffAt_id)
      (hq.contDiffAt.of_le (show ((2*k+1 : ℕ) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by
        rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
        exact le_top))]
    rw [Finset.sum_eq_single 1]
    · simp only [iteratedDeriv_one, deriv_id'', Nat.choose_one_right, Nat.cast_add,
        Nat.cast_one, mul_one, Nat.add_sub_cancel, Nat.factorial_succ]
      have hi := ih (deriv f) hd
      change iteratedDeriv (2*k) q 0 / ((2*k).factorial : ℝ) = _ at hi
      rw [driftFiniteCoeff, iteratedDeriv_succ']
      push_cast
      have hfac : ((2*k).factorial : ℝ) ≠ 0 := by positivity
      have hkfac : (k.factorial : ℝ) ≠ 0 := by positivity
      unfold driftFiniteCoeff at hi
      field_simp at hi ⊢
      rw [Nat.factorial_succ]
      push_cast
      linear_combination (2 * (k+1 : ℝ)) * hi
    · intro i hi hne
      have hz : iteratedDeriv i (fun g : ℝ => g) 0 = 0 := by
        rw [show (fun g : ℝ => g) = fun g => g ^ 1 by simp,
          iteratedDeriv_fun_pow_zero]
        simp [hne]
      rw [hz, mul_zero, zero_mul]
    · simp

def timeGram {d : ℕ} {X : Type} (u : X → Amb d) (t : ℝ) (x y : X) : ℝ :=
  DriftFinite.height (t * ‖u x‖ ^ 2) * DriftFinite.height (t * ‖u y‖ ^ 2) +
    t * inner ℝ (u x) (u y)

theorem timeGram_smooth {d : ℕ} {X : Type} [Fintype X] (u : X → Amb d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (timeGram u) := by
  apply contDiff_pi.mpr
  intro x
  apply contDiff_pi.mpr
  intro y
  exact ((DriftFinite.height_smooth.comp (by fun_prop)).mul
    (DriftFinite.height_smooth.comp (by fun_prop))).add (by fun_prop)

theorem ray_gram {d : ℕ} {X : Type} [Fintype X] (u : X → Amb d) :
    (fun g : ℝ => DriftWard.chartGram (g • u)) =ᶠ[𝓝 0]
      fun g => timeGram u (g ^ 2) := by
  have h (x : X) : ∀ᶠ g : ℝ in 𝓝 0, g ^ 2 * ‖u x‖ ^ 2 ≤ 1 / 4 := by
    have hc : Continuous (fun g : ℝ => g ^ 2 * ‖u x‖ ^ 2) := by fun_prop
    exact (hc.continuousAt.eventually_lt continuousAt_const
      (by norm_num : (0 : ℝ)^2 * ‖u x‖^2 < 1/4)).mono fun _ hg => hg.le
  filter_upwards [Filter.eventually_all.mpr h] with g hg
  have hclip (x : X) : DriftFinite.clipped (g^2 * ‖u x‖^2) = g^2 * ‖u x‖^2 := by
    unfold DriftFinite.clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith [hg x]), mul_one]
  funext x y
  simp only [DriftWard.chartGram, DriftWard.chartHeight, Pi.smul_apply,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right, timeGram, DriftFinite.height, hclip]
  ring

def gramTimeSlice {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (j : Fin 3)
    (u : X → Amb d) (t : ℝ) : ℝ :=
  DriftWard.gramEnergyCoeff P univ κ a j (timeGram u t)

theorem gramTimeSlice_smooth {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (j : Fin 3) (u : X → Amb d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (gramTimeSlice P κ a j u) :=
  (DriftWard.gramEnergyCoeff_smooth P _ κ a j).comp (timeGram_smooth u)

theorem diagonal_ray {X : Type} [Fintype X] [DecidableEq X] {d m : ℕ}
    (f : (X → Amb d) → ℝ) (hf : ContDiffAt ℝ m f 0) (u : X → Amb d) :
    (driftDerivative (m := m) f).diag u =
      iteratedDeriv m (fun g : ℝ => f (g • u)) 0 := by
  let D := iteratedFDeriv ℝ m f 0
  have hdiag : (driftDerivative (m := m) f).diag u = D (fun _ => u) := by
    change (∑ I : Fin m → X, D (fun i => Pi.single (I i) (u (I i)))) = D (fun _ => u)
    have h := D.map_sum (fun (_ : Fin m) (x : X) => Pi.single x (u x))
    rw [LinearMap.sum_single_apply] at h
    exact h.symm
  rw [hdiag, iteratedDeriv_eq_iteratedFDeriv]
  let L : ℝ →L[ℝ] (X → Amb d) := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  obtain ⟨U, hU, hU₀, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ (0 : X → Amb d)), Set.univ_inter] at hfu
  have hpre : (0 : ℝ) ∈ L ⁻¹' U := by simpa only [Set.mem_preimage, map_zero] using hU₀
  have hg : ContDiffAt ℝ m (f ∘ L) 0 :=
    (show ContDiffAt ℝ m f (L 0) by simpa only [map_zero] using hf).comp 0
      L.contDiff.contDiffAt
  have ho : UniqueDiffOn ℝ (L ⁻¹' U) := (hU.preimage L.continuous).uniqueDiffOn
  have h := L.iteratedFDerivWithin_comp_right hfu hU.uniqueDiffOn ho
    (x := 0) hpre (i := m) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho hg hpre, map_zero,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hf hU₀] at h
  have he := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ =>
      A (fun _ => 1)) h
  simpa only [L, D, Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using he.symm

theorem gramTimeSlice_jet {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    [DecidableEq X] (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef)
    (j : Fin 3) (u : X → Amb d) (k : ℕ) :
    driftFiniteCoeff k (gramTimeSlice P κ a j u) =
      (driftDerivative (m := 2*k) (energySlice P κ a j)).diag u /
        ((2*k).factorial : ℝ) := by
  rw [diagonal_ray _ (energySlice_smooth P κ a j)]
  have he : (fun g : ℝ => energySlice P κ a j (g • u)) =ᶠ[𝓝 0]
      fun g => gramTimeSlice P κ a j u (g ^ 2) :=
    (ray_gram u).mono fun g hg => by
      unfold energySlice gramTimeSlice
      exact congrArg (DriftWard.gramEnergyCoeff P univ κ a j) hg
  rw [he.iteratedDeriv_eq]
  exact (square_time_jet _ (gramTimeSlice_smooth P κ a j u) k).symm

end

end SigmaModel.DriftFiniteCoarseAux
