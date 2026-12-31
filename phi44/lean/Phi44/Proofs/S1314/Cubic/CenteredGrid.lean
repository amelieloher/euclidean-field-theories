module

public import Phi44.Proofs.S1314.Cubic.GridLimit
public import Phi44.Defs.S8b.Waves
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Centered momentum quadrature

The centered torus grid uses signed representatives in the
half-open cube. Reflecting and translating the usual grid transfers
the compact-uniform quadrature of the regular integrand.
-/

open Filter MeasureTheory Finset
open scoped NNReal Topology

namespace Phi44.Proofs

@[expose] public noncomputable def cubicCenteredMomentum {N : ℕ} (p : TorusSite N) : Fin 4 → ℝ :=
  fun i => 2 * Real.pi * (p i).valMinAbs / (N : ℝ)

private noncomputable def gridIndex (N : ℕ) [NeZero N] : Fin N ≃ ZMod N :=
  (ZMod.finEquiv N).toEquiv.trans ((Equiv.neg (ZMod N)).trans (Equiv.addRight ((N / 2 : ℕ) : ZMod N)))

private theorem centered_grid_rep {N : ℕ} [NeZero N] (hN : Even N) (a : Fin N) :
    (gridIndex N a).valMinAbs = (N / 2 : ℕ) - (a.val : ℤ) := by
  obtain ⟨n, hn⟩ := hN
  have hn' : N / 2 = n := by omega
  apply (ZMod.valMinAbs_spec _ _).mpr
  constructor
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    change -(ZMod.finEquiv N a) + ((N / 2 : ℕ) : ZMod N) = _
    have he : (ZMod.finEquiv N a : ZMod N) = (a.val : ZMod N) := by
      cases N with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ _ =>
        have hv : (ZMod.finEquiv (_ + 1) a).val = a.val := rfl
        rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (_ + 1) a), hv]
    rw [he]
    abel
  · have ha := a.isLt
    have han : (a.val : ℤ) < (N : ℤ) := by exact_mod_cast ha
    have hnn : 2 * (n : ℤ) = (N : ℤ) := by exact_mod_cast (show 2 * n = N by omega)
    rw [hn']
    exact ⟨by linarith only [han, hnn], by linarith only [hnn, Int.natCast_nonneg a.val]⟩

private theorem centered_grid_number {N : ℕ} [NeZero N] (hN : Even N) (a : Fin N) :
    ((gridIndex N a).valMinAbs : ℝ) / N = 1 / 2 - (a.val : ℝ) / N := by
  have h : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    obtain ⟨n, hn⟩ := hN
    rw [show N / 2 = n by omega, hn]
    push_cast
    ring
  rw [centered_grid_rep hN]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, h]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

@[expose] public noncomputable def cubicMomentumPair (x : Fin 8 → ℝ) :
    (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (fun i => 2 * Real.pi * x (Fin.castAdd 4 i), fun i => 2 * Real.pi * x (Fin.natAdd 4 i))

private noncomputable def pairGrid (N : ℕ) [NeZero N] : (Fin 8 → Fin N) ≃ TorusSite N × TorusSite N :=
  (Equiv.piCongrRight fun _ => gridIndex N).trans
    (Fin.appendEquiv 4 4).symm

/-- Uniform quadrature for the centered pair of torus momenta.
The chart is reflected to send the half-open unit cube to the
centered half-open cube. -/
public theorem cubic_centered_grid_uniform {P : Type*} [PseudoMetricSpace P]
    {s : Set P} (hs : IsCompact s) (F : P × ((Fin 4 → ℝ) × (Fin 4 → ℝ)) → ℝ)
    (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], Even N → ∀ p ∈ s,
      |(∑ k : TorusSite N, ∑ l : TorusSite N,
        F (p, cubicCenteredMomentum k, cubicCenteredMomentum l)) / (N : ℝ) ^ 8 -
        ∫ x in Set.univ.pi (fun _ : Fin 8 => Set.Ico (0 : ℝ) 1),
          F (p, cubicMomentumPair (fun i => 1 / 2 - x i))| < ε := by
  let G (z : P × (Fin 8 → ℝ)) := F (z.1, cubicMomentumPair (fun i => 1 / 2 - z.2 i))
  have hG : Continuous G := by unfold G cubicMomentumPair; fun_prop
  obtain ⟨N₀, hlim⟩ := eventually_atTop.mp (torus_fin_grid_uniform hs G hG hε)
  refine ⟨N₀, fun N hN _ hNe p hp => ?_⟩
  have hh (a : Fin 8 → Fin N) :
      cubicMomentumPair (fun i => 1 / 2 - ((a i).val : ℝ) / N) =
        (cubicCenteredMomentum (pairGrid N a).1, cubicCenteredMomentum (pairGrid N a).2) := by
    ext i
    · change 2 * Real.pi * (1 / 2 - ((a (Fin.castAdd 4 i)).val : ℝ) / N) =
        2 * Real.pi * (gridIndex N (a (Fin.castAdd 4 i))).valMinAbs / (N : ℝ)
      rw [mul_div_assoc, centered_grid_number hNe]
    · change 2 * Real.pi * (1 / 2 - ((a (Fin.natAdd 4 i)).val : ℝ) / N) =
        2 * Real.pi * (gridIndex N (a (Fin.natAdd 4 i))).valMinAbs / (N : ℝ)
      rw [mul_div_assoc, centered_grid_number hNe]
  have h := hlim N hN p hp
  dsimp only [G] at h
  simp_rw [hh] at h
  have hsum := Equiv.sum_comp (pairGrid N) (fun kl =>
    F (p, cubicCenteredMomentum kl.1, cubicCenteredMomentum kl.2))
  rw [hsum, Fintype.sum_prod_type] at h
  exact h

end Phi44.Proofs
