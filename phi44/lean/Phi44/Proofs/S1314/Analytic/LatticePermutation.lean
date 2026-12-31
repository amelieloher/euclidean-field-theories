module

public import Phi44.Defs.S1314.Symbol
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Signed coordinate permutations on the torus

Gibbs energy is invariant under relabeling the lattice by a signed
permutation. Reversal of an edge leaves its summed squared gradient
unchanged.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- The torus automorphism sending axis `k` to axis `σ k`, with the sign
reversed exactly when `b k` is true. -/
def analyticSitePerm (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) :
    TorusSite L ≃+ TorusSite L where
  toFun x j := if b (σ.symm j) then -x (σ.symm j) else x (σ.symm j)
  invFun x k := if b k then -x (σ k) else x (σ k)
  left_inv x := by
    funext k
    by_cases h : b k <;> simp [h]
  right_inv x := by
    funext j
    by_cases h : b (σ.symm j) <;> simp [h]
  map_add' x y := by
    funext j
    by_cases h : b (σ.symm j) <;> simp [h, add_comm]

omit [NeZero L] in
theorem analyticSitePerm_unit (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) (k : Fin 4) :
    analyticSitePerm (L := L) σ b (unitSite k) =
      if b k then -unitSite (σ k) else unitSite (σ k) := by
  ext j
  have he : σ.symm j = k ↔ j = σ k := σ.symm_apply_eq
  by_cases hj : j = σ k
  · subst j
    by_cases h : b k <;> simp [analyticSitePerm, unitSite, h]
  · have hh : σ.symm j ≠ k := fun h => hj (he.mp h)
    by_cases h : b k <;> simp [analyticSitePerm, unitSite, h, hh, hj]

private theorem energy_edge_neg (φ : TorusField L) (y : TorusSite L) :
    (∑ x : TorusSite L, (φ (x + -y) - φ x) ^ 2) =
      ∑ x : TorusSite L, (φ (x + y) - φ x) ^ 2 := by
  refine Fintype.sum_equiv (Equiv.addRight (-y)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, add_assoc, neg_add_cancel, add_zero]
  ring

private theorem energy_sitePerm (mass g : ℝ)
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) (φ : TorusField L) :
    gibbsEnergy L mass g (fun x => φ (analyticSitePerm σ b x)) = gibbsEnergy L mass g φ := by
  let e : TorusSite L ≃+ TorusSite L := analyticSitePerm σ b
  simp only [gibbsEnergy, torusGrad, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmass (n : ℕ) : (∑ x : TorusSite L, φ (e x) ^ n) = ∑ x : TorusSite L, φ x ^ n :=
    Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
  change _ + mass / 2 * (∑ x, φ (e x) ^ 2) + g / 4 * (∑ x, φ (e x) ^ 4) = _
  rw [hmass, hmass]
  have hgrad : (∑ x : TorusSite L, ∑ k : Fin 4,
      (φ (e (x + unitSite k)) - φ (e x)) ^ 2) =
      ∑ x : TorusSite L, ∑ k : Fin 4, (φ (x + unitSite k) - φ x) ^ 2 := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Fintype.sum_equiv σ
    intro k
    calc
      (∑ x : TorusSite L, (φ (e (x + unitSite k)) - φ (e x)) ^ 2) =
        ∑ x : TorusSite L, (φ (x + e (unitSite k)) - φ x) ^ 2 :=
          Fintype.sum_equiv e.toEquiv _ _ fun x => by
            rw [map_add]
            rfl
      _ = _ := by
        rw [show e (unitSite k) = _ from analyticSitePerm_unit σ b k]
        split_ifs
        · exact energy_edge_neg φ _
        · rfl
  change (1 / 2) * (∑ x : TorusSite L, ∑ k : Fin 4,
    (φ (e (x + unitSite k)) - φ (e x)) ^ 2) + _ + _ = _
  rw [hgrad]

/-- The induced permutation of field coordinates preserves the Gibbs law. -/
theorem measurePreserving_torusGibbs_sitePerm (mass g : ℝ)
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) :
    MeasurePreserving (fun (φ : TorusField L) x => φ ((analyticSitePerm σ b).symm x))
      (torusGibbs L mass g) (torusGibbs L mass g) := by
  let e : TorusSite L ≃+ TorusSite L := analyticSitePerm σ b
  let E := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) e.toEquiv
  have hE (φ : TorusField L) : E φ = fun x => φ (e.symm x) := by
    funext x
    have hh := MeasurableEquiv.piCongrLeft_apply_apply e.toEquiv
      (β := fun _ => ℝ) φ (e.symm x)
    change E φ (e (e.symm x)) = φ (e.symm x) at hh
    rwa [e.apply_symm_apply] at hh
  have henergy (φ : TorusField L) : gibbsEnergy L mass g (E φ) = gibbsEnergy L mass g φ := by
    have h := energy_sitePerm mass g σ b (E φ)
    have hh : (fun x => E φ (e x)) = φ := by
      funext x
      rw [hE]
      exact congrArg φ (e.symm_apply_apply x)
    change gibbsEnergy L mass g (fun x => E φ (e x)) = _ at h
    rw [hh] at h
    exact h.symm
  rw [← funext hE]
  have hv : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ _
  refine ⟨E.measurable, Measure.ext_of_lintegral _ fun F _ => ?_⟩
  rw [E.measurableEmbedding.lintegral_map]
  simp only [torusGibbs, lintegral_tilted]
  simpa only [henergy] using
    hv.lintegral_comp_emb E.measurableEmbedding
      (fun φ => ENNReal.ofReal (Real.exp (-gibbsEnergy L mass g φ) /
        ∫ ψ, Real.exp (-gibbsEnergy L mass g ψ)) * F φ)

end Phi44.Proofs
