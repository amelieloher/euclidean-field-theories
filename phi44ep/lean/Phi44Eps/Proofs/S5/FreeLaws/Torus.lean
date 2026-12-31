module

public import Phi44Eps.Statements.S5.FreeStateStatements
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Interaction.Monotone

/-!
# A free law has a weaker interaction than a large torus

Paper `paper/phi44eps.tex`, lines 758, 981, 1012 and 1047. The entry of `J_R` on the torus is the sum over the periodic images. The term of the image `u - v` is the entry on `ℤ³`. If `Λ` embeds into the
torus and `u, v ∈ Λ`, then no other image is the origin, unless `u = v`, and then the images different from the origin are off the diagonal. So all other terms are nonnegative.

* `freeLawBelowTorus`: the target.
* `exists_embedsInTorus`: a finite set embeds into every large torus.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace FreeLaws

private theorem torusProj_sub (N : ℕ) (u v : Site) : torusProj N (u - v) = torusProj N u - torusProj N v := by
  funext k
  simp [torusProj]

private theorem torusProj_zero (N : ℕ) : torusProj N 0 = 0 := by
  funext k
  simp [torusProj]

private theorem cutInteraction_add (ε lam : ℝ) (R : ℝ≥0∞) (z : Site) :
    cutInteraction ε lam R z + (if z = 0 then lam else 0) = cutInteraction ε 0 R z := by
  simp only [cutInteraction, interactionKernel, ite_self]
  ring

/-- The entries of `J_R` between sites of `Λ` are at most those on a torus into which `Λ` embeds. -/
theorem cutInteraction_le_torus {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) {Λ : Finset Site} {N : ℕ} [NeZero N]
    (hN : EmbedsInTorus N Λ) {u v : Site} (hu : u ∈ Λ) (hv : v ∈ Λ) :
    cutInteraction ε lam R (u - v) ≤ torusCutInteraction N ε lam R (torusProj N u) (torusProj N v) := by
  have hiff : torusProj N u = torusProj N v ↔ u - v = 0 := ⟨fun h => sub_eq_zero.2 (hN hu hv h), fun h => by rw [sub_eq_zero.1 h]⟩
  have h := le_hasSum (Interaction.hasSum_torusCutInteraction N hε lam hR (torusProj N u) (torusProj N v)) (u - v) fun z hz => by
    split_ifs with hp
    · refine (Interaction.cutInteraction_pos hε 0 hR fun h0 => hz ?_).le
      rw [h0, torusProj_zero] at hp
      rw [h0, hiff.1 (sub_eq_zero.1 hp.symm)]
    · exact le_rfl
  simp only [torusProj_sub, ite_true, hiff] at h
  rw [← cutInteraction_add ε lam R (u - v)] at h
  exact le_of_add_le_add_right h

/-- A finite set of sites embeds into some torus. -/
theorem exists_embedsInTorus (Λ : Finset Site) : ∃ N : ℕ, N ≠ 0 ∧ EmbedsInTorus N Λ := by
  let S : ℤ := ∑ x ∈ Λ, ∑ k, |x k|
  have hS {x : Site} (hx : x ∈ Λ) (k : Fin 3) : |x k| ≤ S :=
    (single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans
      (single_le_sum (f := fun x : Site => ∑ k, |x k|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hx)
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(2 * S + 1).toNat, by omega, fun x hx y hy hxy => funext fun k => ?_⟩
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hxy k)
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by
    have h3 := abs_sub (y k) (x k)
    have h4 := hS hx k
    have h5 := hS hy k
    omega)
  omega

end FreeLaws

open FreeLaws

/-- **A free law has a weaker interaction than a large torus** (lines 981, 1012 and 1047). -/
theorem freeLawBelowTorus : Phi44Eps.FreeLawBelowTorus.Stmt := by
  intro ε hε g lam R hgb hR Λ N _ hN
  obtain ⟨hJ, -, -⟩ := (interactionIncreases ε hε lam).1 R hR
  have hK := ((interactionIncreases ε hε lam).2.2 N).1 R hR
  have hle : ∀ u ∈ Λ, ∀ v ∈ Λ, cutInteraction ε lam R (u - v) ≤ torusCutInteraction N ε lam R (torusProj N u) (torusProj N v) :=
    fun u hu v hv => cutInteraction_le_torus hε lam hR hN hu hv
  exact ⟨fun m x => spinMoment_boxLaw_le_of_injOn hN hgb hJ hK le_rfl hle x, fun n x hn => signedCumulant_boxLaw_le_of_injOn hN hgb hJ hK le_rfl hle hn x⟩

end Phi44Eps.Proofs
