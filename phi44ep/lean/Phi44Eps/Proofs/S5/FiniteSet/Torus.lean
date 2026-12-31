module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FiniteSet.Compare
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Torus
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Pair

/-!
# The test in a finite set, on a torus

Paper `paper/phi44eps.tex`, lines 1007–1012. "For `u ∈ Λ` the entry `(u,v)` of the difference of the matrices is the sum of `J_R(u,z)` over the periodic images `z ∉ Λ` of `v`, and every
`z ∈ ℤ³ ∖ Λ` occurs for one `v`." The inequality (e.ferro.cut) is multiplied by `w(x) ≤ w(z)w(x-z)` and summed over the torus, where all sums are finite.

* `torus_pairMoment_nonneg`, `torus_pairMoment_eq`: the two-point function on the torus is nonnegative and translation invariant.
* `torus_sum_le`: (e.ferro.test) on a torus into which `Λ` embeds.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FiniteSet

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

theorem torus_pairMoment_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (x y : TorusSite N) :
    0 ≤ pairMoment (torusCutLawTop N ε g lam R 0) x y := by
  have h := (((correlationInequalitiesGriffiths (TorusSite N) g).1 (-lam) _ hgb (((interactionIncreases ε hε lam).2.2 N).1 R hR)).2 2 0 ![x, y] ![]).1
  rw [spinMoment_pair] at h
  exact h

theorem torus_pairMoment_eq (x y : TorusSite N) :
    pairMoment (torusCutLawTop N ε g lam R 0) x y = twoPoint (torusCutLawTop N ε g lam R 0) (y - x) := by
  have h : (torusCutLawTop N ε g lam R 0).map (fun φ z => φ (z + x)) = torusCutLawTop N ε g lam R 0 :=
    freeStateInvariant.2 N ε g lam (torusCutKernelTop N ε R) 0 x
  conv_rhs => rw [← h]
  rw [twoPoint, integral_map (by fun_prop : Measurable fun (φ : TorusField N) z => φ (z + x)).aemeasurable
    (by fun_prop : Measurable fun φ : TorusField N => φ 0 * φ (y - x)).aestronglyMeasurable]
  simp only [zero_add, sub_add_cancel]
  rfl

/-- The excess couplings of the torus are those to the periodic images outside `Λ`. -/
private theorem hasSum_excess (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) {Λ : Finset Site} (u : Λ) (v : TorusSite N) :
    HasSum (fun z : Site => open Classical in if z ∈ Λ then 0 else if torusProj N z = v then cutInteraction ε lam R (u.1 - z) else 0)
      (torusCutInteraction N ε lam R (torusProj N u.1) v - partCoupling (fun x : Λ => torusProj N x.1) (kernelMatrix (cutInteraction ε lam R) Λ) u v) := by
  classical
  have h0 (z : Site) : cutInteraction ε 0 R z = cutInteraction ε lam R z + if z = 0 then lam else 0 := by
    simp only [cutInteraction, interactionKernel, ite_self]
    ring
  -- all images
  have h1 := (Equiv.subLeft u.1).hasSum_iff.2 (Interaction.hasSum_torusCutInteraction N hε lam hR (torusProj N u.1) v)
  have h2 : HasSum (fun z : Site => if torusProj N z = v then cutInteraction ε 0 R (u.1 - z) else 0)
      (torusCutInteraction N ε lam R (torusProj N u.1) v + if torusProj N u.1 = v then lam else 0) := by
    refine h1.congr_fun fun z => ?_
    simp only [Function.comp_apply, Equiv.subLeft_apply, torusProj_sub, sub_right_inj]
  -- the images in `Λ`
  have h3 : HasSum (fun z : Site => if z ∈ Λ then (if torusProj N z = v then cutInteraction ε 0 R (u.1 - z) else 0) else 0)
      (∑ z ∈ Λ, if z ∈ Λ then (if torusProj N z = v then cutInteraction ε 0 R (u.1 - z) else 0) else 0) :=
    hasSum_sum_of_ne_finset_zero fun z hz => ite_eq_right hz
  have h4 : ∑ z ∈ Λ, (if z ∈ Λ then (if torusProj N z = v then cutInteraction ε 0 R (u.1 - z) else 0) else 0) =
      partCoupling (fun x : Λ => torusProj N x.1) (kernelMatrix (cutInteraction ε lam R) Λ) u v + if torusProj N u.1 = v then lam else 0 := by
    rw [sum_congr rfl fun z hz => ite_eq_left hz, ← sum_coe_sort Λ]
    have h5 : (if torusProj N u.1 = v then lam else 0) = ∑ z : Λ, if z = u then (if torusProj N z.1 = v then lam else 0) else 0 := by
      rw [sum_ite_eq', ite_eq_left (mem_univ u)]
    rw [h5, partCoupling, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    have h6 : (u.1 - z.1 = 0) = (z = u) := propext ⟨fun h => Subtype.ext (sub_eq_zero.1 h).symm, fun h => by rw [h, sub_self]⟩
    rw [h0]
    simp only [h6, kernelMatrix]
    split_ifs <;> simp
  rw [h4] at h3
  have h7 := h2.sub h3
  rw [add_sub_add_right_eq_sub] at h7
  refine h7.congr_fun fun z => ?_
  by_cases hz : z ∈ Λ
  · simp only [hz, ite_true, sub_self]
  · have h8 : u.1 - z ≠ 0 := fun h => hz (by rw [← sub_eq_zero.1 h]; exact u.2)
    simp only [hz, ite_false, sub_zero, h0, h8, add_zero]

/-- **(e.ferro.test) on a torus.** -/
theorem torus_sum_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {Λ : Finset Site} (h0 : 0 ∈ Λ) {s : ℝ} (hs : 0 ≤ s)
    (hN : EmbedsInTorus N Λ)
    (hρ : exitWeight g (-lam) (cutInteraction ε lam R) Λ (fun x => Real.exp (s * siteNorm x)) < 1) :
    ∑ x : TorusSite N, ENNReal.ofReal (twoPoint (torusCutLawTop N ε g lam R 0) x) * ENNReal.ofReal (Real.exp (s * torusNorm x)) ≤
      (1 - exitWeight g (-lam) (cutInteraction ε lam R) Λ (fun x => Real.exp (s * siteNorm x)))⁻¹ *
        ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ) x) * ENNReal.ofReal (Real.exp (s * siteNorm x)) := by
  classical
  set ρ := exitWeight g (-lam) (cutInteraction ε lam R) Λ (fun x => Real.exp (s * siteNorm x)) with hρdef
  obtain ⟨hJ, -, -⟩ := (interactionIncreases ε hε lam).1 R hR
  have hK := ((interactionIncreases ε hε lam).2.2 N).1 R hR
  let G : TorusSite N → ℝ≥0∞ := fun x => ENNReal.ofReal (twoPoint (torusCutLawTop N ε g lam R 0) x)
  let W : TorusSite N → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (s * torusNorm x))
  let w : Site → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (s * siteNorm x))
  let S : Λ → ℝ≥0∞ := fun u => ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ) u.1)
  let D : Λ → TorusSite N → ℝ := fun u v =>
    torusCutInteraction N ε lam R (torusProj N u.1) v - partCoupling (fun x : Λ => torusProj N x.1) (kernelMatrix (cutInteraction ε lam R) Λ) u v
  have hinj : Function.Injective fun x : Λ => torusProj N x.1 := fun x y hxy => Subtype.ext (hN x.2 y.2 hxy)
  have hle (u v : Λ) : kernelMatrix (cutInteraction ε lam R) Λ u v ≤ torusCutInteraction N ε lam R (torusProj N u.1) (torusProj N v.1) :=
    FreeLaws.cutInteraction_le_torus hε lam hR hN u.2 v.2
  have hcmp (y : TorusSite N) := pairMoment_le_part hinj hgb (isFerromagnetic_kernelMatrix hJ Λ) hK hle ⟨0, h0⟩ y
  have hD0 (u : Λ) (v : TorusSite N) : 0 ≤ D u v := (hcmp 0).1 u v
  have hS (u : Λ) : pairMoment (ferroLaw g (-lam) (kernelMatrix (cutInteraction ε lam R) Λ) 0) ⟨0, h0⟩ u = twoPoint (cutBoxLaw ε g lam R Λ) u.1 :=
    (Sources.pairMoment_boxLaw_of_mem g (-lam) (cutInteraction ε lam R) h0 u.2).symm
  have hS0 (u : Λ) : 0 ≤ twoPoint (cutBoxLaw ε g lam R Λ) u.1 := Sources.pairMoment_boxLaw_nonneg hgb hJ Λ 0 u.1
  -- the inequality at one site, in `[0,∞]`
  have hcut (y : TorusSite N) : G y ≤ (∑ u, if torusProj N u.1 = y then S u else 0) + ∑ u, ∑ v, S u * ENNReal.ofReal (D u v) * G (y - v) := by
    have h1 := (hcmp y).2
    have e0 : torusProj N (⟨0, h0⟩ : Λ).1 = 0 := torusProj_zero
    have e1 : pairMoment (ferroLaw g (-lam) (torusCutInteraction N ε lam R) 0) (torusProj N (⟨0, h0⟩ : Λ).1) y =
        twoPoint (torusCutLawTop N ε g lam R 0) y := by
      rw [e0]
      rfl
    have e2 (v : TorusSite N) : pairMoment (ferroLaw g (-lam) (torusCutInteraction N ε lam R) 0) v y = twoPoint (torusCutLawTop N ε g lam R 0) (y - v) :=
      torus_pairMoment_eq v y
    have hG0 (v : TorusSite N) : 0 ≤ twoPoint (torusCutLawTop N ε g lam R 0) v := torus_pairMoment_nonneg hε hgb hR 0 v
    simp only [e1, e2, hS] at h1
    refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)))
    · rw [ENNReal.ofReal_sum_of_nonneg fun u _ => by split_ifs <;> [exact hS0 u; exact le_rfl]]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp [S]
    · have hnn (u : Λ) (v : TorusSite N) : 0 ≤ twoPoint (cutBoxLaw ε g lam R Λ) u.1 * D u v * twoPoint (torusCutLawTop N ε g lam R 0) (y - v) :=
        mul_nonneg (mul_nonneg (hS0 u) (hD0 u v)) (hG0 _)
      rw [ENNReal.ofReal_sum_of_nonneg fun u _ => sum_nonneg fun v _ => hnn u v]
      refine sum_congr rfl fun u _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun v _ => hnn u v]
      refine sum_congr rfl fun v _ => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (hS0 u) (hD0 u v)), ENNReal.ofReal_mul (hS0 u)]
  -- the weights
  have hW (v y : TorusSite N) : W y ≤ W v * W (y - v) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hs))
    have := torusNorm_add_le v (y - v)
    rwa [add_sub_cancel] at this
  have hWw (z : Site) : W (torusProj N z) ≤ w z :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (torusNorm_torusProj_le z) hs))
  -- the excess couplings with the weight
  have hex (u : Λ) : ∑ v, ENNReal.ofReal (D u v) * W v ≤
      ∑' z : Site, if z ∈ Λ then 0 else ENNReal.ofReal (cutInteraction ε lam R (u.1 - z)) * w z := by
    have h1 (v : TorusSite N) : ENNReal.ofReal (D u v) * W v =
        ∑' z : Site, if torusProj N z = v then (if z ∈ Λ then 0 else ENNReal.ofReal (cutInteraction ε lam R (u.1 - z)) * W (torusProj N z)) else 0 := by
      have h2 := hasSum_excess (lam := lam) hε hR u v
      have h3 : D u v = _ := h2.tsum_eq.symm
      rw [h3, ENNReal.ofReal_tsum_of_nonneg (fun z => ?_) h2.summable, ← ENNReal.tsum_mul_right]
      · refine tsum_congr fun z => ?_
        by_cases hz : z ∈ Λ <;> by_cases hv : torusProj N z = v <;> simp [hz, hv]
      · split_ifs with hz hv
        · exact le_rfl
        · exact hJ.2.1 _ fun h => hz (by rw [← sub_eq_zero.1 h]; exact u.2)
        · exact le_rfl
    simp only [h1]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_right (hWw z) _
  set T := ∑ y, G y * W y with hT
  have hTt : T ≠ ⊤ := (ENNReal.sum_lt_top.2 fun y _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hmain : T ≤ ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ) x) * w x + ρ * T := by
    calc T ≤ ∑ y, ((∑ u, if torusProj N u.1 = y then S u else 0) + ∑ u, ∑ v, S u * ENNReal.ofReal (D u v) * G (y - v)) * W y :=
          sum_le_sum fun y _ => mul_le_mul_left (hcut y) _
      _ = ∑ u, S u * W (torusProj N u.1) + ∑ u, S u * ∑ v, ENNReal.ofReal (D u v) * ∑ y, G (y - v) * W y := by
          simp only [add_mul, sum_add_distrib, sum_mul]
          congr 1
          · rw [sum_comm]
            refine sum_congr rfl fun u _ => ?_
            simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
          · rw [sum_comm]
            refine sum_congr rfl fun u _ => ?_
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun v _ => ?_
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun y _ => by ring
      _ ≤ ∑ u, S u * w u.1 + ∑ u, S u * ((∑ v, ENNReal.ofReal (D u v) * W v) * T) := by
          refine add_le_add (sum_le_sum fun u _ => mul_le_mul_right (hWw _) _) (sum_le_sum fun u _ => mul_le_mul_right ?_ _)
          rw [sum_mul]
          refine sum_le_sum fun v _ => ?_
          rw [mul_assoc]
          refine mul_le_mul_right ?_ _
          calc ∑ y, G (y - v) * W y ≤ ∑ y, W v * (G (y - v) * W (y - v)) := sum_le_sum fun y _ => by
                rw [mul_left_comm]
                exact mul_le_mul_right (hW v y) _
            _ = W v * T := by
                rw [← mul_sum]
                exact congrArg _ ((Equiv.subRight v).sum_comp fun y => G y * W y)
      _ ≤ ∑ u, S u * w u.1 + ∑ u, S u * ((∑' z : Site, if z ∈ Λ then 0 else ENNReal.ofReal (cutInteraction ε lam R (u.1 - z)) * w z) * T) := by
          gcongr with u
          exact hex u
      _ = _ := by
          rw [hρdef, exitWeight, sum_mul, ← sum_coe_sort Λ, ← sum_coe_sort Λ]
          simp only [mul_assoc]
          rfl
  have h1 : (1 - ρ) * T ≤ ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ) x) * w x := by
    rw [ENNReal.sub_mul fun _ _ => hTt, one_mul]
    exact tsub_le_iff_right.2 hmain
  have h2 : 1 - ρ ≠ 0 := (tsub_pos_of_lt hρ).ne'
  have h3 : 1 - ρ ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  calc T = (1 - ρ)⁻¹ * ((1 - ρ) * T) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h2 h3, one_mul]
    _ ≤ _ := mul_le_mul_right h1 _

end Phi44Eps.Proofs.FiniteSet
