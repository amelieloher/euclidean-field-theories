module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.S8a.Z4Totals.Axes
import Phi44.Proofs.S8a.Z4Totals.AliasBounds
import Phi44.Proofs.S8a.Z4Totals.CosineMoment
import Phi44.Proofs.S8a.Z4Totals.KernelSums

/-!
# The stiffness second moment

The central alias contributes exactly the square of the constant mode.
The remaining aliases contribute a nonnegative error of order mass squared
to the quadratic difference quotient (paper lines 1752–1756).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Z4Totals

private theorem quotient_split {b : ℕ} [NeZero b] (m : ℕ) {ν t r : ℝ} (hr : r ≠ 0)
    (hA : aliasA (b ^ m) ν t (axis r) 0 ≠ 0) (hD : refSymbolD b m ν t (axis r) ≠ 0) :
    invSlope b m ν t (axis r) / r ^ 2 =
      (aliasF (b ^ m) (axis r) 0 ^ 2 / refSymbolD b m ν t (axis r) ^ 2) *
        (energy (axis r) (0 : Fin 4 → Fin (b ^ m)) / r ^ 2) +
      (aliasA (b ^ m) ν t (axis r) 0 / refSymbolD b m ν t (axis r)) ^ 2 *
        ((∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin (b ^ m)),
          aliasF (b ^ m) (axis r) k ^ 2 * energy (axis r) k /
            aliasA (b ^ m) ν t (axis r) k ^ 2) / r ^ 2) := by
  classical
  have he := refSymbolD_eq b m ν t (axis r) hA
  have hP : refSymbol b m ν t (axis r) ≠ 0 := by
    intro hp
    exact hD (by rw [he, hp, mul_zero])
  rw [invSlope, covSlope, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 4 → Fin (b ^ m))), he]
  field_simp
  ring

public theorem stiffness_moment_bound (h1 : ReferenceSymbols.Stmt) (h2 : GaussianReference.onZ4.Stmt)
    (h4 : ReferenceKernels.fourierSeries.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |secondMomentZ4 (refInvDerivNuZ4 b m ν t) + 2 * ((1 + t * tau b m)⁻¹) ^ 2| ≤ B * t ^ 2 := by
  obtain ⟨c, hc, C, _, h1⟩ := h1
  obtain ⟨a, ha, A, hA, h2⟩ := h2
  refine ⟨4 / c ^ 2, by positivity, ?_⟩
  intro b _ hb ho m ν hν t ht
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hs (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) := h2 b hb ho m u hu t ht
  have hd (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) := (hs u hu).2.1
  have hdec (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (x : Site) :
      |refInvDerivNuZ4 b m u t x| ≤ A * Real.exp (-a * siteNorm x) := by
    have H := (hs u hu).2.2.2.2.1 x
    unfold refInvDerivNuZ4
    linarith only [H, abs_nonneg (refInvZ4 b m u t x),
      abs_nonneg (derivWithin (fun t' => refInvZ4 b m u t' x) (Set.Ici 0) t)]
  let K := refInvDerivNuZ4 b m ν t
  have hK := stiffness_total h4 hb ho m hν ht ha hd hdec
  have hW := weighted_summable hA.le ha (hdec ν hν)
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioc 0 Real.pi :=
    Ioc_mem_nhdsGT Real.pi_pos
  have hpunc : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun _ h => ne_of_gt h
  have hsymbol : Tendsto (fun r => invSlope b m ν t (axis r) / r ^ 2)
      (𝓝[>] 0) (𝓝 (-(secondMomentZ4 K) / 2)) := by
    apply ((cosine_second_quotient hK.summable hW).mono_left hpunc).congr'
    filter_upwards [hevent] with r hr
    have hq := axis_mem (by rw [abs_of_pos hr.1]; exact hr.2)
    have hq0 : axis r ≠ 0 := by
      intro hq
      exact hr.1.ne' (by simpa only [axis, Pi.single_eq_same, Pi.zero_apply] using congrFun hq 0)
    have hP (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :
        refSymbol b m u t (axis r) ≠ 0 := by
      intro he
      have hA := central_alias_pos_axis (s := b ^ m)
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hu.1) ht.1 hr.1 hr.2
      have hD := ((h1 b hb ho m u hu).2.1 t ht (axis r) hq).2.2.1
      rw [refSymbolD_eq b m u t (axis r) hA.ne', he, mul_zero] at hD
      exact hc.not_ge hD
    have hf := stiffness_series h4 hb ho m hν ht ha hd hdec hq hq0 hP
    simp only [axis_dot] at hf
    rw [hf.tsum_eq, hK.tsum_eq, sub_zero]
  let central (r : ℝ) :=
    (aliasF (b ^ m) (axis r) 0 ^ 2 / refSymbolD b m ν t (axis r) ^ 2) *
      (energy (axis r) (0 : Fin 4 → Fin (b ^ m)) / r ^ 2)
  let d := (1 + t * tau b m)⁻¹
  have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  have hd₀ : 0 < 1 + t * tau b m := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.1 hτ)
  have hcentral : Tendsto central (𝓝[>] 0) (𝓝 (d ^ 2)) := by
    have H := (((central_weight_limit (b ^ m) ho.pow).pow 2).div
      ((axis_d_limit m ho hν ht).pow 2) (pow_ne_zero _ hd₀.ne')).mul
      (central_energy_limit (b ^ m))
    simpa only [one_pow, one_div, mul_one, inv_pow, d, central, Pi.div_apply] using H.mono_left hpunc
  have hoff : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ invSlope b m ν t (axis r) / r ^ 2 - central r ∧
      invSlope b m ν t (axis r) / r ^ 2 - central r ≤ 2 * ((t + 3 * r ^ 2) / c) ^ 2 := by
    filter_upwards [hevent] with r hr
    have hq := axis_mem (by rw [abs_of_pos hr.1]; exact hr.2)
    have hA₀ := central_alias_pos_axis (s := b ^ m) hνpos ht.1 hr.1 hr.2
    have hD := ((h1 b hb ho m ν hν).2.1 t ht (axis r) hq).2.2.1
    have hD₀ : 0 < refSymbolD b m ν t (axis r) := hc.trans_le hD
    rw [quotient_split m hr.1.ne' hA₀.ne' hD₀.ne']
    dsimp only [central]
    rw [add_sub_cancel_left]
    let W := ∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin (b ^ m)),
      aliasF (b ^ m) (axis r) k ^ 2 * energy (axis r) k / aliasA (b ^ m) ν t (axis r) k ^ 2
    have hW₀ : 0 ≤ W := Finset.sum_nonneg fun k _ =>
      div_nonneg (mul_nonneg (sq_nonneg _) (energy_nonneg _ _)) (sq_nonneg _)
    have hW₂ : W ≤ 2 * r ^ 2 := by
      refine (Finset.sum_le_sum (g := fun k => 2 * aliasF (b ^ m) (axis r) k ^ 2) fun k hk => ?_).trans ?_
      · have hk₁ := noncentral_alias_ge_one ho.pow hq hν ht (Finset.ne_of_mem_erase hk)
        have hE := energy_nonneg (axis r) k
        have hE₂ : energy (axis r) k ≤ 2 * aliasA (b ^ m) ν t (axis r) k := by
          rw [aliasA_energy]
          nlinarith only [mul_le_mul_of_nonneg_right hν.1 hE, ht.1]
        have hEA : energy (axis r) k ≤ 2 * aliasA (b ^ m) ν t (axis r) k ^ 2 := by
          have hh := mul_le_mul_of_nonneg_left hk₁ ((zero_le_one : (0 : ℝ) ≤ 1).trans hk₁)
          nlinarith only [hE₂, hh]
        exact (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hk₁))).mpr (by
          nlinarith only [mul_le_mul_of_nonneg_left hEA (sq_nonneg (aliasF (b ^ m) (axis r) k))])
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (noncentral_weight_le ho.pow r) (by norm_num)
    have hdiv : W / r ^ 2 ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hr.1)).mpr hW₂
    have hfrac : aliasA (b ^ m) ν t (axis r) 0 / refSymbolD b m ν t (axis r) ≤ (t + 3 * r ^ 2) / c :=
      div_le_div_of_nonneg_left (by positivity [ht.1] : 0 ≤ t + 3 * r ^ 2) hc hD |>.trans'
        (div_le_div_of_nonneg_right (central_alias_upper_axis hνpos.le hν.2) hD₀.le)
    constructor
    · exact mul_nonneg (sq_nonneg _) (div_nonneg hW₀ (sq_nonneg _))
    · have hleft := mul_le_mul_of_nonneg_left hdiv
        (sq_nonneg (aliasA (b ^ m) ν t (axis r) 0 / refSymbolD b m ν t (axis r)))
      have hright := pow_le_pow_left₀ (div_nonneg hA₀.le hD₀.le) hfrac 2
      change (aliasA (b ^ m) ν t (axis r) 0 / refSymbolD b m ν t (axis r)) ^ 2 *
        (W / r ^ 2) ≤ _
      nlinarith only [hleft, hright]
  have hlim := hsymbol.sub hcentral
  have hu : Tendsto (fun r : ℝ => 2 * ((t + 3 * r ^ 2) / c) ^ 2)
      (𝓝[>] 0) (𝓝 (2 * (t / c) ^ 2)) := by
    have hcon : ContinuousAt (fun r : ℝ => 2 * ((t + 3 * r ^ 2) / c) ^ 2) 0 := by fun_prop
    simpa using hcon.tendsto.mono_left nhdsWithin_le_nhds
  have hlow := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hoff.mono fun _ h => h.1)
  have hhigh := le_of_tendsto_of_tendsto hlim hu (hoff.mono fun _ h => h.2)
  change |secondMomentZ4 K + 2 * d ^ 2| ≤ _
  rw [abs_of_nonpos (by linarith only [hlow])]
  linarith only [hhigh, show 2 * (2 * (t / c) ^ 2) = 4 / c ^ 2 * t ^ 2 by ring]

end Phi44.Proofs.Z4Totals
