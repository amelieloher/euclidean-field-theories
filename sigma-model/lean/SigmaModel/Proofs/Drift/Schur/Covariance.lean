module

public import SigmaModel.Proofs.Drift.Schur.FourierCoercivity
public import SigmaModel.Proofs.Drift.Schur.Input
public import SigmaModel.Proofs.Drift.Schur.LaplaceEnergy
public import SigmaModel.Proofs.Drift.Schur.PrecisionMoment
public import SigmaModel.Proofs.Drift.Schur.Resolvent
public import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# Ordinary-grid covariance in a drift neighbourhood

The square Poincaré estimate in L2334 gives the coercivity constant on the
scale (L^{-2}). The symmetric resolvent estimate in L2336 then gives the
covariance bound with a rate chosen before the neighbourhood width.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem ordinary_coercivity {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    (hg : (ordinaryGrid φ (L + 1)).IsRegular A) (hA : 0 ≤ A 0) {b h : ℝ}
    (hb : 0 < b) (hh : 0 < h)
    (hw : Summable (fun x => Real.exp (h * latticeSize x) * |κ x|))
    (he : ∀ x, κ (-x) = κ x)
    (hell : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → b * latticeSymbol p ≤ formSymbol κ p)
    (s : Finset Lattice) :
    Bg.IsKernelCoercive (Matrix.of fun x y : s => ((ordinaryGrid φ (L + 1)).precision κ x y : ℂ))
      ((min b 1 / (4 * A 0 + 2)) / (L + 1 : ℝ) ^ 2) := by
  classical
  intro v
  let g := ordinaryGrid φ (L + 1)
  let u (x : Lattice) := if h : x ∈ s then v ⟨x, h⟩ else 0
  have hu (x : Lattice) (hx : x ∉ s) : u x = 0 := by simp [u, hx]
  have hs : Summable (fun x => ‖u x‖ ^ 2) :=
    summable_of_ne_finset_zero (s := s) fun x hx => by simp [hu x hx]
  have hd (i : Fin 2) : Summable (fun x => ‖u (x + unitStep i) - u x‖ ^ 2) := by
    let T := s ∪ s.map (Equiv.subRight (unitStep i)).toEmbedding
    apply summable_of_ne_finset_zero (s := T)
    intro x hx
    have hx₀ : x ∉ s := fun h => hx (Finset.mem_union_left _ h)
    have hxi : x + unitStep i ∉ s := by
      intro h
      apply hx
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨x + unitStep i, h, add_sub_cancel_right _ _⟩)
    simp [hu x hx₀, hu _ hxi]
  have hd' : Summable (fun x => ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2) :=
    summable_sum (fun i _ => hd i)
  obtain ⟨hm, hG⟩ := ordinaryGramEnergy hg.lawful s v
  have hP := ordinaryGridPoincare hg hA u hs hd' hm
  have hS : (∑' x, ‖u x‖ ^ 2) = ∑ x : s, ‖v x‖ ^ 2 := by
    rw [tsum_eq_sum (s := s) (fun x hx => by simp [hu x hx]), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => by simp [u, x.property]
  let E := ∑' x, ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2
  let Q := ∑' Y, ‖ordinaryMean φ hg.lawful u Y‖ ^ 2
  have hE : 0 ≤ E := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := tsum_nonneg fun _ => sq_nonneg _
  have hL : (0 : ℝ) < L + 1 := by positivity
  let η := min b 1 / (4 * A 0 + 2)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hM : (∑ x : s, ‖v x‖ ^ 2) ≤ ((4 * A 0 + 2) * (L + 1 : ℝ) ^ 2) * (E + Q) := by
    calc
      _ = ∑' x, ‖u x‖ ^ 2 := hS.symm
      _ ≤ 4 * A 0 * (L + 1 : ℝ) ^ 2 * E + 2 * (L + 1 : ℝ) ^ 2 * Q := hP
      _ ≤ _ := by
        have h1 := mul_nonneg hE (sq_nonneg (L + 1 : ℝ))
        have h2 := mul_nonneg hQ (sq_nonneg (L + 1 : ℝ))
        nlinarith [mul_nonneg hA h2]
  have hcontrol : (η / (L + 1 : ℝ) ^ 2) * (∑ x : s, ‖v x‖ ^ 2) ≤ b * E + Q := by
    calc
      _ ≤ (η / (L + 1 : ℝ) ^ 2) * (((4 * A 0 + 2) * (L + 1 : ℝ) ^ 2) * (E + Q)) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = min b 1 * E + min b 1 * Q := by
        have hn : (4 * A 0 + 2) ≠ 0 := by positivity
        dsimp [η]
        field_simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hE)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right b 1) hQ)
  have hlap := convolution_compare hh hw
    (laplace_scaled_summable b (fun z => Real.exp (h * latticeSize z))) he
    (laplace_scaled_even b) (fun p hp => (laplace_scaled_symbol b p).trans_le (hell p hp)) s v
  rw [laplace_scaledEnergy] at hlap
  have hmatrix :
      (∑ x : s, star (v x) *
        ((Matrix.of fun x y : s => (g.precision κ x y : ℂ)) *ᵥ v) x).re =
        (∑ x : s, ∑ y : s, star (v x) * (κ (y.val - x.val) : ℂ) * v y).re + Q := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.of_apply, StepGrid.precision,
      convKer, Complex.ofReal_add, add_mul, mul_add, Finset.sum_add_distrib, Complex.add_re]
    have hG' : (∑ x : s, ∑ y : s, (star (v x) *
        (((if g.index x.val = g.index y.val then g.avg (g.index x.val) x *
          g.avg (g.index x.val) y else 0 : ℝ) : ℂ) * v y)).re) = Q := by
      simpa only [Complex.re_sum, mul_assoc] using hG
    simp only [Complex.re_sum, mul_assoc]
    rw [hG']
  change (η / (L + 1 : ℝ) ^ 2) * _ ≤
    (∑ x : s, star (v x) * ((Matrix.of fun x y : s => (g.precision κ x y : ℂ)) *ᵥ v) x).re
  rw [hmatrix]
  exact hcontrol.trans (add_le_add hlap le_rfl)

private theorem precision_even {g : StepGrid} {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x)
    (x y : Lattice) : g.precision κ x y = g.precision κ y x := by
  unfold StepGrid.precision convKer
  rw [show x - y = -(y - x) by abel, he]
  congr 1
  by_cases h : g.index x = g.index y
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

private theorem drift_radius_mono {F : FormClass} {h ε ε' : ℝ} {κ : Lattice → ℝ}
    (hle : ε ≤ ε') (hk : IsDriftScalar F h ε κ) : IsDriftScalar F h ε' κ := by
  obtain ⟨hs, hz, ht, κ₀, h₀, hsum, hclose⟩ := hk
  exact ⟨hs, hz, ht, κ₀, h₀, hsum, hclose.trans (ENNReal.ofReal_le_ofReal hle)⟩

theorem ordinaryCovarianceEstimates (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ A : ℝ, 0 < c ∧ 0 < h₀ ∧ 0 < A ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
        ∀ κ, IsDriftScalar F h ε κ →
          ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
            ∀ x y, |C x y| ≤ A * (L : ℝ) ^ 2 * Real.exp (-c * euclNorm (x - y) / L) := by
  obtain ⟨A, N, hg⟩ := GridInstances.proof φ hφ
  let R := fun j => max 0 (A j)
  have hr L (hL : N ≤ L) : (ordinaryGrid φ L).IsRegular R := by
    obtain ⟨h, _, _⟩ := hg L hL
    refine ⟨h.lawful, h.bump, h.mass_pos, fun x => (h.weight_le x).trans ?_, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    · intro ds s
      exact (h.diff_le ds s).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · intro x hx y hy
      obtain ⟨k, v, hk, hv₁, hv₂, hv₃, hv₄⟩ := h.path x hx y hy
      exact ⟨k, v, hk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
        hv₁, hv₂, hv₃, hv₄⟩
  obtain ⟨B, hB, hmoment⟩ := inputMomentBound F 2
  let M := B + 4 * R 0 * Real.exp 2
  let b := F.lower / 2
  let η := min b 1 / (4 * R 0 + 2)
  let c := min 1 (Real.sqrt (η / (2 * (M + 1))))
  have hR : 0 ≤ R 0 := le_max_left _ _
  have hb : 0 < b := half_pos F.lower_pos
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos (lt_min hb zero_lt_one) (by positivity)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hc : 0 < c := lt_min zero_lt_one (Real.sqrt_pos_of_pos (by positivity))
  refine ⟨c, F.rate, 2 / η, hc, F.rate_pos, by positivity, ?_⟩
  intro h hh hsmall
  obtain ⟨ε₁, hε₁, hEll⟩ := inputElliptic F hh
  obtain ⟨ε₂, hε₂, hMom⟩ := hmoment h hh hsmall
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 / h)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max N (max J 1), ?_⟩
  intro L hL κ hκ
  have hg := hr L ((le_max_left _ _).trans hL)
  have hLpos : 0 < L := hg.lawful.side_pos
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hLpos
  have hLbig : 4 / h ≤ (L : ℝ) := hJ.le.trans
    (by exact_mod_cast (le_max_left J 1).trans ((le_max_right N (max J 1)).trans hL))
  have ha : (L : ℝ)⁻¹ ≤ h / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hLr]
    have := (div_le_iff₀ hh).mp hLbig
    nlinarith only [this]
  have hk := hκ
  obtain ⟨hw, _, ht, _⟩ := hk
  have hsr : Summable (fun x => Real.exp (h * latticeSize x) * |κ x|) := by
    simpa only [latticeSize, mul_comm] using hw
  have hs : Summable (fun x => |κ x|) := hsr.of_nonneg_of_le (fun x => abs_nonneg _) fun x =>
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have he := even_of_turn fun x => (ht x).1
  have hmm := hMom κ (drift_radius_mono (min_le_right _ _) hκ)
  have hm := ordinaryPrecisionMoment hg hR ha hmm.1 hmm.2
  have hell (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ Real.pi) :
      b * latticeSymbol p ≤ formSymbol κ p :=
    (hEll κ (drift_radius_mono (min_le_left _ _) hκ) p hp).1
  have hco (s : Finset Lattice) : Bg.IsKernelCoercive
      (Matrix.of fun x y : s => ((ordinaryGrid φ L).precision κ x y : ℂ)) (η / (L : ℝ) ^ 2) := by
    cases L with
    | zero => omega
    | succ L =>
      simpa only [Nat.cast_succ] using ordinary_coercivity hg hR hb hh hsr he hell s
  obtain ⟨C, hC, hbound⟩ := covarianceOfCoercivity (inv_pos.mpr hLr)
    (div_pos hη (by positivity)) hM (ordinaryPrecisionSummable hg hs)
    (precision_even he) hco hm
  refine ⟨C, hC, fun x y => (hbound x y).trans_eq ?_⟩
  have hr' : min (L : ℝ)⁻¹ (Real.sqrt ((η / (L : ℝ) ^ 2) / (2 * (M + 1)))) =
      c / (L : ℝ) := by
    unfold c
    rw [← min_div_div_right hLr.le, one_div, show
      (η / (L : ℝ) ^ 2) / (2 * (M + 1)) = (η / (2 * (M + 1))) / (L : ℝ) ^ 2 by ring,
      Real.sqrt_div (by positivity : 0 ≤ η / (2 * (M + 1))), Real.sqrt_sq hLr.le]
  rw [hr']
  have hscale : 2 * (η / (L : ℝ) ^ 2)⁻¹ = 2 / η * (L : ℝ) ^ 2 := by
    field_simp
  have hexp : -(c / (L : ℝ)) * euclNorm (x - y) = -c * euclNorm (x - y) / L := by
    ring
  rw [hscale, hexp]

end SigmaModel.DriftSchur
