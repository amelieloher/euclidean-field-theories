module

public import YMFlow.Defs.Lattice
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Series.Series01

/-!
# Lattice sums for the proof of ManySteps

`Σ_{z ∈ ℤ} exp(-a|s-z|)` is bounded uniformly in the real shift `s`; the sum over `ℤ⁴` of a product
is the product of the sums (in `ℝ≥0∞`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.ManySteps

/-- The one-dimensional lattice sum is bounded uniformly in the shift. -/
theorem tsum_exp_shift_le (a : ℝ) (ha : 0 < a) (s : ℝ) :
    Summable (fun z : ℤ => Real.exp (-(a * |s - z|))) ∧
      ∑' z : ℤ, Real.exp (-(a * |s - z|)) ≤ Real.exp a * ∑' n : ℤ, Real.exp (-(a * |(n : ℝ)|)) := by
  set k : ℤ := ⌊s⌋ with hk
  have hbound : ∀ z : ℤ, Real.exp (-(a * |s - z|)) ≤ Real.exp a * Real.exp (-(a * |((z - k : ℤ) : ℝ)|)) := by
    intro z
    have h0 : (k : ℝ) ≤ s := Int.floor_le s
    have h1 : s < k + 1 := Int.lt_floor_add_one s
    have : |((z - k : ℤ) : ℝ)| ≤ |s - z| + 1 := by
      push_cast
      rw [abs_le]
      constructor <;> cases abs_cases (s - z) <;> linarith
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have hs : Summable fun z : ℤ => Real.exp a * Real.exp (-(a * |((z - k : ℤ) : ℝ)|)) := by
    have := ((@Lib.Graphs.summable_B1 a ha)).comp_injective (sub_left_injective (b := k))
    exact (this.mul_left _)
  have hsum : Summable fun z : ℤ => Real.exp (-(a * |s - z|)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hbound hs
  refine ⟨hsum, ?_⟩
  calc ∑' z : ℤ, Real.exp (-(a * |s - z|))
      ≤ ∑' z : ℤ, Real.exp a * Real.exp (-(a * |((z - k : ℤ) : ℝ)|)) :=
        Summable.tsum_le_tsum hbound hsum hs
    _ = Real.exp a * ∑' n : ℤ, Real.exp (-(a * |(n : ℝ)|)) := by
        rw [tsum_mul_left]
        congr 1
        exact (Equiv.subRight k).tsum_eq (fun n : ℤ => Real.exp (-(a * |(n : ℝ)|)))

/-- The sum over `(Fin n → ℤ)` of a product is the product of the sums (in `ℝ≥0∞`). -/
theorem tsum_pi_prod_ennreal : ∀ (n : ℕ) (g : Fin n → ℤ → ℝ≥0∞),
    ∑' y : Fin n → ℤ, ∏ i, g i (y i) = ∏ i, ∑' z, g i z
  | 0, g => by simp
  | n + 1, g => by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp only
    simp_rw [ENNReal.tsum_mul_left, tsum_pi_prod_ennreal n (fun i => g i.succ)]
    rw [ENNReal.tsum_mul_right]

/-- The ENNReal form of the one-dimensional bound. -/
theorem tsum_exp_shift_ennreal (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, ∀ s : ℝ, ∑' z : ℤ, ENNReal.ofReal (Real.exp (-(a * |s - z|))) ≤ ENNReal.ofReal C := by
  refine ⟨Real.exp a * ∑' n : ℤ, Real.exp (-(a * |(n : ℝ)|)), fun s => ?_⟩
  obtain ⟨h1, h2⟩ := tsum_exp_shift_le a ha s
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) h1]
  exact ENNReal.ofReal_le_ofReal h2

open YMFlow

theorem pdist_le_of (x y : Pt ℤ) (n : ℕ) (h : ∀ j, (x j - y j).natAbs ≤ n) : pdist x y ≤ n :=
  Finset.sup_le fun j _ => h j

/-- The pointwise bound behind the lattice sum. -/
theorem decay_pointwise (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a : ℝ) (ha : 0 < a) (q : ℕ) (e y : Pt ℤ) :
    Real.exp (-(a * (pdist e (coarseZ ℓ y) : ℝ) / ℓ)) * (1 + (pdist y 0 : ℝ)) ^ q ≤
      ((q.factorial / (a / (2 * ℓ)) ^ q) * Real.exp (a / (2 * ℓ))) * (1 + (pdist e 0 : ℝ)) ^ q *
        ∏ j : Dir, Real.exp (-((a / 8) * |(e j : ℝ) / ℓ - (y j : ℝ)|)) := by
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set a' : ℝ := a / (2 * ℓ) with ha'
  have ha'pos : 0 < a' := by positivity
  set T : ℝ := (pdist e (coarseZ ℓ y) : ℝ) with hT
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  -- the size of `y`
  have hy : (pdist y 0 : ℝ) ≤ (pdist e 0 : ℝ) + T := by
    have : pdist y 0 ≤ pdist e 0 + pdist e (coarseZ ℓ y) := by
      refine pdist_le_of _ _ _ fun j => ?_
      have h1 := Lib.LatticeSym.natAbs_le_pdist e (0 : Pt ℤ) j
      have h2 := Lib.LatticeSym.natAbs_le_pdist e (coarseZ ℓ y) j
      have h3 : (y j - (0 : Pt ℤ) j).natAbs ≤ (e j - (0 : Pt ℤ) j).natAbs +
          (e j - coarseZ ℓ y j).natAbs := by
        simp only [Pi.zero_apply, sub_zero, coarseZ]
        have : (y j).natAbs ≤ ((ℓ : ℤ) * y j).natAbs := by
          rw [Int.natAbs_mul]
          simp only [Int.natAbs_natCast]
          nlinarith [Nat.zero_le (y j).natAbs]
        refine this.trans ?_
        calc ((ℓ : ℤ) * y j).natAbs = ((e j) - (e j - (ℓ : ℤ) * y j)).natAbs := by ring_nf
          _ ≤ (e j).natAbs + (e j - (ℓ : ℤ) * y j).natAbs := by
            have := Int.natAbs_sub_le (e j) (e j - (ℓ : ℤ) * y j)
            exact this
      omega
    show ((pdist y 0 : ℕ) : ℝ) ≤ (pdist e 0 : ℝ) + (pdist e (coarseZ ℓ y) : ℝ)
    exact_mod_cast this
  have h1 : (1 + (pdist y 0 : ℝ)) ^ q ≤ ((1 + (pdist e 0 : ℝ)) * (1 + T)) ^ q := by
    apply pow_le_pow_left₀ (by positivity)
    have : (0 : ℝ) ≤ (pdist e 0 : ℝ) * T := by positivity
    nlinarith
  have h2 : Real.exp (-(a * T / ℓ)) = Real.exp (-(a' * T)) * Real.exp (-(a' * T)) := by
    rw [← Real.exp_add]
    congr 1
    rw [ha']
    field_simp
    ring
  have h3 := Lib.Series.pow_mul_exp_le q a' ha'pos T hT0
  have h4 : Real.exp (-(a' * T)) ≤ ∏ j : Dir, Real.exp (-((a / 8) * |(e j : ℝ) / ℓ - (y j : ℝ)|)) := by
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rw [Finset.sum_neg_distrib, neg_le_neg_iff]
    have hj : ∀ j : Dir, (a / 8) * |(e j : ℝ) / ℓ - (y j : ℝ)| ≤ (a' / 4) * T := by
      intro j
      have hu : |(e j : ℝ) - (ℓ : ℝ) * (y j : ℝ)| ≤ T := by
        have := Lib.LatticeSym.natAbs_le_pdist e (coarseZ ℓ y) j
        have h' : (((e j - coarseZ ℓ y j).natAbs : ℕ) : ℝ) ≤ T := by
          rw [hT]; exact_mod_cast this
        refine le_trans (le_of_eq ?_) h'
        simp only [coarseZ]
        rw [Nat.cast_natAbs]
        push_cast
        rfl
      have : |(e j : ℝ) / ℓ - (y j : ℝ)| = |(e j : ℝ) - (ℓ : ℝ) * (y j : ℝ)| / ℓ := by
        rw [← abs_of_pos hℓr, ← abs_div, abs_of_pos hℓr]
        congr 1
        field_simp
      rw [this, ha']
      have : (a / 8) * (|(e j : ℝ) - (ℓ : ℝ) * (y j : ℝ)| / ℓ) =
          (a / (2 * ℓ) / 4) * |(e j : ℝ) - (ℓ : ℝ) * (y j : ℝ)| := by
        field_simp
        ring
      rw [this]
      gcongr
    calc ∑ j : Dir, (a / 8) * |(e j : ℝ) / ℓ - (y j : ℝ)| ≤ ∑ _j : Dir, (a' / 4) * T :=
          Finset.sum_le_sum fun j _ => hj j
      _ = a' * T := by simp [Dir]; ring
  have hK : (1 + T) ^ q * Real.exp (-(a' * T)) ≤ (q.factorial / a' ^ q) * Real.exp a' := h3
  calc Real.exp (-(a * T / ℓ)) * (1 + (pdist y 0 : ℝ)) ^ q
      ≤ Real.exp (-(a * T / ℓ)) * ((1 + (pdist e 0 : ℝ)) * (1 + T)) ^ q := by gcongr
    _ = ((1 + T) ^ q * Real.exp (-(a' * T))) * (1 + (pdist e 0 : ℝ)) ^ q * Real.exp (-(a' * T)) := by
        rw [h2, mul_pow]; ring
    _ ≤ ((q.factorial / a' ^ q) * Real.exp a') * (1 + (pdist e 0 : ℝ)) ^ q *
          ∏ j : Dir, Real.exp (-((a / 8) * |(e j : ℝ) / ℓ - (y j : ℝ)|)) := by
        gcongr

/-- The sum over the points of the decaying weight, in `ℝ≥0∞`, bounded uniformly. -/
theorem tsum_pt_decay (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a : ℝ) (ha : 0 < a) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : Pt ℤ,
      ∑' y : Pt ℤ, ENNReal.ofReal (Real.exp (-(a * (pdist e (coarseZ ℓ y) : ℝ) / ℓ)) *
        (1 + (pdist y 0 : ℝ)) ^ q) ≤ ENNReal.ofReal (C * (1 + (pdist e 0 : ℝ)) ^ q) := by
  obtain ⟨C1, hC1⟩ := tsum_exp_shift_ennreal (a / 8) (by positivity)
  set K : ℝ := (q.factorial / (a / (2 * ℓ)) ^ q) * Real.exp (a / (2 * ℓ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hC10 : 0 ≤ C1 := by
    have := hC1 0
    by_contra h
    push Not at h
    have h2 : ENNReal.ofReal C1 = 0 := ENNReal.ofReal_of_nonpos h.le
    rw [h2] at this
    have h3 := le_antisymm this (zero_le)
    have h4 : (ENNReal.ofReal (Real.exp (-((a / 8) * |(0 : ℝ) - ((0 : ℤ) : ℝ)|)))) ≤
        ∑' z : ℤ, ENNReal.ofReal (Real.exp (-((a / 8) * |(0 : ℝ) - (z : ℝ)|))) :=
      ENNReal.le_tsum (0 : ℤ)
    rw [h3] at h4
    simp at h4
  refine ⟨K * C1 ^ 4, by positivity, fun e => ?_⟩
  calc ∑' y : Pt ℤ, ENNReal.ofReal (Real.exp (-(a * (pdist e (coarseZ ℓ y) : ℝ) / ℓ)) *
        (1 + (pdist y 0 : ℝ)) ^ q)
      ≤ ∑' y : Pt ℤ, ENNReal.ofReal (K * (1 + (pdist e 0 : ℝ)) ^ q) *
          ∏ j : Dir, ENNReal.ofReal (Real.exp (-((a / 8) * |(e j : ℝ) / ℓ - (y j : ℝ)|))) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (decay_pointwise ℓ hℓ a ha q e y)
    _ = ENNReal.ofReal (K * (1 + (pdist e 0 : ℝ)) ^ q) *
          ∏ j : Dir, ∑' z : ℤ, ENNReal.ofReal (Real.exp (-((a / 8) * |(e j : ℝ) / ℓ - (z : ℝ)|))) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_pi_prod_ennreal 4 (fun j z => ENNReal.ofReal
          (Real.exp (-((a / 8) * |(e j : ℝ) / ℓ - (z : ℝ)|))))
    _ ≤ ENNReal.ofReal (K * (1 + (pdist e 0 : ℝ)) ^ q) * ∏ _j : Dir, ENNReal.ofReal C1 := by
        gcongr with j
        exact hC1 _
    _ = ENNReal.ofReal (K * C1 ^ 4 * (1 + (pdist e 0 : ℝ)) ^ q) := by
        rw [Finset.prod_const, Finset.card_univ]
        rw [← ENNReal.ofReal_pow hC10, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp [Dir]
        ring

/-- The weighted row sum of a kernel with the decay of `J_{m,j}`, over the links. -/
theorem link_decay_sum (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a : ℝ) (ha : 0 < a) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : Link ℤ,
      Summable (fun f : Link ℤ => Real.exp (-(a * (pdist e.1 (coarseZ ℓ f.1) : ℝ) / ℓ)) *
        (1 + (pdist f.1 0 : ℝ)) ^ q) ∧
      ∑' f : Link ℤ, Real.exp (-(a * (pdist e.1 (coarseZ ℓ f.1) : ℝ) / ℓ)) *
        (1 + (pdist f.1 0 : ℝ)) ^ q ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  obtain ⟨C, hC0, hC⟩ := tsum_pt_decay ℓ hℓ a ha q
  refine ⟨4 * C, by positivity, fun e => ?_⟩
  set g : Link ℤ → ℝ := fun f => Real.exp (-(a * (pdist e.1 (coarseZ ℓ f.1) : ℝ) / ℓ)) *
    (1 + (pdist f.1 0 : ℝ)) ^ q with hg
  have hg0 : ∀ f, 0 ≤ g f := fun f => by positivity
  have hE : ∑' f : Link ℤ, ENNReal.ofReal (g f) ≤ ENNReal.ofReal (4 * C * (1 + (pdist e.1 0 : ℝ)) ^ q) := by
    rw [ENNReal.tsum_prod' (f := fun f : Link ℤ => ENNReal.ofReal (g f))]
    have : ∀ y : Pt ℤ, ∑' i : Dir, ENNReal.ofReal (g (y, i)) = 4 * ENNReal.ofReal (g (y, 0)) := by
      intro y
      rw [tsum_fintype]
      simp [Dir, hg]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left]
    calc 4 * ∑' y : Pt ℤ, ENNReal.ofReal (g (y, 0)) ≤ 4 * ENNReal.ofReal (C * (1 + (pdist e.1 0 : ℝ)) ^ q) := by
          gcongr
          exact hC e.1
      _ = ENNReal.ofReal (4 * C * (1 + (pdist e.1 0 : ℝ)) ^ q) := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hne : ∑' f : Link ℤ, ENNReal.ofReal (g f) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hs : Summable g := by
    have := ENNReal.summable_toReal hne
    refine this.congr fun f => ?_
    exact ENNReal.toReal_ofReal (hg0 f)
  refine ⟨hs, ?_⟩
  have := (ENNReal.ofReal_tsum_of_nonneg hg0 hs).le.trans hE
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

end YMFlow.M1.ManySteps
