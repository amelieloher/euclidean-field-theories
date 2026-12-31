module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Probability.Independence.Integration
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc04

/-!
# YMFlow.Lib.Misc.Misc07

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Chessboard.Axis`
- `YMFlow.M1.Proofs.Chessboard.Chain`
- `YMFlow.M1.Proofs.CondExp.Chain`
- `YMFlow.M1.Proofs.CondLaw.Cell`
- `YMFlow.M1.Proofs.CondLaw.Dens`
- `YMFlow.M1.Proofs.Covariance.Pair`
- `YMFlow.M1.Proofs.CubeGauge.Lip`
- `YMFlow.M1.Proofs.Data.Core`
- `YMFlow.M1.Proofs.F2_2.Deriv`
- `YMFlow.M1.Proofs.F2_6.DysonSeries`
- `YMFlow.M1.Proofs.Fluctuation.Decay`
- `YMFlow.M1.Proofs.Fluctuation.Op`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

theorem reflSym_perm (i : Dir) (k : ℤ) : (reflSym L i k).perm = 1 := rfl

theorem cflip_nat (n : ℕ) : cflip (n : ℤ) = decide (n % 2 = 1) := by
  unfold cflip
  exact decide_eq_decide.2 (by omega)

theorem cshift_nat (ℓ n : ℕ) : cshift L ℓ (n : ℤ) =
    if n % 2 = 1 then ((((n + 1) * ℓ : ℕ)) : Torus L) else (((n * ℓ : ℕ)) : Torus L) := by
  unfold cshift
  have : ((n : ℤ) % 2 = 1) ↔ n % 2 = 1 := by omega
  by_cases h : n % 2 = 1
  · simp [this.2 h, h]
  · have h' : ¬ ((n : ℤ) % 2 = 1) := fun h2 => h (this.1 h2)
    simp [h, h']

theorem cshift_zero (ℓ : ℕ) : cshift L ℓ 0 = 0 := by simp [cshift]

theorem comp_chess_axis {ℓ m : ℕ} (x : Dir → Fin (2 * m)) (i : Dir) (hx : (x i : ℕ) = 0)
    (y : Fin (2 * m)) :
    comp1 (chessSym (L := L) ℓ x) (axisSym L ℓ i (y : ℕ)) =
      chessSym ℓ (Function.update x i y) := by
  have hz : cshift L ℓ ((0 : ℕ) : ℤ) = 0 := cshift_zero ℓ
  refine sym_ext rfl ?_ ?_
  · funext j
    by_cases hj : j = i
    · subst hj
      simp [comp1, axisSym, chessSym, cflip_nat, hx]
    · simp [comp1, axisSym, chessSym, hj]
  · funext j
    by_cases hj : j = i
    · subst hj
      have e1 : (chessSym (L := L) ℓ x).shift j = 0 := by
        simp only [chessSym, hx]
        simp
      have e2 : (axisSym L ℓ j (y : ℕ)).shift j = cshift L ℓ (y : ℕ) := by simp [axisSym]
      have e3 : (chessSym (L := L) ℓ (Function.update x j y)).shift j = cshift L ℓ (y : ℕ) := by
        rw [cshift_nat]
        simp [chessSym]
      show (axisSym L ℓ j (y : ℕ)).sgn j * (chessSym (L := L) ℓ x).shift j +
        (axisSym L ℓ j (y : ℕ)).shift j = _
      rw [e1, e2, e3]
      simp
    · have e2 : (axisSym L ℓ i (y : ℕ)).shift j = 0 := by simp [axisSym, hj]
      have e4 : (axisSym L ℓ i (y : ℕ)).sgn j = 1 := by simp [axisSym, Sym.sgn, hj]
      show (axisSym L ℓ i (y : ℕ)).sgn j * (chessSym (L := L) ℓ x).shift j +
        (axisSym L ℓ i (y : ℕ)).shift j = _
      rw [e2, e4]
      simp [chessSym, Function.update_of_ne hj]

theorem cflip_add (y : ℤ) (m : ℕ) : cflip (y + 2 * m) = cflip y :=
  decide_eq_decide.2 (by omega)

theorem cshift_add {ℓ m : ℕ} (hL : (L : ℕ) = 2 * m * ℓ) (y : ℤ) :
    cshift L ℓ (y + 2 * m) = cshift L ℓ y := by
  have hL0 : ((2 * m * ℓ : ℕ) : Torus L) = 0 := by rw [← hL]; exact ZMod.natCast_self _
  unfold cshift
  by_cases h : y % 2 = 1
  · have h' : (y + 2 * m) % 2 = 1 := by omega
    simp only [h, h', if_true]
    have : (((y + 2 * m + 1) * ℓ : ℤ) : Torus L) =
        (((y + 1) * ℓ : ℤ) : Torus L) + ((2 * m * ℓ : ℕ) : Torus L) := by push_cast; ring
    rw [this, hL0, add_zero]
  · have h' : ¬ (y + 2 * m) % 2 = 1 := by omega
    simp only [h, h', if_false]
    have : (((y + 2 * m) * ℓ : ℤ) : Torus L) =
        ((y * ℓ : ℤ) : Torus L) + ((2 * m * ℓ : ℕ) : Torus L) := by push_cast; ring
    rw [this, hL0, add_zero]

theorem axisSym_period {ℓ m : ℕ} (hL : (L : ℕ) = 2 * m * ℓ) (i : Dir) (y : ℤ) :
    axisSym L ℓ i (y + 2 * m) = axisSym L ℓ i y := by
  refine sym_ext rfl ?_ ?_
  · funext j; simp [axisSym, cflip_add]
  · funext j; simp [axisSym, cshift_add hL]

theorem reflSym_sgn_self (i : Dir) (k : ℤ) : (reflSym L i k).sgn i = -1 := by
  simp [reflSym, Sym.sgn]

theorem reflSym_sgn_ne {i j : Dir} (k : ℤ) (h : j ≠ i) : (reflSym L i k).sgn j = 1 := by
  simp [reflSym, Sym.sgn, h]

theorem comp_axis_refl (ℓ : ℕ) (i : Dir) (p x : ℤ) :
    comp1 (axisSym L ℓ i x) (reflSym L i (p * ℓ)) = axisSym L ℓ i (2 * p - 1 - x) := by
  refine sym_ext rfl ?_ ?_
  · funext j
    by_cases hj : j = i
    · subst hj
      by_cases hx : x % 2 = 1
      · simp [comp1, axisSym, reflSym, cflip, hx, show ¬ ((2 * p - 1 - x) % 2 = 1) by omega]
      · simp [comp1, axisSym, reflSym, cflip, hx, show (2 * p - 1 - x) % 2 = 1 by omega]
    · simp [comp1, axisSym, reflSym, hj]
  · funext j
    by_cases hj : j = i
    · subst hj
      show (reflSym L j (p * ℓ)).sgn j * (axisSym L ℓ j x).shift j +
        (reflSym L j (p * ℓ)).shift j = _
      rw [reflSym_sgn_self]
      simp only [axisSym, reflSym, if_true, cshift]
      by_cases hx : x % 2 = 1
      · simp only [hx, if_true, show ¬ ((2 * p - 1 - x) % 2 = 1) by omega, if_false]
        push_cast; ring
      · simp only [hx, if_false, show (2 * p - 1 - x) % 2 = 1 by omega, if_true]
        push_cast; ring
    · show (reflSym L i (p * ℓ)).sgn j * (axisSym L ℓ i x).shift j +
        (reflSym L i (p * ℓ)).shift j = _
      rw [reflSym_sgn_ne _ hj]
      simp [axisSym, reflSym, hj]

theorem comp_refl_refl (i : Dir) (k : ℤ) :
    comp1 (reflSym L i k) (reflSym L i k) = idSym L := by
  refine sym_ext rfl ?_ ?_
  · funext j; simp [comp1, reflSym, idSym]
  · funext j
    by_cases hj : j = i
    · subst hj
      show (reflSym L j k).sgn j * (reflSym L j k).shift j + (reflSym L j k).shift j = _
      rw [reflSym_sgn_self]
      simp [reflSym, idSym]
    · show (reflSym L i k).sgn j * (reflSym L i k).shift j + (reflSym L i k).shift j = _
      rw [reflSym_sgn_ne _ hj]
      simp [reflSym, idSym, hj]

theorem chessSym_zero {ℓ M : ℕ} (x : Dir → Fin M) (hx : ∀ α, (x α : ℕ) = 0) :
    chessSym (L := L) ℓ x = idSym L := by
  refine sym_ext rfl ?_ ?_
  · funext j; simp [chessSym, idSym, hx]
  · funext j; simp [chessSym, idSym, hx]

theorem axisSym_zero (ℓ : ℕ) (i : Dir) : axisSym L ℓ i 0 = idSym L := by
  refine sym_ext rfl ?_ ?_
  · funext j; simp [axisSym, idSym, cflip]
  · funext j; simp [axisSym, idSym, cshift_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)

/-- The data of one axis in the chessboard estimate (note:1115-1129): the blocks `G x`, `x ∈ ℤ`,
periodic with period `2m`, the reflections `R p`, and the class `Adm p` of the observables of the half
space at `p`. -/
structure Chain (m : ℕ) (δ M : ℝ) (G : ℤ → Ω → ℝ) (R : ℤ → Ω → Ω)
    (Adm : ℤ → (Ω → ℝ) → Prop) : Prop where
  m_pos : 0 < m
  δ_pos : 0 < δ
  meas : ∀ x, Measurable (G x)
  low : ∀ x ω, δ ≤ G x ω
  up : ∀ x ω, G x ω ≤ M
  per : ∀ x, G (x + 2 * m) = G x
  R_meas : ∀ p, Measurable (R p)
  R_map : ∀ p, ν.map (R p) = ν
  R_R : ∀ p ω, R p (R p ω) = ω
  G_R : ∀ p x ω, G x (R p ω) = G (2 * p - 1 - x) ω
  lin : ∀ p f g (c : ℝ), Adm p f → Adm p g → Adm p (fun ω => f ω + c * g ω)
  bdd : ∀ p f, Adm p f → IsBoundedBorel f
  pos : ∀ p f, Adm p f → 0 ≤ pair ν (R p) f f
  prod : ∀ p k, k ≤ m → Adm p (fun ω => ∏ x ∈ Finset.range k, G (p + x) ω)

/-- The product of `k` consecutive blocks from `s`. -/
def pr (G : ℤ → Ω → ℝ) (s : ℤ) (k : ℕ) (ω : Ω) : ℝ := ∏ x ∈ Finset.range k, G (s + x) ω

/-- `a(s, k) = E[∏_{x=s}^{s+k-1} G_x]` (note:1121). -/
noncomputable def aa (G : ℤ → Ω → ℝ) (s : ℤ) (k : ℕ) : ℝ := ∫ ω, pr G s k ω ∂ν

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.Chain

open MeasureTheory YMFlow
variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
variable {ν} {m : ℕ} {δ M : ℝ} {G : ℤ → Ω → ℝ} {R : ℤ → Ω → Ω} {Adm : ℤ → (Ω → ℝ) → Prop}

theorem pr_meas (h : Chain ν m δ M G R Adm) (s : ℤ) (k : ℕ) : Measurable (pr G s k) :=
  Finset.measurable_prod _ fun _ _ => h.meas _

theorem pr_low (h : Chain ν m δ M G R Adm) (s : ℤ) (k : ℕ) (ω : Ω) : δ ^ k ≤ pr G s k ω := by
  unfold pr
  calc δ ^ k = ∏ _x ∈ Finset.range k, δ := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => h.δ_pos.le) fun x _ => h.low _ _

theorem pr_up (h : Chain ν m δ M G R Adm) (s : ℤ) (k : ℕ) (ω : Ω) : pr G s k ω ≤ M ^ k := by
  unfold pr
  calc _ ≤ ∏ _x ∈ Finset.range k, M :=
        Finset.prod_le_prod (fun x _ => h.δ_pos.le.trans (h.low _ _)) fun x _ => h.up _ _
    _ = M ^ k := by simp

theorem pr_bdd (h : Chain ν m δ M G R Adm) (s : ℤ) (k : ℕ) : IsBoundedBorel (pr G s k) :=
  ⟨h.pr_meas s k, M ^ k, fun ω => by
    rw [abs_of_nonneg ((pow_nonneg h.δ_pos.le k).trans (h.pr_low s k ω))]
    exact h.pr_up s k ω⟩

end YMFlow.Lib.Misc.Chain

namespace YMFlow.Lib.Misc.Chain

open MeasureTheory YMFlow
variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
variable {ν} {m : ℕ} {δ M : ℝ} {G : ℤ → Ω → ℝ} {R : ℤ → Ω → Ω} {Adm : ℤ → (Ω → ℝ) → Prop}
variable [IsProbabilityMeasure ν]

theorem pr_int (h : Chain ν m δ M G R Adm) (s : ℤ) (k : ℕ) : Integrable (pr G s k) ν := by
  obtain ⟨hm, C, hC⟩ := h.pr_bdd s k
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

theorem aa_pos (h : Chain ν m δ M G R Adm) (s : ℤ) (k : ℕ) : 0 < aa ν G s k := by
  have h1 : δ ^ k ≤ aa ν G s k := by
    have := integral_mono (integrable_const (δ ^ k)) (h.pr_int s k) (h.pr_low s k)
    have h2 : ∫ _ω, δ ^ k ∂ν = δ ^ k := by simp
    rw [h2] at this
    exact this
  exact lt_of_lt_of_le (pow_pos h.δ_pos k) h1

theorem aa_zero (s : ℤ) : aa ν G s 0 = 1 := by simp [aa, pr]

omit [MeasurableSpace Ω] in
theorem pr_split (s : ℤ) (j k : ℕ) (ω : Ω) :
    pr G s (j + k) ω = pr G s j ω * pr G (s + j) k ω := by
  unfold pr
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure ν] in
theorem pr_refl (h : Chain ν m δ M G R Adm) (p : ℤ) (j : ℕ) (ω : Ω) :
    pr G p j (R p ω) = pr G (p - j) j ω := by
  unfold pr
  have h1 : ∏ x ∈ Finset.range j, G (p + x) (R p ω) = ∏ x ∈ Finset.range j, G (p - 1 - x) ω :=
    Finset.prod_congr rfl fun x _ => by rw [h.G_R]; congr 1; ring
  rw [h1, ← Finset.prod_range_reflect (fun x : ℕ => G (p - j + x) ω) j]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hx := Finset.mem_range.1 hx
  have : ((j - 1 - x : ℕ) : ℤ) = j - 1 - x := by omega
  rw [this]
  congr 1
  ring

omit [IsProbabilityMeasure ν] in
theorem aa_per (h : Chain ν m δ M G R Adm) (k : ℕ) :
    Function.Periodic (fun s => aa ν G s k) (2 * (m : ℤ)) := by
  intro s
  have : pr G (s + 2 * (m : ℤ)) k = pr G s k := by
    funext ω
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [show s + 2 * (m : ℤ) + x = s + x + 2 * (m : ℤ) by ring, h.per]
  simp only [aa, this]

omit [IsProbabilityMeasure ν] in
theorem pr_shift (h : Chain ν m δ M G R Adm) (s : ℤ) (ω : Ω) :
    pr G (s + 1) (2 * m) ω = pr G s (2 * m) ω := by
  have hpos : ∀ x, 0 < G x ω := fun x => h.δ_pos.trans_le (h.low x ω)
  have e1 := Finset.prod_range_succ (fun x : ℕ => G (s + x) ω) (2 * m)
  have e2 := Finset.prod_range_succ' (fun x : ℕ => G (s + x) ω) (2 * m)
  have hl : G (s + ((2 * m : ℕ) : ℤ)) = G (s + ((0 : ℕ) : ℤ)) := by
    push_cast
    rw [add_zero, h.per]
  rw [e1, hl] at e2
  have h0 := hpos (s + ((0 : ℕ) : ℤ))
  have e3 := mul_right_cancel₀ h0.ne' e2
  unfold pr
  rw [e3]
  refine Finset.prod_congr rfl fun x _ => ?_
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure ν] in
theorem aa_full (h : Chain ν m δ M G R Adm) (s : ℤ) : aa ν G s (2 * m) = aa ν G 0 (2 * m) := by
  have hp : Function.Periodic (fun s => aa ν G s (2 * m)) 1 := fun s => by
    simp only [aa]
    congr 1
    funext ω
    exact h.pr_shift s ω
  have := (hp.int_mul s) 0
  simpa using this

omit [IsProbabilityMeasure ν] in
theorem aa_eq_pair (h : Chain ν m δ M G R Adm) (s : ℤ) (j k : ℕ) :
    aa ν G s (j + k) = pair ν (R (s + j)) (pr G (s + j) k) (pr G (s + j) j) := by
  unfold aa pair
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [pr_split, h.pr_refl, add_sub_cancel_right]
  ring

theorem aa_sq_le (h : Chain ν m δ M G R Adm) {j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) (s : ℤ) :
    aa ν G s (j + k) ^ 2 ≤ aa ν G (s + j - k) (k + k) * aa ν G s (j + j) := by
  have e1 := h.aa_eq_pair s j k
  have e2 := h.aa_eq_pair (s + j - k) k k
  have e3 := h.aa_eq_pair s j j
  rw [show s + j - k + k = s + j by ring] at e2
  rw [e1, e2, e3]
  exact pair_cs ν (h.R_meas _) (h.R_map _) (h.R_R _) (Adm (s + j)) (h.lin _) (h.bdd _) (h.pos _)
    (h.prod _ _ hk) (h.prod _ _ hj)

omit [IsProbabilityMeasure ν] in
theorem aa_cast (h : Chain ν m δ M G R Adm) (k : ℕ) {s t : ℤ}
    (hst : (s : ZMod (2 * m)) = (t : ZMod (2 * m))) : aa ν G s k = aa ν G t k := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub s t (2 * m)).1 hst
  have : t = s + q * (2 * (m : ℤ)) := by push_cast at hq; linarith
  rw [this]
  exact ((h.aa_per k).int_mul q s).symm

theorem step_one (h : Chain ν m δ M G R Adm) :
    ∫ ω, G 0 ω ∂ν ≤ (aa ν G 0 (2 * m)) ^ ((1 : ℝ) / (2 * m)) := by
  have hm := h.m_pos
  haveI : NeZero (2 * m) := ⟨by omega⟩
  set c := Real.log (aa ν G 0 (2 * m)) with hc
  let b : ZMod (2 * m) → ℕ → ℝ := fun u n =>
    Real.log (aa ν G (u.val : ℤ) n) - n / (2 * m) * c
  have hbcast : ∀ (t : ℤ) (n : ℕ), b (t : ZMod (2 * m)) n =
      Real.log (aa ν G t n) - n / (2 * m) * c := by
    intro t n
    simp only [b]
    rw [h.aa_cast n (s := (((t : ZMod (2 * m)).val : ℕ) : ℤ)) (t := t)]
    simp
  have hmR : (0 : ℝ) < 2 * m := by positivity
  have hzero : ∀ u, b u 0 = 0 := by
    intro u
    simp [b, aa_zero]
  have hfull : ∀ u, b u (2 * m) = 0 := by
    intro u
    simp only [b]
    rw [h.aa_full, ← hc]
    push_cast
    rw [div_self hmR.ne']
    ring
  have hsplit : ∀ u j k, j ≤ m → k ≤ m →
      ∃ u' v', 2 * b u (j + k) ≤ b u' (2 * j) + b v' (2 * k) := by
    intro u j k hj hk
    refine ⟨u, ((u.val : ℤ) + j - k : ℤ), ?_⟩
    rw [hbcast]
    have hu : u = ((u.val : ℤ) : ZMod (2 * m)) := by simp
    set s : ℤ := (u.val : ℤ) with hs
    have hb : b u (j + k) = Real.log (aa ν G s (j + k)) - ((j + k : ℕ) : ℝ) / (2 * m) * c := by
      rw [hu]; exact hbcast s _
    have hb2 : b u (2 * j) = Real.log (aa ν G s (j + j)) - ((2 * j : ℕ) : ℝ) / (2 * m) * c := by
      rw [hu, hbcast, two_mul]
    rw [hb, hb2, two_mul k]
    have key := h.aa_sq_le hj hk s
    have p1 := h.aa_pos s (j + k)
    have p2 := h.aa_pos (s + j - k) (k + k)
    have p3 := h.aa_pos s (j + j)
    have hl : 2 * Real.log (aa ν G s (j + k)) ≤
        Real.log (aa ν G (s + j - k) (k + k)) + Real.log (aa ν G s (j + j)) := by
      have e : 2 * Real.log (aa ν G s (j + k)) = Real.log (aa ν G s (j + k) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [← Real.log_mul p2.ne' p3.ne', e]
      exact Real.log_le_log (pow_pos p1 2) key
    push_cast
    have e : 2 * (((j : ℝ) + k) / (2 * m) * c) =
        (2 * j) / (2 * m) * c + (k + k) / (2 * m) * c := by
      field_simp
      ring
    linarith [hl, e]
  have hb0 := normalized_nonpos b hzero hfull hsplit 0 1 (by omega)
  simp only [b, ZMod.val_zero, Nat.cast_zero, Nat.cast_one] at hb0
  have hA := h.aa_pos 0 (2 * m)
  have hE : aa ν G 0 1 = ∫ ω, G 0 ω ∂ν := by simp [aa, pr]
  rw [← hE]
  have hp := h.aa_pos 0 1
  rw [← Real.log_le_log_iff hp (Real.rpow_pos_of_pos hA _), Real.log_rpow hA]
  rw [← hc]
  linarith

end YMFlow.Lib.Misc.Chain

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable (F : Flow K)

theorem chainAgree_mono {S S' : Set (Pt (Torus (F.side 0)))} (h : S ⊆ S') :
    ∀ (j : ℕ) (x x' : F.chainSpace j), F.chainAgree S' j x x' → F.chainAgree S j x x'
  | 0, _, _ => fun a e he => a e (h he)
  | j + 1, _, _ => fun a =>
      ⟨chainAgree_mono h j _ _ a.1, fun e he => a.2.1 e (h he), fun z hz => a.2.2 z (h hz)⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {b : ℕ} {Lc Lf : ℕ+}

theorem b_pos (h : (Lf : ℕ) = b * Lc) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · have := Lf.pos
    rw [h, h0] at this
    simp at this
  · exact h0

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem isEnergy_energyAt (F : Flow K) : ∀ (m : ℕ) (hm : F.Def m),
    IsEnergy (F.law m hm) (F.energyAt m hm)
  | 0, _ => by
      show IsEnergy (wilsonLaw _ _) (wilsonEnergy _ _)
      have hZ : 0 < ∫ V : Field (Torus (F.side 0)) (SU N),
          Real.exp (-(F.βs 0 * wilsonAction V)) ∂haarField (F.side 0) :=
        integral_exp_pos (integrable_wilsonWeight N _ _)
      refine ⟨?_, ?_⟩
      · unfold wilsonEnergy
        exact (continuous_const.mul (continuous_wilsonAction N _)).add continuous_const
      · unfold wilsonLaw Measure.tilted
        congr 1
        funext U
        congr 1
        rw [wilsonEnergy, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hZ,
          div_eq_mul_inv]
  | m + 1, hm => F.energy m hm

theorem measurable_cd (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    Measurable fun x : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      F.condDensity m hm1 x.2 x.1 := by
  have hH : Measurable (F.energyAt m hm1.prev) := (isEnergy_energyAt F m hm1.prev).1.measurable
  have hQ : Measurable fun x : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      K.Q (F.side_succ hm1) x.1.1 x.1.2 :=
    (K.Q_meas (F.side_succ hm1)).comp (measurable_fst.comp measurable_fst |>.prodMk
      (measurable_snd.comp measurable_fst))
  unfold Flow.condDensity
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  refine ((hH.comp (measurable_fst.comp measurable_fst)).neg).sub
    (Measurable.const_mul (Finset.measurable_sum _ fun e _ => measurable_rho.comp ?_) _)
  exact ((measurable_pi_apply e).comp measurable_snd).mul
    (((measurable_pi_apply e).comp hQ).inv)

theorem measurable_phi (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    Measurable fun p : F.Fine m × (F.Coarse m × Ω (F.side (m + 1))) =>
      ((p.1, p.2.2), (F.pairMap m hm1 p).2) :=
  (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_snd.comp (F.measurable_pairMap m hm1))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem memℓ2_zero : Memℓ2 (0 : Field ℤ ℝ) := by
  simp [Memℓ2]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem mem_ballLinks_of_ldist (e : Link ℤ) (i : Dir) (ρ : ℕ) (h : ldist e ((0 : Pt ℤ), i) ≤ ρ) :
    e ∈ ballLinks ρ := by
  unfold ballLinks
  rw [Finset.mem_product, Fintype.mem_piFinset]
  refine ⟨fun k => ?_, Finset.mem_univ _⟩
  have h1 : CoordAbs.cabs (e.1 k - (0 : Pt ℤ) k) ≤ ρ :=
    (Finset.le_sup (f := fun k => CoordAbs.cabs (e.1 k - (0 : Pt ℤ) k)) (Finset.mem_univ k)).trans h
  have h2 : (e.1 k).natAbs ≤ ρ := by simpa [CoordAbs.cabs] using h1
  rw [Finset.mem_Icc]
  omega

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

/-- `log(exp(s(A+t)) exp(-sA))`, the local coordinate of 6.4(e). -/
def logExp (s : ℝ) (A t : Lie N) : Lie N := logSU (expSU (s • (A + t)) * expSU (-(s • A)))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Metric Function

theorem pderiv_update {d : ℕ} (i : Fin d) (g : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) (t : ℂ) :
    Facts.pderiv i g (update z i t) = deriv (fun w => g (update z i w)) t := by
  simp [Facts.pderiv, update_idem]

theorem sepHolo_mono {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U V : Set (Fin d → ℂ)}
    (hf : Facts.IsSepHolo f U) (h : V ⊆ U) : Facts.IsSepHolo f V :=
  ⟨hf.1.mono h, fun z hz i => hf.2 z (h hz) i⟩

theorem sepHolo_sub {d : ℕ} {f g : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hf : Facts.IsSepHolo f U) (hg : Facts.IsSepHolo g U) :
    Facts.IsSepHolo (fun z => f z - g z) U :=
  ⟨hf.1.sub hg.1, fun z hz i => (hf.2 z hz i).sub (hg.2 z hz i)⟩

theorem sepHolo_div_const {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hf : Facts.IsSepHolo f U) (c : ℂ) : Facts.IsSepHolo (fun z => f z / c) U :=
  ⟨hf.1.div_const c, fun z hz i => (hf.2 z hz i).div_const c⟩

theorem update_add_single {d : ℕ} (z : Fin d → ℂ) (i j : Fin d) (w h : ℂ) :
    update z j w + Pi.single i h = update (z + Pi.single i h) j (w + if j = i then h else 0) := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  · by_cases hki : k = i
    · subst hki; simp [hkj]
    · simp [hkj, hki]

theorem isSepHolo_shift {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U V : Set (Fin d → ℂ)} (i : Fin d) (h : ℂ)
    (hf : Facts.IsSepHolo f U) (hVU : ∀ z ∈ V, z + Pi.single i h ∈ U) :
    Facts.IsSepHolo (fun z => f (z + Pi.single i h)) V := by
  refine ⟨hf.1.comp (continuous_id.add continuous_const).continuousOn hVU, ?_⟩
  intro z hz j
  have h1 := hf.2 (z + Pi.single i h) (hVU z hz) j
  have h2 : DifferentiableAt ℂ (fun w => f (update (z + Pi.single i h) j w))
      (z j + if j = i then h else 0) := by
    convert h1 using 2
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have h3 := h2.comp (z j) ((differentiableAt_id).add_const (if j = i then h else 0))
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply, id_eq]
  rw [update_add_single]

theorem update_self_add {d : ℕ} (z : Fin d → ℂ) (i : Fin d) (h : ℂ) :
    update z i (z i + h) = z + Pi.single i h := by
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

/-- The local form of step 1, on the ball `ball z0 r` with `closedBall z0 (2r) ⊆ U`. -/
theorem pderiv_local {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hf : Facts.IsSepHolo f U) (i : Fin d) {z0 : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hK : closedBall z0 (2 * r) ⊆ U) : Facts.IsSepHolo (Facts.pderiv i f) (ball z0 r) := by
  have hKc : IsCompact (closedBall z0 (2 * r)) := isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hf.1.mono hK)
  -- slices stay in the compact set
  have hmem : ∀ z ∈ ball z0 r, ∀ t : ℂ, ‖t - z i‖ ≤ r → update z i t ∈ closedBall z0 (2 * r) := by
    intro z hz t ht
    rw [mem_ball] at hz
    rw [mem_closedBall, dist_pi_le_iff (by positivity)]
    intro k
    by_cases hk : k = i
    · subst hk
      have h1 : dist (z k) (z0 k) ≤ dist z z0 := dist_le_pi_dist z z0 k
      rw [update_self, dist_eq_norm]
      have h2 : ‖t - z0 k‖ ≤ ‖t - z k‖ + ‖z k - z0 k‖ := by
        calc ‖t - z0 k‖ = ‖(t - z k) + (z k - z0 k)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [dist_eq_norm] at h1
      linarith
    · rw [update_of_ne hk]
      exact (dist_le_pi_dist z z0 k).trans (by linarith)
  have hdiff : ∀ z ∈ ball z0 r, ∀ t : ℂ, ‖t - z i‖ ≤ r →
      DifferentiableAt ℂ (fun w => f (update z i w)) t := by
    intro z hz t ht
    have := hf.2 (update z i t) (hK (hmem z hz t ht)) i
    simpa [update_idem] using this
  have hbd : ∀ z ∈ ball z0 r, ∀ t : ℂ, ‖t - z i‖ ≤ r → ‖f (update z i t)‖ ≤ B := fun z hz t ht =>
    hB _ (hmem z hz t ht)
  set C : ℝ := 2 * B / (r / 2) ^ 2 with hC
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z0 (mem_closedBall_self (by positivity)))
  have hC0 : 0 ≤ C := by positivity
  let hn : ℕ → ℝ := fun n => (r / 2) * (1 / ((n : ℝ) + 1))
  have hn0 : ∀ n, 0 < hn n := fun n => by positivity
  have hnle : ∀ n, hn n ≤ r / 2 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simpa [hn] using mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ r / 2)
  let fs : ℕ → (Fin d → ℂ) → ℂ := fun n z =>
    (f (z + Pi.single i (hn n : ℂ)) - f z) / (hn n : ℂ)
  have hfs : ∀ n, Facts.IsSepHolo (fs n) (ball z0 r) := by
    intro n
    have h1 : Facts.IsSepHolo (fun z => f (z + Pi.single i (hn n : ℂ))) (ball z0 r) := by
      apply isSepHolo_shift i _ hf
      intro z hz
      rw [← update_self_add]
      exact hK (hmem z hz _ (by simp [abs_of_pos (hn0 n), (hnle n).trans (by linarith : r / 2 ≤ r)]))
    exact sepHolo_div_const (sepHolo_sub h1 (sepHolo_mono hf ((ball_subset_closedBall).trans
      ((closedBall_subset_closedBall (by linarith)).trans hK)))) _
  have hest : ∀ n, ∀ z ∈ ball z0 r, ‖fs n z - Facts.pderiv i f z‖ ≤ C * hn n := by
    intro n z hz
    have hh : ‖(hn n : ℂ)‖ ≤ r / 2 := by simpa [abs_of_pos (hn0 n)] using hnle n
    have ht := taylor2_bound (g := fun w => f (update z i w)) (c := z i) hr
      (fun t ht => hdiff z hz t (by simpa using ht)) (fun t ht => hbd z hz t (by simpa using ht)) hh
    have e1 : update z i (z i + (hn n : ℂ)) = z + Pi.single i (hn n : ℂ) := update_self_add z i _
    have e2 : update z i (z i) = z := update_eq_self i z
    simp only [e1, e2] at ht
    have hne : (hn n : ℂ) ≠ 0 := by exact_mod_cast (hn0 n).ne'
    have hpd : Facts.pderiv i f z = deriv (fun w => f (update z i w)) (z i) := by
      simp [Facts.pderiv]
    have : fs n z - Facts.pderiv i f z =
        (f (z + Pi.single i (hn n : ℂ)) - f z - deriv (fun w => f (update z i w)) (z i) * hn n) /
          (hn n : ℂ) := by
      simp only [fs, hpd]; field_simp
    rw [this, norm_div]
    rw [div_le_iff₀ (by simpa using (hn0 n).ne')]
    have : ‖((hn n : ℝ) : ℂ)‖ = hn n := by simp [abs_of_pos (hn0 n)]
    rw [this] at ht ⊢
    nlinarith [ht]
  have hlim : TendstoLocallyUniformlyOn fs (Facts.pderiv i f) Filter.atTop (ball z0 r) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Filter.Tendsto (fun n : ℕ => C * hn n) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * (r / 2))
      simpa [hn, mul_assoc] using this
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn' z hz
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (hest n z hz) hn'
  exact limitProof d _ fs _ isOpen_ball hfs hlim

theorem isSepHolo_pderiv {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hf : Facts.IsSepHolo f U) (i : Fin d) : Facts.IsSepHolo (Facts.pderiv i f) U := by
  have hloc : ∀ z0 ∈ U, ∃ r : ℝ, 0 < r ∧ Facts.IsSepHolo (Facts.pderiv i f) (ball z0 r) ∧
      ball z0 r ⊆ U := by
    intro z0 hz0
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z0 hz0
    refine ⟨ε / 4, by positivity, pderiv_local hf i (by positivity) ?_, ?_⟩
    · exact (closedBall_subset_ball (by linarith)).trans hεU
    · exact (ball_subset_ball (by linarith)).trans hεU
  refine ⟨?_, fun z hz j => ?_⟩
  · intro z hz
    obtain ⟨r, hr, h, hsub⟩ := hloc z hz
    exact (h.1.continuousAt (ball_mem_nhds z hr)).continuousWithinAt
  · obtain ⟨r, hr, h, hsub⟩ := hloc z hz
    exact h.2 z (mem_ball_self hr) j

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace MeasureTheory Function Set Filter Topology
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

theorem integral_sub_pow (m : ℝ) (k : ℕ) :
    ∫ u in (0 : ℝ)..m, (m - u) ^ k = m ^ (k + 1) / (k + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) m, integral_pow]
  simp

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem norm_conv_le (X Z : 𝔸) {K c : ℝ} (hK : ∀ u ∈ Icc (0 : ℝ) 1, ‖exp (u • X)‖ ≤ K)
    {f : ℝ → 𝔸} (k : ℕ) (hfb : ∀ v ∈ Icc (0 : ℝ) 1, ‖f v‖ ≤ c * v ^ k / k.factorial)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    ‖YMFlow.Lib.Misc.conv_F2_6 X Z f m‖ ≤ c * (‖Z‖ * K) * m ^ (k + 1) / (k + 1).factorial := by
  obtain ⟨hm0, hm1⟩ := hm
  have hk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have key : ‖YMFlow.Lib.Misc.conv_F2_6 X Z f m‖ ≤ ∫ u in (0 : ℝ)..m, c * (‖Z‖ * K) / k.factorial * (m - u) ^ k := by
    refine intervalIntegral.norm_integral_le_of_norm_le hm0 ?_ ?_
    · refine Eventually.of_forall fun u hu => ?_
      have hu0 : 0 < u := hu.1
      have hu1 : u ≤ m := hu.2
      have h1 : ‖f (m - u)‖ ≤ c * (m - u) ^ k / k.factorial :=
        hfb _ ⟨by linarith, by linarith⟩
      have hc : 0 ≤ c * (m - u) ^ k / k.factorial := (norm_nonneg _).trans h1
      have h2 : ‖exp (u • X)‖ ≤ K := hK u ⟨hu0.le, by linarith⟩
      calc ‖f (m - u) * Z * exp (u • X)‖ ≤ ‖f (m - u)‖ * ‖Z‖ * ‖exp (u • X)‖ :=
            (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ (c * (m - u) ^ k / k.factorial) * ‖Z‖ * K := by
            have hK0 : 0 ≤ K := (norm_nonneg _).trans h2
            gcongr
        _ = c * (‖Z‖ * K) / k.factorial * (m - u) ^ k := by ring
    · exact (continuous_const.mul (by fun_prop)).intervalIntegrable _ _
  refine key.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_sub_pow]
  have : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [this]
  field_simp

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem norm_Tn_le (X : 𝔸) {K : ℝ} (hK : ∀ u ∈ Icc (0 : ℝ) 1, ‖exp (u • X)‖ ≤ K) :
    ∀ (n : ℕ) (Y : Fin n → 𝔸) {m : ℝ}, m ∈ Icc (0 : ℝ) 1 →
      ‖Tn X n Y m‖ ≤ K ^ (n + 1) * (∏ i, ‖Y i‖) * m ^ n / n.factorial
  | 0, Y, m, hm => by simpa [Tn] using hK m hm
  | n + 1, Y, m, hm => by
    have h := norm_conv_le X (Y (Fin.last n)) hK (c := K ^ (n + 1) * ∏ i : Fin n, ‖Y i.castSucc‖) n
      (fun v hv => norm_Tn_le X hK n (Fin.init Y) hv) hm
    refine h.trans (le_of_eq ?_)
    rw [Fin.prod_univ_castSucc]
    ring

theorem exp_add_eq_conv (X H : 𝔸) (m : ℝ) :
    exp (m • (X + H)) = exp (m • X) + YMFlow.Lib.Misc.conv_F2_6 X H (fun v => exp (v • (X + H))) m := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => exp ((m - u) • (X + H)) * exp (u • X))
      (-(exp ((m - u) • (X + H)) * H * exp (u • X))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => exp ((m - u) • (X + H)))
        (-(exp ((m - u) • (X + H)) * (X + H))) u := by
      have h2 : HasDerivAt (fun u : ℝ => m - u) (-1) u := HasDerivAt.const_sub m (hasDerivAt_id u)
      have := (hasDerivAt_exp_smul_const (X + H) (m - u)).scomp u h2
      exact this.congr_deriv (by simp)
    refine (HasDerivAt.mul h1 (hasDerivAt_exp_smul_const' X u)).congr_deriv ?_
    noncomm_ring
  have hint : (∫ u in (0 : ℝ)..m, -(exp ((m - u) • (X + H)) * H * exp (u • X))) =
      exp (m • X) - exp (m • (X + H)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)]
    · simp
    · exact (by have := continuous_exp_smul X; have := continuous_exp_smul (X + H); fun_prop :
        Continuous fun u : ℝ => -(exp ((m - u) • (X + H)) * H * exp (u • X))).intervalIntegrable _ _
  rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg, neg_sub] at hint
  unfold YMFlow.Lib.Misc.conv_F2_6
  rw [hint]
  abel

/-- The remainder of the Dyson series. -/
def Rn (X H : 𝔸) : ℕ → ℝ → 𝔸
  | 0 => fun v => exp (v • (X + H))
  | n + 1 => YMFlow.Lib.Misc.conv_F2_6 X H (Rn X H n)

theorem Rn_continuous (X H : 𝔸) : ∀ n, Continuous (Rn X H n)
  | 0 => continuous_exp_smul (X + H)
  | n + 1 => conv_continuous X H (Rn_continuous X H n)

theorem Rn_eq (X H : 𝔸) : ∀ n, Rn X H n = Tn X n (fun _ => H) + Rn X H (n + 1)
  | 0 => by
    funext m
    exact exp_add_eq_conv X H m
  | n + 1 => by
    show YMFlow.Lib.Misc.conv_F2_6 X H (Rn X H n) = YMFlow.Lib.Misc.conv_F2_6 X H (Tn X n (fun _ => H)) + YMFlow.Lib.Misc.conv_F2_6 X H (Rn X H (n + 1))
    conv_lhs => rw [Rn_eq X H n]
    exact conv_add_left X H (Tn_continuous X n _) (Rn_continuous X H _)

theorem exp_eq_sum_add_Rn (X H : 𝔸) (m : ℝ) : ∀ n,
    exp (m • (X + H)) = (∑ k ∈ Finset.range n, Tn X k (fun _ => H) m) + Rn X H n m
  | 0 => by simp [Rn]
  | n + 1 => by
    rw [Finset.sum_range_succ, add_assoc, ← Pi.add_apply (Tn X n (fun _ => H)), ← Rn_eq X H n]
    exact exp_eq_sum_add_Rn X H m n

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem norm_Rn_le (X H : 𝔸) {K K' : ℝ} (hK : ∀ u ∈ Icc (0 : ℝ) 1, ‖exp (u • X)‖ ≤ K)
    (hK' : ∀ u ∈ Icc (0 : ℝ) 1, ‖exp (u • (X + H))‖ ≤ K') :
    ∀ (n : ℕ) {m : ℝ}, m ∈ Icc (0 : ℝ) 1 →
      ‖Rn X H n m‖ ≤ K' * (‖H‖ * K) ^ n * m ^ n / n.factorial
  | 0, m, hm => by simpa [Rn] using hK' m hm
  | n + 1, m, hm => by
    have h := norm_conv_le X H hK (c := K' * (‖H‖ * K) ^ n) n
      (fun v hv => norm_Rn_le X H hK hK' n hv) hm
    refine h.trans (le_of_eq ?_)
    ring

theorem exists_exp_bound (X : 𝔸) : ∃ K : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ‖exp (u • X)‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_exp_smul X).continuousOn
  exact ⟨K, hK⟩

theorem tendsto_Rn_one (X H : 𝔸) : Tendsto (fun n => Rn X H n 1) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_exp_bound X
  obtain ⟨K', hK'⟩ := exists_exp_bound (X + H)
  have h0 : Tendsto (fun n : ℕ => K' * ((‖H‖ * K) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (‖H‖ * K)).const_mul K'
  refine squeeze_zero_norm (fun n => ?_) h0
  have := norm_Rn_le X H hK hK' n (m := 1) ⟨zero_le_one, le_rfl⟩
  simpa [mul_div_assoc, mul_assoc] using this

/-- The Dyson series: `exp` has, at every `X`, the power series with the `n`-th term `Tn X n · 1`. -/
theorem exists_hasFPowerSeriesOnBall_exp (X : 𝔸) :
    ∃ p : FormalMultilinearSeries ℝ 𝔸 𝔸, (∀ n Y, p n Y = Tn X n Y 1) ∧
      HasFPowerSeriesOnBall (fun Z : 𝔸 => exp Z) p X ⊤ := by
  obtain ⟨K, hK⟩ := exists_exp_bound X
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  have hb : ∀ n (Y : Fin n → 𝔸), ‖(TnML X n 1) Y‖ ≤ (K ^ (n + 1) / n.factorial) * ∏ i, ‖Y i‖ := by
    intro n Y
    have := norm_Tn_le X hK n Y (m := 1) ⟨zero_le_one, le_rfl⟩
    simp only [one_pow, mul_one] at this
    show ‖Tn X n Y 1‖ ≤ _
    refine this.trans (le_of_eq ?_)
    ring
  let p : FormalMultilinearSeries ℝ 𝔸 𝔸 := fun n =>
    (TnML X n 1).mkContinuous (K ^ (n + 1) / n.factorial) (hb n)
  have hp : ∀ n Y, p n Y = Tn X n Y 1 := fun n Y => rfl
  have hpn : ∀ n, ‖p n‖ ≤ K ^ (n + 1) / n.factorial := fun n =>
    MultilinearMap.mkContinuous_norm_le _ (by positivity) _
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (K * r)).mul_left K)
    calc ‖p n‖ * (r : ℝ) ^ n ≤ K ^ (n + 1) / n.factorial * (r : ℝ) ^ n := by gcongr; exact hpn n
      _ = K * ((K * r) ^ n / n.factorial) := by ring
  refine ⟨p, hp, ⟨hrad.ge, by simp, fun {y} _ => ?_⟩⟩
  obtain ⟨K', hK'⟩ := exists_exp_bound (X + y)
  have hsum : Summable fun n : ℕ => ‖p n fun _ => y‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((Real.summable_pow_div_factorial (K * ‖y‖)).mul_left K)
    have := (p n).le_opNorm fun _ => y
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    calc ‖p n fun _ => y‖ ≤ ‖p n‖ * ‖y‖ ^ n := this
      _ ≤ K ^ (n + 1) / n.factorial * ‖y‖ ^ n := by gcongr; exact hpn n
      _ = K * ((K * ‖y‖) ^ n / n.factorial) := by ring
  refine ((hsum.of_norm).hasSum_iff_tendsto_nat).2 ?_
  have hlim : Tendsto (fun n => exp ((1 : ℝ) • (X + y)) - Rn X y n 1) atTop
      (𝓝 (exp ((1 : ℝ) • (X + y)) - 0)) := tendsto_const_nhds.sub (tendsto_Rn_one X y)
  simp only [one_smul, sub_zero] at hlim
  refine hlim.congr fun n => ?_
  have := exp_eq_sum_add_Rn X y 1 n
  simp only [one_smul] at this
  rw [this, add_sub_cancel_right]
  rfl

/-- The iterated derivative of `exp`: the sum over permutations of the Dyson integrals. -/
theorem iteratedFDeriv_exp_eq (X : 𝔸) (n : ℕ) (Y : Fin n → 𝔸) :
    iteratedFDeriv ℝ n (fun Z : 𝔸 => exp Z) X Y =
      ∑ σ : Equiv.Perm (Fin n), Tn X n (fun i => Y (σ i)) 1 := by
  obtain ⟨p, hp, h⟩ := exists_hasFPowerSeriesOnBall_exp X
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [hp]

/-- The first derivative of `exp`, as the integral of `e^{(1-u)X} Y e^{uX}`. -/
theorem hasDerivAt_exp_add_smul (X Y : 𝔸) :
    HasDerivAt (fun t : ℝ => exp (X + t • Y))
      (∫ u in (0 : ℝ)..1, exp ((1 - u) • X) * Y * exp (u • X)) 0 := by
  obtain ⟨p, hp, h⟩ := exists_hasFPowerSeriesOnBall_exp X
  have h1 := h.hasFPowerSeriesAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => X + t • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add X
  have := h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have e : (∫ u in (0 : ℝ)..1, exp ((1 - u) • X) * Y * exp (u • X)) =
      (continuousMultilinearCurryFin1 ℝ 𝔸 𝔸 (p 1)) Y := by
    simp [hp, Tn, YMFlow.Lib.Misc.conv_F2_6]
  rw [e]
  exact this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow

theorem ofReal_exp_mul_nnnorm (t x : ℝ) :
    ENNReal.ofReal (Real.exp t) * (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal (Real.exp t * |x|) := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  exact Real.enorm_eq_ofReal_abs x

theorem abs_le_exp_mul_abs {ν : ℝ} (hν : 0 ≤ ν) (d : ℕ) (x : ℝ) :
    |x| ≤ Real.exp (ν * d) * |x| :=
  le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))

/-- The triangle inequality for links. -/
theorem ldist_triangle (e e' e'' : Link ℤ) : ldist e e'' ≤ ldist e e' + ldist e' e'' :=
  pdist_triangle _ _ _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι κ : Type}

/-- The real Hilbert space `ℓ²(ι)`. -/
abbrev L2 (ι : Type) : Type := lp (fun _ : ι => ℝ) 2

theorem memℓp_two_iff {f : ι → ℝ} : Memℓp f 2 ↔ Summable fun i => f i ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [Real.norm_eq_abs, sq_abs]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.L2

open YMFlow
variable {ι κ : Type}

theorem summable_sq (x : L2 ι) : Summable fun i => x i ^ 2 :=
  memℓp_two_iff.1 (lp.memℓp x)

theorem inner_eq (x y : L2 ι) : inner ℝ x y = ∑' i, x i * y i := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i => by simp [mul_comm]

theorem norm_sq (x : L2 ι) : ‖x‖ ^ 2 = ∑' i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq]
  exact tsum_congr fun i => by ring

theorem abs_le (x : L2 ι) (i : ι) : |x i| ≤ ‖x‖ := by
  have := lp.norm_apply_le_norm (p := 2) (by norm_num) x i
  simpa [Real.norm_eq_abs] using this

end YMFlow.Lib.Misc.L2
