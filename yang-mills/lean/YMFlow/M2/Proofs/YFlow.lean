module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Misc.XM2
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# x.yflow: the flow of `y_m` (04:258-267)

`y_m = β_m + s_m + s'_m/β_m` satisfies `β_m/2 ≤ y_m ≤ 2β_m` and (e.yflow) once `β_m ≥ C`. The sequences
`s_m`, `s'_m` are bounded (exponential convergence of `a_{m,1}`, `a_{m,2}`), (e.betaflow) at order two
gives `β_{m+1} - β_m`, and an exact identity reduces (e.yflow) to three terms of order `β_m^{-2}`.
-/

public section

namespace YMFlow.M2.Proofs.YFlow

open Filter Topology

/-- `e^{-cm} = (e^{-c})^m`. -/
private theorem exp_neg_mul_nat (c : ℝ) (m : ℕ) : Real.exp (-(c * m)) = Real.exp (-c) ^ m := by
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- Partial sums of a sequence with an exponential bound are bounded. -/
private theorem sum_bdd_of_exp {d : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ i : ℕ, |d i| ≤ C * Real.exp (-(c * i))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, |∑ i ∈ Finset.range m, d i| ≤ B := by
  set ρ := Real.exp (-c)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨|C| / (1 - ρ), div_nonneg (abs_nonneg C) (by linarith), fun m => ?_⟩
  calc |∑ i ∈ Finset.range m, d i| ≤ ∑ i ∈ Finset.range m, |d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range m, |C| * ρ ^ i := Finset.sum_le_sum fun i _ => by
        rw [← exp_neg_mul_nat]
        exact (h i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    _ = |C| * ∑ i ∈ Finset.Ico 0 m, ρ ^ i := by rw [Finset.mul_sum, Finset.range_eq_Ico]
    _ ≤ |C| * (ρ ^ 0 / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ0 hρ1) (abs_nonneg C)
    _ = |C| / (1 - ρ) := by rw [pow_zero, mul_one_div]

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `s_m` is bounded (p.coefficients: `|a_{m,1} + κ log b| ≤ C e^{-rm}`). -/
private theorem sSeq_bdd (hC : M2.Coefficients1.Stmt N ε K) {q : ℕ} (Fd : PertFlow K q) (hq : 1 ≤ q) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ m, |sSeq N K.b Fd.a m| ≤ U := by
  obtain ⟨-, ⟨r, C, hr, hb⟩, -, -⟩ := hC q hq Fd
  obtain ⟨B, hB0, hB⟩ := sum_bdd_of_exp hr hb
  exact ⟨B, hB0, fun m => by rw [sSeq, abs_neg]; exact hB m⟩

/-- `s'_m` (of `θ`) is bounded. -/
private theorem sSeq'_bdd {θ : ℝ} (hθ : K.IsTwoLoopNumber θ) {q : ℕ} (Fd : PertFlow K q) (hq : 2 ≤ q) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ m, |sSeq'Th N K.b θ Fd.a m| ≤ S := by
  obtain ⟨c, C, hc, hb⟩ := YMFlow.Lib.Misc.two_exp hθ Fd hq
  obtain ⟨B, hB0, hB⟩ := sum_bdd_of_exp hc hb
  exact ⟨B, hB0, fun m => by rw [sSeq'Th, abs_neg]; exact hB m⟩

/-- (e.betaflow) at order two, read for the numbers of `Fd` (`FlowUnique`). -/
private theorem betaflow_two (hE : M2.Energy.Stmt N ε K) (hP : M2.Perturbative.Stmt N ε K) {q : ℕ}
    (Fd : PertFlow K q) (hq : 2 ≤ q) :
    ∃ C0 : ℝ, ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) → 0 < F.βs m →
      |F.βs (m + 1) - F.βs m - Fd.a m 1 - Fd.a m 2 / F.βs m| ≤ C0 / F.βs m ^ 2 := by
  obtain ⟨Fd2⟩ := hP.1 2 (by norm_num)
  obtain ⟨C0, hC0⟩ := hE.2 2 Fd2
  have hu := (hP.2 2 q Fd2.c Fd.c Fd2.Cj Fd.Cj Fd2.a Fd.a Fd2.W Fd.W Fd2.isFlow Fd.isFlow).1
  refine ⟨C0, fun F m hd hβ => ?_⟩
  have h := hC0 F m hd
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hI, Finset.sum_pair (by norm_num)] at h
  rw [← hu m 1 le_rfl (by omega), ← hu m 2 (by norm_num) (by omega)]
  have e1 : F.βs m ^ ((1 : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by simp
  have e2 : F.βs m ^ ((1 : ℝ) - ((2 : ℕ) : ℝ)) = (F.βs m)⁻¹ := by norm_num [Real.rpow_neg_one]
  have e3 : F.βs m ^ (-((2 : ℕ) : ℝ)) = (F.βs m ^ 2)⁻¹ := by
    rw [Real.rpow_neg hβ.le]; norm_num
  rw [e1, e2, e3] at h
  have e4 : F.βs (m + 1) - F.βs m - Fd2.a m 1 - Fd2.a m 2 / F.βs m =
      F.βs (m + 1) - F.βs m - (Fd2.a m 1 * 1 + Fd2.a m 2 * (F.βs m)⁻¹) := by ring
  rw [e4, div_eq_mul_inv]
  exact h

/-- The drift bound (e.rough): `|β_{m+1} - β_m| ≤ |εκ log b| + |κ log b|`. -/
private theorem drift (F : Flow K) (m : ℕ) (hd : F.Def (m + 1)) :
    |F.βs (m + 1) - F.βs m| ≤ |ε * kappa N * Real.log K.b| + |kappa N * Real.log K.b| := by
  have h := abs_le.mp (F.rough m hd)
  have h1 := le_abs_self (ε * kappa N * Real.log K.b)
  have h2 := le_abs_self (kappa N * Real.log K.b)
  have h3 := neg_abs_le (kappa N * Real.log K.b)
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The exact identity behind (e.yflow): with `R = β' - β - a₁ - a₂/β`,
`y' - y + κ log b + T/y = R + s'_{m+1}(β - β')/(ββ') + T(β - y)/(yβ)`. -/
private theorem flow_identity {β β' y y' u u' v v' a1 a2 kL T : ℝ} (hβ : β ≠ 0) (hβ' : β' ≠ 0)
    (hy0 : y ≠ 0) (hy : y = β + u + v / β) (hy' : y' = β' + u' + v' / β')
    (hu' : u' = u - (a1 + kL)) (hv' : v' = v - (a2 + T)) :
    y' - y + kL + T / y =
      (β' - β - a1 - a2 / β) + v' * (β - β') / (β * β') + T * (β - y) / (y * β) := by
  have h1 : T / y - T * (β - y) / (y * β) = T / β := by field_simp; ring
  have h2 : v' * (β - β') / (β * β') = v' / β' - v' / β := by field_simp
  have h3 : v' / β = v / β - a2 / β - T / β := by rw [hv']; ring
  linear_combination hy' - hy + h1 - h2 + hu' + h3

/-- The three terms of `flow_identity` are `O(y^{-2})`. -/
private theorem flow_estimate {β β' y R w T C0 A D S : ℝ} (hβ : 0 < β) (hy : β / 2 ≤ y)
    (hy2 : y ≤ 2 * β) (hβ' : β / 2 ≤ β') (hR : |R| ≤ C0 / β ^ 2) (hw : |w| ≤ S)
    (hd : |β - β'| ≤ A) (hD : |β - y| ≤ D) (hA : 0 ≤ A) (hS : 0 ≤ S) :
    |R + w * (β - β') / (β * β') + T * (β - y) / (y * β)| ≤
      (4 * |C0| + 8 * S * A + 2 * |T| * D) / y ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hβ'0 : 0 < β' := by linarith
  have hyy : y ^ 2 ≤ 4 * β ^ 2 := by nlinarith
  have t1 : |R| ≤ 4 * |C0| / y ^ 2 := hR.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hyy (abs_nonneg C0),
      mul_le_mul_of_nonneg_right (le_abs_self C0) (sq_nonneg y)])
  have t2 : |w * (β - β') / (β * β')| ≤ 8 * S * A / y ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hβ hβ'0),
      div_le_div_iff₀ (mul_pos hβ hβ'0) (by positivity)]
    have h1 : |w| * |β - β'| ≤ S * A := mul_le_mul hw hd (abs_nonneg _) hS
    have h2 : y ^ 2 ≤ 8 * (β * β') := by nlinarith
    calc |w| * |β - β'| * y ^ 2 ≤ (S * A) * (8 * (β * β')) :=
          mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hS hA)
      _ = 8 * S * A * (β * β') := by ring
  have t3 : |T * (β - y) / (y * β)| ≤ 2 * |T| * D / y ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hy0 hβ),
      div_le_div_iff₀ (mul_pos hy0 hβ) (by positivity)]
    have h1 : |T| * |β - y| ≤ |T| * D := mul_le_mul_of_nonneg_left hD (abs_nonneg T)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
    calc |T| * |β - y| * y ^ 2 ≤ (|T| * D) * (2 * (y * β)) :=
          mul_le_mul h1 (by nlinarith) (sq_nonneg _) (mul_nonneg (abs_nonneg T) hD0)
      _ = 2 * |T| * D * (y * β) := by ring
  calc _ ≤ |R| + |w * (β - β') / (β * β')| + |T * (β - y) / (y * β)| := abs_add_three _ _ _
    _ ≤ 4 * |C0| / y ^ 2 + 8 * S * A / y ^ 2 + 2 * |T| * D / y ^ 2 :=
        add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-- The conclusion for one level, from the bounds on `s_m`, `s'_m`, the drift and (e.betaflow). -/
private theorem final {β β' u u' v v' a1 a2 kL T C0 A U S : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U)
    (hS : 0 ≤ S) (hβC : 1 + 2 * A + 2 * (U + S) + (4 * |C0| + 8 * S * A + 2 * |T| * (U + S)) ≤ β)
    (hu : |u| ≤ U) (hv : |v| ≤ S) (hv'S : |v'| ≤ S) (hu' : u' = u - (a1 + kL))
    (hv' : v' = v - (a2 + T)) (hR : |β' - β - a1 - a2 / β| ≤ C0 / β ^ 2) (hd : |β' - β| ≤ A) :
    β / 2 ≤ β + u + v / β ∧ β + u + v / β ≤ 2 * β ∧
      |(β' + u' + v' / β') - (β + u + v / β) + kL + T / (β + u + v / β)| ≤
        (1 + 2 * A + 2 * (U + S) + (4 * |C0| + 8 * S * A + 2 * |T| * (U + S))) /
          (β + u + v / β) ^ 2 := by
  have hK : 0 ≤ 4 * |C0| + 8 * S * A + 2 * |T| * (U + S) := by positivity
  have hβ0 : 0 < β := by linarith
  have hvb : |v / β| ≤ S := by
    rw [abs_div, abs_of_pos hβ0, div_le_iff₀ hβ0]; nlinarith [abs_nonneg v]
  have hD : |β - (β + u + v / β)| ≤ U + S := by
    rw [show β - (β + u + v / β) = -(u + v / β) by ring, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add hu hvb)
  have hD' := abs_le.mp hD
  have hy1 : β / 2 ≤ β + u + v / β := by linarith
  have hy2 : β + u + v / β ≤ 2 * β := by linarith
  have hd' := abs_le.mp hd
  have hβ' : β / 2 ≤ β' := by linarith
  refine ⟨hy1, hy2, ?_⟩
  rw [flow_identity hβ0.ne' (by linarith) (by linarith) rfl rfl hu' hv']
  refine (flow_estimate hβ0 hy1 hy2 hβ' hR hv'S (by rwa [abs_sub_comm]) hD hA hS).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Energy.Stmt N ε K) → (_root_.YMFlow.M2.Coefficients1.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → _root_.YMFlow.M2.YFlow.Stmt N ε K := by
  intro N ε K hE hC hP θ hθ q Fd hq
  obtain ⟨U, hU0, hU⟩ := sSeq_bdd hC Fd (by omega)
  obtain ⟨S, hS0, hS⟩ := sSeq'_bdd hθ Fd hq
  obtain ⟨C0, hC0⟩ := betaflow_two hE hP Fd hq
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧
      ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) → |F.βs (m + 1) - F.βs m| ≤ A :=
    ⟨_, by positivity, drift⟩
  refine ⟨1 + 2 * A + 2 * (U + S) + (4 * |C0| + 8 * S * A +
    2 * |θ * kappa N ^ 2 * Real.log K.b| * (U + S)), by positivity, ?_⟩
  intro F m hd hβC
  have hβ0 : 0 < F.βs m := lt_of_lt_of_le (by positivity) hβC
  have hu' : sSeq N K.b Fd.a (m + 1) =
      sSeq N K.b Fd.a m - (Fd.a m 1 + kappa N * Real.log K.b) := by
    simp only [sSeq, Finset.sum_range_succ]; ring
  have hv' : sSeq'Th N K.b θ Fd.a (m + 1) =
      sSeq'Th N K.b θ Fd.a m - (Fd.a m 2 + θ * kappa N ^ 2 * Real.log K.b) := by
    simp only [sSeq'Th, Finset.sum_range_succ]; ring
  exact final hA0 hU0 hS0 hβC (hU m) (hS m) (hS (m + 1)) hu' hv' (hC0 F m hd hβ0) (hA F m hd)

end YMFlow.M2.Proofs.YFlow
