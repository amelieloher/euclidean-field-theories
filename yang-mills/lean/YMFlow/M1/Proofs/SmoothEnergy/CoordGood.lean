module

public import YMFlow.M1.Proofs.SmoothEnergy.Coord
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# SmoothEnergy: bounds of the coordinate derivatives from those of the mixed derivatives

`Good μ D B φ`: `φ` is a.e. strongly measurable with `‖φ‖_{L^D(μ)} ≤ B`. `coord_good`: if the mixed
derivatives of `G` with unit fields are `Good μ D Bd`, then the coordinate derivatives of order
`j ≤ 5` of `A ↦ G(exp(A)U)` at `0` in unit directions `x_i δ_{e_i}` are `Good μ D (Kc N j * Bd)`, with a
constant `Kc N j` which depends on `N` and `j` only (induction on `j` with `mixed_decomp`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.SmoothEnergy

open YMFlow OrderedFinpartition

section Good

variable {α : Type*} [MeasurableSpace α]

/-- `φ` is a.e. strongly measurable and has `L^D(μ)` norm at most `B`. -/
def Good (μ : Measure α) (D B : ℝ) (φ : α → ℝ) : Prop :=
  AEStronglyMeasurable φ μ ∧ eLpNorm φ (ENNReal.ofReal D) μ ≤ ENNReal.ofReal B

variable {μ : Measure α} {D : ℝ}

theorem good_zero (B : ℝ) : Good μ D B (fun _ => (0 : ℝ)) := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  simp

theorem Good.mono {B B' : ℝ} {φ : α → ℝ} (h : Good μ D B φ) (hB : B ≤ B') : Good μ D B' φ :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hB)⟩

theorem Good.add (hD : 1 ≤ D) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {φ ψ : α → ℝ}
    (h : Good μ D B φ) (h' : Good μ D B' ψ) : Good μ D (B + B') (fun a => φ a + ψ a) := by
  refine ⟨h.1.add h'.1, ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by simpa using ENNReal.ofReal_le_ofReal hD
  refine (eLpNorm_add_le h.1 h'.1 h1).trans ?_
  rw [ENNReal.ofReal_add hB hB']
  exact add_le_add h.2 h'.2

theorem Good.neg {B : ℝ} {φ : α → ℝ} (h : Good μ D B φ) : Good μ D B (fun a => -φ a) := by
  refine ⟨h.1.neg, ?_⟩
  have : (fun a => -φ a) = -φ := rfl
  rw [this, eLpNorm_neg]
  exact h.2

theorem Good.smul {B : ℝ} {φ : α → ℝ} (h : Good μ D B φ) (a : ℝ) :
    Good μ D (|a| * B) (fun x => a * φ x) := by
  refine ⟨h.1.const_mul a, ?_⟩
  have : (fun x => a * φ x) = a • φ := by funext x; simp
  rw [this, eLpNorm_const_smul, ENNReal.ofReal_mul (abs_nonneg a)]
  refine mul_le_mul' ?_ h.2
  simp [Real.enorm_eq_ofReal_abs]

theorem good_sum (hD : 1 ≤ D) {ι : Type*} (s : Finset ι) (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (φ : ι → α → ℝ) (h : ∀ i ∈ s, Good μ D (B i) (φ i)) :
    Good μ D (∑ i ∈ s, B i) (fun a => ∑ i ∈ s, φ i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero (μ := μ) (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hD (hB i) (Finset.sum_nonneg fun j _ => hB j)
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Good

section Coord

variable {N : ℕ} {R : Type} [Fintype (Link R)] [DecidableEq R]

/-- The norm of the `p`-th derivative of `Psi0 k` at `0`. -/
noncomputable def Pn (N k p : ℕ) : ℝ := ‖iteratedFDeriv ℝ p (Psi0 (N := N) k) 0‖

/-- The constant of the induction in `coord_good`: `1` plus the sum over the finpartitions with fewer than
`j` parts of the constant of their number of parts times the product of the norms `Pn` of their parts. -/
noncomputable def Kc (N : ℕ) : ℕ → ℝ
  | j => 1 + ∑ ofp : OrderedFinpartition j,
      if _h : ofp.length < j then Kc N ofp.length * ∏ m : Fin ofp.length, Pn N j (ofp.partSize m)
      else 0
  termination_by j => j
  decreasing_by assumption

theorem Pn_nonneg (N k p : ℕ) : 0 ≤ Pn N k p := norm_nonneg _

theorem Kc_nonneg (N j : ℕ) : 0 ≤ Kc N j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [Kc]
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun ofp _ => ?_)
    split_ifs with hl
    · exact mul_nonneg (ih _ hl) (Finset.prod_nonneg fun m _ => Pn_nonneg _ _ _)
    · exact le_rfl

omit [Fintype (Link R)] [DecidableEq R] in
theorem good_scale {μ : Measure (Field R (SU N))} {D : ℝ} {l : ℕ} (K Bd : ℝ) (Φ : (Fin l → Lie N) → Field R (SU N) → ℝ)
    (hmul : ∀ (r : Fin l → ℝ) (u : Fin l → Lie N) (U : Field R (SU N)),
      Φ (fun m => r m • u m) U = (∏ m, r m) * Φ u U)
    (hzero : ∀ (u : Fin l → Lie N) (m : Fin l), u m = 0 → ∀ U, Φ u U = 0)
    (hunit : ∀ u : Fin l → Lie N, (∀ m, ‖u m‖ ≤ 1) → Good μ D (K * Bd) (Φ u))
    (r : Fin l → ℝ) (u : Fin l → Lie N) (hu : ∀ m, ‖u m‖ ≤ r m) :
    Good μ D (K * (∏ m, r m) * Bd) (Φ u) := by
  by_cases hz : ∃ m, r m = 0
  · obtain ⟨m, hm⟩ := hz
    have hum : u m = 0 := norm_le_zero_iff.1 (hm ▸ hu m)
    have : Φ u = fun _ => 0 := funext fun U => hzero u m hum U
    have hp : ∏ m, r m = 0 := Finset.prod_eq_zero (Finset.mem_univ m) hm
    rw [this, hp]
    simpa using good_zero (μ := μ) (D := D) 0
  · simp only [not_exists] at hz
    have hpos : ∀ m, 0 < r m := fun m => lt_of_le_of_ne ((norm_nonneg _).trans (hu m)) (fun h => hz m h.symm)
    set x : Fin l → Lie N := fun m => (r m)⁻¹ • u m with hx
    have hxn : ∀ m, ‖x m‖ ≤ 1 := fun m => by
      rw [hx, norm_smul, norm_inv, Real.norm_of_nonneg (hpos m).le]
      calc (r m)⁻¹ * ‖u m‖ ≤ (r m)⁻¹ * r m := mul_le_mul_of_nonneg_left (hu m) (inv_nonneg.2 (hpos m).le)
        _ = 1 := inv_mul_cancel₀ (hpos m).ne'
    have hux : u = fun m => r m • x m := by
      funext m; simp [hx, smul_smul, mul_inv_cancel₀ (hpos m).ne']
    have h1 := (hunit x hxn).smul (∏ m, r m)
    have hp : 0 ≤ ∏ m, r m := Finset.prod_nonneg fun m _ => (hpos m).le
    rw [abs_of_nonneg hp] at h1
    have h2 : Φ u = fun U => (∏ m, r m) * Φ x U := by
      funext U; rw [hux]; exact hmul r x U
    rw [h2]
    refine h1.mono (le_of_eq ?_)
    ring

/-- The coordinate derivatives in unit directions at links are `Good` with the constant `Kc N j * Bd`. -/
theorem coord_good (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) (hMix : Mixed.Stmt N)
    {μ : Measure (Field R (SU N))} {D Bd : ℝ} (hD : 1 ≤ D) (hBd : 0 ≤ Bd)
    (G : Field R (SU N) → ℝ)
    (hG : ∀ U, ContDiffAt ℝ 5 (fun A : Field R (Lie N) => G (expMul A U)) 0)
    (hmix : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link R) (As : Fin j → Field R (Lie N)),
      (∀ i, IsUnitFieldAt (es i) (As i)) → Good μ D Bd (mixedDeriv G As)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link R) (x : Fin j → Lie N), (∀ i, ‖x i‖ ≤ 1) →
      Good μ D (Kc N j * Bd) (fun U => iteratedFDeriv ℝ j
        (fun A : Field R (Lie N) => G (expMul A U)) 0 (fun i => atLink (es i) (x i))) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj1 hj5 es x hx
  have hGj : ∀ U, ContDiffAt ℝ j (fun A : Field R (Lie N) => G (expMul A U)) 0 :=
    fun U => (hG U).of_le (by exact_mod_cast hj5)
  have hdec : ∀ U, iteratedFDeriv ℝ j (fun A : Field R (Lie N) => G (expMul A U)) 0
      (fun i => atLink (es i) (x i)) =
      mixedDeriv G (fun i => atLink (es i) (x i)) U +
        (-1) * ∑ ofp : OrderedFinpartition j,
          lowTerm (fun A : Field R (Lie N) => G (expMul A U)) j es x ofp := by
    intro U
    have h1 := mixed_decomp (R := R) hN h hMix j hj1 _ (hGj U) es x hx
    rw [mixedDeriv_eq hN h j G U (hGj U), h1]
    ring
  have hmixG : Good μ D Bd (mixedDeriv G (fun i => atLink (es i) (x i))) := by
    refine hmix j hj1 hj5 es _ fun i => ⟨fun f hf => by simp [atLink, hf], ?_⟩
    simpa [atLink] using hx i
  have hterm : ∀ ofp : OrderedFinpartition j,
      Good μ D ((if _h : ofp.length < j then
        Kc N ofp.length * ∏ m : Fin ofp.length, Pn N j (ofp.partSize m) else 0) * Bd)
        (fun U => lowTerm (fun A : Field R (Lie N) => G (expMul A U)) j es x ofp) := by
    intro ofp
    by_cases hl : ofp.length < j
    · simp only [dif_pos hl]
      have hl1 : 1 ≤ ofp.length := ofp.length_pos (by omega)
      have hl5 : ofp.length ≤ 5 := by omega
      have := good_scale (μ := μ) (D := D) (l := ofp.length) (Kc N ofp.length) Bd
        (fun u U => iteratedFDeriv ℝ ofp.length (fun A : Field R (Lie N) => G (expMul A U)) 0
          (fun m => atLink (plink j es ofp m) (u m)))
        (fun r u U => by
          have : (fun m => atLink (plink j es ofp m) (r m • u m)) =
              fun m => r m • (atLink (plink j es ofp m) (u m) : Field R (Lie N)) := by
            funext m; simp [atLink, Pi.single_smul]
          rw [this]
          exact (iteratedFDeriv ℝ ofp.length _ 0).toMultilinearMap.map_smul_univ _ _)
        (fun u m hum U => ContinuousMultilinearMap.map_coord_zero _ m (by simp [atLink, hum]))
        (fun u hu => ih ofp.length hl hl1 hl5 (plink j es ofp) u hu)
        (fun m => Pn N j (ofp.partSize m)) (uLie j es x ofp)
        (fun m => norm_uLie_le hN h j es x hx ofp m)
      simpa [lowTerm, hl] using this
    · simp only [dif_neg hl, zero_mul]
      have : (fun U => lowTerm (fun A : Field R (Lie N) => G (expMul A U)) j es x ofp) =
          fun _ => (0 : ℝ) := by
        funext U; simp [lowTerm, hl]
      rw [this]
      exact good_zero 0
  have hnn : ∀ ofp : OrderedFinpartition j,
      0 ≤ (if _h : ofp.length < j then
        Kc N ofp.length * ∏ m : Fin ofp.length, Pn N j (ofp.partSize m) else 0) * Bd := by
    intro ofp
    refine mul_nonneg ?_ hBd
    split_ifs
    · exact mul_nonneg (Kc_nonneg _ _) (Finset.prod_nonneg fun m _ => Pn_nonneg _ _ _)
    · exact le_rfl
  have hsum := good_sum hD (Finset.univ : Finset (OrderedFinpartition j)) _ hnn _ fun ofp _ => hterm ofp
  have hall := hmixG.add hD hBd (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => hnn i)) (hsum.smul (-1))
  have hfun : (fun U => iteratedFDeriv ℝ j (fun A : Field R (Lie N) => G (expMul A U)) 0
      (fun i => atLink (es i) (x i))) = fun U =>
      mixedDeriv G (fun i => atLink (es i) (x i)) U +
        (-1) * ∑ ofp : OrderedFinpartition j,
          lowTerm (fun A : Field R (Lie N) => G (expMul A U)) j es x ofp := funext hdec
  rw [hfun]
  refine hall.mono (le_of_eq ?_)
  rw [Kc, abs_neg, abs_one, one_mul, add_mul, one_mul, Finset.sum_mul]

end Coord

end YMFlow.M1.SmoothEnergy
