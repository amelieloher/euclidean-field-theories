module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Proofs.TwoVertices.Vertex
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import YMFlow.Lib.SUChart.SUChart06

/-!
# l.twovertices, helper: the cancellation (c)

A sum over the configurations of cell point `0` of `p·V(·)₀·Π_a |s_a| h_a(dir s_a, α_a)` is `cellSum0` with the fields
`c_a(o) = Σ_α h_a(o,α) e_α` (orthonormality of `lieBasis`), hence zero under (c). In a product `coefProd` of the five
factors whose vertex factor is its value at `t = 0` and whose line factors are `|s_a|` times functions of the direction
and the colour of `s_a`, the sum over the configurations of that vertex vanishes. For the second vertex, after the
coarse shift to the cell point `0` (`ShiftInv`, invariance of the vertex at `t = 0`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

theorem castLE0 {k : ℕ} (h : 3 ≤ k + 3) : (Fin.castLE h (0 : Fin 3) : Fin (k + 3)) = 0 := Fin.ext (by simp)

theorem castLE1 {k : ℕ} (h : 3 ≤ k + 3) : (Fin.castLE h (1 : Fin 3) : Fin (k + 3)) = 1 :=
  Fin.ext (by simp)

theorem castLE2 {k : ℕ} (h : 3 ≤ k + 3) : (Fin.castLE h (2 : Fin 3) : Fin (k + 3)) = 2 := by
  refine Fin.ext ?_
  simp only [Fin.val_castLE, Fin.val_two]

/-- The product of the three line factors. -/
def lineProd (b : ℕ) {k : ℕ} (h : Fin 3 → Option Dir → LieIdx N → ℝ) (c : Fin (k + 3) → JSlot N) : ℝ :=
  (sLen b (c 0).1 * h 0 (sDir (c 0).1) (c 0).2) * (sLen b (c 1).1 * h 1 (sDir (c 1).1) (c 1).2) *
    (sLen b (c 2).1 * h 2 (sDir (c 2).1) (c 2).2)

/-- **The sums over a cell are `cellSum0`.** -/
theorem tsum_cell0 {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) (p : (Fin (k + 3) → JSlot N) → ℝ)
    (h : Fin 3 → Option Dir → LieIdx N → ℝ) :
    ∑' c : Cfg0 N b (k + 2), p c.1 * V c.1 0 * lineProd b h c.1 =
      TwoVertices.cellSum0 b V p (fun a o => ∑ α, h a o α • lieBasis N α) := by
  unfold TwoVertices.cellSum0
  have hs : Function.support (TwoVertices.cellSum0Summand b V p (fun a o => ∑ α, h a o α • lieBasis N α)) ⊆
      {c : Fin (k + 3) → JSlot N | sCellPt b (c 0).1 = 0} := by
    intro c hc
    by_contra hn
    simp only [Set.mem_setOf_eq] at hn
    exact hc (by simp only [TwoVertices.cellSum0Summand]; rw [if_neg hn])
  rw [← tsum_subtype_eq_of_support_subset hs]
  refine tsum_congr fun c => ?_
  have hc : sCellPt b (c.1 0).1 = 0 := c.2
  simp only [TwoVertices.cellSum0Summand, if_pos hc, Fin.prod_univ_three, Lib.SUChart.inner_lieBasis_sum, castLE0, castLE1,
    castLE2, lineProd]

theorem tsum_cell0_eq_zero {k : ℕ} {V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ} {p : (Fin (k + 3) → JSlot N) → ℝ}
    (hV : ∀ c, TwoVertices.cellSum0 b V p c = 0) (h : Fin 3 → Option Dir → LieIdx N → ℝ) :
    ∑' c : Cfg0 N b (k + 2), p c.1 * V c.1 0 * lineProd b h c.1 = 0 := by
  rw [tsum_cell0]; exact hV _

theorem coefProd_five (f₀ f₁ f₂ f₃ f₄ : Fin 3 → ℝ) (n : ℕ) : coefProd ![f₀, f₁, f₂, f₃, f₄] n =
    ∑ e : Fin 5 → Fin 3, if ∑ i, (e i : ℕ) = n then f₀ (e 0) * f₁ (e 1) * f₂ (e 2) * f₃ (e 3) * f₄ (e 4) else 0 := by
  unfold coefProd
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.prod_univ_five]
  rfl

/-- The line factor `|s_a| g_a(·, dir s_a, α_a)`. -/
def lineFac (b : ℕ) {k : ℕ} (g : Fin 3 → Fin 3 → Option Dir → LieIdx N → ℝ) (c : Fin (k + 3) → JSlot N)
    (a : Fin 3) (r : Fin (k + 3)) : Fin 3 → ℝ :=
  fun j => sLen b (c r).1 * g a j (sDir (c r).1) (c r).2

/-- **Cancellation at the first vertex.** -/
theorem cancel_v1 {k : ℕ} {V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ} {p : (Fin (k + 3) → JSlot N) → ℝ}
    (hV : ∀ c, TwoVertices.cellSum0 b V p c = 0) (W : ℝ) (x : Fin 3 → ℝ)
    (g : Fin 3 → Fin 3 → Option Dir → LieIdx N → ℝ) (n : ℕ) (hsum : Summable fun c : Cfg0 N b (k + 2) => p c.1 * V c.1 0)
    (hb : 1 ≤ b) :
    ∑' c : Cfg0 N b (k + 2), W * p c.1 * coefProd ![fun j => if j = 0 then V c.1 0 else 0, x,
      lineFac b g c.1 0 0, lineFac b g c.1 1 1, lineFac b g c.1 2 2] n = 0 := by
  classical
  simp only [coefProd_five, Finset.mul_sum]
  have hterm : ∀ e : Fin 5 → Fin 3, ∃ K : ℝ, ∃ h : Fin 3 → Option Dir → LieIdx N → ℝ,
      ∀ c : Cfg0 N b (k + 2), (W * p c.1 * if ∑ i, (e i : ℕ) = n then (if e 0 = 0 then V c.1 0 else 0) * x (e 1) *
        lineFac b g c.1 0 0 (e 2) * lineFac b g c.1 1 1 (e 3) * lineFac b g c.1 2 2 (e 4) else 0) =
        K * (p c.1 * V c.1 0 * lineProd b h c.1) := by
    intro e
    refine ⟨if ∑ i, (e i : ℕ) = n ∧ e 0 = 0 then W * x (e 1) else 0,
      ![fun o α => g 0 (e 2) o α, fun o α => g 1 (e 3) o α, fun o α => g 2 (e 4) o α], fun c => ?_⟩
    by_cases h1 : ∑ i, (e i : ℕ) = n
    · by_cases h2 : e 0 = 0
      · simp only [h1, h2, and_self, if_true, lineFac, lineProd, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        ring
      · simp [h1, h2]
    · simp [h1]
  choose K h hK using hterm
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_eq_zero fun e _ => ?_
    simp only [hK e, tsum_mul_left, tsum_cell0_eq_zero hV, mul_zero]
  · intro e _
    simp only [hK e]
    refine Summable.mul_left _ ?_
    -- `|lineProd| ≤ Π_a max |h_a|`
    obtain ⟨M, hM⟩ := (Set.finite_range (fun z : Fin 3 × Option Dir × LieIdx N => |h e z.1 z.2.1 z.2.2|)).bddAbove
    have hl : ∀ c : Cfg0 N b (k + 2), ‖lineProd b (h e) c.1‖ ≤ M ^ 3 := by
      intro c
      have hz : ∀ a (r : Fin (k + 3)), |sLen b (c.1 r).1 * h e a (sDir (c.1 r).1) (c.1 r).2| ≤ M := by
        intro a r
        rw [abs_mul]
        have h1 : |h e a (sDir (c.1 r).1) (c.1 r).2| ≤ M := hM ⟨(a, sDir (c.1 r).1, (c.1 r).2), rfl⟩
        have h2 : |sLen b (c.1 r).1| ≤ 1 := by
          rw [abs_of_nonneg (sLen_nonneg _)]; exact sLen_le_one hb _
        calc |sLen b (c.1 r).1| * |h e a (sDir (c.1 r).1) (c.1 r).2| ≤ 1 * M :=
              mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      simp only [lineProd, Real.norm_eq_abs, abs_mul]
      have h0 := hz 0 0
      have h1 := hz 1 1
      have h2 := hz 2 2
      rw [abs_mul] at h1 h2
      have hM0 : 0 ≤ M := (abs_nonneg _).trans h0
      calc |sLen b (c.1 0).1| * |h e 0 (sDir (c.1 0).1) (c.1 0).2| *
            (|sLen b (c.1 1).1| * |h e 1 (sDir (c.1 1).1) (c.1 1).2|) *
            (|sLen b (c.1 2).1| * |h e 2 (sDir (c.1 2).1) (c.1 2).2|) ≤ M * M * M := by
            gcongr; rwa [abs_mul] at h0
        _ = M ^ 3 := by ring
    have := (hsum.abs.mul_right (M ^ 3))
    refine Summable.of_norm_bounded this fun c => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hl c) (abs_nonneg _)

theorem lineFac_shift {k : ℕ} (g : Fin 3 → Fin 3 → Option Dir → LieIdx N → ℝ) (y : Pt ℤ)
    (c : Fin (k + 3) → JSlot N) (a : Fin 3) (r : Fin (k + 3)) :
    lineFac b g (shiftCfg b y c) a r = lineFac b g c a r := by
  funext j
  simp only [lineFac, shiftCfg, sLen_shift, sDir_shift]

/-- **Cancellation at the second vertex**, at the cell point `y`. -/
theorem cancel_v2 {k : ℕ} {V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ} {p : (Fin (k + 3) → JSlot N) → ℝ}
    (hV : ∀ c, TwoVertices.cellSum0 b V p c = 0) (hp : TwoVertices.ShiftInv b p)
    (hV0 : ∀ (u : Pt ℤ) c, V (shiftCfg b u c) 0 = V c 0) (y : Pt ℤ) (W : ℝ) (x : Fin 3 → ℝ)
    (g : Fin 3 → Fin 3 → Option Dir → LieIdx N → ℝ) (n : ℕ) (hsum : Summable fun c : Cfg0 N b (k + 2) => p c.1 * V c.1 0)
    (hb : 1 ≤ b) :
    ∑' c : Cfg0 N b (k + 2), W * p (shiftCfg b y c.1) * coefProd ![x,
      fun j => if j = 0 then V (shiftCfg b y c.1) 0 else 0, lineFac b g (shiftCfg b y c.1) 0 0,
      lineFac b g (shiftCfg b y c.1) 1 1, lineFac b g (shiftCfg b y c.1) 2 2] n = 0 := by
  classical
  simp only [hp y, hV0 y, lineFac_shift]
  -- exchange the first two factors
  have hsw : ∀ c : Cfg0 N b (k + 2), coefProd ![x, fun j => if j = 0 then V c.1 0 else 0, lineFac b g c.1 0 0,
      lineFac b g c.1 1 1, lineFac b g c.1 2 2] n =
      coefProd ![fun j => if j = 0 then V c.1 0 else 0, x, lineFac b g c.1 0 0,
        lineFac b g c.1 1 1, lineFac b g c.1 2 2] n := by
    intro c
    rw [coefProd_five, coefProd_five]
    let σ : (Fin 5 → Fin 3) ≃ (Fin 5 → Fin 3) := Equiv.arrowCongr (Equiv.swap 0 1) (Equiv.refl _)
    refine Fintype.sum_equiv σ _ _ fun e => ?_
    have hs : ∑ i, ((σ e) i : ℕ) = ∑ i, (e i : ℕ) := by
      simp only [σ, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
      exact Equiv.sum_comp (Equiv.swap 0 1).symm (fun i => (e i : ℕ))
    rw [hs]
    have e0 : (σ e) 0 = e 1 := by simp [σ, Equiv.arrowCongr_apply, Equiv.swap_apply_left]
    have e1 : (σ e) 1 = e 0 := by simp [σ, Equiv.arrowCongr_apply, Equiv.swap_apply_right]
    have e2 : (σ e) 2 = e 2 := by simp [σ, Equiv.arrowCongr_apply, Equiv.swap_apply_of_ne_of_ne]
    have e3 : (σ e) 3 = e 3 := by simp [σ, Equiv.arrowCongr_apply, Equiv.swap_apply_of_ne_of_ne]
    have e4 : (σ e) 4 = e 4 := by simp [σ, Equiv.arrowCongr_apply, Equiv.swap_apply_of_ne_of_ne]
    rw [e0, e1, e2, e3, e4]
    split_ifs <;> ring
  simp only [hsw]
  exact cancel_v1 hV W x g n hsum hb

end YMFlow.M3.Proofs.TwoVertices
