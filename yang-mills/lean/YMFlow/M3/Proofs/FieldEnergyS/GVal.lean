module

public import YMFlow.M3.Proofs.FieldEnergyS.SmB

/-!
# l.fieldenergy, Part B: the density of the graph sum on the tori and its limit along coarse lines (B:67-69)

`eT χ` is the sum of the values of the connected vacuum graphs of order `β^{-1}` with the point of the first slot (for
the graph without lines: of the local term) in the set `χ`. For sets which are a partition of the points the sum of the `eT` is
`graphSumT` (`graphSumT_split`). For the cell at the origin, `eT` at `U_*(exp(B))`, `V = exp(B)` is twice differentiable at
`B = 0` (`CSeq.eB_smooth`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ} {TT : Type}

section Torus

variable (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) {Lc Lf : ℕ+}
  (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N)) (tg : GaugeTarget (Torus Lf) N TT)
  (G : GaugeKernels (Torus Lf) N TT) (χ : Pt (Torus Lf) → Prop)

/-- The contraction with the point of the first slot in `χ`. -/
def gValT {n q : ℕ} (Γ : VacGraph n q) : ℝ :=
  if h : 0 < q then ∑ ℓ : Fin q → FLabT Lf N, if χ (ℓ ⟨0, h⟩).1.1 then
    (∏ v : Fin n, vertexT K W0 W1 W2 H V U tg G (Γ.kind v) fun r => ℓ (Γ.slots v r)) *
      ∏ s : Fin q, if s < Γ.pair s then lineT K W0 V U tg G (ℓ s) (ℓ (Γ.pair s)) else 1 else 0
  else YMFlow.Lib.Critical.onX W2.toLocalTerms χ U

/-- The graphs of the sum. -/
def GOK {n q : ℕ} (Γ : VacGraph n q) : Prop := Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = -2

/-- The combinatorial factor. -/
def gCo {n q : ℕ} (Γ : VacGraph n q) : ℝ := (-1 : ℝ) ^ (n + 1) / Γ.symOrder / Γ.classCard

/-- **The density of the graph sum.** -/
def eT : ℝ := ∑ nm ∈ Finset.range 3 ×ˢ Finset.range 7, ∑ Γ : VacGraph nm.1 nm.2,
  if GOK Γ then gCo Γ * gValT K W0 W1 W2 H V U tg G χ Γ else 0

variable {χ}

theorem sum_partition {Y I : Type} [Fintype Y] {χ : Y → I → Prop} (hχ : ∀ x, ∃! y, χ y x) (x : I) (A : ℝ) :
    ∑ y, (if χ y x then A else 0) = A := by
  obtain ⟨y, hy, hu⟩ := hχ x
  rw [Finset.sum_eq_single y (fun y' _ h => if_neg fun h' => h (hu y' h')) (by simp), if_pos hy]

theorem onX_partition {Y : Type} [Fintype Y] {χ : Y → Pt (Torus Lf) → Prop} (hχ : ∀ x, ∃! y, χ y x)
    (W : LocalTerms N c₀ Cj) : ∑ y, YMFlow.Lib.Critical.onX W (χ y) U = W.onTorus U := by
  rw [← YMFlow.Lib.Critical.onX_true]
  unfold YMFlow.Lib.Critical.onX
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos trivial]
  exact sum_partition hχ x _

theorem contractionT_split {Y : Type} [Fintype Y] {χ : Y → Pt (Torus Lf) → Prop} (hχ : ∀ x, ∃! y, χ y x) {n q : ℕ}
    {Γ : VacGraph n q} (hΓ : GOK Γ) :
    contractionT K W0 W1 W2 H V U tg G Γ = ∑ y, gValT K W0 W1 W2 H V U tg G (χ y) Γ := by
  unfold gValT contractionT
  by_cases h : 0 < q
  · simp only [dif_pos h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ => (sum_partition hχ _ _).symm
  · obtain rfl : q = 0 := by omega
    simp only [dif_neg h]
    obtain ⟨rfl, hk⟩ := order_isolated hΓ.2.1 hΓ.2.2
    rw [onX_partition U hχ, Finset.univ_unique, Finset.sum_singleton, Finset.univ_unique, Finset.prod_singleton, hk]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hd : Γ.deg default = 0 := Nat.eq_zero_of_le_zero ((Finset.card_le_univ _).trans (by simp))
    unfold vertexT
    generalize hi : (fun r => (default : Fin 0 → FLabT Lf N) (Γ.slots default r)) = is
    clear hi
    revert is
    rw [hd]
    intro is
    rw [dirDeriv_zero_order]
    show W2.onTorus (expMul 0 U) = _
    rw [expMul_zero']

/-- **The graph sum is the sum of the densities over a partition.** -/
theorem graphSumT_split {Y : Type} [Fintype Y] {χ : Y → Pt (Torus Lf) → Prop} (hχ : ∀ x, ∃! y, χ y x) :
    graphSumT K W0 W1 W2 H V U tg G 2 le_rfl = ∑ y, eT K W0 W1 W2 H V U tg G (χ y) := by
  unfold graphSumT eT
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun nm _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  have e : (Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = 2 * (1 - ((2 : ℕ) : ℤ))) ↔ GOK Γ := by unfold GOK; norm_num
  by_cases hΓ : GOK Γ
  · simp only [if_pos hΓ]
    rw [if_pos (e.2 hΓ), ← Finset.mul_sum, ← contractionT_split K W0 W1 W2 H V U tg G hχ hΓ]
    unfold graphValueT gCo
    ring
  · simp only [if_neg hΓ, Finset.sum_const_zero]
    rw [if_neg fun h => hΓ (e.1 h)]

end Torus

/-! ## Along the critical fields -/

variable {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj} {r r' : ℝ}
  {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- The contraction at `U_*(exp(B))`. -/
def gB0 (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (G : GaugeCond N T TT) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)) (m : ℕ)
    (χ : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)) → Prop) {n q : ℕ} (Γ : VacGraph n q) (B : Field (Torus (Lc m)) (Lie N)) : ℝ :=
  gValT K W0 W1 W2 H (expField B) (UT m (expField B)) (G.tgT (YMFlow.Lib.Critical.fS K Lc m)) (G.onT (YMFlow.Lib.Critical.fS K Lc m)) χ Γ

/-- **The density at `U_*(exp(B))`.** -/
def eB (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (G : GaugeCond N T TT) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)) (m : ℕ)
    (χ : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)) → Prop) (B : Field (Torus (Lc m)) (Lie N)) : ℝ :=
  eT K W0 W1 W2 H (expField B) (UT m (expField B)) (G.tgT (YMFlow.Lib.Critical.fS K Lc m)) (G.onT (YMFlow.Lib.Critical.fS K Lc m)) χ

variable (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (W1 W2 : LocalAction N c₀ Cj)
  (H : HaarChart N)
include h g

theorem CSeq.gB0_smooth (m : ℕ) (χ : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)) → Prop) {n q : ℕ} {Γ : VacGraph n q} (hΓ : GOK Γ) :
    ContDiffAt ℝ 2 (gB0 K W0 W1 W2 H G UT m χ Γ) 0 := by
  unfold gB0 gValT
  by_cases hq : 0 < q
  · simp only [dif_pos hq]
    refine ContDiffAt.sum fun ℓ _ => ?_
    split_ifs
    swap
    · exact contDiffAt_const
    refine (contDiffAt_prod fun v _ => ?_).mul (contDiffAt_prod fun s _ => ?_)
    · have hv := order_vertices hΓ.1 hΓ.2.1 hΓ.2.2 hq v
      exact (CSeq.vB_smooth (h := h)) g W1 W2 H m hv.1 hv.2.2 _
    · split_ifs
      · exact (CSeq.lF_smooth (h := h)) g H m _ _
      · exact contDiffAt_const
  · simp only [dif_neg hq]
    exact (CSeq.onB_smooth (h := h)) H W2.toLocalTerms m χ

theorem CSeq.eB_smooth (m : ℕ) (χ : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)) → Prop) :
    ContDiffAt ℝ 2 (eB K W0 W1 W2 H G UT m χ) 0 := by
  unfold eB eT
  refine ContDiffAt.sum fun nm _ => ContDiffAt.sum fun Γ _ => ?_
  split_ifs with hΓ
  · exact contDiffAt_const.mul ((CSeq.gB0_smooth (h := h)) g W1 W2 H m χ hΓ)
  · exact contDiffAt_const

end YMFlow.M3.Proofs.FieldEnergyS
