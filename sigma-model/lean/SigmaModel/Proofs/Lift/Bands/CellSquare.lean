module

public import SigmaModel.Statements.Lift.Square
public import SigmaModel.Proofs.Bg.Lp.Square.CellSquare

/-!
# The nested-cell square bound

`LiftCellSquare` at L4224–L4231 follows from the zero sum on each parent cell,
the cell inequality for squared norms, and telescoping from depth zero.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

namespace LiftCellSquare

noncomputable section

private def fiber {ι α : Type} [Fintype ι] (a : ι → α) (c : α) : Finset ι := by
  classical
  exact Finset.univ.filter fun x => a x = c

private theorem mem_fiber {ι α : Type} [Fintype ι] (a : ι → α) (c : α) (x : ι) :
    x ∈ fiber a c ↔ a x = c := by
  classical
  simp [fiber]

private def mean {ι α Ω E : Type} [Fintype ι] [AddCommMonoid E] [SMul ℝ E]
    (a : ι → α) (u : ι → Ω → E) (c : α) (ω : Ω) : E :=
  ((fiber a c).card : ℝ)⁻¹ • ∑ x ∈ fiber a c, u x ω

private theorem memLp_mean {ι α Ω E : Type} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {q : ENNReal}
    (a : ι → α) {u : ι → Ω → E} (hu : ∀ x, MemLp (u x) q μ) (c : α) :
    MemLp (mean a u c) q μ :=
  (memLp_finsetSum (fiber a c) fun x _ => hu x).const_smul ((fiber a c).card : ℝ)⁻¹

private theorem sum_mean_fiber {ι α Ω E : Type} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (a : ι → α) (u : ι → Ω → E) (c : α) (ω : Ω) :
    (∑ _x ∈ fiber a c, mean a u c ω) = ∑ x ∈ fiber a c, u x ω := by
  classical
  by_cases he : (fiber a c).Nonempty
  · have hc : ((fiber a c).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr he).ne'
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, mean, smul_inv_smul₀ hc]
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem sum_mean_parent {ι α β Ω E : Type} [Fintype ι] [Fintype α]
    [AddCommGroup E] [Module ℝ E] (a : ι → α) (b : α → β)
    (u : ι → Ω → E) (c : β) (ω : Ω) :
    (∑ x ∈ fiber (b ∘ a) c, mean a u (a x) ω) =
      ∑ x ∈ fiber (b ∘ a) c, u x ω := by
  classical
  rw [← Finset.sum_fiberwise (fiber (b ∘ a) c) a (fun x => mean a u (a x) ω),
    ← Finset.sum_fiberwise (fiber (b ∘ a) c) a (fun x => u x ω)]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : b d = c
  · have hf : (fiber (b ∘ a) c).filter (fun x => a x = d) = fiber a d := by
      ext x
      simp only [Finset.mem_filter, mem_fiber, Function.comp_apply]
      exact ⟨And.right, fun hx => ⟨(congrArg b hx).trans hd, hx⟩⟩
    rw [hf]
    calc
      _ = ∑ _x ∈ fiber a d, mean a u d ω :=
        Finset.sum_congr rfl fun x hx => by rw [(mem_fiber a d x).mp hx]
      _ = _ := sum_mean_fiber a u d ω
  · have hf : (fiber (b ∘ a) c).filter (fun x => a x = d) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx he
      exact hd ((congrArg b he).symm.trans ((mem_fiber (b ∘ a) c x).mp hx))
    simp [hf]

private theorem sum_fiber {ι α M : Type} [Fintype ι] [Fintype α] [AddCommMonoid M]
    (a : ι → α) (f : ι → M) : (∑ c, ∑ x ∈ fiber a c, f x) = ∑ x, f x := by
  classical
  exact Finset.sum_fiberwise Finset.univ a f

private theorem squareNorm_sq {ι Ω E : Type} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (f : ι → Ω → E) :
    Bg.MixedNorm.squareNorm μ p f ^ 2 = ∑ x, lpNorm (f x) (ENNReal.ofReal p) μ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem cell_step {ι α β Ω E : Type} [Fintype ι] [Fintype α]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (p : ℝ) (hp : 2 ≤ p) (a : ι → α) (b : α → β)
    (u : ι → Ω → E) (hu : ∀ x, MemLp (u x) (ENNReal.ofReal p) μ) (c : β) :
    let F := mean a u ∘ a
    let G := mean (b ∘ a) u ∘ (b ∘ a)
    (∑ x ∈ fiber (b ∘ a) c, lpNorm (F x) (ENNReal.ofReal p) μ ^ 2) ≤
      (∑ x ∈ fiber (b ∘ a) c, lpNorm (G x) (ENNReal.ofReal p) μ ^ 2) +
        (p - 1) * ∑ x ∈ fiber (b ∘ a) c, lpNorm (F x - G x) (ENNReal.ofReal p) μ ^ 2 := by
  classical
  dsimp only
  let s := fiber (b ∘ a) c
  let v := mean (b ∘ a) u c
  let w : s → Ω → E := fun x => mean a u (a x.val) - v
  have hv := memLp_mean (b ∘ a) hu c
  have hw (x : s) : MemLp (w x) (ENNReal.ofReal p) μ := (memLp_mean a hu (a x.val)).sub hv
  have hzero (ω : Ω) : ∑ x, w x ω = 0 := by
    change (∑ x : s, (mean a u (a x.val) ω - v ω)) = 0
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun x => mean a u (a x) ω - v ω),
      Finset.sum_sub_distrib]
    change (∑ x ∈ fiber (b ∘ a) c, mean a u (a x) ω) -
      (∑ _x ∈ fiber (b ∘ a) c, mean (b ∘ a) u c ω) = 0
    rw [sum_mean_parent, sum_mean_fiber, sub_self]
  have hcell := Bg.LpCellSquare.proof.2 Ω s E μ p v w hp hv hw
    (Filter.Eventually.of_forall hzero)
  have hadd (x : s) : v + w x = mean a u (a x.val) := by
    dsimp only [w]
    abel
  simp only [hadd, w, Fintype.card_coe] at hcell
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl)
      (fun x => lpNorm (mean a u (a x)) (ENNReal.ofReal p) μ ^ 2),
    ← Finset.sum_subtype s (fun _ => Iff.rfl)
      (fun x => lpNorm (mean a u (a x) - v) (ENNReal.ofReal p) μ ^ 2)] at hcell
  have hG (x : ι) (hx : x ∈ s) : (mean (b ∘ a) u ∘ (b ∘ a)) x = v :=
    congrArg (mean (b ∘ a) u) ((mem_fiber (b ∘ a) c x).mp hx)
  refine hcell.trans_eq ?_
  symm
  rw [← nsmul_eq_mul, ← Finset.sum_const (s := s)]
  congr 1
  · exact Finset.sum_congr rfl fun x hx => by rw [hG x hx]
  · congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [hG x hx, Function.comp_apply]

private theorem nested_step {ι α β Ω E : Type} [Fintype ι] [Fintype α] [Fintype β]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (p : ℝ) (hp : 2 ≤ p) (a : ι → α) (b : α → β)
    (u : ι → Ω → E) (hu : ∀ x, MemLp (u x) (ENNReal.ofReal p) μ) :
    let F := mean a u ∘ a
    let G := mean (b ∘ a) u ∘ (b ∘ a)
    Bg.MixedNorm.squareNorm μ p F ^ 2 ≤ Bg.MixedNorm.squareNorm μ p G ^ 2 +
      (p - 1) * Bg.MixedNorm.squareNorm μ p (F - G) ^ 2 := by
  classical
  dsimp only
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset β))
    fun c _ => cell_step μ p hp a b u hu c
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fiber] at hs
  simpa only [squareNorm_sq, Function.comp_apply, Pi.sub_apply] using hs

private theorem project_index {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} (hg : g.IsLawful) (P : Periods G) (Q : Periods G')
    (hPQ : P.IsCoarse g Q) (x : Lattice) :
    Q.proj (g.index (P.lift (P.proj x))) = Q.proj (g.index x) := by
  have hz : P.proj (P.lift (P.proj x) - x) = 0 := by rw [map_sub, P.proj_lift, sub_self]
  obtain ⟨y, hy, he⟩ := (hPQ _).mp hz
  have hl : P.lift (P.proj x) = x + g.mat *ᵥ y := by rw [← he]; abel
  rw [hl, hg.index_add, map_add, hy, add_zero]

private def cellLabel (X : TorusChain) (g : ℕ → StepGrid) (i h : ℕ)
    (e : EdgeOf (X.Grp i)) : Fin 2 × X.Grp (i + h) :=
  (e.2, X.liftAncestor g i h e.1)

private theorem cellLabel_succ (X : TorusChain) (g : ℕ → StepGrid) {i h : ℕ}
    (hg : (g (i + h)).IsLawful)
    (hX : (X.per (i + h)).IsCoarse (g (i + h)) (X.per (i + (h + 1)))) :
    cellLabel X g i (h + 1) = (fun c =>
      (c.1, (X.per (i + (h + 1))).proj ((g (i + h)).index ((X.per (i + h)).lift c.2)))) ∘
        cellLabel X g i h := by
  funext e
  refine Prod.ext rfl ?_
  exact (project_index hg _ _ hX (ancestor g i ((X.per i).lift e.1) h)).symm

private def average {Ω E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TorusChain) (g : ℕ → StepGrid) (i h : ℕ) (u : EdgeOf (X.Grp i) → Ω → E) :
    EdgeOf (X.Grp i) → Ω → E :=
  mean (cellLabel X g i h) u ∘ cellLabel X g i h

private theorem average_zero {Ω E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TorusChain) (g : ℕ → StepGrid) (i : ℕ) (u : EdgeOf (X.Grp i) → Ω → E) :
    average X g i 0 u = u := by
  classical
  funext e ω
  have hf : fiber (cellLabel X g i 0) (cellLabel X g i 0 e) = {e} := by
    ext x
    simp only [mem_fiber, Finset.mem_singleton]
    change (x.2, (X.per i).proj ((X.per i).lift x.1)) =
      (e.2, (X.per i).proj ((X.per i).lift e.1)) ↔ x = e
    simp only [Periods.proj_lift, Prod.mk.injEq]
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩
  simp [average, mean, hf]

private def avgMatrix (X : TorusChain) (g : ℕ → StepGrid) (i h : ℕ) :
    Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp i)) ℝ :=
  open Classical in
  Matrix.of fun e f =>
    let a := X.liftAncestor g i h
    if e.2 = f.2 ∧ a e.1 = a f.1 then
      ((Finset.univ.filter (fun x => a x = a e.1)).card : ℝ)⁻¹
    else 0

private theorem edge_fiber_card (X : TorusChain) (g : ℕ → StepGrid) (i h : ℕ)
    (e : EdgeOf (X.Grp i)) :
    (fiber (cellLabel X g i h) (cellLabel X g i h e)).card =
      (open Classical in
        Finset.univ.filter fun x => X.liftAncestor g i h x = X.liftAncestor g i h e.1).card := by
  classical
  let a := X.liftAncestor g i h
  let s := Finset.univ.filter (fun x => a x = a e.1)
  let ι : X.Grp i ↪ EdgeOf (X.Grp i) := ⟨fun x => (x, e.2), fun _ _ he =>
    congrArg Prod.fst he⟩
  have hf : fiber (cellLabel X g i h) (cellLabel X g i h e) = s.map ι := by
    ext f
    simp only [mem_fiber, cellLabel, Prod.mk.injEq, Finset.mem_map, s, Finset.mem_filter,
      Finset.mem_univ, true_and]
    change f.2 = e.2 ∧ a f.1 = a e.1 ↔ ∃ x, a x = a e.1 ∧ (x, e.2) = f
    exact ⟨fun he => ⟨f.1, he.2, Prod.ext rfl he.1.symm⟩,
      fun ⟨x, hx, he⟩ => he ▸ ⟨rfl, hx⟩⟩
  rw [hf, Finset.card_map]

private theorem avgMatrix_entry (X : TorusChain) (g : ℕ → StepGrid) (i h : ℕ)
    (e f : EdgeOf (X.Grp i)) :
    avgMatrix X g i h e f = (open Classical in
      if cellLabel X g i h f = cellLabel X g i h e then
        ((fiber (cellLabel X g i h) (cellLabel X g i h e)).card : ℝ)⁻¹ else 0) := by
  classical
  have he :
      (e.2 = f.2 ∧ X.liftAncestor g i h e.1 = X.liftAncestor g i h f.1) ↔
        cellLabel X g i h f = cellLabel X g i h e :=
    ⟨fun hk => Prod.ext hk.1.symm hk.2.symm, fun hk =>
      ⟨(congrArg Prod.fst hk).symm, (congrArg Prod.snd hk).symm⟩⟩
  simp only [avgMatrix, Matrix.of_apply, edge_fiber_card, he]

private theorem avgMatrix_act {Ω E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TorusChain) (g : ℕ → StepGrid) (i h : ℕ) (u : EdgeOf (X.Grp i) → Ω → E) :
    liftKernelAct (avgMatrix X g i h) u = average X g i h u := by
  classical
  funext e ω
  simp only [average, Function.comp_apply, mean, liftKernelAct, avgMatrix_entry,
    ite_smul, zero_smul, Finset.smul_sum]
  have hf : fiber (cellLabel X g i h) (cellLabel X g i h e) =
      Finset.univ.filter (fun f => cellLabel X g i h f = cellLabel X g i h e) := by
    ext f
    simp only [mem_fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hf, Finset.sum_filter]

private theorem liftBand_act {Ω E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TorusChain) (g : ℕ → StepGrid) (i k h : ℕ) (u : EdgeOf (X.Grp i) → Ω → E) :
    liftKernelAct (X.liftBand g i k h) u =
      if h < k then average X g i h u - average X g i (h + 1) u else average X g i h u := by
  have hband : X.liftBand g i k h =
      if h < k then avgMatrix X g i h - avgMatrix X g i (h + 1) else avgMatrix X g i h := rfl
  rw [hband]
  split_ifs
  · rw [← avgMatrix_act, ← avgMatrix_act]
    funext e ω
    simp only [liftKernelAct, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.sub_apply]
  · exact avgMatrix_act X g i h u

end

end LiftCellSquare

open LiftCellSquare in
theorem LiftCellSquare.proof : LiftCellSquare.Stmt := by
  intro φ L hφ hL g i k X hX Ω E _ _ _ μ p u hp hu
  have hLawful (h : ℕ) : (g (i + h)).IsLawful :=
    ordinaryGrid_isLawful φ (Nat.zero_lt_of_lt hL)
  have hstep (h : ℕ) (hh : h < k) :
      Bg.MixedNorm.squareNorm μ p (average X g i h u) ^ 2 ≤
        Bg.MixedNorm.squareNorm μ p (average X g i (h + 1) u) ^ 2 +
          (p - 1) * Bg.MixedNorm.squareNorm μ p (liftKernelAct (X.liftBand g i k h) u) ^ 2 := by
    rw [liftBand_act, ite_eq_left hh]
    unfold average
    rw [cellLabel_succ X g (hLawful h) (hX (i + h) (by omega))]
    exact nested_step μ p hp _ _ u hu
  let N := fun h => Bg.MixedNorm.squareNorm μ p (average X g i h u) ^ 2
  let D := fun h => Bg.MixedNorm.squareNorm μ p (liftKernelAct (X.liftBand g i k h) u) ^ 2
  have hsum (n : ℕ) (hn : n ≤ k) : N 0 ≤ N n + (p - 1) * ∑ h ∈ Finset.range n, D h := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        N 0 ≤ N n + (p - 1) * ∑ h ∈ Finset.range n, D h := ih (by omega)
        _ ≤ (N (n + 1) + (p - 1) * D n) + (p - 1) * ∑ h ∈ Finset.range n, D h :=
          add_le_add_left (hstep n (by omega)) _
        _ = _ := by rw [Finset.sum_range_succ, mul_add]; ring
  have h0 : N 0 = Bg.MixedNorm.squareNorm μ p u ^ 2 := by
    dsimp only [N]
    rw [average_zero]
  have hk : D k = N k := by
    dsimp only [D, N]
    rw [liftBand_act, ite_eq_right (lt_irrefl k)]
  change Bg.MixedNorm.squareNorm μ p u ^ 2 ≤ (p - 1) * ∑ h ∈ Finset.range (k + 1), D h
  rw [← h0, Finset.sum_range_succ, mul_add, hk]
  have hp₁ : 1 ≤ p - 1 := by linarith
  have hN : 0 ≤ N k := sq_nonneg _
  exact (hsum k le_rfl).trans
    ((add_le_add_left (le_mul_of_one_le_left hN hp₁) _).trans_eq (add_comm _ _))

end SigmaModel
