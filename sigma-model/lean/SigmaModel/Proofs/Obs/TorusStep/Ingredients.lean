module

public import SigmaModel.Proofs.Obs.TorusStep.Periodisation
public import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# Periodic kernels of the observation step (L780-L782, L932-L946, L1011)

Absolute row and column bounds suffice for the algebraic identities. Forward differences and the
block average have these bounds by finite support.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ObsTorus

open ObsFold

def gridMap (g : StepGrid) : Lattice →+ Lattice where
  toFun x := g.mat *ᵥ x
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

theorem gridMap_injective {g : StepGrid} (hg : g.IsLawful) :
    Function.Injective (gridMap g) := by
  intro x y h
  change g.mat *ᵥ x = g.mat *ᵥ y at h
  have hz : g.mat *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  have hnorm := norm_mat hg (x - y)
  rw [hz, show euclNorm 0 = 0 by simp [euclNorm]] at hnorm
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hd : euclNorm (x - y) = 0 := (mul_eq_zero.mp hnorm.symm).resolve_left hside.ne'
  ext i
  have hc := coord_abs_le (x - y) i
  rw [hd, abs_nonpos_iff, Int.cast_eq_zero] at hc
  exact sub_eq_zero.mp hc

def coarseSites {G' : Type} [AddCommGroup G'] (T' : Periods G') :
    PeriodQuotient T'.proj.ker Lattice G' :=
  .sites T' T'.proj.ker.subtype
    (fun _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩) Subtype.val_injective

def fineSites {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {g : StepGrid}
    (T : Periods G) (T' : Periods G') (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') :
    PeriodQuotient T'.proj.ker Lattice G :=
  .sites T ((gridMap g).comp T'.proj.ker.subtype)
    (fun x => (hT x).trans ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩,
      by rintro ⟨y, rfl⟩; exact ⟨y, y.property, rfl⟩⟩)
    ((gridMap_injective hg).comp Subtype.val_injective)

namespace PeriodQuotient

abbrev edges {Γ G : Type} [AddGroup Γ] (P : PeriodQuotient Γ Lattice G) :=
  P.rightTag (Fin 2)

abbrev rows {Γ G : Type} [AddGroup Γ] (P : PeriodQuotient Γ Lattice G) :=
  P.edges.leftTag (Fin 2)

end PeriodQuotient

private theorem finite_abs {X : Type} (f : X → ℝ) (S : Finset X) (m : ℝ) (k : ℕ)
    (hm : 0 ≤ m) (hk : S.card ≤ k) (hs : ∀ x ∉ S, f x = 0) (hb : ∀ x, ‖f x‖ ≤ m) :
    Summable (fun x => ‖f x‖) ∧ (∑' x, ‖f x‖) ≤ (k : ℝ) * m := by
  have ho (x : X) (hx : x ∉ S) : ‖f x‖ = 0 := by rw [hs x hx, norm_zero]
  refine ⟨summable_of_ne_finset_zero ho, ?_⟩
  rw [tsum_eq_sum ho]
  exact (Finset.sum_le_card_nsmul _ _ _ fun x _ => hb x).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hm)

theorem grad_abs : AbsBound (gradKer unitStep) := by
  classical
  have hb (e : EdgeOf Lattice) (x : Lattice) : ‖gradKer unitStep e x‖ ≤ 1 := by
    unfold gradKer
    split_ifs <;> norm_num
  refine ⟨2, 4, by norm_num, by norm_num, ?_, ?_⟩
  · intro e
    simp only [zero_mul, Real.exp_zero, one_mul]
    have h := finite_abs (gradKer unitStep e) {e.1, e.1 + unitStep e.2} 1 2
      (by norm_num) Finset.card_le_two (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [gradKer, hx.1, hx.2]) (hb e)
    norm_num at h
    exact h
  · intro x
    simp only [zero_mul, Real.exp_zero, one_mul]
    let F (i : Fin 2) := ({(x, i), (x - unitStep i, i)} : Finset (EdgeOf Lattice))
    have hc (i : Fin 2) : (F i).card ≤ 2 := Finset.card_le_two
    let S := F 0 ∪ F 1
    have hcard : S.card ≤ 4 := by
      apply (Finset.card_union_le _ _).trans
      have := hc 0
      have := hc 1
      omega
    have hs (e : EdgeOf Lattice) (he : e ∉ S) : gradKer unitStep e x = 0 := by
      have he' : e ∉ F e.2 := by
        intro hh
        have hm : e ∈ S := by
          rcases e with ⟨z, i⟩
          fin_cases i
          · exact Finset.mem_union_left _ hh
          · exact Finset.mem_union_right _ hh
        exact he hm
      rcases e with ⟨z, i⟩
      simp only [F, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true,
        not_or] at he'
      have h₀ : x ≠ z := Ne.symm he'.1
      have h₁ : x ≠ z + unitStep i := fun h => he'.2 (eq_sub_of_add_eq h.symm)
      simp [gradKer, h₀, h₁]
    simpa using finite_abs (fun e => gradKer unitStep e x) S 1 4
      (by norm_num) hcard hs (fun e => hb e x)

theorem avg_abs_lawful {g : StepGrid} (hg : g.IsLawful) : AbsBound g.avg := by
  have hb (k : Lattice) (hk : k ∉ g.block) : g.weight k = 0 := by
    have hi : g.index k ≠ 0 := fun hz => hk ((ObsGrid.mem_block_iff_index hg k).mpr hz)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]
  have hs : Summable (fun x => ‖g.weight x‖) :=
    summable_of_ne_finset_zero (s := g.block) fun k hk => by rw [hb k hk, norm_zero]
  let r := ∑' x, ‖g.weight x‖
  have hr : 0 ≤ r := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨r, r, hr, hr, ?_, ?_⟩
  · intro Y
    let e : Lattice ≃ Lattice := Equiv.subRight (g.mat *ᵥ Y)
    simpa only [zero_mul, Real.exp_zero, one_mul, StepGrid.avg, Function.comp_def, e,
      Equiv.subRight_apply] using
      And.intro (e.summable_iff.mpr hs) (e.tsum_eq (fun x => ‖g.weight x‖)).le
  · intro x
    have ho (Y : Lattice) (hY : Y ≠ g.index x) : ‖g.avg Y x‖ = 0 := by
      rw [avg_eq_zero_of_index_ne hg hY.symm, norm_zero]
    simp only [zero_mul, Real.exp_zero, one_mul]
    refine ⟨summable_of_ne_finset_zero (s := {g.index x}) (by simpa using ho), ?_⟩
    rw [tsum_eq_single (g.index x) ho]
    exact hs.le_tsum _ (fun y _ => norm_nonneg (g.weight y))

theorem abs_sum_rows {X Y Z : Type} {K : X ⊕ Y → Z → ℝ}
    (h₁ : AbsBound (fun x z => K (Sum.inl x) z))
    (h₂ : AbsBound (fun y z => K (Sum.inr y) z)) : AbsBound K := by
  obtain ⟨r, c, hr, hc, h₁⟩ := h₁
  obtain ⟨s, d, hs, hd, h₂⟩ := h₂
  refine ⟨max r s, c + d, hr.trans (le_max_left _ _), add_nonneg hc hd, ?_, ?_⟩
  · intro x
    cases x with
    | inl x => exact ⟨(h₁.1 x).1, (h₁.1 x).2.trans (le_max_left _ _)⟩
    | inr x => exact ⟨(h₂.1 x).1, (h₂.1 x).2.trans (le_max_right _ _)⟩
  · intro z
    let f (x : X ⊕ Y) := Real.exp (0 * 0) * ‖K x z‖
    change Summable f ∧ (∑' x, f x) ≤ c + d
    have ha : Summable (f ∘ Sum.inl) := (h₁.2 z).1
    have hb : Summable (f ∘ Sum.inr) := (h₂.2 z).1
    exact ⟨ha.sum f hb, (ha.tsum_sum hb).le.trans (add_le_add (h₁.2 z).2 (h₂.2 z).2)⟩

private theorem abs_finite_tags {I X Y : Type} [Fintype I] {K : I × X → Y → ℝ}
    (h : ∀ i, AbsBound (fun x y => K (i, x) y)) : AbsBound K := by
  choose r c hr hc hb using h
  let r' := ∑ i, r i
  let c' := ∑ i, c i
  refine ⟨r', c', Finset.sum_nonneg (fun i _ => hr i),
    Finset.sum_nonneg (fun i _ => hc i), ?_, ?_⟩
  · rintro ⟨i, x⟩
    exact ⟨((hb i).1 x).1, (((hb i).1 x).2).trans
      (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i))⟩
  · intro y
    let f (p : I × X) := Real.exp (0 * 0) * ‖K p y‖
    have hf : Summable f := (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
      ⟨fun i => ((hb i).2 y).1, Summable.of_finite⟩
    refine ⟨hf, ?_⟩
    change (∑' p, f p) ≤ c'
    rw [hf.tsum_prod, tsum_fintype]
    exact Finset.sum_le_sum fun i _ => ((hb i).2 y).2

private theorem abs_scale {X Y : Type} {A : X → Y → ℝ} (hA : AbsBound A) (t : ℝ) :
    AbsBound (fun x y => t * A x y) := by
  obtain ⟨r, c, hr, hc, hb⟩ := hA
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hb
  refine ⟨‖t‖ * r, ‖t‖ * c, by positivity, by positivity, ?_, ?_⟩
  · intro x
    simp only [zero_mul, Real.exp_zero, one_mul, norm_mul]
    exact ⟨(hb.1 x).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hb.1 x).2 (norm_nonneg _)⟩
  · intro y
    simp only [zero_mul, Real.exp_zero, one_mul, norm_mul]
    exact ⟨(hb.2 y).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hb.2 y).2 (norm_nonneg _)⟩

theorem row_abs (c₀ : ℝ) {E : EdgeOf Lattice → EdgeOf Lattice → ℝ} (h : AbsBound E) :
    AbsBound (rowKer unitStep c₀ E) := by
  apply abs_finite_tags
  intro i
  by_cases hi : i = 0
  · simpa only [rowKer, hi, ite_true] using abs_scale grad_abs (√c₀)
  · simpa only [rowKer, hi, ite_false] using (h.mul grad_abs).2

variable {Γ G : Type} [AddGroup Γ] [AddCommGroup G]

omit [AddCommGroup G] in
theorem grad_invariant (P : PeriodQuotient Γ Lattice G) (s : Γ →+ Lattice)
    (h : ∀ a x, P.shift a x = s a + x) :
    P.edges.Invariant P (gradKer unitStep) := by
  intro a e x
  change gradKer unitStep (P.shift a e.1, e.2) (P.shift a x) = _
  simp [gradKer, h, add_assoc]
  split_ifs <;> rfl

omit [AddCommGroup G] in
theorem row_invariant (P : PeriodQuotient Γ Lattice G) {c₀ : ℝ}
    {E : EdgeOf Lattice → EdgeOf Lattice → ℝ} (hE : P.edges.Invariant P.edges E)
    (hgrad : P.edges.Invariant P (gradKer unitStep)) :
    P.rows.Invariant P (rowKer unitStep c₀ E) := by
  intro a r x
  change (if r.1 = 0 then √c₀ * gradKer unitStep (P.edges.shift a r.2) (P.shift a x)
    else kerMul E (gradKer unitStep) (P.edges.shift a r.2) (P.shift a x)) = _
  rw [hgrad, hE.mul hgrad]
  rfl

theorem fold_grad (P : PeriodQuotient Γ Lattice G) (T : Periods G)
    (hp : P.proj = T.proj) : P.edges.fold P (gradKer unitStep) = gradKer T.step := by
  classical
  funext e x
  have hs (u : Lattice) : Summable
      (fun z : {z // P.proj z = x} => if z.val = u then (1 : ℝ) else 0) := by
    have h : Summable (fun z : Lattice => if z = u then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {u}) (fun z hz => ite_eq_right (by simpa using hz))
    exact h.subtype _
  let u := P.lift e.1
  change (∑' z : {z // P.proj z = x}, gradKer unitStep (u, e.2) z.val) = _
  have he (z : {z // P.proj z = x}) :
      gradKer unitStep (u, e.2) z.val =
        (if z.val = u + unitStep e.2 then 1 else 0) - if z.val = u then 1 else 0 := by
    by_cases h₁ : z.val = u + unitStep e.2 <;> by_cases h₂ : z.val = u <;>
      simp [gradKer, h₁, h₂]
  simp only [he]
  rw [(hs _).tsum_sub (hs _), PeriodQuotient.sum_point, PeriodQuotient.sum_point]
  have hu : P.proj u = e.1 := P.proj_lift _
  rw [hp] at hu ⊢
  simp [gradKer, Periods.step, map_add, hu]
  by_cases hx : x = e.1 + T.proj (unitStep e.2) <;> simp [hx]

theorem fold_row (P : PeriodQuotient Γ Lattice G) (T : Periods G) (hp : P.proj = T.proj)
    (c₀ : ℝ) {E : EdgeOf Lattice → EdgeOf Lattice → ℝ} (hE : AbsBound E)
    (hgrad : P.edges.Invariant P (gradKer unitStep)) :
    P.rows.fold P (rowKer unitStep c₀ E) = rowKer T.step c₀ (P.edges.fold P.edges E) := by
  funext r x
  have hf := P.edges.fold_mul P.edges P hE grad_abs hgrad
  rw [fold_grad P T hp] at hf
  have hg := congrFun (congrFun (fold_grad P T hp) r.2) x
  by_cases hi : r.1 = 0
  · simpa only [rowKer, hi, ite_true, PeriodQuotient.fold, foldKernel,
      PeriodQuotient.rows, PeriodQuotient.leftTag, Prod.map_fst, Prod.map_snd, id_eq,
      tsum_mul_left] using congrArg (√c₀ * ·) hg
  · simpa only [rowKer, hi, ite_false, PeriodQuotient.fold, foldKernel,
      PeriodQuotient.rows, PeriodQuotient.leftTag, Prod.map_fst, Prod.map_snd, id_eq]
      using congrFun (congrFun hf r.2) x

end SigmaModel.ObsTorus
