module

public import SigmaModel.Proofs.Stiff.RegularMapDecay.Sum
public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Defs.Compact.Energy
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry

/-!
# The vertices of the finite map on a cut grid

For `RegularMapDecay` (P2:L2735–2736, L2728–2734). The tensor and area vertices of the actions
are families of local monomials centred at the block of their first site. The bounds on the
weighted coefficients do not depend on the side of the grid.
-/

public section

namespace SigmaModel.RegularMapDecay

open Finset SigmaModel.Compact SigmaModel.DriftMapFold

variable {d : ℕ}

namespace Field

variable {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] {F : Field d X Y}

/-- Two families of vertices make one family. -/
@[expose] def Family.add {A B : Type} [Fintype A] [Fintype B] {N M : ℝ} (V : F.Family A N)
    (W : F.Family B M) : F.Family (A ⊕ B) (N + M) where
  V := Sum.elim V.V W.V
  c := Sum.elim V.c W.c
  degree_le := by
    rintro (a | b)
    exacts [V.degree_le a, W.degree_le b]
  sum_le y := by
    have hV := V.sum_le y
    have hW := W.sum_le y
    rw [sum_filter] at hV hW ⊢
    rw [Fintype.sum_sum_type]
    exact add_le_add hV hW

/-- The same family with a larger bound. -/
@[expose] def Family.mono {A : Type} [Fintype A] {N M : ℝ} (V : F.Family A N) (h : N ≤ M) :
    F.Family A M :=
  ⟨V.V, V.c, V.degree_le, fun y => (V.sum_le y).trans h⟩

end Field

private theorem sum_block_le_card (g : Grid) (hg : g.Legal) (y : g.Y) {L : ℕ} (hL : g.L = L)
    (f : g.X → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, g.index x = y → f x ≤ M) :
    ∑ x with g.index x = y, f x ≤ ((L : ℝ) + 1) ^ 2 * M := by
  refine (sum_le_card_nsmul _ _ M fun x hx => hf x (mem_filter.mp hx).2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have h := CompactMinimumComparison.block_card_bound g hg y
  rw [hL] at h
  exact_mod_cast h

/-- The labelled vertex of a tensor. -/
private noncomputable def tensorVertex {m : ℕ} {X Y : Type} (T : DriftTensor d X m) (b : ℝ)
    (i : (Fin m → X) × (Fin m → Fin d)) : ActionMonomial d X Y :=
  ⟨m, fun j => (.inl (i.1 j), i.2 j), T i.1 (fun j => EuclideanSpace.single (i.2 j) 1) * b⟩

private noncomputable def areaTwo {X Y : Type} (a : X × Fin d) : ActionMonomial d X Y :=
  ⟨2, fun _ => (.inl a.1, a.2), -(1 / 2)⟩

private noncomputable def areaFour {X Y : Type} (a : X × Fin d × Fin d) :
    ActionMonomial d X Y :=
  ⟨4, fun j => (.inl a.1, if j.val < 2 then a.2.1 else a.2.2), -(1 / 4)⟩

private theorem tensorVertex_sum {m : ℕ} {X Y : Type} [Fintype X] (T : DriftTensor d X m)
    (b : ℝ) (u : X → Amb d) (v : Y → Amb d)
    (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, T I w = A w) :
    ∑ i : (Fin m → X) × (Fin m → Fin d), (tensorVertex T b i).eval u v = b * T.diag u := by
  rw [tensor_diag_eq_slot_sum T u hT, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [tensorVertex, ActionMonomial.eval, Sum.elim_inl]
  rw [mul_comm (T I _) b, mul_assoc]
  rfl

private theorem areaTwo_sum {X Y : Type} [Fintype X] (u : X → Amb d) (v : Y → Amb d) :
    ∑ i : X × Fin d, (areaTwo i).eval u v = -(∑ x, ‖u x‖ ^ 2) / 2 := by
  rw [area_quadratic_eq_slot_sum, Fintype.sum_prod_type]
  change (∑ x : X, ∑ j : Fin d, -(1 / 2) * ∏ _ : Fin 2, u x j) = _
  simp only [Fin.prod_univ_two, ← mul_sum]
  ring

private theorem areaFour_sum {X Y : Type} [Fintype X] (u : X → Amb d) (v : Y → Amb d) :
    ∑ i : X × Fin d × Fin d, (areaFour i).eval u v = -(∑ x, ‖u x‖ ^ 4) / 4 := by
  rw [area_quartic_eq_slot_sum]
  simp only [Fintype.sum_prod_type]
  change (∑ x, ∑ i, ∑ j, -(1 / 4) * ∏ k : Fin 4, u x (if k.val < 2 then i else j)) = _
  have h (x : X) (i j : Fin d) :
      (∏ k : Fin 4, u x (if k.val < 2 then i else j)) = (u x i * u x i) * (u x j * u x j) := by
    have h₀ : (0 : Fin 4).val < 2 := by decide
    have h₁ : (1 : Fin 4).val < 2 := by decide
    have h₂ : ¬ (2 : Fin 4).val < 2 := by decide
    have h₃ : ¬ (3 : Fin 4).val < 2 := by decide
    simp only [Fin.prod_univ_four, h₀, h₁, h₂, h₃, ite_true, ite_false]
    ring
  simp only [h, ← mul_sum]
  ring

/-- The two area vertices. -/
theorem area_families (d L : ℕ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (g : Grid), g.Legal → g.L = L →
      ∀ F : Field d g.X g.Y, F.cell = g.index →
        (∃ V : F.Family (g.X × Fin d) N, ∀ u v,
          ∑ a, (V.V a).eval u v = -(∑ x, ‖u x‖ ^ 2) / 2) ∧
        (∃ V : F.Family (g.X × Fin d × Fin d) N, ∀ u v,
          ∑ a, (V.V a).eval u v = -(∑ x, ‖u x‖ ^ 4) / 4) := by
  refine ⟨((L : ℝ) + 1) ^ 2 * ((d : ℝ) ^ 2 + d), by positivity, ?_⟩
  intro g hg hL F hcell
  have hzero (x : g.X) (A : ActionMonomial d g.X g.Y) (hA : ∀ i, (A.site i).1 = .inl x) :
      F.spread A (g.index x) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [hA i]
    change F.δ (F.cell x) (g.index x) = 0
    rw [hcell, F.δ_self]
  refine ⟨⟨⟨areaTwo, fun a => g.index a.1, fun _ => (by norm_num : 2 ≤ 6),
      fun y => ?_⟩, fun u v => areaTwo_sum u v⟩,
    ⟨⟨areaFour, fun a => g.index a.1, fun _ => (by norm_num : 4 ≤ 6),
      fun y => ?_⟩, fun u v => areaFour_sum u v⟩⟩
  · have hw (a : g.X × Fin d) : F.weight (areaTwo a) (g.index a.1) = 1 / 2 := by
      unfold Field.weight
      rw [hzero a.1 (areaTwo a) fun _ => rfl, mul_zero, Real.exp_zero, mul_one]
      change |(-(1 / 2) : ℝ)| = 1 / 2
      norm_num
    simp only [hw]
    rw [sum_filter, Fintype.sum_prod_type]
    have he (x : g.X) : (∑ _b : Fin d, if g.index x = y then (1 / 2 : ℝ) else 0) =
        if g.index x = y then (d : ℝ) / 2 else 0 := by
      split_ifs <;> simp [div_eq_mul_inv]
    simp only [he]
    rw [← sum_filter]
    refine (sum_block_le_card g hg y hL (fun _ => (d : ℝ) / 2) (M := (d : ℝ) / 2)
      (by positivity) fun _ _ => le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  · have hw (a : g.X × Fin d × Fin d) : F.weight (areaFour a) (g.index a.1) = 1 / 4 := by
      unfold Field.weight
      rw [hzero a.1 (areaFour a) fun _ => rfl, mul_zero, Real.exp_zero, mul_one]
      change |(-(1 / 4) : ℝ)| = 1 / 4
      norm_num
    simp only [hw]
    rw [sum_filter, Fintype.sum_prod_type]
    have he (x : g.X) : (∑ _b : Fin d × Fin d, if g.index x = y then (1 / 4 : ℝ) else 0) =
        if g.index x = y then (d : ℝ) ^ 2 / 4 else 0 := by
      split_ifs <;> simp [div_eq_mul_inv, pow_two]
    simp only [he]
    rw [← sum_filter]
    refine (sum_block_le_card g hg y hL (fun _ => (d : ℝ) ^ 2 / 4) (M := (d : ℝ) ^ 2 / 4)
      (by positivity) fun _ _ => le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith

/-- The block distance is at most the fine distance divided by the block side, plus two. -/
theorem coarse_dist_le (g : Grid) (hg : g.Legal) (x y : g.X) :
    (siteDist (g.index x) (g.index y) : ℝ) ≤ siteDist x y / g.L + 4 + 4 := by
  have hL : (2 : ℝ) ≤ g.L := by exact_mod_cast hg.2.1
  have hL0 : (0 : ℝ) < g.L := by linarith
  have h : (g.L : ℝ) * siteDist (g.index x) (g.index y) ≤ siteDist x y + 4 * (g.L + 1) := by
    exact_mod_cast CompactMinimumComparison.coarse_dist_le_fine g hg x y
  rw [add_assoc, ← sub_le_iff_le_add, le_div_iff₀ hL0]
  nlinarith

/-- A sum over `k + 1` sites, the first in a set, of products of factors which join each other
site to the first one. -/
private theorem sum_star_le {Z : Type*} [Fintype Z] (k : ℕ) (f : Z → Z → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) {M : ℝ} (hM : ∀ x, ∑ y, f x y ≤ M) (p : Z → Prop)
    [DecidablePred p] :
    ∑ x : Fin (k + 1) → Z with p (x 0), ∏ j : Fin k, f (x 0) (x j.succ) ≤
      ∑ z with p z, M ^ k := by
  classical
  rw [sum_filter, ← (Fin.consEquiv fun _ : Fin (k + 1) => Z).sum_comp, Fintype.sum_prod_type,
    sum_filter]
  refine sum_le_sum fun z _ => ?_
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  split_ifs
  · have h := (Fintype.prod_sum (fun (_ : Fin k) y => f z y)).symm
    rw [h, prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun y _ => hf z y) (hM z) k
  · simp

/-- The tensor vertices: a tensor with decay at rate `csp` in the fine diameter, where `csp` is
at least `8 / L`. -/
theorem tensor_family (d L k : ℕ) (hk : k + 1 ≤ 6) {csp KT b : ℝ} (hcsp : 0 < csp)
    (hKT : 0 ≤ KT) (hscale : 8 ≤ (L : ℝ) * csp) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (g : Grid), g.Legal → g.L = L →
      ∀ F : Field d g.X g.Y, F.cell = g.index →
      (∀ y z, F.δ y z = siteDist y z) → F.s ≤ 1 / 1000 →
      ∀ T : DriftTensor d g.X (k + 1),
      (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Amb d) ℝ,
        ∀ w, T I w = A w) →
      (∀ (I : Fin (k + 1) → g.X) (w : Fin (k + 1) → Amb d), (∀ j, ‖w j‖ ≤ 1) →
        |T I w| ≤ KT * Real.exp (-csp * diameter I)) →
      ∃ V : F.Family ((Fin (k + 1) → g.X) × (Fin (k + 1) → Fin d)) N, ∀ u v,
        ∑ a, (V.V a).eval u v = b * T.diag u := by
  obtain ⟨M, hM, hmass⟩ := CompactQuartic.exp_mass (a := csp / 12) (by positivity)
  set K₀ : ℝ := KT * |b| * Real.exp 2 with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨((d : ℝ) ^ (k + 1)) * (((L : ℝ) + 1) ^ 2 * (K₀ * M ^ k)), by positivity, ?_⟩
  intro g hg hL F hcell hδ hs T hT hbound
  have hL0 : (0 : ℝ) < L := by
    have h := hg.2.1
    exact_mod_cast (show 0 < L by omega)
  refine ⟨⟨tensorVertex T b, fun a => g.index (a.1 0), fun _ => hk, fun y => ?_⟩,
    fun u v => tensorVertex_sum T b u v hT⟩
  have hw (a : (Fin (k + 1) → g.X) × (Fin (k + 1) → Fin d)) :
      F.weight (tensorVertex T b a) (g.index (a.1 0)) ≤
        K₀ * ∏ j : Fin k, Real.exp (-(csp / 12) * siteDist (a.1 0) (a.1 j.succ)) := by
    set D : ℝ := ((diameter a.1 : ℕ) : ℝ) with hD
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hfar (i : Fin (k + 1)) : (siteDist (a.1 i) (a.1 0) : ℝ) ≤ D := by
      rw [hD, Nat.cast_le]
      exact CompactQuartic.dist_le_diameter a.1 i 0
    have hspread : F.spread (tensorVertex T b a) (g.index (a.1 0)) ≤ 6 * (D / L) + 48 := by
      have hterm (i : Fin (k + 1)) :
          F.δ (F.cell (a.1 i)) (g.index (a.1 0)) ≤ D / L + 8 := by
        rw [hcell, hδ]
        refine (coarse_dist_le g hg (a.1 i) (a.1 0)).trans ?_
        rw [hL, add_assoc]
        have h := div_le_div_of_nonneg_right (hfar i) hL0.le
        linarith
      change ∑ i : Fin (k + 1), F.δ (F.cell (a.1 i)) (g.index (a.1 0)) ≤ _
      refine (sum_le_sum fun i _ => hterm i).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h₁ : ((k + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hk
      have h₂ : 0 ≤ D / L + 8 := by positivity
      exact (mul_le_mul_of_nonneg_right h₁ h₂).trans_eq (by ring)
    have hsum : ∑ j : Fin k, (siteDist (a.1 0) (a.1 j.succ) : ℝ) ≤ 5 * D := by
      have h (j : Fin k) : (siteDist (a.1 0) (a.1 j.succ) : ℝ) ≤ D := by
        rw [hD, Nat.cast_le]
        exact CompactQuartic.dist_le_diameter a.1 0 j.succ
      refine (sum_le_sum fun j _ => h j).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 5 by omega)) hD0
    have hexp : -csp * D + 13 * F.s * F.spread (tensorVertex T b a) (g.index (a.1 0)) ≤
        2 + ∑ j : Fin k, -(csp / 12) * siteDist (a.1 0) (a.1 j.succ) := by
      have hDL : 0 ≤ D / L := div_nonneg hD0 hL0.le
      have h₁ : 13 * F.s * F.spread (tensorVertex T b a) (g.index (a.1 0)) ≤
          13 * (1 / 1000) * (6 * (D / L) + 48) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hspread
          (F.spread_nonneg _ _) (by norm_num)
      have h₂ : 8 * (D / L) ≤ csp * D := by
        rw [← mul_div_assoc, div_le_iff₀ hL0]
        nlinarith [mul_le_mul_of_nonneg_right hscale hD0]
      rw [← mul_sum]
      have h₃ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ csp / 12 by positivity)
      have h₄ : 0 ≤ csp * D := mul_nonneg hcsp.le hD0
      linarith
    have hentry : |T a.1 (fun j => EuclideanSpace.single (a.2 j) 1)| ≤
        KT * Real.exp (-csp * D) :=
      hbound _ _ fun j => by rw [PiLp.norm_single, norm_one]
    unfold Field.weight
    change |T a.1 (fun j => EuclideanSpace.single (a.2 j) 1) * b| *
      Real.exp (13 * F.s * F.spread (tensorVertex T b a) (g.index (a.1 0))) ≤ _
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hentry (abs_nonneg b))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_sum, hK₀, mul_assoc (KT * |b|), ← Real.exp_add]
    refine le_of_eq_of_le (b := KT * |b| * Real.exp
      (-csp * D + 13 * F.s * F.spread (tensorVertex T b a) (g.index (a.1 0)))) ?_
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))
    rw [Real.exp_add]
    ring
  refine (sum_le_sum fun a _ => hw a).trans ?_
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [sum_ite_irrel, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_zero]
  rw [← sum_filter, ← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hstar := sum_star_le (Z := g.X) k (fun x y => Real.exp (-(csp / 12) * siteDist x y))
    (fun _ _ => (Real.exp_pos _).le) (M := M) (fun x => hmass g.fine x)
    (fun x => g.index x = y)
  refine (mul_le_mul_of_nonneg_left (hstar.trans (sum_block_le_card g hg y hL
    (fun _ => M ^ k) (pow_nonneg hM.le _) fun _ _ => le_rfl)) hK₀0).trans_eq ?_
  ring

end SigmaModel.RegularMapDecay
