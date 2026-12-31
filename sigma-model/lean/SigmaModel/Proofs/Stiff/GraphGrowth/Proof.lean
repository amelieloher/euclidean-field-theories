module

public import SigmaModel.Statements.Stiff.Disk
import SigmaModel.Proofs.Stiff.GraphGrowth.Walks
import SigmaModel.Proofs.Stiff.GraphGrowth.SameGrid
import SigmaModel.Proofs.Stiff.GraphGrowth.CrossGrid
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Hist.WordCount.Lattice
import Mathlib.Tactic.FinCases

/-!
# `GluedGraphGrowth` (`u.clk.graph-growth`, P2:L2764–2770)

The graph formed from two fine grids by identifying matched sites keeps each grid embedded, is
connected, and has balls of quadratic size with a universal constant.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel

namespace GluedGraphGrowth

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}
  (P : RulePatchMap g.index id g'.index id m)

/-- The fine sites of the first grid which are identified with sites of the second. -/
private def common (_ : RulePatchMap g.index id g'.index id m) : Set g.X :=
  {x | g.index x ∈ neighbourhood A s ∧ g.index x ∈ neighbourhood A (3 * s / 4)}

open Classical in
private noncomputable def phi (x : g.X) : g'.X :=
  if h : g.index x ∈ neighbourhood A s then (P.fine ⟨x, h⟩).val else 0

private theorem phi_eq {x : g.X} (h : g.index x ∈ neighbourhood A s) :
    phi P x = (P.fine ⟨x, h⟩).val := by
  simp only [phi, dite_eq_left h]

private theorem phi_inj {x y : g.X} (hx : x ∈ common P) (hy : y ∈ common P)
    (h : phi P x = phi P y) : x = y := by
  rw [phi_eq P hx.1, phi_eq P hy.1] at h
  exact congrArg Subtype.val (P.fine.injective (Subtype.ext h))

open Classical in
/-- A representative of the class of an endpoint. -/
private noncomputable def normal : Endpoint g g' → g.X ⊕ g'.X
  | .inl (_, x) => .inl x
  | .inr (_, y) => if h : ∃ x, x ∈ common P ∧ phi P x = y then .inl h.choose else .inr y

private theorem normal_rel (a b : Endpoint g g') (h : glueRel P a b) :
    normal P a = normal P b := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨t, x, hx, rfl, rfl⟩
  · rfl
  · rfl
  · have hc : x.val ∈ common P := ⟨x.2, hx⟩
    have h : ∃ z, z ∈ common P ∧ phi P z = (P.fine x).val := ⟨x.val, hc, phi_eq P x.2⟩
    simp only [normal, dite_eq_left h]
    exact congrArg Sum.inl
      (phi_inj P hc h.choose_spec.1 ((phi_eq P x.2).trans h.choose_spec.2.symm))

/-- A function of endpoints which respects the gluing relation is a function on the graph. -/
private noncomputable def descend {β : Sort*} (f : Endpoint g g' → β)
    (hf : ∀ a b, glueRel P a b → f a = f b) : Glued P → β :=
  Quotient.lift f fun a b (h : Relation.EqvGen (glueRel P) a b) => by
    induction h with
    | rel a b h => exact hf a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem descend_glue {β : Sort*} (f : Endpoint g g' → β)
    (hf : ∀ a b, glueRel P a b → f a = f b) (a : Endpoint g g') :
    descend P f hf (Stiff.glue P a) = f a := rfl

private theorem glue_eq {a b : Endpoint g g'} (h : glueRel P a b) :
    Stiff.glue P a = Stiff.glue P b :=
  Quotient.sound (s := Relation.EqvGen.setoid (glueRel P)) (Relation.EqvGen.rel _ _ h)

private theorem glue_surj (v : Glued P) : ∃ u, Stiff.glue P u = v := Quotient.exists_rep v

private theorem glue_inl (t : Bool) (x : g.X) :
    Stiff.glue P (.inl (t, x)) = Stiff.glue P (.inl (false, x)) := by
  cases t
  · rfl
  · exact (glue_eq P (Or.inl ⟨x, rfl, rfl⟩)).symm

private theorem glue_inr (t : Bool) (x : g'.X) :
    Stiff.glue P (.inr (t, x)) = Stiff.glue P (.inr (false, x)) := by
  cases t
  · rfl
  · exact (glue_eq P (Or.inr (Or.inl ⟨x, rfl, rfl⟩))).symm

private theorem inl_inj : Function.Injective fun x => Stiff.glue P (.inl (false, x)) := by
  intro x y h
  exact Sum.inl_injective (congrArg (descend P (normal P) (normal_rel P)) h)

private theorem inr_inj : Function.Injective fun x => Stiff.glue P (.inr (false, x)) := by
  intro x y h
  have h' : normal P (.inr (false, x)) = normal P (.inr (false, y)) :=
    congrArg (descend P (normal P) (normal_rel P)) h
  simp only [normal] at h'
  split_ifs at h' with hx hy hy
  · rw [← hx.choose_spec.2, ← hy.choose_spec.2, Sum.inl_injective h']
  · exact Sum.inr_injective h'

private theorem meet (x : g.X) (y : g'.X) :
    Stiff.glue P (.inl (false, x)) = Stiff.glue P (.inr (false, y)) ↔
      x ∈ common P ∧ phi P x = y := by
  constructor
  · intro h
    have h' : normal P (.inl (false, x)) = normal P (.inr (false, y)) :=
      congrArg (descend P (normal P) (normal_rel P)) h
    simp only [normal] at h'
    split_ifs at h' with hy
    obtain rfl := Sum.inl_injective h'
    exact hy.choose_spec
  · rintro ⟨hx, rfl⟩
    rw [phi_eq P hx.1]
    exact glue_eq P (Or.inr (Or.inr ⟨false, ⟨x, hx.1⟩, hx.2, rfl, rfl⟩))

private theorem adj_cases (v w : Glued P) (h : (gluedGraph P).Adj v w) :
    (∃ x y, v = Stiff.glue P (.inl (false, x)) ∧ w = Stiff.glue P (.inl (false, y)) ∧
      siteDist x y ≤ 1) ∨
    ∃ x y, v = Stiff.glue P (.inr (false, x)) ∧ w = Stiff.glue P (.inr (false, y)) ∧
      siteDist x y ≤ 1 := by
  obtain ⟨_, u, u', rfl, rfl, h⟩ := h
  rcases u with ⟨a, x⟩ | ⟨a, x⟩ <;> rcases u' with ⟨b, y⟩ | ⟨b, y⟩ <;>
    simp only [fineAdj, or_self] at h
  · refine Or.inl ⟨x, y, glue_inl P a x, glue_inl P b y, ?_⟩
    rcases h with h | h
    · exact h.2.le
    · rw [Bg.PathGeometry.dist_comm]
      exact h.2.le
  · refine Or.inr ⟨x, y, glue_inr P a x, glue_inr P b y, ?_⟩
    rcases h with h | h
    · exact h.2.le
    · rw [Bg.PathGeometry.dist_comm]
      exact h.2.le

private theorem adj_inl {x y : g.X} (h : siteDist x y = 1) :
    (gluedGraph P).Adj (Stiff.glue P (.inl (false, x))) (Stiff.glue P (.inl (false, y))) := by
  refine ⟨fun he => ?_, .inl (false, x), .inl (false, y), rfl, rfl, Or.inl ⟨rfl, h⟩⟩
  rw [(Bg.PathGeometry.dist_zero_iff x y).mpr (inl_inj P he)] at h
  exact zero_ne_one h

private theorem adj_inr {x y : g'.X} (h : siteDist x y = 1) :
    (gluedGraph P).Adj (Stiff.glue P (.inr (false, x))) (Stiff.glue P (.inr (false, y))) := by
  refine ⟨fun he => ?_, .inr (false, x), .inr (false, y), rfl, rfl, Or.inl ⟨rfl, h⟩⟩
  rw [(Bg.PathGeometry.dist_zero_iff x y).mpr (inr_inj P he)] at h
  exact zero_ne_one h

/-- A map of a torus which sends neighbours to adjacent vertices has a connected image. -/
private theorem reach_torus {V : Type*} (G : SimpleGraph V) {a : ℕ} [NeZero a] (ha : 2 ≤ a)
    (f : Site a a → V) (hf : ∀ x y, siteDist x y = 1 → G.Adj (f x) (f y)) (x y : Site a a) :
    G.Reachable (f x) (f y) := by
  have h1 : (-1 : ZMod a).valMinAbs.natAbs = 1 := by
    rw [ZMod.natAbs_valMinAbs_neg, ← Nat.cast_one,
      ZMod.valMinAbs_natCast_of_le_half (by omega)]
    rfl
  have hstep : ∀ e : Site a a, e = (1, 0) ∨ e = (0, 1) → ∀ (z : Site a a) (n : ℕ),
      G.Reachable (f z) (f (z + n • e)) := by
    intro e he z n
    induction n with
    | zero => rw [zero_nsmul, add_zero]
    | succ n ih =>
      refine ih.trans (hf _ _ ?_).reachable
      rw [succ_nsmul, ← add_assoc]
      generalize z + n • e = w
      rcases he with rfl | rfl <;> simp [siteDist, h1]
  have e : y = x + (y.1 - x.1).val • ((1, 0) : Site a a) + (y.2 - x.2).val • (0, 1) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [e]
  exact (hstep _ (Or.inl rfl) x _).trans (hstep _ (Or.inr rfl) _ _)

private theorem two_le_fine {g : Grid} (hg : g.Legal) : 2 ≤ g.fine := by
  have := Nat.mul_le_mul hg.2.1 hg.1
  have := hg.2.2.1
  omega

private theorem connected (hg : g.Legal) (hg' : g'.Legal) (hA : A.Nonempty) :
    (gluedGraph P).Connected := by
  obtain ⟨Y, hY⟩ := hA
  obtain ⟨c, hc⟩ := exists_site hg Y
  have hmem : ∀ r, g.index c ∈ neighbourhood A r := fun r =>
    mem_near.mpr ⟨Y, hY, by simp [hc, siteDist]⟩
  have hcc : c ∈ common P := ⟨hmem _, hmem _⟩
  have h : ∀ v, (gluedGraph P).Reachable (Stiff.glue P (.inl (false, c))) v := by
    intro v
    obtain ⟨u, rfl⟩ := glue_surj P v
    rcases u with ⟨t, x⟩ | ⟨t, x⟩
    · rw [glue_inl P t x]
      exact reach_torus _ (two_le_fine hg) (fun x => Stiff.glue P (.inl (false, x)))
        (fun _ _ h => adj_inl P h) c x
    · rw [glue_inr P t x, (meet P c _).mpr ⟨hcc, rfl⟩]
      exact reach_torus _ (two_le_fine hg') (fun x => Stiff.glue P (.inr (false, x)))
        (fun _ _ h => adj_inr P h) (phi P c) x
  have : Nonempty (Glued P) := ⟨Stiff.glue P (.inl (false, c))⟩
  exact ⟨fun v w => (h v).symm.trans (h w)⟩

private theorem torus_ncard {a : ℕ} [NeZero a] (x : Site a a) (r : ℕ) :
    {y | siteDist x y ≤ r}.ncard ≤ (2 * r + 1) ^ 2 := by
  have e : {y | siteDist x y ≤ r} = ↑(Finset.univ.filter fun y => siteDist x y ≤ r) := by
    ext y
    simp
  rw [e, Set.ncard_coe_finset]
  exact HistoryWordCount.card_siteDist_le x r

private theorem finite_glued : Finite (Glued P) :=
  Finite.of_surjective (Stiff.glue P) (glue_surj P)

/-- Ball growth for two grids of very different sizes. -/
private theorem growth_cross (hg : g.Legal) (hg' : g'.Legal) (hLL : g.L = g'.L)
    (hP : P.GridOffsets) (hs : g.L ≤ s) (hm : m.sameGrid = false) (hfine : 4 * g.fine ≤ g'.fine)
    (z : Glued P) (l : ℕ) :
    {y | (gluedGraph P).edist z y ≤ l}.ncard ≤ 20000 * (1 + l) ^ 2 := by
  have := finite_glued P
  let S : Sheets (Glued P) g.X g'.X :=
    { G := gluedGraph P
      ι := fun x => Stiff.glue P (.inl (false, x))
      ι' := fun x => Stiff.glue P (.inr (false, x))
      C := common P
      φ := phi P
      d := siteDist
      d' := siteDist
      cover := fun v => by
        obtain ⟨u, rfl⟩ := glue_surj P v
        rcases u with ⟨t, x⟩ | ⟨t, x⟩
        · exact Or.inl ⟨x, glue_inl P t x⟩
        · exact Or.inr ⟨x, glue_inr P t x⟩
      ι_inj := inl_inj P
      ι'_inj := inr_inj P
      meet := meet P
      adj := adj_cases P
      d_self := fun a => (Bg.PathGeometry.dist_zero_iff a a).mpr rfl
      d_triangle := Bg.PathGeometry.dist_triangle
      d'_self := fun a => (Bg.PathGeometry.dist_zero_iff a a).mpr rfl
      d'_triangle := Bg.PathGeometry.dist_triangle }
  have haxis := cross_axis P hg hg' hLL hP hs hm hfine
  refine S.ncard_ball_le ?_ torus_ncard torus_ncard ?_ z l
  · intro c hc c' hc'
    change siteDist c c' ≤ siteDist (phi P c) (phi P c')
    rw [phi_eq P hc.1, phi_eq P hc'.1, siteDist_crd, siteDist_crd]
    exact Nat.add_le_add (haxis ⟨c, hc.1⟩ ⟨c', hc'.1⟩ 0).1 (haxis ⟨c, hc.1⟩ ⟨c', hc'.1⟩ 1).1
  · intro l K hKC hK
    change Set g.X at K
    obtain ⟨T, hT, hcov⟩ := cover l K hK
    refine ⟨T, hT, fun c hc => ?_⟩
    obtain ⟨e, he, heK, hclose⟩ := hcov c hc
    have heC : e ∈ common P := hKC heK
    have hcC : c ∈ common P := hKC hc
    have hsmall : ∀ j, (crd e j - crd c j).valMinAbs.natAbs ≤ 4 * l := by
      intro j
      refine (valMinAbs_le_of_cast (((crd e j).val : ℤ) - (crd c j).val) ?_).trans (hclose j)
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    refine ⟨e, he, ?_, ?_⟩
    · change siteDist e c ≤ 8 * l
      rw [siteDist_crd]
      have h0 := hsmall 0
      have h1 := hsmall 1
      omega
    · change siteDist (phi P e) (phi P c) ≤ 16 * l
      rw [phi_eq P heC.1, phi_eq P hcC.1, siteDist_crd]
      have h : ∀ j, (crd (P.fine ⟨e, heC.1⟩).val j -
          crd (P.fine ⟨c, hcC.1⟩).val j).valMinAbs.natAbs ≤
            2 * (((crd e j).val : ℤ) - (crd c j).val).natAbs :=
        fun j => (haxis ⟨e, heC.1⟩ ⟨c, hcC.1⟩ j).2
      have h0 := h 0
      have h1 := h 1
      have := hclose 0
      have := hclose 1
      omega

/-- Ball growth for a match within one grid. -/
private theorem growth_same {g : Grid} {A A' : Finset g.Y} {s : ℕ} {m : Match A A' s}
    (P : RulePatchMap g.index id g.index id m) (hg : g.Legal) (hP : P.GridOffsets)
    (hs : g.L ≤ s) (hm : m.sameGrid = true) (z : Glued P) (l : ℕ) :
    {y | (gluedGraph P).edist z y ≤ l}.ncard ≤ 20000 * (1 + l) ^ 2 := by
  have := finite_glued P
  obtain ⟨T, hT, himg⟩ := same_isometry P hg hP hs hm
  have hTinj : Function.Injective T := fun x y h => by
    have h0 := hT x y
    rw [h, (Bg.PathGeometry.dist_zero_iff (T y) (T y)).mpr rfl] at h0
    exact (Bg.PathGeometry.dist_zero_iff x y).mp h0.symm
  set e : g.X ≃ g.X := Equiv.ofBijective T hTinj.bijective_of_finite with he
  have heT : ∀ x, e x = T x := fun _ => rfl
  have hsymm : ∀ x y, siteDist (e.symm x) (e.symm y) = siteDist x y := by
    intro x y
    rw [← hT, ← heT, ← heT, e.apply_symm_apply, e.apply_symm_apply]
  let f : Endpoint g g → g.X := Sum.elim Prod.snd fun p => e.symm p.2
  have hf : ∀ a b, glueRel P a b → f a = f b := by
    rintro a b (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨t, x, _, rfl, rfl⟩)
    · rfl
    · rfl
    · change x.val = e.symm (P.fine x).val
      rw [himg, ← heT, e.symm_apply_apply]
  refine ncard_ball_le_of_proj (gluedGraph P) (descend P f hf) siteDist
    (fun a => (Bg.PathGeometry.dist_zero_iff a a).mpr rfl) Bg.PathGeometry.dist_triangle ?_
    (fun t x => if t then Stiff.glue P (.inr (false, e x))
      else Stiff.glue P (.inl (false, x))) ?_ torus_ncard z l
  · intro v w hvw
    rcases adj_cases P v w hvw with ⟨x, y, rfl, rfl, hd⟩ | ⟨x, y, rfl, rfl, hd⟩
    · exact hd
    · exact (hsymm x y).le.trans hd
  · intro v
    obtain ⟨u, rfl⟩ := glue_surj P v
    rcases u with ⟨t, x⟩ | ⟨t, x⟩
    · exact ⟨false, glue_inl P t x⟩
    · refine ⟨true, (glue_inr P t x).trans ?_⟩
      change Stiff.glue P (.inr (false, x)) = Stiff.glue P (.inr (false, e (e.symm x)))
      rw [e.apply_symm_apply]

/-- `u.clk.graph-growth`, P2:L2764–2770. -/
theorem proof : GluedGraphGrowth.Stmt := by
  refine ⟨20000, by norm_num, ?_⟩
  intro g g' hg hg' hLL A A' hA s hs m hsame hcross P hP
  refine ⟨fun t x y h => ?_, fun t x y h => ?_, connected P hg hg' hA, fun l z => ?_⟩
  · exact inl_inj P ((glue_inl P t x).symm.trans (h.trans (glue_inl P t y)))
  · exact inr_inj P ((glue_inr P t x).symm.trans (h.trans (glue_inr P t y)))
  change {y | (gluedGraph P).edist z y ≤ l}.ncard ≤ 20000 * (1 + l) ^ 2
  cases hm : m.sameGrid
  · exact growth_cross P hg hg' hLL hP hs hm (hcross hm).1 z l
  · obtain ⟨hfine, hcoarse⟩ := hsame hm
    have e : g' = g := by
      cases g
      cases g'
      simp_all
    subst e
    exact growth_same P hg hP hs hm z l

end GluedGraphGrowth

end SigmaModel
