module

public import SigmaModel.Proofs.Drift.TorusMatch.Truncation
import all SigmaModel.Proofs.Drift.TorusMatch.Truncation
public import SigmaModel.Proofs.Step.LowExpansion.FieldTaylor
import all SigmaModel.Proofs.Step.LowExpansion.ShortStencils
import all SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Step.LowExpansion.FieldStencils
import SigmaModel.Proofs.Step.LowExpansion.OriginSupports
public import SigmaModel.Proofs.Step.LowExpansion.NumeratorTaylor
public import SigmaModel.Proofs.Step.LowExpansion.FieldOrders
public import SigmaModel.Proofs.Drift.TorusMatch.PolynomialCut
import all SigmaModel.Proofs.Drift.TorusMatch.PolynomialCut

/-!
# Finite stencils for the truncated formal step, L2231–L2241

The distance cuts leave finite rows and transpose rows. The resulting
precision and sample paths use finite stencils, so the ordinary Taylor
realization of the formal coefficients applies. Adapted from
Step/LowExpansion/FieldStencils.lean in sigma-model.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical StepSymmetry LowExpansionAux
open scoped Matrix

private theorem cut_rows {A B T : Type} [Finite T] (K : A → B → ℝ)
    (p : A → Lattice) (q : B → Lattice) (tag : B → T)
    (hinj : Function.Injective fun b => (q b, tag b)) (R : ℝ) :
    FiniteKernelRows (fun a b => if Periods.plane.dist (p a) (q b) ≤ R then K a b else 0) := by
  have he (a : A) (b : B) : Periods.plane.dist (p a) (q b) ≤ R ↔
      placeDist (p a) (q b) ≤ R/2 := by
    rw [plane_dist, placeDist, ← ObsTorus.euclNorm_neg (p a - q b), neg_sub]
    constructor <;> intro H <;> linarith
  simp_rw [he]
  exact finite_cut_rows K p q tag hinj (R/2)

private theorem cut_cols {A B T : Type} [Finite T] (K : A → B → ℝ)
    (p : A → Lattice) (q : B → Lattice) (tag : A → T)
    (hinj : Function.Injective fun a => (p a, tag a)) (R : ℝ) :
    FiniteKernelRows (kerT
      (fun a b => if Periods.plane.dist (p a) (q b) ≤ R then K a b else 0)) := by
  have he (a : A) (b : B) : Periods.plane.dist (p a) (q b) ≤ R ↔
      placeDist (p a) (q b) ≤ R/2 := by
    rw [plane_dist, placeDist, ← ObsTorus.euclNorm_neg (p a - q b), neg_sub]
    constructor <;> intro H <;> linarith
  simp_rw [he]
  exact finite_cut_cols K p q tag hinj (R/2)

private theorem site_tag_inj : Function.Injective fun x : Lattice => (x, ()) :=
  fun _ _ e => congrArg Prod.fst e

private theorem site_block_inj {g : StepGrid} (hg : g.IsLawful) :
    Function.Injective (fun x : Lattice => g.mat *ᵥ x) :=
  Matrix.mulVec_injective_of_det_ne_zero (FreeStep.grid_det_ne hg)

private theorem edge_tag_base_inj : Function.Injective
    (fun e : EdgeOf Lattice => (e.1,e.2)) := fun _ _ h => h

private theorem block_edge_inj {g : StepGrid} (hg : g.IsLawful) :
    Function.Injective (fun e : EdgeOf Lattice => (g.mat *ᵥ e.1,e.2)) := by
  intro e f h
  change (g.mat *ᵥ e.1, e.2) = (g.mat *ᵥ f.1, f.2) at h
  have he := Prod.mk.inj h
  exact Prod.ext (site_block_inj hg he.1) he.2

private theorem finite_root_cuts (g : StepGrid) (hg : g.IsLawful)
    (O : StepOps Lattice Lattice) (R : ℝ) :
    CutStencilData (cutOps g Periods.plane Periods.plane O R) := by
  let p : RowOf Lattice ⊕ Lattice → Lattice := Sum.elim rowSite (fun x => g.mat *ᵥ x)
  let q : RowOf Lattice ⊕ Lattice → Lattice := Sum.elim rowSite id
  let b : RowOf Lattice → Lattice := fun r => g.mat *ᵥ rowSite r
  let rt : RowOf Lattice → Fin 2 × Fin 2 := fun r => (r.1,r.2.2)
  let st : RowOf Lattice ⊕ Lattice → (Fin 2 × Fin 2) ⊕ Unit :=
    Sum.elim (fun r => Sum.inl (rt r)) (fun _ => Sum.inr ())
  have hrow : Function.Injective fun r => (rowSite r, rt r) :=
    row_tag_inj edge_tag_base_inj
  have hb : Function.Injective fun r => (b r, rt r) :=
    row_tag_inj (block_edge_inj hg)
  have hp : Function.Injective fun r => (p r, st r) :=
    sum_tag_inj edge_tag_base_inj (site_block_inj hg)
  have hq : Function.Injective fun r => (q r, st r) :=
    sum_tag_inj edge_tag_base_inj Function.injective_id
  refine ⟨cut_rows O.root Prod.fst Prod.fst Prod.snd edge_tag_base_inj R,
    cut_cols O.root Prod.fst Prod.fst Prod.snd edge_tag_base_inj R,
    cut_rows O.root' Prod.fst Prod.fst Prod.snd edge_tag_base_inj R,
    cut_cols O.root' Prod.fst Prod.fst Prod.snd edge_tag_base_inj R, ?_, ?_, ?_, ?_⟩
  · have he : Periods.plane.blockBase g Periods.plane = fun x => g.mat *ᵥ x :=
      funext (base_apply g)
    simpa only [cutOps, he, p, b] using cut_rows O.isoM p b rt hb R
  · have he : Periods.plane.blockBase g Periods.plane = fun x => g.mat *ᵥ x :=
      funext (base_apply g)
    simpa only [cutOps, he, p, b] using cut_cols O.isoM p b st hp R
  · exact cut_rows O.isoN q rowSite rt hrow R
  · exact cut_cols O.isoN q rowSite st hq R

private theorem field_stencils {I : FormalInput Lattice Lattice}
    (hcut : CutStencilData I.ops) (hcov : FiniteKernelRows I.ops.cov)
    (hAvg : FiniteKernelRows I.ops.avg ∧ FiniteKernelRows (kerT I.ops.avg)) :
    FiniteFieldStencils I := by
  have hrow : FiniteKernelRows I.rows ∧ FiniteKernelRows (kerT I.rows) :=
    row_stencils _ _ _ hcut.root hcut.rootT
  have hrow' : FiniteKernelRows I.rows' ∧ FiniteKernelRows (kerT I.rows') :=
    row_stencils _ _ _ hcut.root' hcut.root'T
  have hFull : FiniteKernelRows I.full := by
    intro r
    unfold SigmaModel.FormalInput.full
    cases r with
    | inl r => exact hrow.1 r
    | inr r => exact hAvg.1.neg r
  have hFullT : FiniteKernelRows (kerT I.full) := hrow.2.sum_column hAvg.2.neg
  have hp : FiniteKernelRows I.prec := (hrow.2.mul hrow.1).add (hAvg.2.mul hAvg.1)
  have hsym : kerT I.prec = I.prec := by
    funext x y
    unfold kerT SigmaModel.FormalInput.prec StepOps.gram kerMul
    congr 1 <;> exact tsum_congr fun _ => mul_comm _ _
  exact ⟨hrow.1, hrow'.1, hFull, hFullT, hcov, hcut.isoM, hcut.isoMT,
    hcut.isoN, hcut.isoNT, hAvg.1, hp, hsym ▸ hp⟩

/-- All field operations in the truncated plane input have finite rows. -/
theorem cut_field_stencils (g : StepGrid) (hg : g.IsLawful)
    (O : StepOps Lattice Lattice) (n : ℕ) (c₀ : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (R : ℝ) :
    FiniteFieldStencils
      (⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O R,
        c₀,sym,a⟩ : FormalInput Lattice Lattice) := by
  let I : FormalInput Lattice Lattice :=
    ⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O R,c₀,sym,a⟩
  have hc : FiniteKernelRows I.ops.cov :=
    cut_rows O.cov id id (fun _ => ()) site_tag_inj R
  have htag : Function.Injective (fun x : Lattice => (g.mat *ᵥ x, ())) :=
    fun x y h => site_block_inj hg (congrArg Prod.fst h)
  have he : Periods.plane.blockBase g Periods.plane = fun x => g.mat *ᵥ x :=
    funext (base_apply g)
  have hAvg : FiniteKernelRows I.ops.avg ∧ FiniteKernelRows (kerT I.ops.avg) := by
    refine ⟨?_,?_⟩
    · simpa only [I, cutOps, he, id_eq] using
        cut_rows O.avg (fun x => g.mat *ᵥ x) id (fun _ => ()) site_tag_inj R
    · simpa only [I, cutOps, he, id_eq] using
        cut_cols O.avg (fun x => g.mat *ᵥ x) id (fun _ => ()) htag R
  exact field_stencils (finite_root_cuts g hg O R) hc hAvg

/-- The kinetic rows of a cut input kill constants. -/
theorem cut_field_mass (g : StepGrid) (hg : g.IsLawful)
    (O : StepOps Lattice Lattice) (n : ℕ) (c₀ : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (R : ℝ) :
    let I : FormalInput Lattice Lattice :=
      ⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O R,c₀,sym,a⟩
    I.AvgOne → LowExpansionAux.FormalInput.FieldMass I := by
  let I : FormalInput Lattice Lattice :=
    ⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O R,c₀,sym,a⟩
  change I.AvgOne → LowExpansionAux.FormalInput.FieldMass I
  intro hOne
  have hcut := finite_root_cuts g hg O R
  exact ⟨rowKer_sum _ _ _ hcut.root, rowKer_sum _ _ _ hcut.root', hOne⟩

/-- The origin weights and cutoff displacement families have finite support. -/
theorem cut_origin_stencils (g : StepGrid) (hg : g.IsLawful)
    (O : StepOps Lattice Lattice) (n : ℕ) (c₀ : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (R : ℝ) :
    OriginStencils (⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,cutPoly a R⟩ :
      FormalInput Lattice Lattice) := by
  let I : FormalInput Lattice Lattice :=
    ⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,cutPoly a R⟩
  refine ⟨site_weight_finite I hg rfl rfl, row_weight_finite I hg rfl rfl,
    bond_weight_finite I, normal_weight_finite I, ?_⟩
  intro p _
  refine (displacement_finite p.2 R).subset ?_
  intro r hr
  change cutPoly a R p.1 p.2 r ≠ 0 at hr
  by_contra hn
  exact hr (ite_eq_right hn)

end SigmaModel.DriftTorusMatch
