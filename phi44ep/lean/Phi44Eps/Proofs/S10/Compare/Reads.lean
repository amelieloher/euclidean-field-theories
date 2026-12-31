module

public import Phi44Eps.Proofs.S10.Compare.Lattice
public import Phi44Eps.Proofs.S10.Compare.State
public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.Logic.Equiv.Fin.Basic
import Phi44Eps.Proofs.S10.LatticeOperations.Contact
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.LatticeOperations.Join
import Phi44Eps.Proofs.S10.LatticeOperations.Pinned
import Phi44Eps.Proofs.S10.LatticeOperations.Trees
import Phi44Eps.Proofs.S7.Bounds.PairMoments

/-!
# The weights of Section 7 as measures

Paper `paper/phi44eps.tex`, lines 1801–1815 and 1856–1872. `Reads R w μ` says that the weights `w` are absolutely summable and give the measure `μ`. This is linear, and the operations of the flow are those on measures.
The labels of a join and of a contact are listed as in `Proofs/S10/Stationary/Weights.lean`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps

variable {m : ℕ} {R : ℝ}

/-- The weights `w` give the measure `μ`. -/
@[expose] def Reads (R : ℝ) (w : (Fin m → Site) → ℝ) (μ : SignedMeasure (Fin m → Space)) : Prop := (Summable fun x : PinnedFamily Site m => |w x.1|) ∧ latticeMeasure R w = μ

private theorem integral_reads {w : (Fin m → Site) → ℝ} {μ : SignedMeasure (Fin m → Space)} (h : Reads R w μ) {f : (Fin m → Space) → ℝ} (hf : Measurable f) (hB : ∀ z, |f z| ≤ 1) :
    HasSum (fun x : PinnedFamily Site m => w x.1 * f fun i => scaledSite R (x.1 i)) (∫ᵛ z, f z ∂•μ) := by
  rw [← h.2]
  have h1 := integral_atoms h.1 (fun x : PinnedFamily Site m => fun i => scaledSite R (x.1 i)) hf hB
  have h2 := (summable_mul_bdd h.1 (g := fun x : PinnedFamily Site m => f fun i => scaledSite R (x.1 i)) fun x => hB _).of_abs.hasSum
  rwa [← h1] at h2

private theorem reads_of_hasSum {w : (Fin m → Site) → ℝ} {μ : SignedMeasure (Fin m → Space)} (hw : Summable fun x : PinnedFamily Site m => |w x.1|)
    (h : ∀ f : (Fin m → Space) → ℝ, Measurable f → (∀ z, |f z| ≤ 1) → HasSum (fun x : PinnedFamily Site m => w x.1 * f fun i => scaledSite R (x.1 i)) (∫ᵛ z, f z ∂•μ)) : Reads R w μ :=
  ⟨hw, ext_integral fun f hf hB => (integral_reads (R := R) ⟨hw, rfl⟩ hf hB).unique (h f hf hB)⟩

variable {w w' : (Fin m → Site) → ℝ} {μ μ' : SignedMeasure (Fin m → Space)}

theorem Reads.congr (h : Reads R w μ) (he : ∀ x : PinnedFamily Site m, w' x.1 = w x.1) : Reads R w' μ :=
  reads_of_hasSum (h.1.congr fun x => by rw [he]) fun f hf hB => (integral_reads h hf hB).congr_fun fun x => by rw [he]

theorem Reads.add (h : Reads R w μ) (h' : Reads R w' μ') : Reads R (fun x => w x + w' x) (μ + μ') :=
  reads_of_hasSum (h.1.of_abs.add h'.1.of_abs).abs fun f hf hB => by
    rw [integral_add_bdd _ _ hf hB]
    exact ((integral_reads h hf hB).add (integral_reads h' hf hB)).congr_fun fun x => add_mul _ _ _

theorem Reads.sub (h : Reads R w μ) (h' : Reads R w' μ') : Reads R (fun x => w x - w' x) (μ - μ') :=
  reads_of_hasSum (h.1.of_abs.sub h'.1.of_abs).abs fun f hf hB => by
    rw [integral_sub_bdd _ _ hf hB]
    exact ((integral_reads h hf hB).sub (integral_reads h' hf hB)).congr_fun fun x => sub_mul _ _ _

theorem Reads.smul (h : Reads R w μ) (c : ℝ) : Reads R (fun x => c * w x) (c • μ) :=
  reads_of_hasSum (h.1.of_abs.mul_left c).abs fun f hf hB => by
    rw [integral_smul_signed]
    exact ((integral_reads h hf hB).mul_left c).congr_fun fun x => mul_assoc _ _ _

theorem Reads.zero : Reads R (fun _ : Fin m → Site => (0 : ℝ)) 0 :=
  reads_of_hasSum (by simp) fun f _ _ => by
    rw [VectorMeasure.integral_zero_vectorMeasure]
    simp

theorem Reads.sum {κ : Type*} (s : Finset κ) {w : κ → (Fin m → Site) → ℝ} {μ : κ → SignedMeasure (Fin m → Space)} (h : ∀ k ∈ s, Reads R (w k) (μ k)) :
    Reads R (fun x => ∑ k ∈ s, w k x) (∑ k ∈ s, μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Reads.zero
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Reads.mass (h : Reads R w μ) : HasSum (fun x : PinnedFamily Site m => w x.1) (μ Set.univ) := by
  have h1 := integral_reads h measurable_one (fun _ => by simp)
  have h2 : ∫ᵛ z, (1 : (Fin m → Space) → ℝ) z ∂•μ = μ Set.univ := by rw [← integral_indicator_set μ MeasurableSet.univ, Set.indicator_univ]
  rw [h2] at h1
  simpa using h1

/-! ### Displacements -/

/-- A measure of displacements as one of configurations of two points. -/
theorem reads_displacement {q : Site → ℝ} (hq : Summable fun x => |q x|) : Reads R (fun x : Fin 2 → Site => q (x 1 - x 0)) ((siteMeasure R q).map displacementConfig) := by
  let e : PinnedFamily Site 2 ≃ Site :=
    { toFun := fun x => x.1 1
      invFun := fun y => ⟨![0, y], fun i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        rfl⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        fin_cases i
        · exact (x.2 0 rfl).symm
        · rfl)
      right_inv := fun y => rfl }
  have h0 (x : PinnedFamily Site 2) : x.1 0 = 0 := x.2 0 rfl
  have h1 : (Summable fun x : PinnedFamily Site 2 => |q (x.1 1 - x.1 0)|) := by
    simp only [h0, sub_zero]
    exact e.summable_iff.2 hq
  refine ⟨h1, ?_⟩
  change _ = (atoms q (scaledSite R)).map displacementConfig
  rw [atoms_map hq _ measurable_displacementConfig, ← atoms_congr_equiv hq _ e]
  change atoms _ _ = _
  congr 1
  · funext x
    change q (x.1 1 - x.1 0) = q (x.1 1)
    rw [h0, sub_zero]
  · funext x i
    fin_cases i
    · change scaledSite R (x.1 0) = 0
      rw [h0, scaledSite_zero]
    · rfl

/-! ### The running weights -/

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

private theorem exists_listSubset {m l : ℕ} (B : Finset (Fin m)) (h : #B + 1 = l) : ∃ e : Fin l ≃ Option B, ∀ x : Option B → Site, listSubset B h x = x ∘ e := by
  let f : Fin l → Option B := fun k => if hk : k.val < #B then some (B.orderIsoOfFin rfl ⟨k, hk⟩) else none
  have hf : Function.Injective f := by
    intro k k' hkk
    by_cases h1 : k.val < #B <;> by_cases h2 : k'.val < #B <;> simp only [f, h1, h2, dite_true, dite_false, reduceCtorEq] at hkk
    · have h3 := (B.orderIsoOfFin rfl).injective (Option.some.inj hkk)
      exact Fin.ext (Fin.mk.inj_iff.1 h3)
    · exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by rw [Fintype.card_fin, Fintype.card_option, Fintype.card_coe, h]⟩), fun x => funext fun k => ?_⟩
  simp only [listSubset, Equiv.ofBijective_apply, Function.comp_apply, f]
  split_ifs <;> rfl

private theorem exists_attached (m : ℕ) : ∃ e : Fin (m + 2) ≃ Option (Option (Fin m)), ∀ x : Option (Option (Fin m)) → Site,
    Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none) = x ∘ e := by
  refine ⟨finSuccEquivLast.trans (Equiv.optionCongr finSuccEquivLast), fun x => funext fun k => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp
  · refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [listAttached]

/-- The contact of the running weights. -/
theorem reads_contact (hR : 0 < R) (hw : IsShapeWeight (shapeWeight ε g lam R : (Fin (m + 1 + 2) → Site) → ℝ)) :
    Reads R (contactShape R (shapeWeight ε g lam R) : (Fin (m + 1) → Site) → ℝ)
      (signedConfigTrace (latticeHeatDensity R) (m := m + 1) (latticeMeasure R (shapeWeight ε g lam R : (Fin (m + 1 + 2) → Site) → ℝ))) := by
  obtain ⟨e, he⟩ := exists_attached (m + 1)
  obtain ⟨h1, h2⟩ := contact_operation hR (shapeWeight ε g lam R : (Fin (m + 1 + 1 + 1) → Site) → ℝ) hw
  have h3 : (fun x : Option (Option (Fin (m + 1))) → Site => shapeWeight ε g lam R (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none) : Fin (m + 1 + 1 + 1) → Site)) =
      shapeWeight ε g lam R := funext fun x => (congrArg (fun y : Fin (m + 1 + 1 + 1) → Site => shapeWeight ε g lam R y) (he x)).trans (Present.shapeWeight_reindex e x)
  rw [h3] at h1 h2
  exact ⟨h1.2, h2⟩

/-- A join of weights that do not depend on the order of the labels. -/
theorem reads_join {B : Finset (Fin 6)} (h : #B + 1 = 4) (h' : #Bᶜ + 1 = 4) (W : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → Site) → ℝ)
    (hW : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (x : ι → Site), W (x ∘ e) = W x) (hw : IsShapeWeight (W : (Fin 4 → Site) → ℝ)) :
    Reads R (joinShape R B W W) ((signedJoin (latticeHeatLaw R) B (latticeMeasure R (W : (Fin 4 → Site) → ℝ)) (latticeMeasure R (W : (Fin 4 → Site) → ℝ))).map pinConfig) := by
  obtain ⟨e, he⟩ := exists_listSubset B h
  obtain ⟨e', he'⟩ := exists_listSubset Bᶜ h'
  obtain ⟨h1, h2⟩ := join_operation R B h h' W W hw hw
  simp only [he, he', hW] at h1 h2
  exact ⟨h1.2, h2⟩

end Phi44Eps.Proofs.Compare
