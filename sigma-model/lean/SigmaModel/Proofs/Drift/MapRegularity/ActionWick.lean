module

public import SigmaModel.Proofs.Drift.MapRegularity.ActionVertices
public import SigmaModel.Proofs.Drift.MapRegularity.FamilyWick

/-!
# Finite diagram formulas for `DriftMapRegularity`

L2252–2269 and L2300. The action vertices, mean prediction and covariance
give the single and joined Wick diagrams for both corrections.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftMapRegularity

noncomputable section

def fieldCoordinate {Y : Type} [Fintype Y] {d : ℕ} (y : Y) (b : Fin d) :
    (Y → Amb d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj b).comp (ContinuousLinearMap.proj y)

def slotMean {X Y : Type} [Fintype Y] {d : ℕ} (P : Matrix X Y ℝ) :
    (X ⊕ Y) × Fin d → (Y → Amb d) →L[ℝ] ℝ
  | (.inl x, b) => ∑ y, P x y • fieldCoordinate y b
  | (.inr y, b) => fieldCoordinate y b

theorem slotMean_apply {X Y : Type} [Fintype Y] {d : ℕ} (P : Matrix X Y ℝ)
    (i : (X ⊕ Y) × Fin d) (v : Y → Amb d) :
    slotMean P i v = Sum.elim (fun x => ∑ y, P x y • v y) v i.1 i.2 := by
  rcases i with ⟨i | i, b⟩
  · simp [slotMean, fieldCoordinate, WithLp.ofLp_sum, smul_eq_mul, _root_.sum_apply]
  · rfl

theorem slotMean_single {X Y : Type} [Fintype Y] [DecidableEq Y] {d : ℕ}
    (P : Matrix X Y ℝ) (i : (X ⊕ Y) × Fin d) (y : Y) (w : Amb d) :
    slotMean P i (Pi.single y w) =
      match i.1 with
      | .inl x => P x y * w i.2
      | .inr y' => if y' = y then w i.2 else 0 := by
  rcases i with ⟨x | y', i⟩
  · rw [slotMean_apply]
    change (∑ z : Y, P x z • (Pi.single y w : Y → Amb d) z) i = _
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz
      simp [Pi.single_eq_of_ne hz]
    · intro h
      exact (h (Finset.mem_univ y)).elim
  · rw [slotMean_apply]
    by_cases h : y' = y <;> simp [Pi.single_apply, h]

namespace BlockVertex

def wickVertex {J X Y : Type} [Fintype Y] {d : ℕ} (S : BlockVertex J d) (site : Y × J → X)
    (z : Fin S.sites → Y) (P : Matrix X Y ℝ) (base : X) :
    WickVertex (X × Fin d) (Y → Amb d) where
  arity := S.arity
  noise := univ.filter (fun i => (S.coordinate site z i).1.isLeft)
  index i := (Sum.elim id (fun _ => base) (S.coordinate site z i).1,
    (S.coordinate site z i).2)
  mean i := slotMean P (S.coordinate site z i)

theorem wickVertex_noise {J X Y : Type} [Fintype Y] {d : ℕ} (S : BlockVertex J d)
    (site : Y × J → X) (z : Fin S.sites → Y) (P : Matrix X Y ℝ) (base : X) :
    (S.wickVertex site z P base).noise =
      univ.filter (fun i => (S.offset i).isLeft) := by
  have he (i : Fin S.arity) : (S.coordinate site z i).1.isLeft =
      (S.offset i).isLeft := by
    unfold coordinate
    cases S.offset i <;> rfl
  simp only [wickVertex, he]

theorem wickVertex_eval {J X Y : Type} [Fintype Y] {d : ℕ} (S : BlockVertex J d)
    (site : Y × J → X) (z : Fin S.sites → Y) (P : Matrix X Y ℝ) (base : X)
    (v : Y → Amb d) (η : X × Fin d → ℝ) :
    (S.wickVertex site z P base).eval v η =
      S.eval site z (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun i => η (x, i))) v := by
  classical
  rw [WickVertex.eval, mixedSlotProduct_eq _ _ (subset_univ _)]
  apply prod_congr rfl
  intro i _
  change _ = Sum.elim
    (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun b => η (x, b))) v
      (S.coordinate site z i).1 (S.coordinate site z i).2
  have hm : i ∈ (S.wickVertex site z P base).noise ↔
      (S.coordinate site z i).1.isLeft = true :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
  have hv : (S.wickVertex site z P base).mean i v =
      Sum.elim (fun x => ∑ y, P x y • v y) v (S.coordinate site z i).1
        (S.coordinate site z i).2 := slotMean_apply P _ v
  rw [hv]
  cases h : (S.coordinate site z i).1 with
  | inl x =>
    rw [ite_eq_left (hm.mpr (by rw [h]; rfl))]
    have hi : (S.wickVertex site z P base).index i = (x, (S.coordinate site z i).2) := by
      change (Sum.elim id (fun _ => base) (S.coordinate site z i).1, _) = _
      rw [h]
      rfl
    rw [hi]
    simp [add_comm]
  | inr y =>
    rw [ite_eq_right (fun hi => by simpa [h] using hm.mp hi)]
    simp

end BlockVertex

abbrev PlacedVertex (J Y : Type) (d m k : ℕ) :=
  (s : ActionChoice J d m k) × (Fin (actionVertex s).sites → Y)

def actionWickVertex {J X Y : Type} [Fintype Y] {d m k : ℕ}
    (site : Y × J → X) (P : Matrix X Y ℝ) (base : X) (s : PlacedVertex J Y d m k) :
    WickVertex (X × Fin d) (Y → Amb d) :=
  (actionVertex s.1).wickVertex site s.2 P base

def actionWickCoeff {J X Y : Type} [Fintype J] [DecidableEq J] {d m k : ℕ}
    (ω : J → ℝ) (site : Y × J → X) (T : DriftTensor d X m)
    (p q : ℝ) (s : PlacedVertex J Y d m k) : ℝ :=
  actionVertexCoeff ω site T p q s.1 s.2

theorem vertex_family_action {J X Y : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype Y] {d : ℕ}
    (ω : J → ℝ) (hω : ∑ j, ω j = 1) (site : Y × J ≃ X) (T : DriftTensors d X)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, T.G I w = A w)
    (P : Matrix X Y ℝ) (base : X) (v : Y → Amb d) (η : X × Fin d → ℝ) :
    let Q : Matrix Y X ℝ := fun y x => ∑ j, if site (y, j) = x then ω j else 0
    let u := fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun i => η (x, i))
    let A₄ := actionWickVertex (d := d) (m := 4) (k := 1) site P base
    let A₆ := actionWickVertex (d := d) (m := 6) (k := 2) site P base
    let c₄ := actionWickCoeff (k := 1) ω site T.F (1 / 24) (-(1 / 2))
    let c₆ := actionWickCoeff (k := 2) ω site T.G (1 / 720) (-(1 / 4))
    driftActionTerms Q T u v = (vertexFamilyEval A₄ c₄ v η, vertexFamilyEval A₆ c₆ v η) := by
  classical
  intro Q u A₄ A₆ c₄ c₆
  have he (m k : ℕ) (R : DriftTensor d X m)
      (hR : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
        ∀ w, R I w = A w) (p q : ℝ) :
      vertexFamilyEval (actionWickVertex (m := m) (k := k) site P base)
        (actionWickCoeff ω site R p q) v η =
          p * R.diag u + driftChartTerm m Q u v + q * ∑ x, (‖u x‖ ^ 2) ^ k := by
    unfold vertexFamilyEval actionWickCoeff actionWickVertex
    rw [Fintype.sum_sigma]
    simp only [BlockVertex.wickVertex_eval]
    exact action_vertices ω hω site R hR p q u v
  change driftActionTerms Q T u v =
    (vertexFamilyEval (actionWickVertex (m := 4) (k := 1) site P base)
      (actionWickCoeff ω site T.F (1 / 24) (-(1 / 2))) v η,
      vertexFamilyEval (actionWickVertex (m := 6) (k := 2) site P base)
        (actionWickCoeff ω site T.G (1 / 720) (-(1 / 4))) v η)
  rw [he 4 1 T.F hF, he 6 2 T.G hG]
  simp only [driftActionTerms, pow_one, ← pow_mul, neg_mul, div_eq_inv_mul, mul_one]
  rfl

end

end SigmaModel.DriftMapRegularity

