module

public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Proofs.Loc.Score.Contraction
public import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel
public import SigmaModel.Proofs.Spin.Planar.Step

/-! Composition of the folded free predictions in the Duhamel identity, L4253–L4255. -/

public section

open scoped Matrix

namespace SigmaModel.LiftLag

open ObsFold

private theorem chain_abs {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℕ → ℝ}
    (hg : ∀ j, (g j).IsRegular A) (ht : IsFreeTower g κ C) (i m : ℕ) :
    AbsBound (predChain g C i m) := by
  induction m with
  | zero => exact absBound_one
  | succ m ih => exact (ih.mul (SpinPlanar.pred_abs (hg _) (ht.cov _))).2

/-- The folded chain at depth zero is the identity. -/
theorem pred_zero (X : TorusChain) (g : ℕ → StepGrid)
    (C : ℕ → Lattice → Lattice → ℝ) (i : ℕ) :
    X.liftPred g C i 0 = Matrix.of kerOne := by
  classical
  change Matrix.of (foldKernel (X.per i).lift (X.per i).proj kerOne) = _
  rw [fold_one]

/-- Folding a chain followed by one additional prediction commutes with composition. -/
theorem pred_succ {X : TorusChain} {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℕ → ℝ} {F : FormClass}
    (hg : ∀ j, (g j).IsRegular A) (hκ : ∀ j, IsForm F (κ j))
    (ht : IsFreeTower g κ C) (i m : ℕ)
    (hT : (X.per (i + m)).IsCoarse (g (i + m)) (X.per (i + m + 1))) :
    X.liftPred g C i (m + 1) =
      X.liftPred g C i m *
        Matrix.of (foldKernel (X.per (i + m)).lift (X.per (i + m + 1)).proj
          ((g (i + m)).pred (C (i + m)))) := by
  let T := X.per (i + m)
  let U := X.per (i + m + 1)
  let u : U.proj.ker →+ Lattice := U.proj.ker.subtype
  let t : U.proj.ker →+ Lattice :=
    { toFun := fun z => (g (i + m)).mat *ᵥ z.val
      map_zero' := Matrix.mulVec_zero _
      map_add' := fun a b => Matrix.mulVec_add _ _ _ }
  have hU (x : Lattice) : U.proj x = 0 ↔ x ∈ Set.range u :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hT' (x : Lattice) : T.proj x = 0 ↔ x ∈ Set.range t := by
    refine (hT x).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  have hInv (γ : U.proj.ker) (x Y : Lattice) :
      (g (i + m)).pred (C (i + m)) (t γ + x) (u γ + Y) =
        (g (i + m)).pred (C (i + m)) x Y := by
    change (g (i + m)).pred (C (i + m))
      ((g (i + m)).mat *ᵥ γ.val + x) (γ.val + Y) = _
    rw [add_comm _ x, add_comm _ Y]
    have hs : Summable (fun z => |κ (i + m) z|) := by
      simpa only [convKer, sub_zero, Real.norm_eq_abs] using (conv_abs (hκ (i + m))).row 0
    exact DriftHighPrediction.prediction_translate (hg _) hs (ht.cov _) x Y γ.val
  have he := fold_mul (X.per i) T U t u hT' hU (chain_abs hg ht i m)
    (SpinPlanar.pred_abs (hg _) (ht.cov _)) hInv
  ext x y
  have h := congrFun (congrFun he x) y
  change foldKernel (X.per i).lift U.proj
    (kerMul (predChain g C i m) ((g (i + m)).pred (C (i + m)))) x y =
      ∑ j, foldKernel (X.per i).lift T.proj (predChain g C i m) x j *
        foldKernel T.lift U.proj ((g (i + m)).pred (C (i + m))) j y
  rw [h, kerMul, tsum_fintype]

end SigmaModel.LiftLag
