module

public import SigmaModel.Proofs.Exp.WeightLaw.InnerSmooth
public import SigmaModel.Proofs.Exp.WeightLaw.SelectionAssembly
public import SigmaModel.Proofs.Exp.WeightLaw.LawScales

/-! Uniform tolerance for the selection at common finite geometry (L7087–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical IntegralBase ExpRegion MeasureTheory

variable {n : ℕ} [NeZero n] {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The finite anchor and draw cardinalities are fixed by the common step geometry. -/
theorem selection_uniform (X₀ : StepOn ℝ n G G') (C : Finset (StepLabel G G'))
    (K γ g₀ g₁ M τ : ℝ) (hK : 1 ≤ K) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hM : 0 ≤ M) (hτ : 0 < τ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepData)
      (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef)
      (T : Periods G) (T' : Periods G') (F : TermFamily 𝕜 n G) (Kf : WeightFamily 𝕜 n G),
      let Y : StepOn 𝕜 n G G' := ⟨X,T,T',F,Kf⟩
      let Y' : StepOn 𝕜 n G G' := ⟨{X with O := O',S := S',poly := a'},T,T',F,Kf⟩
      let B := X₀.selections.support C
      let m := StepOn.patternOf C
      SameGeometry Y X₀ → InnerScales Y g₀ g₁ → X.S.c₀ = S'.c₀ →
      LawComparison Y Y' B m (X₀.free B m) K γ e → TestPackage Y C M →
      ∀ r₀, LawScales X r₀ → LawScales Y'.toStepData r₀ →
      ∀ δ κ, Y.F.IsRegular T 8 X.M X.u 32 δ → Y.K.IsRegular T X.M X.u 32 κ →
      SelectionDifferenceLe Y C (Y.selections.weight C) (Y.weightWith Y' C) τ := by
  obtain ⟨N,hN,hInner⟩ := normalized_inner X₀ C K γ g₀ g₁ M hK hγ hγ₁ hg₀ hg₁ hM
  let B := X₀.selections.support C
  let m := StepOn.patternOf C
  let D := 1+∑ o ∈ B, ∑ x ∈ B, (1+(X₀.T'.graphDist x o:ℝ))^8
  let Q := (Fintype.card (X₀.drawn B m → Option X₀.g.block):ℝ)
  have hD : 1 ≤ D := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let A := 8*Q*N*D^7+1
  have hA : 0 < A := by dsimp [A]; positivity
  let e := min 1 (τ/A)
  have he : 0 < e := lt_min zero_lt_one (div_pos hτ hA)
  have he' : e ≤ 1 := min_le_left _ _
  refine ⟨e,he,he',?_⟩
  intro 𝕜 _ X O' S' a' T T' F Kf Y Y' B' m' hgeo hsc hc hLaw hTest r₀ hS hS' δ κ hF hKf
  have hB : Y.selections.support C = B :=
    selection_support_eq_of_scales Y X₀ hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks C
  have hI : Y.free B m = X₀.free B m := hLaw.free
  have hsets := sampling_sets_eq_of_scales Y X₀ hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks B m
  have hdraw := hsets.2.2.2.2.2
  have hQ' : (Fintype.card (Y.drawn B m → Option Y.g.block):ℝ) = Q := by
    simp only [Q,Fintype.card_fun,Fintype.card_option,Fintype.card_coe,hdraw,hgeo.grid]
  have hDist (o : G') (ho : o ∈ B) (x : G') (hx : x ∈ B) :
      (1+(T'.graphDist x o:ℝ))^8 ≤ D := by
    have hT : T' = X₀.T' := hgeo.coarse
    rw [hT]
    have h₁ : (1+(X₀.T'.graphDist x o:ℝ))^8 ≤
        ∑ y ∈ B, (1+(X₀.T'.graphDist y o:ℝ))^8 :=
      Finset.single_le_sum (f := fun y => (1+(X₀.T'.graphDist y o:ℝ))^8)
        (fun _ _ => by positivity) hx
    have h₂ : (∑ y ∈ B, (1+(X₀.T'.graphDist y o:ℝ))^8) ≤
        ∑ z ∈ B, ∑ y ∈ B, (1+(X₀.T'.graphDist y z:ℝ))^8 :=
      Finset.single_le_sum (f := fun z => ∑ y ∈ B, (1+(X₀.T'.graphDist y z:ℝ))^8)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ho
    exact (h₁.trans h₂).trans (le_add_of_nonneg_left zero_le_one)
  have hbound : 8*Q*(N*e)*D^7 ≤ τ := by
    have hh : A*e ≤ τ := by
      calc
        _ ≤ A*(τ/A) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
        _ = τ := by field_simp
    dsimp [A] at hh
    nlinarith only [hh,he.le]
  refine @selection_from_inner 𝕜 _ n _ G G' _ _ X O' S' a' T T' F Kf C M (N*e) τ D
    (mul_nonneg hN.le he.le) hD hTest hS.read hS'.read hsc.coarse hsc.positive hS.maskOutput
    hS'.maskOutput δ κ hF hKf ?_ ?_ ?_ ?_
  · rw [hB]
    exact hDist
  · rw [hB,hQ']
    exact hbound
  · rw [hB]
    intro V hGood σ η
    have h := hInner 𝕜 Y O' S' a' hgeo hsc hc e he.le he' hLaw hTest
    have h' := h (Y.choice B m σ) (by
      intro y k hk
      unfold StepOn.choice at hk
      split at hk
      · rename_i hy
        cases hσ : σ ⟨y,hy⟩ with
        | none => simp [hσ] at hk
        | some t =>
          have heq : t.val = k := by simpa [hσ] using hk
          exact heq ▸ t.property
      · simp at hk) η V hGood 0 (by norm_num) (Or.inr rfl) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
    simpa only [lawRead,iteratedFDeriv_zero_apply,rotate_zero] using h'
  · rw [hB]
    intro hno V hGood σ η
    let A := Y.choice B m σ
    have hA : ∀ y k, A y = some k → k ∈ Y.g.block := by
      intro y k hk
      unfold A StepOn.choice at hk
      split at hk
      · rename_i hy
        cases hσ : σ ⟨y,hy⟩ with
        | none => simp [hσ] at hk
        | some t =>
          have heq : t.val = k := by simpa [hσ] using hk
          exact heq ▸ t.property
      · simp at hk
    refine ⟨fun j D => ?_,fun j hj D hD => ?_⟩
    · exact inner_smooth X₀ C j K γ g₀ g₁ M hK hγ hγ₁ hg₀ hg₁ Y O' S' a'
        hgeo hsc hc e he.le he' hLaw hTest hno A hA η V hGood D
    · exact hInner 𝕜 Y O' S' a' hgeo hsc hc e he.le he' hLaw hTest
        A hA η V hGood j hj (Or.inl hno) D hD

end SigmaModel.WeightLaw
