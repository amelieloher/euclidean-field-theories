module

public import SigmaModel.Proofs.Step.LowExpansion.ShortStencils
public import SigmaModel.Proofs.Step.LowExpansion.FieldOrders
public import SigmaModel.Proofs.Step.LowExpansion.Average

/-! The concrete plane short sampling stencils and their constant-mode cancellations (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

theorem grad_row_sum (s : Fin 2 → Lattice) (e : EdgeOf Lattice) :
    (∑' x, gradKer s e x) = 0 := by
  let _ : DecidableEq Lattice := fun x y => Classical.propDecidable (x = y)
  let S : Finset Lattice := {e.1, e.1 + s e.2}
  rw [tsum_eq_sum (s := S)]
  · simp only [gradKer, Finset.sum_sub_distrib]
    have h₁ : e.1 + s e.2 ∈ S := by simp [S]
    have h₂ : e.1 ∈ S := by simp [S]
    have hs (y : Lattice) (hy : y ∈ S) : (∑ x ∈ S, if x = y then (1:ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x hx hxy; simp [hxy]
      · exact fun h => (h hy).elim
    change (∑ x ∈ S, if x = e.1 + s e.2 then (1:ℝ) else 0) -
      (∑ x ∈ S, if x = e.1 then (1:ℝ) else 0) = 0
    rw [hs _ h₁,hs _ h₂,sub_self]
  · intro x hx
    have h₁ : x ≠ e.1 := fun h => hx (by simp [S,h])
    have h₂ : x ≠ e.1 + s e.2 := fun h => hx (by simp [S,h])
    simp [gradKer,h₁,h₂]

theorem rowKer_sum (s : Fin 2 → Lattice) (c₀ : ℝ)
    (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) (hK : FiniteKernelRows K)
    (r : RowOf Lattice) : (∑' x, rowKer s c₀ K r x) = 0 := by
  by_cases h : r.1 = 0
  · simp [rowKer, h, tsum_mul_left, grad_row_sum]
  · simp only [rowKer, h, ite_false]
    let S := (hK r.2).toFinset
    let T := S.biUnion fun e => ({e.1, e.1 + s e.2} : Finset Lattice)
    have hz (e : EdgeOf Lattice) (he : e ∉ S) : K r.2 e = 0 := by
      by_contra hh
      exact he ((Set.Finite.mem_toFinset (hK r.2)).mpr hh)
    have heq (x : Lattice) : kerMul K (gradKer s) r.2 x =
        ∑ e ∈ S, K r.2 e * gradKer s e x :=
      tsum_eq_sum fun e he => by simp [hz e he]
    have hT (e : EdgeOf Lattice) (he : e ∈ S) (x : Lattice) (hx : x ∉ T) :
        gradKer s e x = 0 := by
      have h₁ : x ≠ e.1 := fun h => hx (Finset.mem_biUnion.mpr ⟨e,he,by simp [h]⟩)
      have h₂ : x ≠ e.1 + s e.2 := fun h => hx (Finset.mem_biUnion.mpr ⟨e,he,by simp [h]⟩)
      simp [gradKer,h₁,h₂]
    rw [tsum_eq_sum (s := T)]
    · simp only [heq]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro e he
      rw [← Finset.mul_sum]
      have hh : (∑ x ∈ T, gradKer s e x) = ∑' x, gradKer s e x :=
        (tsum_eq_sum (s := T) (hT e he)).symm
      rw [hh, grad_row_sum, mul_zero]
    · intro x hx
      rw [heq]
      exact Finset.sum_eq_zero fun e he => by simp [hT e he x hx]

/-- The short formal input uses finite rows and transpose rows throughout the sample. -/
theorem short_stencils (X : StepData) (n : ℕ) (hg : X.g.IsLawful)
    (havg : X.O.avg = X.g.avg) : FiniteFieldStencils (X.shortIn n) := by
  let I := X.shortIn n
  have hI : I.ops = X.shortO := by
    simp [I, StepData.shortIn, formalInput, StepOps.fold_plane]
  have hcut := cut_stencils X.O X.g hg (cutRange X.M)
  have hav : I.ops.avg = X.g.avg := by rw [hI]; exact havg
  have hroot : I.ops.root = X.cutO.root := by rw [hI]; rfl
  have hroot' : I.ops.root' = X.cutO.root' := by rw [hI]; rfl
  have hrow : FiniteKernelRows I.rows ∧ FiniteKernelRows (kerT I.rows) := by
    rw [SigmaModel.FormalInput.rows, hroot]
    exact row_stencils _ _ _ hcut.root hcut.rootT
  have hrow' : FiniteKernelRows I.rows' ∧ FiniteKernelRows (kerT I.rows') := by
    rw [SigmaModel.FormalInput.rows', hroot']
    exact row_stencils _ _ _ hcut.root' hcut.root'T
  have hA := avg_stencils hg
  have hAvg : FiniteKernelRows I.ops.avg ∧ FiniteKernelRows (kerT I.ops.avg) := by
    rw [hav]
    exact hA
  have hFull : FiniteKernelRows I.full := by
    intro r
    unfold SigmaModel.FormalInput.full
    cases r with
    | inl r => exact hrow.1 r
    | inr Y => exact hAvg.1.neg Y
  have hFullT : FiniteKernelRows (kerT I.full) := hrow.2.sum_column hAvg.2.neg
  have hp : FiniteKernelRows I.prec := by
    unfold SigmaModel.FormalInput.prec StepOps.gram
    exact (hrow.2.mul hrow.1).add (hAvg.2.mul hAvg.1)
  have hsym : kerT I.prec = I.prec := by
    funext x y
    unfold kerT SigmaModel.FormalInput.prec StepOps.gram kerMul
    congr 1 <;> exact tsum_congr fun _ => mul_comm _ _
  have hcov : FiniteKernelRows I.ops.cov := by rw [hI]; exact short_cov_stencils X
  refine ⟨hrow.1, hrow'.1, hFull, hFullT, hcov, ?_, ?_, ?_, ?_, hAvg.1, hp, ?_⟩
  · rw [hI]; exact hcut.isoM
  · rw [hI]; exact hcut.isoMT
  · rw [hI]; exact hcut.isoN
  · rw [hI]; exact hcut.isoNT
  · rwa [hsym]

theorem short_fieldMass (X : StepData) (n : ℕ) (hg : X.g.IsLawful)
    (hOne : (X.shortIn n).AvgOne) :
    FormalInput.FieldMass (X.shortIn n) := by
  let I := X.shortIn n
  have hI : I.ops = X.shortO := by
    simp [I, StepData.shortIn, formalInput, StepOps.fold_plane]
  have hcut := cut_stencils X.O X.g hg (cutRange X.M)
  refine ⟨?_, ?_, hOne⟩
  · intro r
    unfold SigmaModel.FormalInput.rows
    rw [hI]
    exact rowKer_sum _ _ _ hcut.root r
  · intro r
    unfold SigmaModel.FormalInput.rows'
    rw [hI]
    exact rowKer_sum _ _ _ hcut.root' r

end SigmaModel.LowExpansionAux

