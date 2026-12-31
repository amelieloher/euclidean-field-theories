module

public import SigmaModel.Proofs.Step.LowExpansion.TangentFinite
public import SigmaModel.Proofs.Step.LowExpansion.TangentJets

/-! The two finite matrix exponents in terms of the short contractions (L2040–L2055). -/

public section

namespace SigmaModel.LowExpansionAux.FormalInput

open Classical
open scoped Matrix

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n) (t : ℝ)

theorem tangent_split (hS : FiniteFieldStencils I) (U : X → ℝ → Amb n) (x : X) :
    pathTangent I φ U x t = tangentLow I φ U x t - tangentHigh I φ U x t := by
  classical
  let S := (hS.prec x).toFinset
  have hz (w : X) (hw : w ∉ S) : I.prec x w = 0 := by
    by_contra hn
    exact hw (Set.Finite.mem_toFinset (hS.prec x) |>.mpr hn)
  unfold pathTangent tangentLow tangentHigh
  rw [tsum_eq_sum (s := S) (fun w hw => by simp [hz w hw]),
    tsum_eq_sum (s := S) (fun w hw => by simp [hz w hw]),
    tsum_eq_sum (s := S) (fun w hw => by simp [hz w hw]), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  obtain ⟨A,hA⟩ := covRadial_support I φ hS w
  simp only [smul_eq_mul]
  rw [finite_reassoc_sub I.ops.cov hS.cov (fun z => pathCovRadial I φ w z t) A
    (fun z hz => congrFun (hA z hz).1 t)]
  ring

variable {S : Finset X} {o : X} {ρ : ℝ} (D : MatrixReadDomain I S o ρ)
  (T : S → Sph n) (hT : ∀ i, (T i : Amb n) = pathRef I φ i t)
  (U : X → ℝ → Amb n) (hU : ∀ i : S, inner ℝ (T i : Amb n) (U i t) = 0)
  (x : S) (hx : (x : X) = o)

include hT in
theorem restricted_chord :
    chordMat (restrictedH I S) T = restrictedN I φ t S := by
  ext i j
  simp only [chordMat,restrictedH,restrictedN,pathRadial,hT,smul_eq_mul,
    real_inner_self_eq_norm_sq]

include D hx in
theorem traceTerm_zero :
    traceTerm (restrictedC I S) (restrictedN I φ t S) 0 x =
      (1/2:ℝ) * pathCovRadial I φ o o t := by
  unfold traceTerm
  rw [pow_one,(trace_read φ t D x hx).1]
  norm_num

include D hx in
theorem traceTerm_one :
    traceTerm (restrictedC I S) (restrictedN I φ t S) 1 x =
      -(1/4:ℝ) * traceHigh I φ o t := by
  unfold traceTerm
  rw [(trace_read φ t D x hx).2]
  norm_num

include D hx hT hU in
theorem tangentTerm_zero (b : ℝ) :
    tangentTerm b (restrictedH I S) (restrictedC I S) (restrictedN I φ t S)
      T (fun y => U y t) 0 x = -(b/2) * tangentLow I φ U o t := by
  rw [tangentTerm_contract _ _ _ _ _ hU,pow_zero,one_mul]
  simp only [restrictedH,restrictedC,hT]
  rw [← tangentLow_read φ t U D x hx]
  rfl

include D hx hT hU in
theorem tangentTerm_one (b : ℝ) :
    tangentTerm b (restrictedH I S) (restrictedC I S) (restrictedN I φ t S)
      T (fun y => U y t) 1 x = (b/2) * tangentHigh I φ U o t := by
  rw [tangentTerm_contract _ _ _ _ _ hU,pow_one,Matrix.neg_mul]
  simp only [restrictedH,hT,Matrix.neg_apply]
  rw [← tangentHigh_read φ t U D x hx]
  have he (w : S) :
      (∑ w' : S, -((restrictedC I S * restrictedN I φ t S) *
        restrictedC I S) w w' * ∑ y : S, I.prec y w' * inner ℝ (pathRef I φ w' t) (U y t)) =
        -(∑ z : S, (restrictedC I S * restrictedN I φ t S) w z *
          ∑ y : S, I.ops.cov z y * restrictedMixed I φ t S U y) := by
    let A := restrictedC I S * restrictedN I φ t S
    change (∑ w' : S, -(A * restrictedC I S) w w' *
      ∑ y : S, I.prec y w' * inner ℝ (pathRef I φ w' t) (U y t)) = _
    change _ = -(∑ z : S, A w z *
      ∑ y : S, I.ops.cov z y * restrictedMixed I φ t S U y)
    simp only [Matrix.mul_apply,restrictedC,restrictedMixed,smul_eq_mul,neg_mul,
      Finset.sum_neg_distrib]
    congr 1
    simp only [Finset.mul_sum,Finset.sum_mul]
    calc
      _ = ∑ w' : S, ∑ z : S, ∑ y : S,
          A w z * I.ops.cov z w' * I.prec y w' *
            inner ℝ (pathRef I φ w' t) (U y t) := by
        apply Finset.sum_congr rfl
        intro w' _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by rw [Finset.sum_comm]; simp only [mul_assoc]
  simp_rw [he,mul_neg,Finset.sum_neg_distrib]
  ring

end SigmaModel.LowExpansionAux.FormalInput
