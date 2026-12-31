module

public import SigmaModel.Proofs.Exp.WeightLaw.LawComparison

/-! Uniform entry comparison from the common window data (L7073–7085). -/

public section

namespace SigmaModel.WeightLaw

open Classical Matrix
open scoped Matrix Matrix.Norms.Elementwise

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The window lower and upper bounds, and the common covariance modulus, give the
full entry budget of the two sampling laws. -/
theorem pair_entries (X : StepOn 𝕜 n G G') (O' : StepOps Lattice Lattice)
    (S' : StepGeometry) (a' : PolyCoef) (B : Finset G') (m : Finset (Mark G G'))
    (I : Finset G) (hI : X.free B m = I) (K γ C e : ℝ) (hγ : 0 ≤ γ)
    (he : 0 ≤ e) (hCK : C ≤ K) :
    let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
      X.T,X.T',X.F,X.K⟩
    RegionalEntries X K → RegionalEntries Y K → X.S.c₀ = Y.S.c₀ →
    (∀ r s, ‖X.ker.root r s-Y.ker.root r s‖ ≤ e/4) →
    (∀ r s, ‖X.ker.root' r s-Y.ker.root' r s‖ ≤ e) →
    (∀ r s, ‖X.ker.isoM r s-Y.ker.isoM r s‖ ≤ e) →
    X.ker.avg = Y.ker.avg →
    (∀ x y, |X.covK B m x y| ≤ C) →
    (∀ x y, |Y.covK B m x y| ≤ C) →
    (∀ f : G → ℝ, γ*∑ x ∈ X.free B m, f x^2 ≤
      ∑ x ∈ X.free B m, ∑ y ∈ X.free B m, f x*X.covK B m x y*f y) →
    (∀ f : G → ℝ, γ*∑ x ∈ Y.free B m, f x^2 ≤
      ∑ x ∈ Y.free B m, ∑ y ∈ Y.free B m, f x*Y.covK B m x y*f y) →
    (∀ i j : I, ‖X.covK B m i j-Y.covK B m i j‖ ≤ e) →
    LawComparison X Y B m I K γ e := by
  intro Y hX hY hc hr hr' hm havg hCX hCY hQX hQY hdiff
  obtain ⟨hPX,hBX,hSX⟩ := window_matrix_bounds X B m I γ C hγ hCX hQX
  obtain ⟨hPY,hBY,hSY⟩ := window_matrix_bounds Y B m I γ C hγ hCY hQY
  refine ⟨hI,hX,hY,fun i j => (hr i j).trans (by linarith),hr',hm,?_,hI,
    fun i j => (hBX ⟨i,hI.symm ▸ i.property⟩ ⟨j,hI.symm ▸ j.property⟩).trans hCK,
    fun i j => (hBY ⟨i,hI.symm ▸ i.property⟩ ⟨j,hI.symm ▸ j.property⟩).trans hCK,
    hdiff,hSX,hSY,hPX,hPY⟩
  intro r s
  cases r with
  | inl r =>
    change ‖rowKer X.T.step X.S.c₀ X.ker.root r s -
      rowKer X.T.step Y.S.c₀ Y.ker.root r s‖ ≤ e
    rw [← hc]
    exact (rowKer_entry_difference X.T.step X.S.c₀ X.ker.root Y.ker.root
      (by positivity) hr r s).trans_eq (by ring)
  | inr r =>
    change ‖-X.ker.avg r s-(-Y.ker.avg r s)‖ ≤ e
    rw [havg,sub_self,norm_zero]
    exact he

end SigmaModel.WeightLaw

