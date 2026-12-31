module

public import SigmaModel.Proofs.Drift.TorusMatch.Leading
public import SigmaModel.Proofs.Drift.FoldedJets.FiniteInput
public import SigmaModel.Proofs.Drift.FiniteJoint.EnergyJets
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.MapFolding.SchurFold

/-!
# Leading Hessian in DriftFormalFoldedJets, L2221–2223 and L2250.
The folded Step quadratic term is the Schur complement of the positive
common-chart precision.
-/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

theorem leading_square_entry {d L s : ℕ} [NeZero L] [NeZero s]
    (hd : 0 < d) (hL : 8 ≤ L) (hs : 3 ≤ s)
    {φ : ℝ → ℝ} {Cl : StepClass} {𝒯 : FormalTower}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hreg : 𝒯.IsRegular Cl κ C ε)
    (hgrid : 𝒯.grid = fun _ => ordinaryGrid φ L)
    (hsym : 𝒯.sym = Finset.univ)
    (i : ℕ) {σ : ℕ → ℕ → ℝ} {K h : ℝ}
    (ha : CoefBound (𝒯.poly i) σ K) (hh : 0 < h)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet 𝒯.sym (κ i) (𝒯.poly i) T)
    (J : Fin 2 → Site s s) (w : Fin 2 → Amb d) :
    driftSquareMap φ L s (T.eval 0) 0 2 J w =
      driftFoldedFormalJets
        (𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) (Periods.square s s)) 0 2 J w := by
  let P := Periods.square (L*s) (L*s)
  let U := Periods.square s s
  let I := 𝒯.input i (𝒯.poly i) P U
  let Q := driftAverageMatrix (ordinaryGrid φ L) P U
  let K₀ : Matrix (Site (L*s) (L*s)) (Site (L*s) (L*s)) ℝ :=
    foldKernel P.lift P.proj (convKer (κ i))
  let H := K₀ + Qᵀ * Q
  have hreg' := hreg.adapted i
  rw [hsym] at hjet
  have hs' : 3 ≤ L*s := by nlinarith
  have hk := DriftFiniteJoint.leading_kinetic hd hs' hreg'.regular.form ha hh hT hjet
  change Matrix.of ((T.eval 0).fold P).K = K₀ at hk
  have hcoarse : P.IsCoarse (ordinaryGrid φ L) U := ObsFold.square_coarse φ L s
  rw [show ordinaryGrid φ L = 𝒯.grid i from (congrFun hgrid i).symm] at hcoarse
  obtain ⟨_, hH, hC, hp, hgram⟩ := folded_matrix_data hreg' P U hcoarse
  rw [congrFun hgrid i] at hH hC hp hgram
  change H.PosDef at hH
  let S : Matrix (Site s s) (Site s s) ℝ := 1 - Q * H⁻¹ * Qᵀ
  have hSym : ∀ x y, S x y = S y x := by
    have hc : (H⁻¹).IsHermitian := hH.inv.isHermitian
    have hct : (H⁻¹)ᵀ = H⁻¹ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hc.eq
    have he : Sᵀ = S := by
      simp only [S, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, hct, Matrix.mul_assoc]
    intro x y
    exact congrFun (congrFun he y) x
  let D' : Matrix (RowOf (Site s s)) (Site s s) ℝ :=
    rowKer U.step Cl.c₀ ((𝒯.ops i).fold P U).root'
  change D'ᵀ * D' = S at hgram
  have hGram : kerMul (kerT I.rows') I.rows' = S := by
    funext x y
    have he : (D'ᵀ * D') x y = S x y := congrFun (congrFun hgram x) y
    rw [Matrix.mul_apply] at he
    change (∑ r, D' r x * D' r y) = S x y at he
    dsimp only [I, FormalTower.input, formalInput, FormalInput.rows']
    rw [hreg.c₀_eq]
    simpa only [kerMul, kerT, tsum_fintype] using he
  change driftFiniteMap Q ((T.eval 0).fold P) 0 2 J w = driftFoldedFormalJets I 0 2 J w
  rw [DriftTorusMatch.leading_entry I S hSym hGram]
  rw [DriftMapFold.zero_time_scalar_entry Q _ (by rw [hk]; exact hSym), hk]

end SigmaModel.DriftFoldedJets
