module

public import SigmaModel.Proofs.Drift.FoldedJets.FoldedSetup
public import SigmaModel.Proofs.Drift.FoldedJets.DiagonalCoefficient
public import SigmaModel.Proofs.Drift.JetDefects.Coefficients
public import SigmaModel.Proofs.Drift.FoldedJets.EnergyHomogeneity
public import SigmaModel.Proofs.Drift.JetDefects.TimeSmooth
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth

/-!
# Extraction from the common finite action reconstruction,
L2264–2271 and L2296–2302.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open DriftJetDefects DriftFiniteConditionalAux DriftWard Filter
open scoped Matrix Topology

noncomputable section

structure ReadoutInput (d L s : ℕ) [NeZero L] [NeZero s] where
  D : FoldedSetup (L*s) d (Site s s)
  grid : StepGrid
  weight_sum : ∑ k : grid.block, grid.weight k = 1
  q_eq : D.data.Q = fun y x => ∑ k : grid.block,
    if (Periods.square (L*s) (L*s)).siteOf grid (Periods.square s s) y k = x
    then grid.weight k else 0

namespace ReadoutInput

variable {d L s : ℕ} [NeZero L] [NeZero s] (S : ReadoutInput d L s)

def Q := S.D.data.Q
def V := S.D.data.T
def C := S.D.data.C

theorem row_sum (y : Site s s) : ∑ x, S.Q y x = 1 := S.D.data.rows y

theorem quartic_multilinear (t : ℝ) (I : Fin 4 → Site (L*s) (L*s)) :
    ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (S.V t).F I w = A w := S.D.data.multiF t I

theorem sextic_multilinear (t : ℝ) (I : Fin 6 → Site (L*s) (L*s)) :
    ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (S.V t).G I w = A w := S.D.data.multiG t I

theorem map_smooth (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin m → Site s s) (w : Fin m → Amb d) :
    ContDiffAt ℝ 2 (fun t => driftFiniteMap S.Q (S.V t) t m I w) 0 :=
  map_path_smooth (fun k : S.grid.block => S.grid.weight k) S.weight_sum
    (fun y k => (Periods.square (L*s) (L*s)).siteOf S.grid (Periods.square s s) y k)
    S.Q S.q_eq S.V 2 m hm S.quartic_multilinear S.sextic_multilinear
    (fold_quartic_mix S.D.rate S.D.localJet S.D.I.fine)
    (fold_sextic_mix S.D.T S.D.I.fine) I w S.D.data.smoothK S.D.data.positive
    (S.D.data.positive_near.mono fun _ ht => ht.inv.posSemidef)

theorem action_reconstruct (fallback : Site (L*s) (L*s) × Fin d)
    (v : Site s s → Amb d) :
    ∀ᶠ t in 𝓝 0, driftFiniteOutputAction S.Q (S.V t) t v =
      (driftFiniteMap S.Q (S.V t) t 2).diag v / 2 +
      t * (driftFiniteMap S.Q (S.V t) t 4).diag v / 24 +
      t^2 * (driftFiniteMap S.Q (S.V t) t 6).diag v / 720 + driftFiniteAreaAction t v := by
  filter_upwards [S.D.data.positive_near] with t ht
  exact output_action_reconstruct (fun k : S.grid.block => S.grid.weight k) S.weight_sum
    (fun y k => (Periods.square (L*s) (L*s)).siteOf S.grid (Periods.square s s) y k)
    (S.V t) S.Q S.q_eq (S.quartic_multilinear t) (S.sextic_multilinear t)
    ht.inv.posSemidef fallback t v

end ReadoutInput

variable {d L s : ℕ} [NeZero L] [NeZero s] (S : ReadoutInput d L s)

def mapPath (m : ℕ) (t : ℝ) : DriftTensor d (Site s s) m :=
  driftFiniteMap S.Q (S.V t) t m

theorem map_diag_smooth (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) (v : Site s s → Amb d) :
    ContDiffAt ℝ 2 (fun t => (mapPath S m t).diag v / m.factorial) 0 := by
  unfold DriftTensor.diag
  exact (ContDiffAt.sum fun J _ => S.map_smooth m hm J _).div_const _

theorem map_diag_coefficients (fallback : Site (L*s) (L*s) × Fin d) (v : Site s s → Amb d) :
    let f (t : ℝ) := driftFiniteEffectiveAction S.Q (S.V t) t v -
      driftFiniteEffectiveAction S.Q (S.V t) t 0
    driftFiniteCoeff 1 f = diagonalCoeff (mapPath S 2) 1 v +
      diagonalCoeff (mapPath S 4) 0 v ∧
    driftFiniteCoeff 2 f = diagonalCoeff (mapPath S 2) 2 v +
      diagonalCoeff (mapPath S 4) 1 v + diagonalCoeff (mapPath S 6) 0 v := by
  intro f
  have h := S.action_reconstruct fallback v
  have he : f =ᶠ[𝓝 0] fun t => (mapPath S 2 t).diag v / (2:ℕ).factorial +
      t*((mapPath S 4 t).diag v / (4:ℕ).factorial) +
      t^2*((mapPath S 6 t).diag v / (6:ℕ).factorial) := by
    filter_upwards [h] with t ht
    unfold driftFiniteOutputAction at ht
    unfold f mapPath
    norm_num at ⊢
    linarith
  have hh := time_coefficients (map_diag_smooth S 2 (.inl rfl) v)
    (map_diag_smooth S 4 (.inr (.inl rfl)) v) (map_diag_smooth S 6 (.inr (.inr rfl)) v)
  rw [coeff_congr he 1,coeff_congr he 2]
  simpa only [diagonalCoeff,driftFiniteCoeff,Nat.factorial_one,Nat.factorial_zero,
    Nat.cast_one,div_one,iteratedDeriv_zero,show (2:ℕ).factorial = 2 by decide,
    Nat.cast_ofNat] using hh

theorem map_diag_coeff_smooth (j m : ℕ) (hj : j ≤ 2) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    {r : ℕ∞} : ContDiff ℝ r (diagonalCoeff (mapPath S m) j) :=
  diagonal_coeff_smooth _ j (fun t => map_entry_multilinear S.Q (S.V t) t)
    (fun J w => (S.map_smooth m hm J w).of_le (by exact_mod_cast hj))

theorem map_diag_coeff_read (j m l : ℕ) (hj : j ≤ 2) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin l → Site s s) (w : Fin l → Amb d) :
    driftDerivative (diagonalCoeff (mapPath S m) j) I w =
      if l = m then driftFiniteCoeff j (fun t => mapPath S l t I w) else 0 := by
  rw [diagonal_coeff_mixed (mapPath S m) j l I w
    (fun t => map_entry_multilinear S.Q (S.V t) t)
    (fun J w => (S.map_smooth m hm J w).of_le (by exact_mod_cast hj))]
  have he (t : ℝ) : driftDerivative (fun v => (mapPath S m t).diag v / m.factorial) I w =
      if l = m then mapPath S l t I w else 0 := by
    let f (v : Site s s → Amb d) :=
      (if m = 2 then driftFiniteQuadratic (1-S.Q*S.C t*S.Qᵀ) v else 0) +
      (if m = 2 then t*(driftGaussianTerms S.Q (S.V t) (S.C t) v).1
        else if m = 4 then (driftGaussianTerms S.Q (S.V t) (S.C t) v).1 else 0) +
      t^(3-m/2)*(driftGaussianTerms S.Q (S.V t) (S.C t) v).2
    have hf : ContDiffAt ℝ ⊤ f 0 := by
      have hg := DriftPlaneMap.gaussian_terms_smooth (n := ⊤) S.Q (S.V t) (S.C t)
        (fun y => (S.row_sum y).trans_ne one_ne_zero)
        (S.quartic_multilinear t) (S.sextic_multilinear t)
      have hq : ContDiff ℝ ⊤ (driftFiniteQuadratic (d := d) (1-S.Q*S.C t*S.Qᵀ)) := by
        unfold driftFiniteQuadratic
        apply ContDiff.div_const
        apply ContDiff.sum
        intro x _
        apply ContDiff.sum
        intro y _
        exact contDiff_const.mul ((contDiff_apply _ _ x).inner ℝ (contDiff_apply _ _ y))
      have h₁ : ContDiff ℝ ⊤ (fun v => if m = 2 then t*(driftGaussianTerms S.Q (S.V t)
          (S.C t) v).1 else if m = 4 then (driftGaussianTerms S.Q (S.V t) (S.C t) v).1
          else 0) := by
        split_ifs
        · exact contDiff_const.mul hg.1
        · exact hg.1
        · exact contDiff_const
      have h₀ : ContDiff ℝ ⊤ (fun v : Site s s → Amb d => if m = 2 then
          driftFiniteQuadratic (1-S.Q*S.C t*S.Qᵀ) v else 0) := by
        split_ifs
        · exact hq
        · exact contDiff_const
      exact ((h₀.add h₁).add (contDiff_const.mul hg.2)).contDiffAt
    have hmap : mapPath S m t = driftDerivative f := rfl
    rw [hmap,diagonal_read_derivative f hf l I w]
    split_ifs with h
    · subst l
      rfl
    · rfl
  simp_rw [he]
  split_ifs
  · rfl
  · simp [driftFiniteCoeff]

end

end SigmaModel.DriftFoldedJets


