module

public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets
public import SigmaModel.Statements.Step.JetAssembly
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Convert ordinary parameter-jet estimates to the tested rotation jets used
in LowWindowRetainedBound, L2028–L2038. -/

public section

namespace SigmaModel.WindowRetained

variable {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜] {n r : ℕ}
  {T : Periods G} {u : ℝ} {Y : G} {E : Finset (EdgeOf G)}

/-- A fixed uniform operator-norm budget for each tested rotation path bounds
the particular mixed derivative used by SmoothLe. -/
theorem smoothLe_of_path_jets (f : Config G n → 𝕜) (N : ℝ)
    (hsm : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n), ContDiffAt ℝ r (fun t => f (rotateSpins A t V)) 0)
    (hjet : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      ∀ m ≤ r, ∀ A : Fin m → G → Skew n,
        (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          u * (1 + (T.graphDist x Y : ℝ)) ^ 8 * ‖v‖) →
        LiftFlatScore.JetAt r (fun t => f (rotateSpins A t V)) 0 N) :
    T.SmoothLe r u Y E f ((r + 1 : ℝ) * N) := by
  classical
  refine ⟨hsm,fun _ => N,by simp,?_⟩
  intro m hm V hV A hA
  have h := hjet V hV m hm A hA
  let L := iteratedFDeriv ℝ m (fun t => f (rotateSpins A t V)) (0 : Fin m → ℝ)
  have hp : (∏ j : Fin m, ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) := by
        gcongr with j
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
          by_cases hi : i = j <;> simp [hi]
      _ = 1 := by simp
  exact ((L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans
    (h.2 m hm)

/-- Restrict a tested smoothness estimate to a lower derivative order. -/
theorem smoothLe_restrict_order {r' : ℕ} (hr : r' ≤ r) (hu : 0 ≤ u)
    {f : Config G n → 𝕜} {N : ℝ}
    (h : T.SmoothLe r u Y E f N) : T.SmoothLe r' u Y E f N :=
  ⟨fun V hV m A => (h.1 V hV m A).of_le (by exact_mod_cast hr),
    Tools.jetLe_mono_order h.2 hr hu⟩

end SigmaModel.WindowRetained
