module

public import YMFlow.M2.Proofs.FixedField.S1.TorusJet

/-!
# l.fixedfield: the limits `L_c → ∞` of the symmetrised derivatives of `𝒢^{L_c}`, `𝓗^{L_c}`

From `IsBlockAverage K W P` and `torus_jets`, for critical families at fixed radii on every torus.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric Equiv

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}

/-- The symmetrised derivative of order `l` at `0` of a torus function, along projected links. -/
def symD {Lc : ℕ+} (G : Field (Torus Lc) (Lie N) → ℝ) (l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  ∑ σ : Perm (Fin l), iteratedFDeriv ℝ l G 0 (fun i => atLink (projLink Lc (es (σ i))) (Xs (σ i)))

theorem block_limits (hN : 0 < N) (H : HaarChart N) {P : ℕ → (l : ℕ) → Form N l}
    (hP : IsBlockAverage K W P) {r₀ r'₀ cH₀ : ℝ} (hB₀ : CritField.Body K (W 0) r₀ r'₀)
    (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    (UstarF : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hT₀ : ∀ Lc, CritT K (W 0) Lc r₀ r'₀ cH₀ (UstarF Lc)) :
    (∀ es Xs, Tendsto (fun Lc => 1 / 2 * symD (Gc K W (UstarF Lc)) 2 es Xs) atTop (𝓝 (P 0 2 es Xs))) ∧
    (∀ es Xs, Tendsto (fun Lc => 1 / 6 * symD (Gc K W (UstarF Lc)) 3 es Xs) atTop (𝓝 (P 1 3 es Xs))) ∧
    (∀ es Xs, Tendsto (fun Lc => 1 / 24 * symD (Gc K W (UstarF Lc)) 4 es Xs) atTop (𝓝 (P 2 4 es Xs))) ∧
    (∀ es Xs, Tendsto (fun Lc => 1 / 2 * symD (Hc K W (UstarF Lc)) 2 es Xs) atTop (𝓝 (P 2 2 es Xs))) := by
  obtain ⟨Ptor, hTB, hCD, hlim⟩ := hP
  have hJ := fun Lc => torus_jets hN H (hTB Lc) hB₀ hr₀ hr'₀ hcrit (hT₀ Lc)
  have hdd : ∀ (Lc : ℕ+) (j l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      dirDeriv (Ptor Lc j) 0 (fun i => projLink Lc (es i)) Xs =
        iteratedFDeriv ℝ l (Ptor Lc j) 0 (fun i => atLink (projLink Lc (es i)) (Xs i)) :=
    fun Lc j l es Xs => dirDeriv_eq_iter ((hCD Lc j).contDiffAt.of_le (by exact_mod_cast le_top)) _ _
  refine ⟨fun es Xs => ?_, fun es Xs => ?_, fun es Xs => ?_, fun es Xs => ?_⟩
  · refine (hlim 0 2 es Xs).congr fun Lc => ?_
    rw [hdd, (hJ Lc).1]; rfl
  · refine (hlim 1 3 es Xs).congr fun Lc => ?_
    rw [hdd, (hJ Lc).2.1]; rfl
  · refine (hlim 2 4 es Xs).congr fun Lc => ?_
    rw [hdd, (hJ Lc).2.2.1]; rfl
  · refine (hlim 2 2 es Xs).congr fun Lc => ?_
    rw [hdd, (hJ Lc).2.2.2]; rfl

end YMFlow.M2.Proofs.FixedField.S1
