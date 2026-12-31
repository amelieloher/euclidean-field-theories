module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Defs.Sec09a.Information

/-!
# Informations and displacements of a sampled crossing

Lemma 9.5, Section 9.3 ((9.9)).

The path `Y` is sampled from `𝔉_N` under `P_* = heightSampledLaw … N` on `Ω × Path`, and `k` is
uniform on a run, independent of the noise and of `Y`. A conditional information given `k` and a
σ-field of the noise, "averaged over" the conditioning (Section 9.1), is the average over
`k` of the conditional informations at fixed `k`: since `k` is independent of `(ξ, Y)` and takes
finitely many values, conditioning on `k` amounts to fixing it.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

variable (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]

/-- `I_i = I([Y_k]_i, [Y_{k+s}]_i ; ξ_{[k,k+s]} | ξ_{[0,k]}, k)` for `k` uniform on the run
`a, …, a+n-1`, in `[0, ∞]`.

Lemma 9.5 (ii). -/
def crossingInfoPast (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N : ℝ) (a n s : ℕ) (i : ℤ) :
    ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico a (a + n),
    condMutualInfo (heightSampledLaw η d v P ξ N)
      (fun p : Ω × Path => (squareIndex i (p.2 k), squareIndex i (p.2 ((k + s : ℕ) : ℝ))))
      (pathNoiseSigma ξ (timeSlab k ((k + s : ℕ) : ℝ))) (pathNoiseSigma ξ (timeSlab 0 k))

/-- The same information with the future noise `ξ_{[k+s,N]}` in place of `ξ_{[0,k]}`:
`I([Y_k]_i, [Y_{k+s}]_i ; ξ_{[k,k+s]} | ξ_{[k+s,N]}, k)`.

Lemma 9.5: "and the same bound holds with `ξ_{[k+s,N]}` in place of `ξ_{[0,k]}`". -/
def crossingInfoFuture (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N : ℝ) (a n s : ℕ) (i : ℤ) :
    ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico a (a + n),
    condMutualInfo (heightSampledLaw η d v P ξ N)
      (fun p : Ω × Path => (squareIndex i (p.2 k), squareIndex i (p.2 ((k + s : ℕ) : ℝ))))
      (pathNoiseSigma ξ (timeSlab k ((k + s : ℕ) : ℝ)))
      (pathNoiseSigma ξ (timeSlab ((k + s : ℕ) : ℝ) N))

/-- The mean squared displacement `E_*[|Y_{k+s} - Y_k|²]` over the sampled path and `k` uniform on
the run.

Lemma 9.5, Lemma 9.6. -/
def meanSquaredDisplacement (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N : ℝ) (a n s : ℕ) : ℝ :=
  runAverage a n fun k =>
    ∫ p : Ω × Path, ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2 ∂heightSampledLaw η d v P ξ N

/-- The informations `I^-` and `I^+` of the two neighbouring noises about the positions at the cuts
`k₁ = k - s̄`, `k₂ = k`, `k₃ = k + s`, `k₄ = k + s + s̄`, for `k` uniform on the integers of
`[N/3, N/2]`, at meshes `i₁ ≤ i₂` ((9.9)):
`I^- = I([Y_{k₁}]_{i₂}, [Y_{k₂}]_{i₂}, [Y_{k₂}]_{i₁} ; ξ_{[k₁,k₂]} | ξ_{[0,k₁]}, k)`.

Section 9.3. -/
def neighbourInfoPast (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N sbar : ℕ) (i₁ i₂ : ℤ) :
    ℝ≥0∞ :=
  ((levelRun N).card : ℝ≥0∞)⁻¹ * ∑ k ∈ levelRun N,
    condMutualInfo (heightSampledLaw η d v P ξ N)
      (fun p : Ω × Path => ((squareIndex i₂ (p.2 ((k - sbar : ℕ) : ℝ)),
        squareIndex i₂ (p.2 k)), squareIndex i₁ (p.2 k)))
      (pathNoiseSigma ξ (timeSlab ((k - sbar : ℕ) : ℝ) k))
      (pathNoiseSigma ξ (timeSlab 0 ((k - sbar : ℕ) : ℝ)))

/-- `I^+ = I([Y_{k₃}]_{i₂}, [Y_{k₄}]_{i₂}, [Y_{k₃}]_{i₁}, [Y_{k₂}]_{i₁} - [Y_{k₃}]_{i₁} ;
ξ_{[k₃,k₄]} | ξ_{[k₄,N]}, k)` ((9.9)).

Section 9.3. -/
def neighbourInfoFuture (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N s sbar : ℕ) (i₁ i₂ : ℤ) :
    ℝ≥0∞ :=
  ((levelRun N).card : ℝ≥0∞)⁻¹ * ∑ k ∈ levelRun N,
    condMutualInfo (heightSampledLaw η d v P ξ N)
      (fun p : Ω × Path => (((squareIndex i₂ (p.2 ((k + s : ℕ) : ℝ)),
        squareIndex i₂ (p.2 ((k + s + sbar : ℕ) : ℝ))), squareIndex i₁ (p.2 ((k + s : ℕ) : ℝ))),
        squareIndex i₁ (p.2 k) - squareIndex i₁ (p.2 ((k + s : ℕ) : ℝ))))
      (pathNoiseSigma ξ (timeSlab ((k + s : ℕ) : ℝ) ((k + s + sbar : ℕ) : ℝ)))
      (pathNoiseSigma ξ (timeSlab ((k + s + sbar : ℕ) : ℝ) N))

end KPZ
