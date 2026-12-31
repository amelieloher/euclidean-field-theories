module

public import SigmaModel.Statements.Step.JetAssembly
public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! Multiplication of Taylor errors, LowWindowRetainedBound, L2038–L2048. -/

public section

namespace SigmaModel.WindowRetained

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
  {f g : Config G n → 𝕜} {N M : ℝ}

/-- The product bound for tested smooth jets includes their differentiability. -/
theorem smoothLe_mul (hu : 0 < u)
    (hf : T.SmoothLe r u o E f N) (hg : T.SmoothLe r u o E g M) :
    T.SmoothLe r u o E (fun q => f q * g q)
      (((r + 1 : ℝ) ^ (r + 3) * (r.factorial : ℝ)) * N * M) := by
  exact ⟨fun q hq j A => (hf.1 q hq j A).mul (hg.1 q hq j A),
    Tools.jetLe_mul hu hf.2 hg.2 hf.1 hg.1⟩

/-- Replacing two leading factors gives a sixth-order error when the factors have second
order budgets and their individual remainders have fourth order budgets. -/
theorem smoothLe_product_error {F H : Config G n → 𝕜} {A B : ℝ} (hu : 0 < u)
    (hg : T.SmoothLe r u o E g M) (hF : T.SmoothLe r u o E F N)
    (hf : T.SmoothLe r u o E (fun q => f q - F q) A)
    (hh : T.SmoothLe r u o E (fun q => g q - H q) B) :
    T.SmoothLe r u o E (fun q => f q * g q - F q * H q)
      (((r + 1 : ℝ) ^ (r + 3) * (r.factorial : ℝ)) * A * M +
        ((r + 1 : ℝ) ^ (r + 3) * (r.factorial : ℝ)) * N * B) := by
  have h₁ := smoothLe_mul hu hf hg
  have h₂ := smoothLe_mul hu hF hh
  have he : (fun q => f q * g q - F q * H q) =
      (fun q => (f q - F q) * g q) + (fun q => F q * (g q - H q)) := by
    funext q
    change _ = (f q - F q) * g q + F q * (g q - H q)
    ring
  rw [he]
  exact h₁.add h₂

end SigmaModel.WindowRetained
