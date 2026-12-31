module

public import SigmaModel.Statements.Step.LowExpansionAssembly
public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! Factor size estimates from the two Taylor remainders in LowExpansionParts (L2038–L2061). -/

public section

namespace SigmaModel.LowExpansionAux

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
    {T : Periods G} {u : ℝ} {Y : G} {E : Finset (EdgeOf G)}
    {f g : Config G n → 𝕜} {N M : ℝ}

theorem smoothLe_add (hf : T.SmoothLe r u Y E f N) (hg : T.SmoothLe r u Y E g M) :
    T.SmoothLe r u Y E (fun q => f q + g q) (N + M) :=
  ⟨fun q hq j A => (hf.1 q hq j A).add (hg.1 q hq j A),
    Tools.jetLe_add hf.2 hg.2 hf.1 hg.1⟩

theorem smoothLe_neg (hf : T.SmoothLe r u Y E f N) :
    T.SmoothLe r u Y E (fun q => -f q) N := by
  refine ⟨fun q hq j A => (hf.1 q hq j A).neg, ?_⟩
  simpa only [neg_one_mul, norm_neg, norm_one, one_mul] using
    (Tools.jetLe_const_mul (-1 : 𝕜) hf.2 hf.1)

theorem smoothLe_sub (hf : T.SmoothLe r u Y E f N) (hg : T.SmoothLe r u Y E g M) :
    T.SmoothLe r u Y E (fun q => f q - g q) (N + M) := by
  simpa only [sub_eq_add_neg] using smoothLe_add hf (smoothLe_neg hg)

end SigmaModel.LowExpansionAux
