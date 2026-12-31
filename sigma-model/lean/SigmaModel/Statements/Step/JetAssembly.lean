module

public import SigmaModel.Defs.Step.Over

/-! Addition of tested jets (l.step.restore/moments, L2030–L2060). -/

@[expose] public section


namespace SigmaModel


variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  {T : Periods G} {r : ℕ} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

theorem Periods.SmoothLe.add {f g : Config G n → 𝕜} {A B : ℝ}
    (hf : T.SmoothLe r u o E f A) (hg : T.SmoothLe r u o E g B) :
    T.SmoothLe r u o E (f + g) (A + B) := by
  obtain ⟨sf, a, ha, ja⟩ := hf
  obtain ⟨sg, b, hb, jb⟩ := hg
  refine ⟨fun q hq m Z => (sf q hq m Z).add (sg q hq m Z), fun j => a j + b j,
    by rw [Finset.sum_add_distrib]; exact add_le_add ha hb, ?_⟩
  intro j hj q hq Z hZ
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have h := iteratedFDeriv_add_apply ((sf q hq j Z).of_le hj') ((sg q hq j Z).of_le hj')
  change ‖iteratedFDeriv ℝ j ((fun z => f (rotateSpins Z z q)) +
    fun z => g (rotateSpins Z z q)) 0 _‖ ≤ _
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (ja j hj q hq Z hZ) (jb j hj q hq Z hZ))

theorem Periods.SmoothLe.sub_chain {f g h : Config G n → 𝕜} {A B : ℝ}
    (hf : T.SmoothLe r u o E (fun V => f V - g V) A)
    (hg : T.SmoothLe r u o E (fun V => g V - h V) B) :
    T.SmoothLe r u o E (fun V => f V - h V) (A + B) := by
  have he : (fun V => f V - g V) + (fun V => g V - h V) = fun V => f V - h V := by
    funext V
    change (f V - g V) + (g V - h V) = f V - h V
    abel
  rw [← he]
  exact hf.add hg

end SigmaModel
