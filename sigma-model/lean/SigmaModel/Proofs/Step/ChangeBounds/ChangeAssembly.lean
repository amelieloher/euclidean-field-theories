module

public import SigmaModel.Proofs.Step.ChangeBounds.GeometryTools

/-! # Closure of local mask changes under the sums in L2116–L2137. -/

public section

namespace SigmaModel.ChangeFamily.IsSupported

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  {T : Periods G} {u : ℝ}

theorem add {F H : ChangeFamily 𝕜 n G} (hf : F.IsSupported T u)
    (hh : H.IsSupported T u) : (F + H).IsSupported T u := by
  constructor
  · intro Y P
    exact (hf.measurable Y P).add (hh.measurable Y P)
  · intro Y P V W h
    change F Y P V + H Y P V = F Y P W + H Y P W
    rw [hf.depends Y P h, hh.depends Y P h]
  · intro Y P g V
    change F Y P (rotConfig g V) + H Y P (rotConfig g V) = F Y P V + H Y P V
    rw [hf.invariant, hh.invariant]
  · intro Y P V h
    by_contra hc
    apply h
    change F Y P V + H Y P V = 0
    rw [not_ne_iff.mp (fun hn => hc (hf.connected Y P V hn)),
      not_ne_iff.mp (fun hn => hc (hh.connected Y P V hn)), add_zero]
  · intro Y P V h
    change F Y P V + H Y P V = 0
    rw [hf.short_zero Y P V h, hh.short_zero Y P V h, add_zero]

theorem tsum {I : Type} [Countable I] {F : I → ChangeFamily 𝕜 n G}
    (h : ∀ i, (F i).IsSupported T u) :
    ChangeFamily.IsSupported T u (fun Y P V => ∑' i, F i Y P V) := by
  constructor
  · intro Y P
    exact Measurable.tsum fun i => (h i).measurable Y P
  · intro Y P V W hVW
    exact tsum_congr fun i => (h i).depends Y P hVW
  · intro Y P g V
    exact tsum_congr fun i => (h i).invariant Y P g V
  · intro Y P V hn
    by_contra hc
    apply hn
    exact (tsum_congr fun i =>
      not_ne_iff.mp (fun hne => hc ((h i).connected Y P V hne))).trans tsum_zero
  · intro Y P V hV
    exact (tsum_congr fun i => (h i).short_zero Y P V hV).trans tsum_zero

theorem ofReal {F : ChangeFamily ℝ n G} (h : F.IsSupported T u) :
    ChangeFamily.IsSupported T u (fun Y P V => (F Y P V : 𝕜)) := by
  refine ⟨fun Y P => RCLike.continuous_ofReal.measurable.comp (h.measurable Y P),
    fun Y P V W hVW => congrArg RCLike.ofReal (h.depends Y P hVW),
    fun Y P g V => congrArg RCLike.ofReal (h.invariant Y P g V), ?_, ?_⟩
  · intro Y P V hn
    apply h.connected Y P V
    intro hz
    apply hn
    simp [hz]
  · intro Y P V hV
    simp [h.short_zero Y P V hV]

theorem const_mul (c : 𝕜) {F : ChangeFamily 𝕜 n G} (h : F.IsSupported T u) :
    ChangeFamily.IsSupported T u (fun Y P V => c * F Y P V) := by
  refine ⟨fun Y P => (h.measurable Y P).const_mul c,
    fun Y P V W hVW => congrArg (c * ·) (h.depends Y P hVW),
    fun Y P g V => congrArg (c * ·) (h.invariant Y P g V), ?_, ?_⟩
  · intro Y P V hn
    apply h.connected Y P V
    intro hz
    apply hn
    simp [hz]
  · intro Y P V hV
    simp [h.short_zero Y P V hV]

end SigmaModel.ChangeFamily.IsSupported
