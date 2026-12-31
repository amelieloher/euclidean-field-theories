module

public import SigmaModel.Proofs.Exp.WeightFactor.JetProduct
public import SigmaModel.Proofs.Exp.WeightFactor.MarkedRatio
public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets

/-! # Compulsory and optional factor differences from the exponent jets (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical Filter
open scoped Topology Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform bounded jet of the same cutoff multiplies the optional exponent difference. -/
theorem power_factor_difference (r : ℕ) (i : Fin 3) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ 0, ∀ (f g a : E → ℝ) (t : ℝ),
      LiftFlatScore.JetAt r f 0 B → LiftFlatScore.JetAt r g 0 B →
      LiftFlatScore.JetAt r a 0 D → LiftFlatScore.JetAt r (fun z => f z-g z) 0 t →
      LiftFlatScore.JetAt r (fun z => (a z : 𝕜)*StepOn.powerPart i (f z : 𝕜) -
        (a z : 𝕜)*StepOn.powerPart i (g z : 𝕜)) 0 (C*t) := by
  obtain ⟨C,hC,H⟩ := powerPart_difference (E := E) r i B hB
  refine ⟨(2:ℝ)^r*D*C,by positivity,fun f g a t hf hg ha hd => ?_⟩
  have H' := (ha.mul (H f g 0 t hf hg hd))
  have h := cast_real_jet (𝕜 := 𝕜) H'
  have he : (fun z => (a z : 𝕜)*StepOn.powerPart i (f z : 𝕜) -
        (a z : 𝕜)*StepOn.powerPart i (g z : 𝕜)) =
      fun z => ((a z*(StepOn.powerPart i (f z)-StepOn.powerPart i (g z)) : ℝ) : 𝕜) := by
    funext z
    rw [powerPart_cast,powerPart_cast,RCLike.ofReal_mul,RCLike.ofReal_sub,mul_sub]
  rw [he]
  convert h using 1
  ring

/-- If the common cutoff vanishes in a germ, the optional-factor difference has zero jet. -/
theorem zero_cutoff_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') {j r : ℕ} (A : Fin j → G' → Skew n)
    (κ : TermKind) (o : G') (P : Finset G') (i : Fin 3)
    (hu : 0 < X.u) (hK : 0 < X.Kc)
    (hsmall : ¬ X.IsSmall s (wide X.g X.T' X.M 10 (X.place (.term κ o P 0)))) :
    LiftFlatScore.JetAt r (fun z => X.factor {s with V := rotateSpins A z s.V} (.term κ o P i) -
      Y.factor {s with V := rotateSpins A z s.V} (.term κ o P i)) 0 0 := by
  have H := IntegralBase.att_zero_germ X s A (X.place (.term κ o P 0)) hu hK hsmall
  have he : (fun z => X.factor {s with V := rotateSpins A z s.V} (.term κ o P i) -
      Y.factor {s with V := rotateSpins A z s.V} (.term κ o P i)) =ᶠ[nhds 0]
      fun _ => 0 := by
    filter_upwards [H] with z hz
    have hplace : Y.place (.term κ o P i) = X.place (.term κ o P 0) := by
      rw [h.same]; rfl
    have hx : X.att {s with V := rotateSpins A z s.V} (X.place (.term κ o P i)) = 0 := hz
    have hy : Y.att {s with V := rotateSpins A z s.V} (Y.place (.term κ o P i)) = 0 := by
      rw [hplace,← h.att]; exact hz
    simp only [StepOn.factor,hx,hy,RCLike.ofReal_zero,zero_mul,sub_self]
  have hzero : LiftFlatScore.JetAt r (fun _ : Fin j → ℝ => (0:𝕜)) 0 0 := by
    simpa only [norm_zero] using LiftFlatScore.JetAt.const r (0:𝕜) (0:Fin j → ℝ)
  exact hzero.congr he

end SigmaModel.WeightFactor
