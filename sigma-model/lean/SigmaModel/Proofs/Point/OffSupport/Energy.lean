module

public import SigmaModel.Proofs.Point.Dissipation.WeightedHeat

/-! Scalar dissipation combined with a weighted form energy, L7466–L7488. -/

public section

open scoped InnerProductSpace NNReal

namespace SigmaModel.RangeOffSupport

open Bg Spectrum RangeDissipationTools

section
variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The gradient component of a single-valued graph is unique. -/
theorem gradient_unique {G : Submodule ℂ (WithLp 2 (E × F))}
    (hG : IsClosedGraph G) {f : E} {v w : F}
    (hv : WithLp.toLp 2 (f, v) ∈ G) (hw : WithLp.toLp 2 (f, w) ∈ G) : v = w := by
  have h := G.sub_mem hv hw
  have hh : WithLp.toLp 2 ((0 : E), v - w) ∈ G := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using h
  exact sub_eq_zero.mp (hG.single_valued _ hh)

/-- The squared norm derivative of scalar heat equals minus twice its graph energy. -/
theorem scalar_energy_deriv
    {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}
    (hP : IsFormCalculus G P) (f : E) (s : ℝ) (hs : 0 < s) (v : F)
    (hv : WithLp.toLp 2 (Spectrum.heat P s f, v) ∈ G) :
    HasDerivAt (fun t => ‖Spectrum.heat P t f‖ ^ 2) (-2 * ‖v‖ ^ 2) s := by
  obtain ⟨_, _, _, _, hg, hd⟩ := SpectrumSmoothing.proof _ _ _ P hP s f hs
  let h := P (fun r => (r : ℂ) * Spectrum.heatSymbol s r) f
  change HasDerivAt (fun t => Spectrum.heat P t f) (-h) s at hd
  obtain ⟨d, hdg, hadj⟩ := hg
  have he := gradient_unique hP.graph hdg hv
  subst d
  have hi := hadj _ hv
  change ⟪h, Spectrum.heat P s f⟫_ℂ = ⟪v, v⟫_ℂ at hi
  have hr := congrArg RCLike.re hi
  rw [inner_self_eq_norm_sq] at hr
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hsq := hd.norm_sq
  rw [real_inner_eq_re_inner, inner_neg_right, map_neg, inner_re_symm,
    hr] at hsq
  convert hsq using 1
  ring

/-- Adding scalar energy to weighted form energy absorbs the inhomogeneous dissipation
term in Grönwall. The initial weighted gradient must vanish. -/
theorem off_support_energy
    {G : Submodule ℂ (WithLp 2 (E × F))} {Q : Submodule ℂ (WithLp 2 (F × H))}
    {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} {R : (ℝ≥0 → ℂ) → F →L[ℂ] F}
    (hP : IsFormCalculus G P) (hR : IsFormCalculus Q R)
    (M : F →L[ℂ] F) (K : ℝ) (hK : 0 ≤ K)
    (hgen : ∀ v h, IsGenerator Q v h →
      -RCLike.re ⟪M v, M h⟫_ℂ ≤ K / 2 * (‖M v‖ ^ 2 + ‖v‖ ^ 2))
    (f : E) (v : F) (hzero : M v = 0)
    (hgraph : ∀ s, 0 < s →
      WithLp.toLp 2 (Spectrum.heat P s f, Spectrum.heat R s v) ∈ G)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖M (Spectrum.heat R t v)‖ ^ 2 ≤ K * Real.exp (K * t) * ‖f‖ ^ 2 := by
  let V (s : ℝ) := Spectrum.heat R s v
  let B (s : ℝ) := ‖M (V s)‖ ^ 2 + (K / 2) * ‖Spectrum.heat P s f‖ ^ 2
  have hcV : Continuous V := (SpectrumHeatSemigroup.proof _ _ _ R hR).1 v
  have hcF := (SpectrumHeatSemigroup.proof _ _ _ P hP).1 f
  have hcB : Continuous B :=
    ((M.continuous.comp hcV).norm.pow 2).add ((hcF.norm.pow 2).const_mul _)
  have hd (s : ℝ) (hs : 0 < s) : ∃ b, HasDerivAt B b s ∧ b ≤ K * B s := by
    obtain ⟨_, _, _, _, hg, hd⟩ := SpectrumSmoothing.proof _ _ _ R hR s v hs
    let h := R (fun r => (r : ℂ) * Spectrum.heatSymbol s r) v
    change HasDerivAt V (-h) s at hd
    have hm := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd
    change HasDerivAt (fun u => M (V u)) (M (-h)) s at hm
    let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
    have hsq := hm.norm_sq
    rw [map_neg, real_inner_eq_re_inner, inner_neg_right, map_neg] at hsq
    have hf := scalar_energy_deriv hP f s hs (V s) (hgraph s hs)
    refine ⟨_, hsq.add (hf.const_mul (K / 2)), ?_⟩
    have hp := hgen (V s) h hg
    change _ ≤ K * (‖M (V s)‖ ^ 2 + (K / 2) * ‖Spectrum.heat P s f‖ ^ 2)
    nlinarith only [hp, sq_nonneg (K * ‖Spectrum.heat P s f‖)]
  have hbound := exponential_bound hcB hd ht
  have hR0 : Spectrum.heat R 0 = 1 := by
    rw [Spectrum.heat, show Spectrum.heatSymbol 0 = fun _ => 1 by
      funext r; simp [Spectrum.heatSymbol], hR.calculus.one]
  have hP0 : Spectrum.heat P 0 = 1 := by
    rw [Spectrum.heat, show Spectrum.heatSymbol 0 = fun _ => 1 by
      funext r; simp [Spectrum.heatSymbol], hP.calculus.one]
  have he : B 0 = (K / 2) * ‖f‖ ^ 2 := by
    simp [B, V, hR0, hP0, hzero]
  rw [he] at hbound
  calc
    _ ≤ B t := by
      dsimp [B, V]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ Real.exp (K * t) * ((K / 2) * ‖f‖ ^ 2) := hbound
    _ ≤ _ := by
      have hh := mul_nonneg (Real.exp_nonneg (K * t)) (sq_nonneg ‖f‖)
      nlinarith only [mul_nonneg hK hh]

end

end SigmaModel.RangeOffSupport
