module

public import SigmaModel.Proofs.Cal.EntropyForward.General
public import SigmaModel.Proofs.Entropy.Windows.EventCount
public import SigmaModel.Proofs.Entropy.Windows.Square
public import SigmaModel.Proofs.Prob.Disintegration.ConditionalTV
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-!
# One colour of `CalEntropyForward`, P2:L4780–4793

The abstract form of Step 2 of the proof of `l.cal.entropy`. A coupling `μ` of the reference
kernel `K₀` with a kernel `K'` which is a product over the windows is given, with an exponential
bound on the simultaneous disagreements. It is restored under the changed law `T` (the output of
`T` is kept) and under the fresh reference draw from the changed input. The disagreements are
counted by the entropy inequality, and the restricted outputs are compared by the entropy of a
product.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyForward

universe uΩ uV uZ uW uι uX

variable {Ω : Type uΩ} {V : Type uV} {Z : Type uZ} {W : Type uW} [MeasurableSpace Ω]
  [MeasurableSpace V] [MeasurableSpace Z] [MeasurableSpace W] {ι : Type uι} [Fintype ι]
  {X : ι → Type uX} [∀ a, MeasurableSpace (X a)] [∀ a, StandardBorelSpace (X a)]
  [∀ a, MeasurableEq (X a)]

/-- The data of one colour: the changed law, its input and output, the reference kernels and the
coupling with the restricted outputs. -/
structure ColourData (Ω : Type uΩ) (V : Type uV) (Z : Type uZ) (W : Type uW)
    [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Z] [MeasurableSpace W]
    {ι : Type uι} [Fintype ι] (X : ι → Type uX) [∀ a, MeasurableSpace (X a)] where
  P : Measure Ω
  T : Measure Ω
  f : Ω → V
  g : Ω → Z
  h : Ω → W
  K₀ : Kernel V W
  η : Kernel (V × Z) W
  read : ∀ a, W → X a
  μ : Measure ((V × W) × (∀ a, X a))
  K' : Kernel V (∀ a, X a)
  κ : ∀ a, Kernel V (X a)
  p : ℝ

/-- The hypotheses on the data of one colour. -/
structure ColourData.Valid (c : ColourData Ω V Z W X) : Prop where
  probP : IsProbabilityMeasure c.P
  probT : IsProbabilityMeasure c.T
  ac : c.T ≪ c.P
  kl : klDiv c.T c.P ≠ ∞
  measf : Measurable c.f
  measg : Measurable c.g
  meash : Measurable c.h
  markovK₀ : IsMarkovKernel c.K₀
  refLaw : c.P.map (fun z => ((c.f z, c.g z), c.h z)) =
    c.P.map (fun z => (c.f z, c.g z)) ⊗ₘ c.K₀.comap Prod.fst measurable_fst
  markovη : IsMarkovKernel c.η
  newLaw : c.T.map (fun z => ((c.f z, c.g z), c.h z)) =
    c.T.map (fun z => (c.f z, c.g z)) ⊗ₘ c.η
  measread : ∀ a, Measurable (c.read a)
  probμ : IsProbabilityMeasure c.μ
  full : c.μ.map Prod.fst = c.P.map (fun z => (c.f z, c.h z))
  markovK' : IsMarkovKernel c.K'
  restricted : c.μ.map (fun z => (z.1.1, z.2)) = c.P.map c.f ⊗ₘ c.K'
  markovκ : ∀ a, IsMarkovKernel (c.κ a)
  product : ∀ v, c.K' v = Measure.pi fun a => c.κ a v
  p_nonneg : 0 ≤ c.p
  p_le_one : c.p ≤ 1
  fails : ∀ I : Finset ι,
    c.μ.real (⋂ a ∈ I, {z | c.read a z.1.2 ≠ z.2 a}) ≤ c.p ^ I.card

omit [Fintype ι] [∀ a, StandardBorelSpace (X a)] [∀ a, MeasurableEq (X a)] in
/-- The distance of the restricted outputs of a kernel from the windows of the draw coupled with
it is at most the probability of a disagreement. -/
private theorem coupling_bound {A : Type*} [MeasurableSpace A] (m : Measure A) [SFinite m]
    (γ : Kernel A W) [IsMarkovKernel γ] (ρ : Kernel (A × W) (∀ a, X a)) [IsMarkovKernel ρ]
    (read : ∀ a, W → X a) (hread : ∀ a, Measurable (read a)) (a : ι)
    (hE : MeasurableSet {q : (A × W) × (∀ a, X a) | read a q.1.2 ≠ q.2 a}) :
    ∫⁻ v, Bg.tv ((γ.map (read a)) v) (((γ ⊗ₖ ρ).snd.map fun x => x a) v) ∂m ≤
      ((m ⊗ₘ γ) ⊗ₘ ρ) {q | read a q.1.2 ≠ q.2 a} := by
  rw [Measure.compProd_apply hE,
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hE)]
  refine lintegral_mono fun v => ?_
  have hu : Measurable (fun y : W × (∀ a, X a) => read a y.1) := (hread a).comp measurable_fst
  have hv : Measurable (fun y : W × (∀ a, X a) => y.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  have h1 : (γ.map (read a)) v = ((γ ⊗ₖ ρ) v).map (fun y => read a y.1) := by
    rw [Kernel.map_apply _ (hread a)]
    conv_lhs => rw [← Kernel.fst_compProd γ ρ]
    rw [Kernel.fst_apply, Measure.map_map (hread a) measurable_fst]
    rfl
  have h2 : ((γ ⊗ₖ ρ).snd.map fun x => x a) v = ((γ ⊗ₖ ρ) v).map (fun y => y.2 a) := by
    rw [Kernel.map_apply _ (measurable_pi_apply a), Kernel.snd_apply,
      Measure.map_map (measurable_pi_apply a) measurable_snd]
    rfl
  rw [h1, h2]
  refine (tv_map_le_disagreement _ hu hv).trans ?_
  have hE' : MeasurableSet {y : W × (∀ a, X a) | read a y.1 ≠ y.2 a} :=
    hE.preimage ((measurable_prodMk_left (x := v)).prodMap measurable_id)
  rw [Kernel.compProd_apply hE']
  rfl

/-- The estimate for one colour: the mean distances of the output windows of the changed law from
the reference are bounded by the entropy and the failure probability. -/
theorem ColourData.bound {c : ColourData Ω V Z W X} (hc : c.Valid) :
    ∑ a, (∫⁻ v, Bg.tv ((c.η.map (c.read a)) v)
        (((c.K₀.comap Prod.fst measurable_fst : Kernel (V × Z) W).map (c.read a)) v)
        ∂(c.T.map fun z => (c.f z, c.g z))).toReal ≤
      2 * ((klDiv c.T c.P).toReal + Fintype.card ι * (Real.exp 1 - 1) * c.p) +
        Real.sqrt (Fintype.card ι * ((klDiv c.T c.P).toReal / 2)) := by
  obtain ⟨P, T, f, g, h, K₀, η, read, μ, K', κ, p⟩ := c
  obtain ⟨_, _, hac, hkl, hf, hg, hh, _, hPlaw, _, hTlaw, hread, _, hfull, _, hres, _, hprod,
    hp0, hp1, hfail⟩ := hc
  dsimp only at *
  have : Nonempty ((V × W) × (∀ a, X a)) := nonempty_of_isProbabilityMeasure μ
  have : Nonempty (∀ a, X a) := this.map Prod.snd
  set inp : Ω → V × Z := fun z => (f z, g z) with hinp
  have hinpm : Measurable inp := hf.prodMk hg
  set mT := T.map inp with hmT
  set mP := P.map inp with hmP
  have : IsProbabilityMeasure mT :=
    (Measure.isProbabilityMeasure_map_iff hinpm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure mP :=
    (Measure.isProbabilityMeasure_map_iff hinpm.aemeasurable).mpr inferInstance
  set K₁ : Kernel (V × Z) W := K₀.comap Prod.fst measurable_fst with hK₁
  set ρ : Kernel (V × W) (∀ a, X a) := μ.condKernel with hρ
  have hπ : Measurable (fun y : (V × Z) × W => (y.1.1, y.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  set ρ₁ : Kernel ((V × Z) × W) (∀ a, X a) := ρ.comap _ hπ with hρ₁
  set νT := (mT ⊗ₘ η) ⊗ₘ ρ₁ with hνT
  set σT := (mT ⊗ₘ K₁) ⊗ₘ ρ₁ with hσT
  set νP := (mP ⊗ₘ K₁) ⊗ₘ ρ₁ with hνP
  have htriple : Measurable (fun z => (inp z, h z)) := hinpm.prodMk hh
  have : IsProbabilityMeasure μ := inferInstance
  -- the three entropies
  have hklν : klDiv νT νP ≤ klDiv T P := by
    rw [hνT, hνP, klDiv_compProd_left, ← hTlaw, ← hPlaw]
    exact klDiv_map_le _ _ htriple
  have hklσ : klDiv σT νP ≤ klDiv T P := by
    rw [hσT, hνP, klDiv_compProd_left, klDiv_compProd_left]
    exact klDiv_map_le _ _ hinpm
  -- the reference joint law is the coupling
  have hPfh : P.map (fun z => (f z, h z)) = (P.map f) ⊗ₘ K₀ := by
    have h1 := congrArg (fun ν => ν.map (Prod.map Prod.fst id)) hPlaw
    rw [map_compProd_comap _ _ _ measurable_fst,
      Measure.map_map (measurable_fst.prodMap measurable_id) htriple, hmP,
      Measure.map_map measurable_fst hinpm] at h1
    exact h1
  have hfst : μ.fst = P.map (fun z => (f z, h z)) := hfull
  have hμ : νP.map (Prod.map (fun y : (V × Z) × W => (y.1.1, y.2)) id) = μ := by
    have h1 : (mP ⊗ₘ K₁).map (fun y : (V × Z) × W => (y.1.1, y.2)) = μ.fst := by
      rw [hfst, ← hPlaw, Measure.map_map hπ htriple]
      rfl
    rw [hνP, hρ₁, map_compProd_comap _ _ _ hπ, h1, hρ, μ.disintegrate μ.condKernel]
  -- the failures
  set E : ι → Set (((V × Z) × W) × (∀ a, X a)) := fun a => {q | read a q.1.2 ≠ q.2 a} with hEdef
  have hEm (a : ι) : MeasurableSet (E a) :=
    (measurableSet_eq_fun ((hread a).comp (measurable_snd.comp measurable_fst))
      ((measurable_pi_apply a).comp measurable_snd)).compl
  have hfailP (I : Finset ι) : νP.real (⋂ a ∈ I, E a) ≤ p ^ I.card := by
    refine le_trans (le_of_eq ?_) (hfail I)
    have hm : MeasurableSet (⋂ a ∈ I, {z : (V × W) × (∀ a, X a) | read a z.1.2 ≠ z.2 a}) :=
      Finset.measurableSet_biInter I fun a _ =>
        (measurableSet_eq_fun ((hread a).comp (measurable_snd.comp measurable_fst))
          ((measurable_pi_apply a).comp measurable_snd)).compl
    conv_rhs => rw [← hμ]
    rw [map_measureReal_apply (hπ.prodMap measurable_id) hm]
    simp only [Set.preimage_iInter]
    rfl
  set I := (klDiv T P).toReal with hI
  set F := I + Fintype.card ι * (Real.exp 1 - 1) * p with hF
  have hcount (ν : Measure (((V × Z) × W) × (∀ a, X a))) [IsProbabilityMeasure ν]
      (hν : klDiv ν νP ≤ klDiv T P) : ∑ a, ν.real (E a) ≤ F := by
    have h1 := EntropyEventCount.proof _ ι ν νP E p hp0 hp1 hEm (ne_top_of_le_ne_top hkl hν) hfailP
    have h2 := ENNReal.toReal_mono hkl hν
    rw [hF, mul_assoc]
    linarith
  have hcT := hcount νT hklν
  have hcS := hcount σT hklσ
  -- the reference restricted law given the input
  set L : Kernel V (∀ a, X a) := (K₀ ⊗ₖ ρ).snd with hL
  have hLK : ∀ᵐ v ∂(P.map f), L v = K' v := by
    refine Kernel.ae_eq_of_compProd_eq ?_
    rw [← hres, hL, ← map_compProd_compProd, ← hPfh, ← hfst, hρ, μ.disintegrate μ.condKernel]
  have hKL (w : V × Z) : (K₁ ⊗ₖ ρ₁).snd w = L w.1 := by
    ext t ht
    rw [Kernel.snd_apply' _ _ ht, hL, Kernel.snd_apply' _ _ ht,
      Kernel.compProd_apply (measurable_snd ht), Kernel.compProd_apply (measurable_snd ht)]
    rfl
  have hLP : ∀ᵐ w ∂mP, (K₁ ⊗ₖ ρ₁).snd w = K' w.1 := by
    have h1 : mP.map Prod.fst = P.map f := Measure.map_map measurable_fst hinpm
    rw [← h1] at hLK
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hLK] with w hw
    rw [hKL, hw]
  have hmac : mT ≪ mP := hac.map hinpm
  have hLT : ∀ᵐ w ∂mT, (K₁ ⊗ₖ ρ₁).snd w = K' w.1 := hmac.ae_le hLP
  -- the product entropy
  set ηr : Kernel (V × Z) (∀ a, X a) := (η ⊗ₖ ρ₁).snd with hηr
  set K'' : Kernel (V × Z) (∀ a, X a) := K'.comap Prod.fst measurable_fst with hK''
  set κ' : ∀ a, Kernel (V × Z) (X a) := fun a => (κ a).comap Prod.fst measurable_fst with hκ'
  have : ∀ a, IsMarkovKernel (κ' a) := fun a => by rw [hκ']; infer_instance
  have hklr : klDiv (mT ⊗ₘ ηr) (mP ⊗ₘ K'') ≤ klDiv T P := by
    have hg2 : Measurable (fun q : ((V × Z) × W) × (∀ a, X a) => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h1 : mP ⊗ₘ K'' = νP.map (fun q => (q.1.1, q.2)) := by
      rw [hνP, map_compProd_compProd]
      exact Measure.compProd_congr (hLP.mono fun w hw => hw.symm)
    rw [h1, hηr, ← map_compProd_compProd mT η ρ₁]
    exact (klDiv_map_le _ _ hg2).trans hklν
  have hsq := EntropyWindowSquare.proof (V × Z) ι X mT mP ηr K'' κ' (fun w => hprod w.1)
  set d : ι → V × Z → ℝ≥0∞ := fun a w => Bg.tv ((ηr.map fun x => x a) w) (κ' a w) with hd
  have hsqI : ∑ a, ∫⁻ w, d a w ^ 2 ∂mT ≤ ENNReal.ofReal (I / 2) := by
    have h1 : 2 * ∑ a, ∫⁻ w, d a w ^ 2 ∂mT ≤ ENNReal.ofReal I := by
      rw [hI, ENNReal.ofReal_toReal hkl]
      exact hsq.trans hklr
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
      ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact h1
  have hmarkov (a : ι) : IsMarkovKernel (ηr.map fun x => x a) :=
    Kernel.IsMarkovKernel.map _ (measurable_pi_apply a)
  have hdm (a : ι) : Measurable (d a) :=
    (ProbConditionalTV.proof _ (X a) (ηr.map fun x => x a) (κ' a)).1
  have hd1 (a : ι) (w : V × Z) : d a w ≤ 1 := tv_prob_le_one _ _
  have hmid := sum_toReal_lintegral_le_sqrt mT d hdm hd1
    (div_nonneg ENNReal.toReal_nonneg two_pos.le) hsqI
  -- the triangle inequality in each window
  have hmarkovr (a : ι) : IsMarkovKernel (η.map (read a)) :=
    Kernel.IsMarkovKernel.map _ (hread a)
  have hmarkovK (a : ι) : IsMarkovKernel (K₁.map (read a)) :=
    Kernel.IsMarkovKernel.map _ (hread a)
  have hwin (a : ι) : (∫⁻ w, Bg.tv ((η.map (read a)) w) ((K₁.map (read a)) w) ∂mT).toReal ≤
      νT.real (E a) + (∫⁻ w, d a w ∂mT).toReal + σT.real (E a) := by
    have h1 : ∫⁻ w, Bg.tv ((η.map (read a)) w) ((K₁.map (read a)) w) ∂mT ≤
        νT (E a) + (∫⁻ w, d a w ∂mT) + σT (E a) := by
      have hT := coupling_bound mT η ρ₁ read hread a (hEm a)
      have hS := coupling_bound mT K₁ ρ₁ read hread a (hEm a)
      have hS' : ∫⁻ w, Bg.tv (κ' a w) ((K₁.map (read a)) w) ∂mT ≤ σT (E a) := by
        refine le_trans (le_of_eq (lintegral_congr_ae (hLT.mono fun w hw => ?_))) hS
        rw [Bg.TotalVariation.symm, Kernel.map_apply _ (measurable_pi_apply a), hw, hprod,
          (measurePreserving_eval (fun a => κ a w.1) a).map_eq]
        rfl
      have hm1 : Measurable fun w => Bg.tv ((η.map (read a)) w) ((ηr.map fun x => x a) w) :=
        (ProbConditionalTV.proof _ (X a) (η.map (read a)) (ηr.map fun x => x a)).1
      calc ∫⁻ w, Bg.tv ((η.map (read a)) w) ((K₁.map (read a)) w) ∂mT
          ≤ ∫⁻ w, Bg.tv ((η.map (read a)) w) ((ηr.map fun x => x a) w) + d a w +
              Bg.tv (κ' a w) ((K₁.map (read a)) w) ∂mT := by
            refine lintegral_mono fun w => ?_
            refine (Bg.TotalVariation.triangle _ (κ' a w) _).trans (add_le_add ?_ le_rfl)
            exact Bg.TotalVariation.triangle _ _ _
        _ = (∫⁻ w, Bg.tv ((η.map (read a)) w) ((ηr.map fun x => x a) w) ∂mT) +
              (∫⁻ w, d a w ∂mT) + ∫⁻ w, Bg.tv (κ' a w) ((K₁.map (read a)) w) ∂mT := by
            rw [lintegral_add_left (hm1.fun_add (hdm a)), lintegral_add_left hm1]
        _ ≤ _ := add_le_add (add_le_add hT le_rfl) hS'
    have hfin : ∫⁻ w, d a w ∂mT ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((lintegral_mono (hd1 a)).trans (by simp))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hfin⟩, measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hfin⟩)
      (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) hfin] at h2
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hwin a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith

end SigmaModel.CalEntropyForward
