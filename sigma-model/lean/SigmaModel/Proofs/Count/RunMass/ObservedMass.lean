module

public import SigmaModel.Defs.Step.Prefix
public import SigmaModel.Proofs.Obs.Law.ObserveMass

/-! Real observation mass along finite chains, for CountRunMassIdentity (L2172, L7108). -/

public section

open MeasureTheory

namespace SigmaModel
namespace CountRunMass

private theorem observe_real_mass {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] (g : StepGrid) (A : ℕ → ℝ) (b : ℝ) (hn : 2 ≤ n)
    (hg : g.IsRegular A) (hb : 0 < b) (T : Periods G) (T' : Periods G')
    (hc : T.IsCoarse g T') (f : Config G n → ℝ) (hf : Integrable f (productUnif G n)) :
    Continuous (g.observe T T' b f) ∧
      (∫ V, g.observe T T' b f V ∂productUnif G' n) = ∫ q, f q ∂productUnif G n := by
  let fC (q : Config G n) : ℂ := f q
  have hfC : Integrable fC (productUnif G n) := Complex.ofRealCLM.integrable_comp hf
  obtain ⟨hcont, hmass⟩ := (ObserveMass.proof n g A b hn hg hb G G' T T' hc).1 fC hfC
  have he (V : Config G' n) :
      g.observe T T' b fC V = (g.observe (𝕜 := ℝ) T T' b f V : ℂ) := by
    simp only [StepGrid.observe, fC, ← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => (Complex.ofReal_mul _ _).symm
  constructor
  · have h := Complex.continuous_re.comp hcont
    simpa only [Function.comp_def, he, Complex.ofReal_re] using h
  · apply Complex.ofReal_injective
    simp_rw [he, integral_complex_ofReal] at hmass
    simpa only [fC, integral_complex_ofReal] using hmass

/-- An integrable nonnegative real weight of positive mass stays integrable and has the same
mass at every compatible observation, with nonnegative outputs. -/
theorem observed_real_mass {n : ℕ} (hn : 2 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (N : ℕ)
    (hc : X.IsCompatible g N) (hr : ∀ i < N, (g i).IsRegular A ∧ 0 < b i)
    (f : Config (X.Grp 0) n → ℝ) (hf : Integrable f (productUnif (X.Grp 0) n))
    (hp : ∀ q, 0 ≤ f q) (hm : 0 < ∫ q, f q ∂productUnif (X.Grp 0) n)
    (i : ℕ) (hi : i ≤ N) :
    Integrable (X.observed g b f i) (productUnif (X.Grp i) n) ∧
      (∀ q, 0 ≤ X.observed g b f i q) ∧
      (∫ q, X.observed g b f i q ∂productUnif (X.Grp i) n) =
        ∫ q, f q ∂productUnif (X.Grp 0) n := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : ∀ k, IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  induction i with
  | zero => exact ⟨hf, hp, rfl⟩
  | succ i ih =>
    obtain ⟨hint, hnonneg, heq⟩ := ih (by omega)
    have hi' : i < N := by omega
    obtain ⟨hg, hb⟩ := hr i hi'
    obtain ⟨hcont, hmass⟩ := observe_real_mass (g i) A (b i) hn hg hb
      (X.per i) (X.per (i + 1)) (hc i hi') _ hint
    have hpos := (ObserveMass.proof n (g i) A (b i) hn hg hb _ _
      (X.per i) (X.per (i + 1)) (hc i hi')).2 _ hint hnonneg (heq ▸ hm)
    rw [TorusChain.observed]
    exact ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      fun q => (hpos q).le, hmass.trans heq⟩

end CountRunMass
end SigmaModel
