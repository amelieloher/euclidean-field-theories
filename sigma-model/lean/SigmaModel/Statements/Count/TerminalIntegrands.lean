module

public import SigmaModel.Statements.Count.Rotation

/-! # Terminal integrands for p.count.rotation (L7104–L7108) -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The smooth exponential in `Periods.densityForm` with volume zero (L7104). -/
noncomputable def countSmoothFactor {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (U : Periods G) (u : ℝ) (e : CountRemainder n G) (q : Config G n) : ℂ :=
  open Classical in
  NormedSpace.exp (-(∑ o, ∑ P, ∑ X, if U.Short u X q then e.smooth o P X q else 0))

/-- The kinetic and polynomial exponential in `Periods.densityForm` (L7104). -/
noncomputable def countEnergyFactor {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (U : Periods G) (S : StepGeometry) (i : ℕ) (b u : ℝ) (a : PolyCoef) (q : Config G n) : ℂ :=
  (Real.exp (-b * U.energy S i u q - U.polySum turnCodes a b u q) : ℂ)

/-- Bounds on a pair of factors of a terminal density (L7104–L7107). -/
def CountFactorLe {X : Type} (f g : X → ℂ) (K d : ℝ) : Prop :=
  ∀ q, ‖f q‖ ≤ K ∧ ‖g q‖ ≤ K ∧ ‖f q - g q‖ ≤ K * d

private theorem CountFactorLe.mul {X : Type} {f g p q : X → ℂ} {K J d : ℝ}
    (h : CountFactorLe f g K d) (h' : CountFactorLe p q J d) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    CountFactorLe (fun x => f x * p x) (fun x => g x * q x) (2 * K * J) d := by
  intro x
  obtain ⟨hf, hg, hfg⟩ := h x
  obtain ⟨hp, hq, hpq⟩ := h' x
  have hu : K * J ≤ 2 * K * J := by nlinarith [mul_nonneg hK hJ]
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul hf hp (norm_nonneg _) hK).trans hu),
    (norm_mul_le _ _).trans ((mul_le_mul hg hq (norm_nonneg _) hK).trans hu), ?_⟩
  have ht : f x * p x - g x * q x = (f x - g x) * p x + g x * (p x - q x) := by ring
  have hd : 0 ≤ K * d := (norm_nonneg _).trans hfg
  rw [ht]
  refine (norm_add_le _ _).trans ?_
  calc
    ‖(f x - g x) * p x‖ + ‖g x * (p x - q x)‖ ≤ K * d * J + K * (J * d) :=
      add_le_add ((norm_mul_le _ _).trans (mul_le_mul hfg hp (norm_nonneg _) hd))
        ((norm_mul_le _ _).trans (mul_le_mul hg hpq (norm_nonneg _) hK))
    _ = 2 * K * J * d := by ring

/-- The fixed terminal parameters and the comparisons of kernels, polynomials and lists.
The bound comes before the varying strengths, levels and lists (L7104–L7108). -/
def CountTerminalEstimate
    (Q : ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G], Periods G →
      ℝ → ℝ → ℝ → ℝ → StepGeometry → StepGeometry → ℕ → PolyCoef → PolyCoef →
      CountRemainder n G → CountRemainder n G →
      (Config G n → ℂ) → (Config G n → ℂ) → Prop) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (U : Periods G) (w : ℝ), 3 ≤ w → U.Long w →
    ∀ (M : ℕ) (u δ ω c B d R c₀ bmin bmax : ℝ) (σ : ℕ → ℕ → ℝ),
    0 < M → 0 < u → 0 < δ → 0 < ω → 0 < c → 0 < B →
    0 < d → 0 < R → 0 < c₀ → 0 < bmin → bmin ≤ bmax →
    ∃ K : ℝ, 0 < K ∧
    ∀ (b : ℝ), bmin ≤ b → b ≤ bmax →
    ∀ (i : ℕ) (ε ε' : ℕ → EdgeCoef) (a a' : PolyCoef) (e e' : CountRemainder n G) (t : ℝ),
      0 ≤ t → (ε i).DistLe 0 c B → (ε' i).DistLe 0 c B → (ε i).DistLe (ε' i) c t →
      CoefBound a σ B → CoefBound a' σ B → CoefBound (a - a') σ t →
      e.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w →
      e'.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w →
      let dist := (e - e').norm U 7 M u 32 δ ω
      dist < ∞ →
      let f := U.densityForm (StepGeometry.ofRoots c₀ d R ε)
        i turnCodes b u a (0 : ℂ) e.smooth e.cover
      let f' := U.densityForm (StepGeometry.ofRoots c₀ d R ε')
        i turnCodes b u a' (0 : ℂ) e'.smooth e'.cover
      (∀ q, (f q).im = 0 ∧ (f' q).im = 0 ∧ 0 ≤ (f q).re ∧ 0 ≤ (f' q).re) →
      Q U K (dist.toReal + t) b u (StepGeometry.ofRoots c₀ d R ε)
        (StepGeometry.ofRoots c₀ d R ε') i a a' e e' f f'

/-- Compare the kinetic and polynomial powers with common masks (L7104). -/
def CountTerminalEnergy.Stmt : Prop :=
  CountTerminalEstimate fun {n} {_} _ _ U K d b u S S' i a a' _ _ _ _ =>
    CountFactorLe (countEnergyFactor (n := n) U S i b u a) (countEnergyFactor U S' i b u a') K d

/-- Compare the smooth exponents term by term (L7104). -/
def CountTerminalSmooth.Stmt : Prop :=
  CountTerminalEstimate fun U K d _ u _ _ _ _ _ e e' _ _ =>
    CountFactorLe (countSmoothFactor U u e) (countSmoothFactor U u e') K d

/-- Telescoping the finite signed covers (L7105–L7107). -/
def CountTerminalCover.Stmt : Prop :=
  CountTerminalEstimate fun U K d _ u _ _ _ _ _ e e' _ _ =>
    CountFactorLe (U.coverSum e.cover u) (U.coverSum e'.cover u) K d

/-- The density predicates supply measurable coefficients and finite absolute bounds (L7108).
Finite product area then gives integrability of the volume-subtracted real densities. -/
def CountTerminalIntegrable.Stmt : Prop :=
  CountTerminalEstimate fun {n G} _ _ _ _ _ _ _ _ _ _ _ _ _ _ f f' =>
    Integrable (fun q => (f q).re) (productUnif G n) ∧
    Integrable (fun q => (f' q).re) (productUnif G n)

/-- Uniform positive terminal mass from a short-chord cap (L7108).
There are no active bonds on the cap, so only the empty cover contributes. -/
def CountTerminalCap.Stmt : Prop :=
  CountTerminalIntegrable.Stmt →
  CountTerminalEstimate fun {n G} _ _ _ cap _ _ _ _ _ _ _ _ _ _ f f' =>
    cap ≤ ∫ q, (f q).re ∂productUnif G n ∧ cap ≤ ∫ q, (f' q).re ∂productUnif G n

/-- Assemble the product bound, integrability and the common lower mass bound (L7104–L7108). -/
theorem countTerminalIntegrands (hE : CountTerminalEnergy.Stmt) (hS : CountTerminalSmooth.Stmt)
    (hW : CountTerminalCover.Stmt) (hI : CountTerminalIntegrable.Stmt)
    (hC : CountTerminalCap.Stmt) : CountTerminalIntegrands.Stmt := by
  intro n hn G _ _ U w hw hlong M u δ ω c B d R c₀ bmin bmax σ hM hu hδ hω hc hB hd hR hc₀ hb hb'
  obtain ⟨KE, hKE, hE⟩ := hE n hn G U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hb hb'
  obtain ⟨KS, hKS, hS⟩ := hS n hn G U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hb hb'
  obtain ⟨KW, hKW, hW⟩ := hW n hn G U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hb hb'
  have hIntegrable := hI
  obtain ⟨KI, hKI, hI⟩ := hI n hn G U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hb hb'
  obtain ⟨KC, hKC, hC⟩ := hC hIntegrable n hn G U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hb hb'
  refine ⟨2 * (2 * KE * KS) * KW, KC, by positivity, hKC, ?_⟩
  intro b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' dist hfin f f' hReal
  have tE := hE b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' hfin hReal
  have tS := hS b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' hfin hReal
  have tW := hW b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' hfin hReal
  have tI := hI b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' hfin hReal
  have tC := hC b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' hfin hReal
  refine ⟨tI.1, tI.2, ?_, tC.1, tC.2⟩
  have h := (tE.mul tS hKE.le hKS.le).mul tW (by positivity) hKW.le
  intro q
  change ‖U.densityForm (StepGeometry.ofRoots c₀ d R ε) i turnCodes b u a 0 e.smooth e.cover q -
    U.densityForm (StepGeometry.ofRoots c₀ d R ε') i turnCodes b u a' 0 e'.smooth e'.cover q‖ ≤
      2 * (2 * KE * KS) * KW * (((e - e').norm U 7 M u 32 δ ω).toReal + t)
  simpa [Periods.densityForm, countEnergyFactor, countSmoothFactor, zero_mul, zero_sub]
    using (h q).2.2

end SigmaModel
