module

public import SigmaModel.Proofs.Tilt.GrowthMeans.FixedData
public import SigmaModel.Proofs.Tilt.GrowthMeans.Data
public import SigmaModel.Proofs.Tilt.GrowthMeans.History
public import SigmaModel.Proofs.Tilt.MeansStep
public import SigmaModel.Proofs.Cal.Support.Step
public import SigmaModel.Proofs.Stiff.Interpolation.Geometry
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Grad.FrameRule.NormalizedWallLimit

/-!
# The pair moments of one step of one chain, P2:L5480–5497

The constants of the rules are fixed; this file treats one chain, one step and one coarse field.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Compact Stiff Grad Cal Hist
open scoped RealInnerProductSpace ENNReal NNReal

/-- What is known about the reverse law `μ` of one step at the coarse field `V`. -/
structure StepPairs {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (V : Config g.Y n)
    (μ : Measure (Config g.X n)) (b τ α M K2 aPred B : ℝ) : Prop where
  legal : g.Legal
  side : 10 ≤ g.L
  prob : IsProbabilityMeasure μ
  strength : 1 ≤ b
  mean : ∀ᵐ v ∂μ, ∀ y, 1/2 ≤ ‖g.mean φ v y‖
  pred : g.PredictionBound φ K aPred B
  sum_P : ∀ x, ∑ Y, g.P φ K x Y = 1
  far : ∀ x, 3/4 ≤ ‖g.predict φ K V x‖
  pair : ∀ a c : g.X, siteDist (g.index a) (g.index c) ≤ 3 →
    ‖g.T φ K V a - g.T φ K V c‖ ≤ K2 * (tav α V (g.index a) + tav α V (g.index c)) →
    PairMoments g φ K V μ b τ α M 0 a c

/-- The guard on the centres from the estimate of the centres. -/
private theorem guard_centre {τ σ Cc m KM : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hCc : 0 ≤ Cc)
    (hKM : 0 ≤ KM) (hm0 : 0 ≤ m) (hm : m ≤ KM * τ) (hσ : σ ≤ τ/200)
    (hτc : τ * (64 * (Cc * (KM + KM^2) + 1)) ≤ 1) :
    Cc * (τ^2 * m + m^2) + 2*σ < τ/32 := by
  have h1 : τ^2 * m + m^2 ≤ (KM + KM^2) * τ^2 := by
    have h2 : τ^2 * m ≤ τ^2 * (KM * τ) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    have h3 : m^2 ≤ (KM * τ)^2 := pow_le_pow_left₀ hm0 hm 2
    have h4 : τ^2 * (KM * τ) ≤ KM * τ^2 := by
      have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hKM (sq_nonneg τ))
      linarith
    rw [mul_pow] at h3
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 hCc
  have h6 : Cc * ((KM + KM^2) * τ^2) ≤ τ/64 := by
    have h7 : τ * (Cc * (KM + KM^2)) ≤ 1/64 := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hτ.le
    nlinarith
  linarith

/-- The centres of the data of one step are within the guard. -/
private theorem centres_guard {g : Grid} {d : ℕ} (W : ConditionalData g d)
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hI : W.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    {V : Config g.Y (d+1)} (hV : V ∈ chart W.tests.τ) (hτ : 0 < W.tests.τ)
    (hτ1 : W.tests.τ ≤ 1) (hac : 0 < ac) (hCc : 0 ≤ Cc) (hσ : W.tests.σ ≤ W.tests.τ/200)
    (hτc : W.tests.τ * (64 * (Cc * ((|8 * CompactMargins.expMass ac| + 1) +
      (|8 * CompactMargins.expMass ac| + 1)^2) + 1)) ≤ 1) (y : g.X) :
    ‖(W.centres V y : Amb (d+1)) - W.pred V y‖ + 2*W.tests.σ < W.tests.τ/32 := by
  obtain ⟨Sstar, -, -, -, -, h⟩ := hI.2.2.2.2.2.2.2.1
  have hV4 : V ∈ chart (4*W.tests.τ) := fun e => (hV e).trans_le (by linarith)
  have h2 := (h V hV4 y).2.2
  have hmaj : g.majorant ac V y ≤ 2 * W.tests.τ * (4 * CompactMargins.expMass ac) :=
    ConditionalInterpolation.majorant_le (g := g) hac hτ.le (V := V)
      (fun e => (hV e).trans_le (by linarith)) y
  have hmaj' : g.majorant ac V y ≤ (|8 * CompactMargins.expMass ac| + 1) * W.tests.τ := by
    refine hmaj.trans (le_trans (le_of_eq (by ring :
      2 * W.tests.τ * (4 * CompactMargins.expMass ac) =
        8 * CompactMargins.expMass ac * W.tests.τ)) (mul_le_mul_of_nonneg_right ?_ hτ.le))
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have h3 := guard_centre hτ hτ1 hCc (by positivity)
    (show 0 ≤ g.majorant ac V y from
      Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    hmaj' hσ hτc
  exact lt_of_le_of_lt (add_le_add h2 le_rfl) h3

/-- `b^(-1/2) ≤ τ³` once `b ≥ τ^(-6)`. -/
private theorem rpow_le_cube {b τ : ℝ} (hτ : 0 < τ) (hb : 0 < b) (h : (τ^6)⁻¹ ≤ b) :
    b ^ (-(1/2 : ℝ)) ≤ τ^3 := by
  have h1 : (τ^3)⁻¹ ≤ Real.sqrt b := by
    refine (Real.le_sqrt (by positivity) hb.le).mpr (le_trans (le_of_eq ?_) h)
    rw [inv_pow, ← pow_mul]
  rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  exact inv_le_of_inv_le₀ (pow_pos hτ 3) h1

/-- The two exponentially small errors are absorbed by the error of the estimate. -/
private theorem absorb_errors {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {K : Matrix g.X g.X ℝ}
    {V : Config g.Y n} {μ ν : Measure (Config g.X n)} {b τ α M e₁ e₂ : ℝ} {a c : g.X}
    (hτ : 0 ≤ τ) (hb : 0 < b) (h : PairMoments g φ K V ν b τ α M e₁ a c)
    (hμ : ∀ j : ℕ, j ≤ 2 → ∫ q, pairPow a c j q ∂μ ≤ (∫ q, pairPow a c j q ∂ν) + e₂)
    (h₁ : e₁ ≤ b ^ (-(3/2 : ℝ))) (h₂ : e₂ ≤ b ^ (-(3/2 : ℝ))) :
    PairMoments g φ K V μ b τ α (M+2) 0 a c := by
  have hr : 0 ≤ b ^ (-(3/2 : ℝ)) := Real.rpow_nonneg hb.le _
  have ht : 0 ≤ τ * (tav α V (g.index a)^2 + tav α V (g.index c)^2) :=
    mul_nonneg hτ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨?_, ?_⟩
  · have h3 := (hμ 1 (by norm_num)).trans (add_le_add h.1 le_rfl)
    linarith
  · have h3 := (hμ 2 le_rfl).trans (add_le_add h.2 le_rfl)
    linarith

/-- The pair moments of the residual law of the data `W`, at rules in the large range. -/
private theorem residual_of_data {g : Grid} {d : ℕ} (hd : 2 ≤ d) (W : ConditionalData g d)
    {V : Config g.Y (d+1)} {ν : Measure (Config g.X (d+1))} {r : Rules}
    {Km : Matrix g.X g.X ℝ} {b M0 vh Ch ch : ℝ} (F : DataFacts W V ν r Km b M0 vh Ch ch)
    {cstar Cstar α C1 Cr Cm K2 Ct KC K Λ : ℝ} {N₀ : ℕ} {Cp cp : ℝ≥0 → ℝ}
    (hR : RegularFacts W V cstar Cstar α C1 Cr Cm N₀ Cp cp) (hcs : 0 < cstar)
    (hCm : 0 ≤ Cm)
    (Hpair : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (χ : PassProfile (1/32) (1/16)) (τ r ta tb : ℝ), 0 < τ → τ ≤ 1 → 0 < r → r ≤ τ^3 →
      0 ≤ ta → 0 ≤ tb → ta ≤ Ct*τ → tb ≤ Ct*τ → Ct*τ ≤ 1 →
      ∀ (T T' : Amb (d+1)), ‖T‖ = 1 → ‖T'‖ = 1 → ‖T - T'‖ ≤ K2*(ta+tb) →
      ∀ (e e' : Amb d →ₗᵢ[ℝ] Amb (d+1)) (Z Z' : Ω → Amb d), MemLp Z 6 μ → MemLp Z' 6 μ →
      (eLpNorm Z 6 μ).toReal ≤ C1*ta^3 + (2*Cr)/2*r →
      (eLpNorm Z' 6 μ).toReal ≤ C1*tb^3 + (2*Cr)/2*r →
      ‖∫ a, Z a ∂μ‖ ≤ (Cm * Real.exp 3)*(r+ta)^3 →
      ‖∫ a, Z' a ∂μ‖ ≤ (Cm * Real.exp 3)*(r+tb)^3 →
      ∀ c₁ c₂ c₁₂ : ℝ, |c₁₂| ≤ KC →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e (Z a)⟫ ∂μ) -
          r^2 * c₁ * ⟪u, Bg.spinProj T (Bg.spinProj T v)⟫| ≤ (Cm * Real.exp 3)*(r+ta)^4) →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e' (Z' a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
          r^2 * c₂ * ⟪u, Bg.spinProj T' (Bg.spinProj T' v)⟫| ≤ (Cm * Real.exp 3)*(r+tb)^4) →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
          r^2 * c₁₂ * ⟪u, Bg.spinProj T (Bg.spinProj T' v)⟫| ≤ (Cm * Real.exp 3)*(r+ta)^4) →
      (∫ a, ‖spinAt T e (cutCoord χ τ (Z a)) - spinAt T' e' (cutCoord χ τ (Z' a))‖^2 ∂μ ≤
          ‖T-T'‖^2 + r^2 * d * (c₁ + c₂ - 2*c₁₂) + K * (r^3 + τ*(ta^2+tb^2))) ∧
        ∫ a, (‖spinAt T e (cutCoord χ τ (Z a)) -
            spinAt T' e' (cutCoord χ τ (Z' a))‖^2)^2 ∂μ ≤ K * (r^3 + τ*(ta^2+tb^2)))
    (hL : 0 < g.L) (hV : V ∈ chart r.t.τ) (hτ : 0 < r.t.τ) (hτ1 : r.t.τ ≤ 1)
    (hb : 0 < b) (hbτ : b ^ (-(1/2 : ℝ)) ≤ r.t.τ^3) (hCt : Ct * r.t.τ ≤ 1)
    (ht : ∀ x, tav α V (g.index x) ≤ Ct * r.t.τ) (hC : r.B * (g.L : ℝ)^2 ≤ KC)
    (hac : 0 < r.ac) (hCc : 0 ≤ r.Cc) (hσ : r.t.σ ≤ r.t.τ/200)
    (hτc : r.t.τ * (64 * (r.Cc * ((|8 * CompactMargins.expMass r.ac| + 1) +
      (|8 * CompactMargins.expMass r.ac| + 1)^2) + 1)) ≤ 1)
    (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord W.trunc τ z - cutCoord W.trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    (a c : g.X) (hd3 : siteDist (g.index a) (g.index c) ≤ 3)
    (hT : ‖g.T r.φ Km V a - g.T r.φ Km V c‖ ≤
      K2 * (tav α V (g.index a) + tav α V (g.index c))) :
    PairMoments g r.φ Km V ν b r.t.τ α K (128 * Λ * (Cp 2 * Real.exp (-cp 2 * b))) a c := by
  have hτW : W.tests.τ = r.t.τ := by rw [F.tests]
  have hWb : W.b = b := F.strength
  have : IsProbabilityMeasure (compactResidual W V) := F.law.symm ▸ F.prob
  have hVW : V ∈ chart W.tests.τ := hτW.symm ▸ hV
  have hcen := centres_guard W F.input hVW (hτW.symm ▸ hτ) (hτW.symm ▸ hτ1) hac hCc
    (by rw [hτW, F.tests]; exact hσ) (by rw [hτW]; exact hτc)
  have hstep := residual_step hd GradNormalizedWallLimit.proof hCm Hpair W F.input hL hcs hVW
    hR F.positive (hτW.symm ▸ hτ) (hτW.symm ▸ hτ1) (hWb.symm ▸ hb)
    (by rw [hτW, hWb]; exact hbτ) (hτW.symm ▸ hCt) (fun x => hτW.symm ▸ ht x)
    (fun x y => (F.covariance x y).trans hC) hcen hΛ hlip a c hd3
    (by
      change ‖g.T W.φ W.incoming.K V a - g.T W.φ W.incoming.K V c‖ ≤ _
      rw [F.phi, F.kernel]
      exact hT)
  rw [F.law, F.phi, F.kernel, hWb, hτW] at hstep
  exact hstep

/-- The pair moments of one reverse step of one chain. -/
theorem chain_pairs {d : ℕ} (hd : 2 ≤ d) {r : Rules} (hv : r.Valid)
    {vh Ch ch b₁ b₂ b₅ Bh ch' H₁ M0 cstar Cstar α C1 Cr Cm K2 Ct KC K Λ : ℝ} {L N₀ : ℕ}
    {Cp cp : ℝ≥0 → ℝ}
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (Hch : DataBuilder d r.φ r.α vh r.Cmove r.Pmove r.cDrop r.cPath r.s₀ Ch ch b₁)
    (Hreg : ∀ (g : Grid), g.L = L → ∀ (b : ℝ) (I : Incoming g (d+1))
      (S : Config g.Y (d+1) → Config g.X (d+1))
      (Z : Config g.X (d+1) × Config g.Y (d+1) → ℝ), b₂ ≤ b →
      let W : ConditionalData g d := ⟨r.φ, r.t, b, I, S, Z, trunc, radial, penCut, wallCut⟩
      W.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => M0) r.Ader r.j →
      ∀ V ∈ chart r.t.τ, RegularFacts W V cstar Cstar α C1 Cr Cm N₀ Cp cp)
    (Hh : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D →
      ∀ (E : Reference D true), E.ReverseEquations r.φ r.t r.a₂ r.cut →
      ∀ i : Fin s.J, b₅ ≤ D.b i.val → ∀ V ∈ levelSupport D r.t true i.succ,
        IsProbabilityMeasure (Cal.residual D r i V) →
        (∀ᵐ q ∂Cal.residual D r i V, q ∈ chart r.t.τ) →
        IsProbabilityMeasure (E.reverse.steps i V) ∧
          ∀ (a a' : (s.grid hs true i).X) (j : ℕ), j ≤ 2 →
            ∫ q : Config (s.grid hs true i).X s.n, pairPow a a' j q ∂E.reverse.steps i V ≤
              (∫ q : Config (s.grid hs true i).X s.n, pairPow a a' j q ∂Cal.residual D r i V) +
                32 * Bh * Real.exp (-ch' * D.b i.val))
    (Hsup : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₁ ≤ s.H → r.ChainInput D →
      ∀ i : Fin s.J, ∀ V ∈ levelSupport D r.t true i.succ,
      letI := (D.steps true i).order
      (((s.grid hs true i).reverseJoint r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
        ((D.laws true).centres i) ((D.steps true i).data.weights ∅) V).map
        (fun z => ((D.steps true i).data.weights ∅).undo z.1 z.2))
          (levelSupport D r.t true i.castSucc)ᶜ = 0)
    (hcs : 0 < cstar) (hCm : 0 ≤ Cm)
    (Hpair : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (χ : PassProfile (1/32) (1/16)) (τ r ta tb : ℝ), 0 < τ → τ ≤ 1 → 0 < r → r ≤ τ^3 →
      0 ≤ ta → 0 ≤ tb → ta ≤ Ct*τ → tb ≤ Ct*τ → Ct*τ ≤ 1 →
      ∀ (T T' : Amb (d+1)), ‖T‖ = 1 → ‖T'‖ = 1 → ‖T - T'‖ ≤ K2*(ta+tb) →
      ∀ (e e' : Amb d →ₗᵢ[ℝ] Amb (d+1)) (Z Z' : Ω → Amb d), MemLp Z 6 μ → MemLp Z' 6 μ →
      (eLpNorm Z 6 μ).toReal ≤ C1*ta^3 + (2*Cr)/2*r →
      (eLpNorm Z' 6 μ).toReal ≤ C1*tb^3 + (2*Cr)/2*r →
      ‖∫ a, Z a ∂μ‖ ≤ (Cm * Real.exp 3)*(r+ta)^3 →
      ‖∫ a, Z' a ∂μ‖ ≤ (Cm * Real.exp 3)*(r+tb)^3 →
      ∀ c₁ c₂ c₁₂ : ℝ, |c₁₂| ≤ KC →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e (Z a)⟫ ∂μ) -
          r^2 * c₁ * ⟪u, Bg.spinProj T (Bg.spinProj T v)⟫| ≤ (Cm * Real.exp 3)*(r+ta)^4) →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e' (Z' a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
          r^2 * c₂ * ⟪u, Bg.spinProj T' (Bg.spinProj T' v)⟫| ≤ (Cm * Real.exp 3)*(r+tb)^4) →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
          r^2 * c₁₂ * ⟪u, Bg.spinProj T (Bg.spinProj T' v)⟫| ≤ (Cm * Real.exp 3)*(r+ta)^4) →
      (∫ a, ‖spinAt T e (cutCoord χ τ (Z a)) - spinAt T' e' (cutCoord χ τ (Z' a))‖^2 ∂μ ≤
          ‖T-T'‖^2 + r^2 * d * (c₁ + c₂ - 2*c₁₂) + K * (r^3 + τ*(ta^2+tb^2))) ∧
        ∫ a, (‖spinAt T e (cutCoord χ τ (Z a)) -
            spinAt T' e' (cutCoord χ τ (Z' a))‖^2)^2 ∂μ ≤ K * (r^3 + τ*(ta^2+tb^2)))
    (Hedge : ∀ (R n : ℕ) [NeZero R] (τ : ℝ), 0 ≤ τ → ∀ V : Config (Site R R) n,
      V ∈ chart τ → ∀ x, edgeAverage α (Bg.ambientConfig V) x ≤ Ct * τ)
    (hrL : r.L = L) (hL : 10 ≤ L) (hc : 0 < r.c) (haP : 0 < r.aPred)
    (hM : ∀ m ≤ 8, r.M (max 4 m) ≤ M0) (hKC : r.B * (L : ℝ)^2 ≤ KC)
    (hτ : 0 < r.t.τ) (hτ1 : r.t.τ ≤ 1) (hCt : Ct * r.t.τ ≤ 1)
    (hac : 0 < r.ac) (hCc : 0 ≤ r.Cc) (hσ : r.t.σ ≤ r.t.τ/200)
    (hτc : r.t.τ * (64 * (r.Cc * ((|8 * CompactMargins.expMass r.ac| + 1) +
      (|8 * CompactMargins.expMass r.ac| + 1)^2) + 1)) ≤ 1)
    (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord trunc τ z - cutCoord trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    (hb₁ : 1 ≤ b₁) (hBh : 0 < Bh) (hch' : 0 < ch') (hCp : 0 < Cp 2) (hcp : 0 < cp 2)
    {sL : ℕ} {sH sβ sD₀ : ℝ} {sR smesh : ℕ}
    {hs : (⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).Valid}
    (D : Chain _ hs) (E : Reference D true) (hEv : E.Valid r)
    (i : Fin (⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).J)
    (V : Config (Schedule.grid _ hs true i).Y (d+1)) (hV : V ∈ levelSupport D r.t true i.succ)
    (hH : H₁ ≤ sH) (hbb1 : b₁ ≤ D.b i.val) (hbb2 : b₂ ≤ D.b i.val) (hbb5 : b₅ ≤ D.b i.val)
    (hbτ2 : (r.t.τ^2)⁻¹ ≤ D.b i.val) (hbτ6 : (r.t.τ^6)⁻¹ ≤ D.b i.val)
    (hbX1 : (2*(32*Bh)/ch'^2)^2 ≤ D.b i.val)
    (hbX2 : (2*(128*Λ*(Cp 2))/(cp 2)^2)^2 ≤ D.b i.val) :
    StepPairs (Schedule.grid _ hs true i) r.φ (D.incoming true i).K V (E.reverse.steps i V)
      (D.b i.val) r.t.τ α (K+2) K2 r.aPred r.B := by
  have hCI := hEv.1
  have hrev : E.ReverseEquations r.φ r.t r.a₂ r.cut := hEv.2.2.2.2.1
  have hb1 : 1 ≤ D.b i.val := hb₁.trans hbb1
  have hb0 : 0 < D.b i.val := zero_lt_one.trans_le hb1
  obtain ⟨hleg, hgL, hVτ, hPB, hP1, F⟩ := exists_data hd D r hv hCI (M0 := M0) Hch hc haP hM
    i hbb1 hbτ2 V hV trunc radial penCut wallCut
  have hgL' : (Schedule.grid _ hs true i).L = L := hgL.trans hrL
  have hR := Hreg _ hgL' (D.b i.val) (D.incoming true i) ((D.laws true).centres i)
    ((D.laws true).Zstep i) hbb2 F.input V hVτ
  have htx : ∀ x : (Schedule.grid _ hs true i).X,
      tav α V ((Schedule.grid _ hs true i).index x) ≤ Ct * r.t.τ := by
    intro x
    have : NeZero (Schedule.grid _ hs true i).coarse := (Schedule.grid _ hs true i).coarse_pos
    exact Hedge _ (d+1) r.t.τ hτ.le V hVτ _
  have hsup := Hsup _ hs D hH hCI i V hV
  obtain ⟨hμp, hμ⟩ := Hh _ hs D hCI E hrev i hbb5 V hV F.prob F.chart
  have heq := hrev.2.1 i V hV
  have hfar : ∀ x, 3/4 ≤ ‖(Schedule.grid _ hs true i).predict r.φ (D.incoming true i).K V x‖ := by
    intro x
    have h := (hR.1 x).le
    change 3/4 ≤ ‖Grid.predict (Schedule.grid _ hs true i) _ _ V x‖ at h
    rwa [F.phi, F.kernel] at h
  refine ⟨hleg, hL.trans_eq hgL'.symm, hμp, hb1, ?_, hPB, hP1, hfar, fun a c hac' hT => ?_⟩
  · have h0 : ∀ᵐ v ∂E.reverse.steps i V, v ∈ levelSupport D r.t true i.castSucc := by
      refine ae_iff.mpr ?_
      change (E.reverse.steps i V) (levelSupport D r.t true i.castSucc)ᶜ = 0
      exact (congrArg (fun m => m (levelSupport D r.t true i.castSucc)ᶜ) heq).trans hsup
    filter_upwards [h0] with v hv' y
    exact Tilt.StepAsm.half_le_mean r hCI i v hv' y
  have hstep := residual_of_data hd _ F hR hcs hCm Hpair
    (by rw [hgL']; omega) hVτ hτ hτ1 hb0 (rpow_le_cube hτ hb0 hbτ6) hCt htx
    (by rw [hgL']; exact hKC) hac hCc hσ hτc hΛ hlip a c hac' hT
  refine absorb_errors hτ.le hb0 hstep (fun j hj => hμ a c j hj) ?_ ?_
  · have h := mul_exp_neg_le_rpow (C := 128*Λ*(Cp 2)) (c := cp 2) (b := D.b i.val)
      (mul_nonneg (mul_nonneg (by norm_num) hΛ) hCp.le) hcp hb1 hbX2
    exact le_trans (le_of_eq (by ring)) h
  · exact mul_exp_neg_le_rpow (mul_nonneg (by norm_num) hBh.le) hch' hb1 hbX1

end SigmaModel.TiltGrowthMeans
