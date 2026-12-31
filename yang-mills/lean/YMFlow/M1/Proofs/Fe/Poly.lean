module

public import YMFlow.M1.Proofs.Fe.Mono
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

namespace YMFlow.M1.Fe

open MeasureTheory MvPolynomial

variable {σ τ : Type}

/-- The path of Statement 6.11: `θ A + (1-θ) J B + (1-θ²)^{1/2} Z` on the fine variables, and `B` on
the coarse ones (coordinates). -/
@[expose] noncomputable def pathVal [Fintype τ] (J : σ → τ → ℝ) (ζ : σ → ℝ) (θ : ℝ) (a : σ → ℝ) (bb : τ → ℝ) : σ ⊕ τ → ℝ :=
  Sum.elim (fun p => θ * a p + (1 - θ) * (∑ q, J p q * bb q) + Real.sqrt (1 - θ ^ 2) * ζ p) bb

/-- Functions of `(a, b)` which are polynomials. -/
@[expose] def IsPolyFn (h : (σ → ℝ) → (τ → ℝ) → ℝ) : Prop :=
  ∃ q : MvPolynomial (σ ⊕ τ) ℝ, ∀ a bb, h a bb = eval (Sum.elim a bb) q

theorem IsPolyFn.mul {h h' : (σ → ℝ) → (τ → ℝ) → ℝ} (H : IsPolyFn h) (H' : IsPolyFn h') :
    IsPolyFn fun a bb => h a bb * h' a bb := by
  obtain ⟨q, hq⟩ := H; obtain ⟨q', hq'⟩ := H'
  exact ⟨q * q', fun a bb => by show h a bb * h' a bb = _; rw [hq, hq', map_mul]⟩

theorem IsPolyFn.const (c : ℝ) : IsPolyFn fun (_ : σ → ℝ) (_ : τ → ℝ) => c :=
  ⟨C c, fun _ _ => by simp⟩

theorem IsPolyFn.coordA (p : σ) : IsPolyFn fun (a : σ → ℝ) (_ : τ → ℝ) => a p :=
  ⟨X (Sum.inl p), fun _ _ => by simp⟩

theorem IsPolyFn.coordB (q : τ) : IsPolyFn fun (_ : σ → ℝ) (bb : τ → ℝ) => bb q :=
  ⟨X (Sum.inr q), fun _ _ => by simp⟩

theorem IsPolyFn.linB [Fintype τ] (c : τ → ℝ) : IsPolyFn fun (_ : σ → ℝ) (bb : τ → ℝ) => ∑ q, c q * bb q :=
  ⟨∑ q, C (c q) * X (Sum.inr q), fun _ _ => by simp⟩

variable {Ω : Type}

/-- The functions `(θ, a, b, ω) ↦ Σ g(θ) Q(ζ(ω)) h(a, b)` with `g` continuous, `Q` a polynomial in the
`ζ_p` and `h` a polynomial function of `(a, b)`. -/
inductive InG (ζ : σ → Ω → ℝ) : (ℝ → (σ → ℝ) → (τ → ℝ) → Ω → ℝ) → Prop
  | tensor (g : ℝ → ℝ) (Q : MvPolynomial σ ℝ) (h : (σ → ℝ) → (τ → ℝ) → ℝ) :
      Continuous g → IsPolyFn h →
      InG ζ (fun θ a bb ω => g θ * eval (fun p => ζ p ω) Q * h a bb)
  | add (f f') : InG ζ f → InG ζ f' → InG ζ (fun θ a bb ω => f θ a bb ω + f' θ a bb ω)

variable {ζ : σ → Ω → ℝ}

theorem InG.congr {f f' : ℝ → (σ → ℝ) → (τ → ℝ) → Ω → ℝ} (h : InG ζ f)
    (e : ∀ θ a bb ω, f θ a bb ω = f' θ a bb ω) : InG ζ f' := by
  have : f = f' := by funext θ a bb ω; exact e θ a bb ω
  rw [← this]; exact h

theorem InG.mul {f f' : ℝ → (σ → ℝ) → (τ → ℝ) → Ω → ℝ} (hf : InG ζ f) (hf' : InG ζ f') :
    InG ζ (fun θ a bb ω => f θ a bb ω * f' θ a bb ω) := by
  induction hf with
  | tensor g Q h hg hh =>
    induction hf' with
    | tensor g' Q' h' hg' hh' =>
      have := InG.tensor (ζ := ζ) (fun θ => g θ * g' θ) (Q * Q') (fun a bb => h a bb * h' a bb)
        (hg.mul hg') (hh.mul hh')
      exact this.congr fun θ a bb ω => by simp only [map_mul]; ring
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      exact (InG.add _ _ ih₁ ih₂).congr fun θ a bb ω => by ring
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    exact (InG.add _ _ ih₁ ih₂).congr fun θ a bb ω => by ring

theorem InG.add' {f f' : ℝ → (σ → ℝ) → (τ → ℝ) → Ω → ℝ} (hf : InG ζ f) (hf' : InG ζ f') :
    InG ζ (fun θ a bb ω => f θ a bb ω + f' θ a bb ω) := InG.add f f' hf hf'

variable [Fintype τ] (J : σ → τ → ℝ)

/-- The polynomial `P` along the path is in the class `InG`. -/
theorem inG_path (P : MvPolynomial (σ ⊕ τ) ℝ) :
    InG ζ (fun θ a bb ω => eval (pathVal J (fun p => ζ p ω) θ a bb) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact (InG.tensor (ζ := ζ) (fun _ => c) 1 (fun _ _ => 1) continuous_const
      (IsPolyFn.const 1)).congr fun θ a bb ω => by simp
  | add P Q hP hQ => exact (InG.add _ _ hP hQ).congr fun θ a bb ω => by simp
  | mul_X P i hP =>
    have hX : InG ζ (fun θ a bb ω => pathVal J (fun p => ζ p ω) θ a bb i) := by
      rcases i with p | q
      · have h1 := InG.tensor (ζ := ζ) (fun θ => θ) 1 (fun a (_ : τ → ℝ) => a p) continuous_id
          (IsPolyFn.coordA p)
        have h2 := InG.tensor (ζ := ζ) (fun θ => 1 - θ) 1 (fun _ bb => ∑ q, J p q * bb q)
          (continuous_const.sub continuous_id) (IsPolyFn.linB (J p))
        have h3 := InG.tensor (ζ := ζ) (fun θ => Real.sqrt (1 - θ ^ 2)) (X p) (fun (_ : σ → ℝ) (_ : τ → ℝ) => 1)
          (by fun_prop) (IsPolyFn.const 1)
        have := (h1.add' h2).add' h3
        exact this.congr fun θ a bb ω => by simp [pathVal]
      · exact (InG.tensor (ζ := ζ) (fun _ => 1) 1 (fun _ bb => bb q)
          continuous_const (IsPolyFn.coordB q)).congr fun θ a bb ω => by simp [pathVal]
    exact (hP.mul hX).congr fun θ a bb ω => by simp

section Expect

variable [MeasurableSpace Ω] [Fintype σ] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hypotheses on the Gaussian variables: measurable, all absolute moments finite. -/
structure ZetaOK (ζ : σ → Ω → ℝ) (μ : Measure Ω) : Prop where
  meas : ∀ p, Measurable (ζ p)
  int : ∀ p (l : ℕ), Integrable (fun ω => |ζ p ω| ^ l) μ

theorem ZetaOK.integrable_eval (hζ : ZetaOK ζ μ) (Q : MvPolynomial σ ℝ) :
    Integrable (fun ω => eval (fun p => ζ p ω) Q) μ := by
  refine (integral_eval_le Q ζ (fun p ω => |ζ p ω|) hζ.meas (fun p ω => le_rfl)
    (fun p ω => abs_nonneg _) hζ.int Q.totalDegree le_rfl
    (1 + ∑ i, ∑ l ∈ Finset.range (Q.totalDegree + 1), ∫ ω, |ζ i ω| ^ l ∂μ) ?_ ?_).1
  · have : 0 ≤ ∑ i, ∑ l ∈ Finset.range (Q.totalDegree + 1), ∫ ω, |ζ i ω| ^ l ∂μ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => integral_nonneg fun ω => by positivity
    linarith
  · intro i l hl
    have h1 : ∫ ω, |ζ i ω| ^ l ∂μ ≤ ∑ l ∈ Finset.range (Q.totalDegree + 1), ∫ ω, |ζ i ω| ^ l ∂μ :=
      Finset.single_le_sum (f := fun l => ∫ ω, |ζ i ω| ^ l ∂μ)
        (fun l _ => integral_nonneg fun ω => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    have h2 : ∑ l ∈ Finset.range (Q.totalDegree + 1), ∫ ω, |ζ i ω| ^ l ∂μ ≤
        ∑ i, ∑ l ∈ Finset.range (Q.totalDegree + 1), ∫ ω, |ζ i ω| ^ l ∂μ :=
      Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.range (Q.totalDegree + 1), ∫ ω, |ζ i ω| ^ l ∂μ)
        (fun i _ => Finset.sum_nonneg fun l _ => integral_nonneg fun ω => by positivity)
        (Finset.mem_univ i)
    linarith

omit [Fintype τ] in
/-- The expectation and the `θ`-integral of a function of the class `InG`: integrable, continuous in
`θ`, and a polynomial function of `(a, b)`. -/
theorem InG.expect (hζ : ZetaOK ζ μ) {f : ℝ → (σ → ℝ) → (τ → ℝ) → Ω → ℝ} (hf : InG ζ f) :
    (∀ θ a bb, Integrable (f θ a bb) μ) ∧
    (∀ a bb, Continuous fun θ => ∫ ω, f θ a bb ω ∂μ) ∧
    ∃ q : MvPolynomial (σ ⊕ τ) ℝ, ∀ a bb,
      ∫ θ in (0 : ℝ)..1, ∫ ω, f θ a bb ω ∂μ = eval (Sum.elim a bb) q := by
  induction hf with
  | tensor g Q h hg hh =>
    obtain ⟨qh, hqh⟩ := hh
    have hint := hζ.integrable_eval Q
    refine ⟨fun θ a bb => (hint.const_mul (g θ)).mul_const (h a bb) |>.congr
      (Filter.Eventually.of_forall fun ω => rfl), fun a bb => ?_, ?_⟩
    · have : ∀ θ, ∫ ω, g θ * eval (fun p => ζ p ω) Q * h a bb ∂μ =
          g θ * h a bb * ∫ ω, eval (fun p => ζ p ω) Q ∂μ := fun θ => by
        rw [integral_mul_const, integral_const_mul]; ring
      simp_rw [this]
      exact (hg.mul continuous_const).mul continuous_const
    · refine ⟨C (∫ θ in (0 : ℝ)..1, g θ) * C (∫ ω, eval (fun p => ζ p ω) Q ∂μ) * qh, fun a bb => ?_⟩
      have : ∀ θ, ∫ ω, g θ * eval (fun p => ζ p ω) Q * h a bb ∂μ =
          g θ * h a bb * ∫ ω, eval (fun p => ζ p ω) Q ∂μ := fun θ => by
        rw [integral_mul_const, integral_const_mul]; ring
      simp_rw [this]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hqh]
      simp only [map_mul, eval_C]; ring
  | add f f' _ _ ih ih' =>
    obtain ⟨i1, c1, q1, h1⟩ := ih
    obtain ⟨i2, c2, q2, h2⟩ := ih'
    refine ⟨fun θ a bb => (i1 θ a bb).add (i2 θ a bb), fun a bb => ?_, q1 + q2, fun a bb => ?_⟩
    · simp_rw [integral_add (i1 _ a bb) (i2 _ a bb)]
      exact (c1 a bb).add (c2 a bb)
    · simp_rw [integral_add (i1 _ a bb) (i2 _ a bb)]
      rw [intervalIntegral.integral_add ((c1 a bb).intervalIntegrable _ _)
        ((c2 a bb).intervalIntegrable _ _), h1, h2, map_add]

theorem path_expect (hζ : ZetaOK ζ μ) (J : σ → τ → ℝ) (P : MvPolynomial (σ ⊕ τ) ℝ) :
    ∃ q : MvPolynomial (σ ⊕ τ) ℝ, ∀ a bb,
      (∀ θ, Integrable (fun ω => eval (pathVal J (fun p => ζ p ω) θ a bb) P) μ) ∧
      (Continuous fun θ => ∫ ω, eval (pathVal J (fun p => ζ p ω) θ a bb) P ∂μ) ∧
      ∫ θ in (0 : ℝ)..1, ∫ ω, eval (pathVal J (fun p => ζ p ω) θ a bb) P ∂μ =
        eval (Sum.elim a bb) q := by
  obtain ⟨h1, h2, q, h3⟩ := (inG_path (ζ := ζ) J P).expect hζ
  exact ⟨q, fun a bb => ⟨fun θ => h1 θ a bb, h2 a bb, h3 a bb⟩⟩

end Expect

end YMFlow.M1.Fe
