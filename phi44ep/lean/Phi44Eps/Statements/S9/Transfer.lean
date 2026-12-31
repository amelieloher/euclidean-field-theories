module

public import Phi44Eps.Statements.S9.BackwardPath

/-!
# The formula e.src.transfer

Paper `paper/phi44eps.tex`, lines 3176–3208: the derivatives of a solution of the linear equation at the length `R` are the means of its derivatives at `R₀` along the backward path, plus the integral of the means of the forcing. It is an unnumbered
display between Lemma 9.11 and the proof of Theorem 9.10, in the two situations of the theorem. The first step, for the truncated source, is `SourceTransfer.partTruncated` in situation (b); it follows from `ItoMean`. In situation (a) the same step, and the common
equation (line 3163) with `S_R` (line 3167), are part of the proof of `SourceTransfer.partTwoLaws`. `ItoMean` needs a path and a tangent that are adapted: at the length `r` they are functions of the noise on `[r,R]`, by the uniqueness in
`BackwardPathWellPosed` on `[r,R]`. `ItoMean` asks for a continuous time derivative,
and `IsLossSolution` assumes no continuity of `S_R` in `R`: apply it to the averages `κ⁻¹ ∫_t^{t+κ} G(s,z) ds` and let `κ → 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Values in directions with infinite support -/

/-- The terms of the series for `∂^ℓ T(h)[v₁,…,v_ℓ]` over the sites. -/
def jetTerm (T : SourceJet) {l : ℕ} (h : Field) (v : Fin l → Field) (x : Fin l → Site) : ℝ :=
  (∏ i, v i (x i)) * T l h fun i => Pi.single (x i) 1

/-- `∂^ℓ T(h)[v₁,…,v_ℓ] = ∑_{x₁,…,x_ℓ} v₁(x₁)⋯v_ℓ(x_ℓ) ∂^ℓ T(h)[δ_{x₁},…,δ_{x_ℓ}]`, for directions `v_i` that need not have finite support. -/
def jetSeries (T : SourceJet) {l : ℕ} (h : Field) (v : Fin l → Field) : ℝ := ∑' x, jetTerm T h v x

/-- The function `Q ∂^{|I|+1}W(h)[v_I]` in e.src.B (line 3180), for a kernel `Q` on `ℤ³`. -/
def jetPush (Q : Site → ℝ) (W : SourceJet) {l : ℕ} (h : Field) (v : Fin l → Field) (I : Finset (Fin l)) : Field :=
  fun x => ∑' y, Q (x - y) * jetSeries W h (subfamilySnoc v I (Pi.single y 1))

/-- `F_ℓ(h)[v₁,…,v_ℓ] = ∑_{|I| ≥ 2} ∂^{ℓ+1-|I|}T(h)[Q ∂^{|I|+1}W(h)[v_I], v_{I^c}]` (e.src.B, line 3180), in situation (b). -/
def jetForcing (Q : Site → ℝ) (W T : SourceJet) {l : ℕ} (h : Field) (v : Fin l → Field) : ℝ :=
  ∑ I : Finset (Fin l) with 2 ≤ I.card, jetSeries T h (subfamilySnoc v Iᶜ (jetPush Q W h v I))

/-- `ϰ_{r,R} = exp(-∫_r^R ϰ(u) du/u)` (line 3190). -/
def lossFactor (ϰ : ℝ → ℝ) (r R : ℝ) : ℝ := Real.exp (-∫ u in r..R, ϰ u / u)

/-- The right side of e.src.transfer: `value = ϰ_{R₀,R} E[X] + ∫_{R₀}^R ϰ_{r,R} E[Y_r] dr/r`, with the integrability of all terms. -/
structure IsTransfer (R₀ R : ℝ) (ϰ : ℝ → ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (value : ℝ) (X : Ω → ℝ) (Y : ℝ → Ω → ℝ) : Prop where
  start : Integrable X P
  forcing : ∀ r ∈ Set.Icc R₀ R, Integrable (Y r) P
  interval : IntervalIntegrable (fun r => lossFactor ϰ r R * (∫ ω, Y r ω ∂P) / r) volume R₀ R
  eq : value = lossFactor ϰ R₀ R * ∫ ω, X ω ∂P + ∫ r in R₀..R, lossFactor ϰ r R * (∫ ω, Y r ω ∂P) / r

/-! ### Situation (b) -/

/-- **The formula e.src.transfer in situation (b)** (line 3192), `1 ≤ ℓ ≤ 4`. `U ω` is the backward path from `h` and `V i ω` the derivative `𝒥_r q_i`. The series for all values converge absolutely, almost surely. -/
def SourceTransfer.partLoss.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam R₀ : ℝ) (R₁ : ℝ≥0∞), IsOneLawSituation K ε g lam R₀ R₁ → ∀ (ϰ : ℝ → ℝ) (T S : ℝ → SourceJet), IsLossSolution ε g lam R₀ R₁ ϰ T S →
    ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ℝ → Field), (latticeBackwardSystem ε g lam).IsNoise R₀ R M P →
    ∀ h, IsSource h → ∀ U : Ω → ℝ → Field, (∀ᵐ ω ∂P, (latticeBackwardSystem ε g lam).IsPath R₀ R (M ω) h (U ω)) →
    ∀ l, 1 ≤ l → l ≤ 4 → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
    ∀ V : Fin l → Ω → ℝ → Field, (∀ i, ∀ᵐ ω ∂P, (latticeBackwardSystem ε g lam).IsTangent R₀ R (U ω) (q i) (V i ω)) →
      let v : ℝ → Ω → Fin l → Field := fun r ω i => V i ω r
      (∀ r ∈ Set.Icc R₀ R, ∀ᵐ ω ∂P, Summable (jetTerm (T r) (U ω r) (v r ω)) ∧ Summable (jetTerm (S r) (U ω r) (v r ω)) ∧
        ∀ I : Finset (Fin l), 2 ≤ I.card →
          (∀ y, Summable (jetTerm (logZJet ε g lam r) (U ω r) (subfamilySnoc (v r ω) I (Pi.single y 1)))) ∧
          (∀ x, Summable fun y => flowKernel ε r (x - y) * jetSeries (logZJet ε g lam r) (U ω r) (subfamilySnoc (v r ω) I (Pi.single y 1))) ∧
          Summable (jetTerm (T r) (U ω r) (subfamilySnoc (v r ω) Iᶜ (jetPush (flowKernel ε r) (logZJet ε g lam r) (U ω r) (v r ω) I)))) ∧
      IsTransfer R₀ R ϰ P (T R l h q) (fun ω => jetSeries (T R₀) (U ω R₀) (v R₀ ω)) fun r ω =>
        jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) (U ω r) (v r ω) + jetSeries (S r) (U ω r) (v r ω)

/-- `Y^L_r`: what Itô's formula leaves for the function `h ↦ T_r(ψ_L h)`, which depends on finitely many values of the source (line 3200). The first three terms are `(r ∂_r + ϰ) ∂^ℓT_r` at the source `ψ_L k` by e.src.linear; the others are
the second derivative, the drift of the path and the equation of `𝒥_r`, all with the factors `ψ_L`. For `ψ_L = 1` it is `F_{ℓ,r} + ∂^ℓS_r`. -/
def truncatedForcing (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (T S : ℝ → SourceJet) (ψ : Space → ℝ) (L r : ℝ) {l : ℕ} (k : Field) (v : Fin l → Field) : ℝ :=
  let B := latticeBackwardSystem ε g lam
  let k' : Field := truncatedSource ψ L k
  let w : Fin l → Field := fun i => truncatedSource ψ L (v i)
  jetTrace (flowKernel ε r) (T r) l k' w / 2 + jetDrift (flowKernel ε r) (logZJet ε g lam r) (T r) l k' w + S r l k' w
    - (∑' p : Site × Site, flowKernel ε r (p.1 - p.2) * ψ (scaledSite L p.1) * ψ (scaledSite L p.2) *
        T r (l + 1 + 1) k' (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) w (Pi.single p.1 1)) (Pi.single p.2 1))) / 2
    - T r (l + 1) k' (Fin.snoc (α := fun _ => Field) w (truncatedSource ψ L (B.drift r k)))
    - ∑ i, T r l k' (Function.update w i (truncatedSource ψ L (B.response r k (v i))))

/-- **The formula for the truncated source, situation (b)** (first step of e.src.transfer, line 3200: "We apply the formula to the function `h ↦ T_r(ψ_L h)`, which depends on finitely many values of the source"). `ItoMean.Stmt` gives it; the limit
`L → ∞` gives `SourceTransfer.partLoss.Stmt`. -/
def SourceTransfer.partTruncated.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam R₀ : ℝ) (R₁ : ℝ≥0∞), IsOneLawSituation K ε g lam R₀ R₁ → ∀ (ϰ : ℝ → ℝ) (T S : ℝ → SourceJet), IsLossSolution ε g lam R₀ R₁ ϰ T S →
    ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ℝ → Field), (latticeBackwardSystem ε g lam).IsNoise R₀ R M P →
    ∀ h, IsSource h → ∀ U : Ω → ℝ → Field, (∀ᵐ ω ∂P, (latticeBackwardSystem ε g lam).IsPath R₀ R (M ω) h (U ω)) →
    ∀ l, 1 ≤ l → l ≤ 4 → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
    ∀ V : Fin l → Ω → ℝ → Field, (∀ i, ∀ᵐ ω ∂P, (latticeBackwardSystem ε g lam).IsTangent R₀ R (U ω) (q i) (V i ω)) →
    ∀ ψ, IsCutoffProfile ψ → ∀ L : ℝ, 0 < L →
      IsTransfer R₀ R ϰ P (T R l (truncatedSource ψ L h) fun i => truncatedSource ψ L (q i))
        (fun ω => T R₀ l (truncatedSource ψ L (U ω R₀)) fun i => truncatedSource ψ L (V i ω R₀))
        fun r ω => truncatedForcing ε g lam T S ψ L r (U ω r) fun i => V i ω r

/-! ### Situation (a) -/

section TwoLaws

variable (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space)

/-- `h_i(x) = N_i^{-(3+α)/2} h(O_i(x/N_i))` (line 3158). -/
def lawSource (i : Fin 2) (h : Space → ℝ) : Field := unitSource ε (N i) (h ∘ O i)

/-- The derivatives of `W_r^{(i)}`, as functions of `h_i`: those of `log Z^{(i)}` at the length `N_i r`. -/
def lawJet (i : Fin 2) (r : ℝ) : SourceJet := logZJet ε (g i) (lam i) (N i * r)

/-- `∂^ℓ T_r(h)[v₁,…,v_ℓ]`, `T_r = W_r^{(1)} - W_r^{(2)}` (line 3160). -/
def twoLawValue (r : ℝ) {l : ℕ} (h : Space → ℝ) (v : Fin l → Space → ℝ) : ℝ :=
  jetSeries (lawJet ε N g lam 0 r) (lawSource ε N O 0 h) (fun j => lawSource ε N O 0 (v j)) -
    jetSeries (lawJet ε N g lam 1 r) (lawSource ε N O 1 h) fun j => lawSource ε N O 1 (v j)

/-- `Q_r ∂^{|I|+1}W̄_r(h)[v_I]`, a function on `ℝ³`. -/
def twoLawPush (r : ℝ) {l : ℕ} (h : Space → ℝ) (v : Fin l → Space → ℝ) (I : Finset (Fin l)) : Space → ℝ := fun x =>
  (∑ i, ∑' y : Site, cutDensity ε r (x - O i (scaledSite (N i) y)) *
    (N i ^ (-((3 + alphaExp ε) / 2)) *
      jetSeries (lawJet ε N g lam i r) (lawSource ε N O i h) (subfamilySnoc (fun j => lawSource ε N O i (v j)) I (Pi.single y 1)))) / 2

/-- `F_{ℓ,r}(h)[v₁,…,v_ℓ]` (e.src.B, line 3180) in situation (a). -/
def twoLawForcing (r : ℝ) {l : ℕ} (h : Space → ℝ) (v : Fin l → Space → ℝ) : ℝ :=
  ∑ I : Finset (Fin l) with 2 ≤ I.card, ∑ i : Fin 2, (-1) ^ i.val *
    jetSeries (lawJet ε N g lam i r) (lawSource ε N O i h)
      (subfamilySnoc (fun j => lawSource ε N O i (v j)) Iᶜ (lawSource ε N O i (twoLawPush ε N g lam O r h v I)))

/-- `Q_r^{(i)} - Q_r` between the points `x/N_i` and `y/N_i`, as a kernel for the derivatives in `h_i`: `Q^{(i)}` is `α d` times the heat kernel of `ℤ³` at the length `N_i r`. -/
def kernelError (i : Fin 2) (r : ℝ) : Site → ℝ := fun y => flowKernel ε (N i * r) y - N i ^ (-(3 + alphaExp ε)) * cutDensity ε r (scaledSite (N i) y)

/-- The derivatives of `tr((Q^{(i)}-Q) ∂²W^{(i)}) + ⟨∂W^{(i)}, (Q^{(i)}-Q) ∂W^{(i)}⟩` (line 3167), as functions of `h_i`. -/
def errorJet (i : Fin 2) (r : ℝ) : SourceJet := fun l h q =>
  jetTrace (kernelError ε N i r) (lawJet ε N g lam i r) l h q + jetDrift (kernelError ε N i r) (lawJet ε N g lam i r) (lawJet ε N g lam i r) l h q

/-- `∂^ℓ S_r(h)[v₁,…,v_ℓ]` in situation (a) (line 3167). -/
def twoLawErrorValue (r : ℝ) {l : ℕ} (h : Space → ℝ) (v : Fin l → Space → ℝ) : ℝ :=
  (∑ i : Fin 2, (-1) ^ i.val * jetSeries (errorJet ε N g lam i r) (lawSource ε N O i h) fun j => lawSource ε N O i (v j)) / 2

end TwoLaws

/-- **The formula e.src.transfer in situation (a)** (line 3192), `1 ≤ ℓ ≤ 8`, where `ϰ = 0`. The source `h` and the test functions are functions on `ℝ³`, not in units of a length. -/
def SourceTransfer.partTwoLaws.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (R₀ : ℝ) (R₁ : ℝ≥0∞), IsTwoLawSituation K ε N g lam R₀ R₁ →
    ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ℝ → Space → ℝ), (twoLawBackwardSystem ε N g lam O).IsNoise R₀ R M P →
    ∀ h, IsC2Source h → ∀ U : Ω → ℝ → Space → ℝ, (∀ᵐ ω ∂P, (twoLawBackwardSystem ε N g lam O).IsPath R₀ R (M ω) h (U ω)) →
    ∀ l, 1 ≤ l → l ≤ 8 → ∀ q : Fin l → Space → ℝ, (∀ i, ContDiff ℝ 2 (q i) ∧ HasCompactSupport (q i)) →
    ∀ V : Fin l → Ω → ℝ → Space → ℝ, (∀ i, ∀ᵐ ω ∂P, (twoLawBackwardSystem ε N g lam O).IsTangent R₀ R (U ω) (q i) (V i ω)) →
      let v : ℝ → Ω → Fin l → Space → ℝ := fun r ω i => V i ω r
      (∀ r ∈ Set.Icc R₀ R, ∀ᵐ ω ∂P, ∀ i : Fin 2,
        let k := lawSource ε N O i (U ω r)
        let w : Fin l → Field := fun j => lawSource ε N O i (v r ω j)
        Summable (jetTerm (lawJet ε N g lam i r) k w) ∧ Summable (jetTerm (errorJet ε N g lam i r) k w) ∧
        ∀ I : Finset (Fin l), 2 ≤ I.card →
          (∀ y, Summable (jetTerm (lawJet ε N g lam i r) k (subfamilySnoc w I (Pi.single y 1)))) ∧
          (∀ x, Summable fun y : Site => cutDensity ε r (x - O i (scaledSite (N i) y)) * jetSeries (lawJet ε N g lam i r) k (subfamilySnoc w I (Pi.single y 1))) ∧
          Summable (jetTerm (lawJet ε N g lam i r) k (subfamilySnoc w Iᶜ (lawSource ε N O i (twoLawPush ε N g lam O r (U ω r) (v r ω) I))))) ∧
      IsTransfer R₀ R (fun _ => 0) P (twoLawValue ε N g lam O R h q) (fun ω => twoLawValue ε N g lam O R₀ (U ω R₀) (v R₀ ω)) fun r ω =>
        twoLawForcing ε N g lam O r (U ω r) (v r ω) + twoLawErrorValue ε N g lam O r (U ω r) (v r ω)

/-! ### The series and the norms -/

/-- **The value of a form at integrals of unit tests** (used in Steps 1 and 2 of the proof of Theorem 9.10, lines 3255 and 3268, with Lemma 9.11(i)). The weights `a_i` decay exponentially, and by
e.src.point the values at `δ_{x₁},…,δ_{x_ℓ}` grow at most polynomially (order `40ℓ`), so the series converges absolutely, for every order. Of `T` only the linearity at the order `ℓ` is
assumed (an `IsSourceJet` has it): the forcing `F_ℓ` is not an `IsSourceJet`. -/
def JetSeriesIntegral.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 1 ≤ r → ∀ (T : SourceJet) (l : ℕ), 1 ≤ l →
    (∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → ∀ (i : Fin l) (u v : Field) (a b : ℝ), u.support.Finite → v.support.Finite →
      T l h (Function.update q i (a • u + b • v)) = a * T l h (Function.update q i u) + b * T l h (Function.update q i v)) →
    jetNorm ε r T l < ⊤ →
    ∀ h, IsSource h → ∀ (A c : ℝ) (a : Fin l → Space → ℝ) (qb : Fin l → Space → Space → ℝ), 0 < c → (∀ i, Measurable (a i)) → (∀ i b, |a i b| ≤ A * Real.exp (-(c * ‖b‖))) →
      (∀ i b, IsUnitTest b (qb i b)) → (∀ i, Measurable (Function.uncurry (qb i))) →
      let v : Fin l → Field := fun i x => ∫ b, a i b * unitSource ε r (qb i b) x
      Summable (jetTerm T h v) ∧ Integrable (fun b : Fin l → Space => (∏ i, a i (b i)) * T l h fun i => unitSource ε r (qb i (b i))) ∧
      jetSeries T h v = ∫ b : Fin l → Space, (∏ i, a i (b i)) * T l h fun i => unitSource ε r (qb i (b i))

/-! ### Checks -/

theorem lossFactor_self (ϰ : ℝ → ℝ) (R : ℝ) : lossFactor ϰ R R = 1 := by simp [lossFactor]

/-- At `R₀ = R` the formula is trivial, if the path starts at `h` and the values agree. -/
theorem isTransfer_self {R : ℝ} {ϰ : ℝ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ} {Y : ℝ → Ω → ℝ} (hY : ∀ r ∈ Set.Icc R R, Integrable (Y r) P) :
    IsTransfer R R ϰ P t (fun _ => t) Y :=
  ⟨integrable_const _, hY, by simp, by simp [lossFactor_self]⟩

/-- Expansion of one direction with finite support. -/
theorem jet_expand_one {T : SourceJet} (hT : IsSourceJet T) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) (i : Fin l)
    (s : Finset Site) (u : Site → ℝ) : T l h (Function.update q i (∑ x ∈ s, u x • Pi.single x 1)) = ∑ x ∈ s, u x * T l h (Function.update q i (Pi.single x 1)) := by
  classical
  have hs : ∀ x : Site, (Pi.single x (1 : ℝ) : Field).support.Finite := fun x => (Set.finite_singleton x).subset Pi.support_single_subset
  have hsum : ∀ s : Finset Site, (∑ x ∈ s, u x • (Pi.single x (1 : ℝ) : Field)).support.Finite := by
    intro s
    refine (s.finite_toSet).subset fun y hy => ?_
    by_contra h'
    refine hy ?_
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [ite_eq_right (fun e => h' (by simpa [e] using hx)), mul_zero]
  induction s using Finset.induction_on with
  | empty =>
    have := hT.linear l hl h hh q hq i 0 0 0 0 (by simp) (by simp)
    simpa using this
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
    have := hT.linear l hl h hh q hq i (Pi.single x 1) (∑ x ∈ s, u x • Pi.single x 1) (u x) 1 (hs x) (hsum s)
    simpa using this

/-- For directions with finite support the series is the value of the jet. -/
theorem jetSeries_eq {T : SourceJet} (hT : IsSourceJet T) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) :
    Summable (jetTerm T h q) ∧ jetSeries T h q = T l h q := by
  classical
  let s : Fin l → Finset Site := fun i => (hq i).toFinset
  have hexp : ∀ i, q i = ∑ x ∈ s i, q i x • (Pi.single x (1 : ℝ) : Field) := by
    intro i
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset, Function.mem_support]
    by_cases hy : q i y = 0 <;> simp [hy]
  have hsingle : ∀ x : Site, (Pi.single x (1 : ℝ) : Field).support.Finite := fun x => (Set.finite_singleton x).subset Pi.support_single_subset
  have hzero : ∀ x ∉ Fintype.piFinset s, jetTerm T h q x = 0 := by
    intro x hx
    simp only [Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have : q i (x i) = 0 := by simpa [s] using hi
    simp only [jetTerm]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this, zero_mul]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [jetSeries, tsum_eq_sum hzero]
  -- a multilinear map on the finitely supported functions
  let sub : Submodule ℝ Field :=
    { carrier := {f | f.support.Finite}
      add_mem' := fun {a b} ha hb => (ha.union hb).subset (Function.support_add a b)
      zero_mem' := by simp
      smul_mem' := fun c f hf => hf.subset (Function.support_const_smul_subset c f) }
  let Φ : MultilinearMap ℝ (fun _ : Fin l => sub) ℝ :=
    { toFun := fun f => T l h fun i => (f i : Field)
      map_update_add' := by
        intro inst f i x y
        obtain rfl : inst = instDecidableEqFin l := Subsingleton.elim _ _
        have e : ∀ z : sub, (fun j => ((Function.update f i z) j : Field)) = Function.update (fun j => (f j : Field)) i (z : Field) := by
          intro z; funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have := hT.linear l hl h hh (fun j => (f j : Field)) (fun j => (f j).2) i x y 1 1 x.2 y.2
        rw [e, e, e]
        simpa using this
      map_update_smul' := by
        intro inst f i c x
        obtain rfl : inst = instDecidableEqFin l := Subsingleton.elim _ _
        have e : ∀ z : sub, (fun j => ((Function.update f i z) j : Field)) = Function.update (fun j => (f j : Field)) i (z : Field) := by
          intro z; funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have := hT.linear l hl h hh (fun j => (f j : Field)) (fun j => (f j).2) i x 0 c 0 x.2 (by simp)
        rw [e, e]
        simpa using this }
  have h1 := Φ.map_sum_finset (α := fun _ => Site) (fun i x => q i x • (⟨Pi.single x 1, hsingle x⟩ : sub)) s
  have h2 : ∀ x : Fin l → Site, Φ (fun i => q i (x i) • (⟨Pi.single (x i) 1, hsingle (x i)⟩ : sub)) = jetTerm T h q x := by
    intro x
    rw [Φ.map_smul_univ]
    rfl
  simp only [h2] at h1
  rw [← h1]
  change T l h _ = _
  congr 1
  funext i
  conv_rhs => rw [hexp i]
  simp

/-- Consistency of situation (a): at finite `v_i` the value is the difference of the derivatives. -/
theorem twoLawValue_eq {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {r : ℝ} (hJ : ∀ i, IsSourceJet (lawJet ε N g lam i r)) {l : ℕ} (hl : 1 ≤ l)
    {h : Space → ℝ} (hh : ∀ i, IsSource (lawSource ε N O i h)) {v : Fin l → Space → ℝ} (hv : ∀ i j, (lawSource ε N O i (v j)).support.Finite) :
    twoLawValue ε N g lam O r h v = lawJet ε N g lam 0 r l (lawSource ε N O 0 h) (fun j => lawSource ε N O 0 (v j)) -
      lawJet ε N g lam 1 r l (lawSource ε N O 1 h) fun j => lawSource ε N O 1 (v j) := by
  rw [twoLawValue, (jetSeries_eq (hJ 0) hl (hh 0) (hv 0)).2, (jetSeries_eq (hJ 1) hl (hh 1) (hv 1)).2]

/-- The two bounds of Theorem 9.10 remain true for a smaller `c` and a larger `C`. -/
theorem LinearEquationBounds.mono {l₀ l₁ : ℕ} {c C c' C' R₀ : ℝ} {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {a z s : ℕ → ℝ → ℝ≥0∞} (H : LinearEquationBounds l₀ l₁ c C R₀ R₁ gbar a z s)
    (hR₀ : 0 < R₀) (hc : c' ≤ c) (hC : C ≤ C') (hC' : 0 ≤ C') : LinearEquationBounds l₀ l₁ c' C' R₀ R₁ gbar a z s := by
  have pow : ∀ r R : ℝ, R₀ ≤ r → r ≤ R → (r / R) ^ c ≤ (r / R) ^ c' := fun r R h1 h2 =>
    Real.rpow_le_rpow_of_exponent_ge (div_pos (hR₀.trans_le h1) ((hR₀.trans_le h1).trans_le h2)) ((div_le_one ((hR₀.trans_le h1).trans_le h2)).2 h2) hc
  have first : ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal (C * (R₀ / R) ^ c) ≤ ENNReal.ofReal (C' * (R₀ / R) ^ c') := fun R h1 =>
    ENNReal.ofReal_le_ofReal (mul_le_mul hC (pow R₀ R le_rfl h1) (Real.rpow_nonneg (div_nonneg hR₀.le (hR₀.le.trans h1)) _) hC')
  have second : ∀ (R : ℝ) (B : ℝ → ℝ≥0∞), ENNReal.ofReal C * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) * B r ≤
      ENNReal.ofReal C' * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c') * B r := fun R B => by
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal hC) (iSup₂_mono fun r hr => ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow r R hr.1 hr.2)) le_rfl
  exact ⟨fun R h1 h2 l h3 h4 => (H.gap R h1 h2 l h3 h4).trans (add_le_add (mul_le_mul' (first R h1) le_rfl) (second R _)),
    fun R h1 h2 => (H.all R h1 h2).trans (add_le_add (mul_le_mul' (first R h1) le_rfl) (second R _))⟩

end Phi44Eps
