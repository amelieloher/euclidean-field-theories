module

public import SigmaModel.Proofs.Tilt.PathTerm.Holder
public import SigmaModel.Proofs.Tilt.PathTerm.Steps
public import SigmaModel.Proofs.Tilt.PathTerm.Product

/-!
# Hölder's inequality for one family of paths (for `TiltPathTerm`, P2:L5719–5733)

From the bounds of the four averages (endpoint with margins, gains of the two runs, failures) to
the bound of the average of the path terms.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathTerm

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The product of the four bounds of Hölder's inequality, read in the reals. -/
private theorem ofReal_factors (K X M B₁ B₂ Z p a e : ℝ) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hM : 0 ≤ M) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hZ : 0 ≤ Z) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hpa : 0 ≤ p/a) (he : 0 ≤ e) :
    ENNReal.ofReal K ^ p *
      ((ENNReal.ofReal X ^ a * ENNReal.ofReal M) ^ (p/a) * ENNReal.ofReal B₁ ^ (e/2) *
        ENNReal.ofReal B₂ ^ (e/2) * ENNReal.ofReal Z ^ e) =
    ENNReal.ofReal (K^p * ((X^a * M)^(p/a) * B₁^(e/2) * B₂^(e/2) * Z^e)) := by
  have he2 : 0 ≤ e/2 := by positivity
  have hXa : 0 ≤ X^a * M := mul_nonneg (Real.rpow_nonneg hX _) hM
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg hXa _),
    ← ENNReal.ofReal_rpow_of_nonneg hK hp, ← ENNReal.ofReal_rpow_of_nonneg hXa hpa,
    ← ENNReal.ofReal_rpow_of_nonneg hB₁ he2, ← ENNReal.ofReal_rpow_of_nonneg hB₂ he2,
    ← ENNReal.ofReal_rpow_of_nonneg hZ he, ENNReal.ofReal_mul (Real.rpow_nonneg hX _),
    ← ENNReal.ofReal_rpow_of_nonneg hX ha]

/-- The bound of the average of the path terms from the four averages of Hölder's inequality.
`N l` is the number of labels at step `l`, `q l` the weight of an ordinary step, `y x` the blocks
of the path of the anchor `x`; `x` is the ratio of the strengths and `C₀ E₀` the endpoint bound. -/
theorem combine (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (lo hi : Fin (s.J+1)) {ι : Type*} [Fintype ι]
    [Nonempty ι] (Q : ι → Measure (DescentSample D)) (γ : ι → BlockPath s hs)
    (N : Fin s.J → ℕ) (q : Fin s.J → ℝ) (y : ι → ∀ k : Fin (s.J+1), s.LevelSite true k)
    (hcard : ∀ x l, ((γ x).2 l).card = N l)
    (hbdata : ∀ l : Fin s.J, letI := (D.steps true l).order
      (D.steps true l).data.b = D.b l.val)
    (hq : ∀ x, ∀ l ∈ stepsIn s lo hi, N l = 0 →
      (s.grid hs true l).Q φ ((γ x).1 l.succ) ((γ x).1 l.castSucc) = q l)
    (hy : ∀ x, ∀ l ∈ stepsIn s lo hi, y x l.succ = (γ x).1 l.succ)
    (hR : ∀ x, MeasurableSet (recordedPrescribed D lo hi (γ x).2))
    (m T : ℕ) (Cs Kg K p a e ratio θ xm C₀ E₀ c t U U₁ δ Bm : ℝ)
    (hC : 1 ≤ C) (hCs : 0 ≤ Cs) (hKg : 1 ≤ Kg) (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 < a)
    (hpa : p ≤ a) (he : 0 < e) (he1 : e ≤ 1) (hsum : p/a + 2*e = 1) (hθ : 0 < θ)
    (hx : θ ≤ ratio) (hxm : ratio ≤ xm) (hxm1 : 1 ≤ xm) (hC₀ : 0 ≤ C₀) (hE₀ : 0 ≤ E₀)
    (hE₁ : E₀ ≤ 1) (hc : 0 ≤ c) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hK1 : 1 ≤ K)
    (hKstep : C * max Cs 1 * 2 * Kg ≤ K) (hKpre : Kg * θ^(5/4*p - 2) * C₀^p ≤ K)
    (hb : ∀ l ∈ stepsIn s lo hi, 1 ≤ D.b l.val ∧ D.b l.val ≤ Bm)
    (hqS : ∀ l ∈ stepsIn s lo hi, N l = 0 → 0 ≤ q l ∧ q l ≤ 1)
    (hN : ∀ l ∈ stepsIn s lo hi, N l ≤ m) (hT : (stepsIn s lo hi).card ≤ T)
    (hU1 : 1 ≤ U) (hUX : C₀^p ≤ U) (hUY : Kg^(1+T) * xm^2 ≤ U)
    (hU₁ : (max 1 (K * Bm^(2*P)))^(m*T) ≤ U₁) (hδ : U₁ * (7 * U^2 * t) ≤ δ)
    (hA₀ : (∑ x, ∫⁻ ω, chordMargins lo hi (γ x) ω ^ a ∂Q x) / Fintype.card ι ≤
      ENNReal.ofReal (C₀*E₀ + t^(1/p)) ^ a * ENNReal.ofReal
        (∏ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0),
          Cs * (1+Real.log (D.b l.val))^P * N l))
    (hA₁ : (∑ x, ∫⁻ ω, firstGain φ ((stepsIn s lo hi).filter fun l => N l = 0) (y x) ω ^ (p/e)
        ∂Q x) / Fintype.card ι ≤
      ENNReal.ofReal (Kg^(1 + ((stepsIn s lo hi).filter fun l => ¬N l = 0).card) *
        ratio^(5/4*(p/e)) + t^(1/e)))
    (hA₂ : (∑ x, ∫⁻ ω, secondGain φ ((stepsIn s lo hi).filter fun l => N l = 0) (y x) ω ^ (p/e)
        ∂Q x) / Fintype.card ι ≤
      ENNReal.ofReal (Kg^(1 + ((stepsIn s lo hi).filter fun l => ¬N l = 0).card) *
        ratio^(5/4*(p/e))))
    (hA₃ : (∑ x, Q x (recordedPrescribed D lo hi (γ x).2)) / Fintype.card ι ≤
      ENNReal.ofReal (Real.exp (-c * ∑ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0),
        D.b l.val * N l) + t^(1/e))) :
    (∑ x, ∫⁻ ω, (pathWeight φ C P lo hi ω (γ x))^p * (chordAt ω lo ((γ x).1 lo))^p ∂Q x) /
        Fintype.card ι ≤
      ENNReal.ofReal ((∏ l ∈ stepsIn s lo hi, if N l = 0 then (q l)^p else
          (K * D.b l.val^(2*P))^N l * Real.exp (-(c*e) * D.b l.val * N l)) *
        (K * ratio^2 * E₀^p) + δ) := by
  have hmain := product_bound (stepsIn s lo hi) N (fun l => D.b l.val) q m T P C Cs Kg K p a e
    ratio θ xm C₀ E₀ c t U U₁ δ Bm hC hCs hKg hp hp1 ha hpa he he1 hθ hx hxm hxm1 hC₀ hE₀ hE₁
    hc ht ht1 hK1 hKstep hKpre hb hqS hN hT hU1 hUX hUY hU₁ hδ
  have hJb : ∀ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0), 1 ≤ D.b l.val :=
    fun l hl => (hb l (Finset.mem_filter.mp hl).1).1
  have hIq : ∀ l ∈ (stepsIn s lo hi).filter (fun l => N l = 0), 0 ≤ q l := fun l hl =>
    (hqS l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2).1
  have hkb0 : ∀ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0),
      0 ≤ C^N l * D.b l.val^P := fun l hl => by
    have h1 := hJb l hl
    have : 0 ≤ C := by linarith
    have : 0 ≤ D.b l.val := by linarith
    positivity
  have hkq0 := Finset.prod_nonneg hIq
  have hMr : 0 ≤ ∏ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0),
      Cs * (1+Real.log (D.b l.val))^P * N l :=
    Finset.prod_nonneg fun l hl => by
      have := Real.log_nonneg (hJb l hl)
      positivity
  have hF : ∀ (x : ι) (ω : DescentSample D),
      (pathWeight φ C P lo hi ω (γ x))^p * (chordAt ω lo ((γ x).1 lo))^p ≤
        ENNReal.ofReal ((∏ l ∈ (stepsIn s lo hi).filter (fun l => N l = 0), q l) *
            ∏ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0), C^N l * D.b l.val^P)^p *
          (chordMargins lo hi (γ x) ω ^ p *
            firstGain φ ((stepsIn s lo hi).filter fun l => N l = 0) (y x) ω ^ (p/2) *
            secondGain φ ((stepsIn s lo hi).filter fun l => N l = 0) (y x) ω ^ (p/2) *
            (recordedPrescribed D lo hi (γ x).2).indicator 1 ω) := by
    intro x ω
    rw [ENNReal.ofReal_mul hkq0, ENNReal.ofReal_prod_of_nonneg hIq,
      ENNReal.ofReal_prod_of_nonneg hkb0]
    exact pathWeight_chord_le φ C P lo hi (γ x) N q (y x) (hcard x) hbdata (hq x) (hy x) ω p hp
  have hHolder := average_holder Q
    (fun x ω => (pathWeight φ C P lo hi ω (γ x))^p * (chordAt ω lo ((γ x).1 lo))^p)
    (fun x => chordMargins lo hi (γ x))
    (fun x => firstGain φ ((stepsIn s lo hi).filter fun l => N l = 0) (y x))
    (fun x => secondGain φ ((stepsIn s lo hi).filter fun l => N l = 0) (y x))
    (fun x => recordedPrescribed D lo hi (γ x).2)
    (fun x => measurable_chordMargins lo hi (γ x)) (fun x => measurable_firstGain φ _ (y x))
    (fun x => measurable_secondGain φ _ (y x)) hR p a e hp ha he hsum _ _ _ _ _
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hF hA₀ hA₁ hA₂ hA₃
  refine hHolder.trans ?_
  have hx0 : 0 ≤ ratio := hθ.le.trans hx
  have hB0 : 0 ≤ Kg^(1 + ((stepsIn s lo hi).filter fun l => ¬N l = 0).card) *
      ratio^(5/4*(p/e)) := by
    have : 0 ≤ Kg := by linarith
    positivity
  have hte : 0 ≤ t^(1/e) := Real.rpow_nonneg ht _
  rw [ofReal_factors _ _ _ _ _ _ _ _ _ (mul_nonneg hkq0 (Finset.prod_nonneg hkb0))
    (add_nonneg (mul_nonneg hC₀ hE₀) (Real.rpow_nonneg ht _)) hMr (add_nonneg hB0 hte)
    hB0 (add_nonneg (Real.exp_pos _).le hte) hp.le ha.le (div_nonneg hp.le ha.le) he.le]
  exact ENNReal.ofReal_le_ofReal hmain

end SigmaModel.TiltPathTerm
