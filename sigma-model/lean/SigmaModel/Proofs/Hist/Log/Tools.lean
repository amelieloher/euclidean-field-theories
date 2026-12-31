module

public import SigmaModel.Statements.Hist.Log
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Compact.LocalCentres.Retraction

/-!
# Tools for p.hist.log (P2:L2243–2299)

Means and covariances of square integrable tests, elementary numerical bounds, and the
bookkeeping of lists of derivative labels.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist ProbabilityTheory
open scoped ContDiff ENNReal ComplexConjugate

namespace SigmaModel.HistLog

noncomputable section

/-! ### Probability -/

section Prob

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]

theorem abs_mean_le {f : S → ℝ} (hf : MemLp f 2 μ) {e : ℝ} (he : 0 ≤ e)
    (h : (∫ x, |f x| ^ 2 ∂μ) ≤ e ^ 2) : |∫ x, f x ∂μ| ≤ e := by
  have hv := variance_nonneg f μ
  rw [variance_eq_sub hf] at hv
  apply abs_le_of_sq_le_sq _ he
  have : (∫ x, (f ^ 2) x ∂μ) = ∫ x, |f x| ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [sq_abs]
  linarith [this]

theorem abs_mean_sub_le {f f' : S → ℝ} (hf : MemLp f 2 μ) (hf' : Measurable f') {G : ℝ}
    (hG : ∀ x, |f' x| ≤ G) {e : ℝ} (he : 0 ≤ e)
    (h : (∫ x, |f x - f' x| ^ 2 ∂μ) ≤ e ^ 2) : |(∫ x, f x ∂μ) - ∫ x, f' x ∂μ| ≤ e := by
  have hL : MemLp f' 2 μ := MemLp.of_bound hf'.aestronglyMeasurable G (ae_of_all _ hG)
  rw [← integral_sub (hf.integrable one_le_two) (hL.integrable one_le_two)]
  exact abs_mean_le (hf.sub hL) he h

theorem integrable_of_bound {f : S → ℝ} (hf : Measurable f) {G : ℝ} (hG : ∀ x, |f x| ≤ G) :
    Integrable f μ := (integrable_const G).mono' hf.aestronglyMeasurable (ae_of_all _ hG)

theorem histCov_real {f g : S → ℝ} (hf : Measurable f) (hg : Measurable g) {G : ℝ}
    (hfG : ∀ x, |f x| ≤ G) (hgG : ∀ x, |g x| ≤ G) :
    histCov μ (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) =
      (((∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * ∫ x, g x ∂μ : ℝ) : ℂ) := by
  unfold histCov
  rw [integral_complex_ofReal, integral_complex_ofReal]
  have hfi := integrable_of_bound (μ := μ) hf hfG
  have hgi := integrable_of_bound (μ := μ) hg hgG
  have hfg : Integrable (fun x => f x * g x) μ :=
    integrable_of_bound (G := G * G) (hf.mul hg) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hfG x) (hgG x) (abs_nonneg _) ((abs_nonneg _).trans (hfG x))
  set a := ∫ x, f x ∂μ with ha
  set c := ∫ x, g x ∂μ with hc
  have h1 : (fun x => conj ((f x : ℂ) - (a : ℂ)) * ((g x : ℂ) - (c : ℂ))) =
      fun x => (((f x - a) * (g x - c) : ℝ) : ℂ) := by
    funext x
    rw [← Complex.ofReal_sub, Complex.conj_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  rw [h1, integral_complex_ofReal]
  congr 1
  have e1 : (∫ x, (f x * g x - f x * c) ∂μ) = (∫ x, f x * g x ∂μ) - a * c := by
    rw [integral_sub hfg (hfi.mul_const c), integral_mul_const]
  have e2 : (∫ x, (a * g x - a * c) ∂μ) = 0 := by
    rw [integral_sub (hgi.const_mul a) (integrable_const _), integral_const_mul]
    simp [← hc]
  calc (∫ x, (f x - a) * (g x - c) ∂μ)
      = ∫ x, ((f x * g x - f x * c) - (a * g x - a * c)) ∂μ := by
        congr 1; funext x; ring
    _ = _ := by
        have i1 : Integrable (fun x => f x * g x - f x * c) μ := hfg.sub (hfi.mul_const c)
        have i2 : Integrable (fun x => a * g x - a * c) μ :=
          (hgi.const_mul a).sub (integrable_const _)
        rw [integral_sub i1 i2, e1, e2, sub_zero]

theorem cov_scaled {f g : S → ℝ} (hf : Measurable f) (hg : Measurable g) {G e : ℝ} (hG : 0 < G)
    (h : ‖histCov μ (fun x => ((f x / G : ℝ) : ℂ)) (fun x => ((g x / G : ℝ) : ℂ))‖ ≤ e)
    (hfG : ∀ x, |f x| ≤ G) (hgG : ∀ x, |g x| ≤ G) :
    |(∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * ∫ x, g x ∂μ| ≤ G ^ 2 * e := by
  have hb : ∀ {u : S → ℝ}, (∀ x, |u x| ≤ G) → ∀ x, |u x / G| ≤ 1 := fun hu x => by
    rw [abs_div, abs_of_pos hG, div_le_one hG]; exact hu x
  rw [histCov_real (hf.div_const G) (hg.div_const G) (hb hfG) (hb hgG), Complex.norm_real,
    Real.norm_eq_abs] at h
  have e1 : (∫ x, f x / G * (g x / G) ∂μ) = (∫ x, f x * g x ∂μ) / G ^ 2 := by
    rw [← integral_div]
    congr 1; funext x; field_simp
  rw [e1, integral_div, integral_div] at h
  have e2 : (∫ x, f x * g x ∂μ) / G ^ 2 - (∫ x, f x ∂μ) / G * ((∫ x, g x ∂μ) / G) =
      ((∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * ∫ x, g x ∂μ) / G ^ 2 := by field_simp
  rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < G ^ 2), div_le_iff₀ (by positivity)] at h
  linarith

end Prob

/-! ### Numbers -/

theorem poly_exp (Q : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, 1 ≤ b → b ^ Q * Real.exp (-c * b) ≤ K := by
  refine ⟨(Q.factorial : ℝ) / c ^ Q, by positivity, fun b hb => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * b) (by nlinarith) Q
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  have he : Real.exp (-c * b) * Real.exp (c * b) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-c * b)
  calc b ^ Q * Real.exp (-c * b) * c ^ Q = (c ^ Q * b ^ Q) * Real.exp (-c * b) := by ring
    _ ≤ (Real.exp (c * b) * Q.factorial) * Real.exp (-c * b) :=
        mul_le_mul_of_nonneg_right h hpos.le
    _ = (Real.exp (-c * b) * Real.exp (c * b)) * Q.factorial := by ring
    _ = _ := by rw [he, one_mul]

theorem square_exp {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 1 ≤ s →
      9 * (2 * (s : ℝ) + 1) ^ 2 ≤ K * Real.exp (c * s) := by
  obtain ⟨K, hK, h⟩ := poly_exp 2 hc
  refine ⟨81 * K, by positivity, fun s hs => ?_⟩
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 := h s hs'
  have he : Real.exp (-c * s) * Real.exp (c * s) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (c * s)
  have h2 : (s : ℝ) ^ 2 ≤ K * Real.exp (c * s) := by
    calc (s : ℝ) ^ 2 = (s : ℝ) ^ 2 * Real.exp (-c * s) * Real.exp (c * s) := by
          rw [mul_assoc, he, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hpos.le
  nlinarith

/-- Interpolation of the two bounds. -/
theorem interpolate {x P e₁ e₂ : ℝ} (hP : 0 ≤ P) (h₁ : x ≤ P * Real.exp (-e₁))
    (h₂ : x ≤ P * Real.exp (-e₂)) (hx : 0 ≤ x) : x ≤ P * Real.exp (-(e₁ + e₂) / 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc x ^ 2 = x * x := sq x
    _ ≤ (P * Real.exp (-e₁)) * (P * Real.exp (-e₂)) := mul_le_mul h₁ h₂ hx (hx.trans h₁)
    _ = P ^ 2 * (Real.exp (-e₁) * Real.exp (-e₂)) := by ring
    _ = (P * Real.exp (-(e₁ + e₂) / 2)) ^ 2 := by
        rw [mul_pow, ← Real.exp_add, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

/-! ### Geometry -/

theorem card_ball_le {R : ℕ} (x : Site R R) (s : ℕ) :
    (Compact.ball x s).card ≤ (2 * s + 1) ^ 2 := by
  unfold Compact.ball square
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, sq]

theorem card_neighbourhood_le {R : ℕ} [NeZero R] (A : Finset (Site R R)) (s : ℕ) :
    (Compact.neighbourhood A s).card ≤ A.card * (2 * s + 1) ^ 2 := by
  have h : Compact.neighbourhood A s ⊆ A.biUnion fun y => Compact.ball y s := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨y, hy, CompactLocalCentres.mem_ball_of_dist_le _ _ _ ?_⟩
    rwa [SquareTorus.siteDist_comm]
  exact (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ _
    fun y _ => card_ball_le y s)

theorem nonempty_neighbourhood {R : ℕ} [NeZero R] {A : Finset (Site R R)} (hA : A.Nonempty)
    (s : ℕ) : (Compact.neighbourhood A s).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, by simp [siteDist]⟩⟩

theorem setDistance_le {R : ℕ} {A D : Finset (Site R R)} {a d : Site R R}
    (ha : a ∈ A) (hd : d ∈ D) : setDistance A D ≤ siteDist a d := by
  unfold setDistance
  rw [dite_eq_left ⟨(a, d), Finset.mem_product.mpr ⟨ha, hd⟩⟩]
  exact Finset.inf'_le (fun xy : Site R R × Site R R => siteDist xy.1 xy.2)
    (Finset.mem_product.mpr ⟨ha, hd⟩ : (a, d) ∈ A ×ˢ D)

theorem setDistance_neighbourhood {R : ℕ} [NeZero R] {A D : Finset (Site R R)}
    (hA : A.Nonempty) (hD : D.Nonempty) {s : ℕ} (h : 10 * s ≤ setDistance A D) :
    8 * s ≤ setDistance (Compact.neighbourhood A s) (Compact.neighbourhood D s) := by
  have hne := (nonempty_neighbourhood hA s).product (nonempty_neighbourhood hD s)
  conv_rhs => unfold setDistance
  rw [dite_eq_left hne]
  refine Finset.le_inf' _ _ fun xy hxy => ?_
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨a, ha, hxa⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨d, hd, hyd⟩ := (Finset.mem_filter.mp hy).2
  have h1 := h.trans (setDistance_le ha hd)
  have h2 := CompactLocalCentres.siteDist_triangle a xy.1 d
  have h3 := CompactLocalCentres.siteDist_triangle xy.1 xy.2 d
  rw [SquareTorus.siteDist_comm a xy.1] at h2
  omega

theorem neighbourhood_neighbourhood {R : ℕ} [NeZero R] (A : Finset (Site R R)) (s t : ℕ) :
    Compact.neighbourhood (Compact.neighbourhood A s) t ⊆ Compact.neighbourhood A (s + t) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨z, hz, hyz⟩ := (Finset.mem_filter.mp hy).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, ?_⟩
  have := CompactLocalCentres.siteDist_triangle x y z
  omega

/-! ### Lists of derivatives -/

section Lists

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

theorem subsetJet_comp (f : State X Y n → ℝ) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (A : Finset (Fin m)) {k : ℕ} (g : Fin k → Fin m) (hg : StrictMono g)
    (hA : ∀ i, g i ∈ A) (hk : A.card = k) :
    subsetJet f r I v A = jointJet f r (I ∘ g) (v ∘ g) := by
  subst hk
  have : g = A.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hA hg
  rw [this]
  rfl

omit [NeZero R] in
/-- A subset of the labels is a list of its own. -/
theorem normalizedJet_sub (E : Set d.Word) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (S : Finset (Fin m)) (A : Finset (Fin S.card)) :
    d.normalizedJet E r (I ∘ S.orderEmbOfFin rfl) (v ∘ S.orderEmbOfFin rfl) A =
      d.normalizedJet E r I v (A.map (S.orderEmbOfFin rfl).toEmbedding) := by
  unfold StepData.normalizedJet
  congr 1
  rw [subsetJet_comp (d.Z E) r I v (A.map (S.orderEmbOfFin rfl).toEmbedding)
    ((S.orderEmbOfFin rfl) ∘ (A.orderEmbOfFin rfl))
    ((S.orderEmbOfFin rfl).strictMono.comp (A.orderEmbOfFin rfl).strictMono)
    (fun i => Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem A rfl i, rfl⟩)
    (Finset.card_map _)]
  rfl

theorem map_univ_orderEmb (S : Finset (Fin m)) :
    (Finset.univ : Finset (Fin S.card)).map (S.orderEmbOfFin rfl).toEmbedding = S := by
  rw [Finset.map_eq_image]
  exact Finset.image_orderEmbOfFin_univ S rfl

omit [NeZero R] in
theorem normalizedJet_univ (E : Set d.Word) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (S : Finset (Fin m)) :
    d.normalizedJet E r (I ∘ S.orderEmbOfFin rfl) (v ∘ S.orderEmbOfFin rfl) Finset.univ =
      d.normalizedJet E r I v S := by
  rw [normalizedJet_sub, map_univ_orderEmb]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem admissible_sub {I : Fin m → X ⊕ Y} (hI : admissibleJet I) {S : Finset (Fin m)}
    (hS : S.Nonempty) : admissibleJet (I ∘ S.orderEmbOfFin rfl) := by
  have hc : S.card ≤ m := by simpa using S.card_le_univ
  refine ⟨hS.card_pos, ?_⟩
  rcases hI.2 with h | ⟨h, hr⟩
  · exact Or.inl (hc.trans h)
  · rcases Nat.lt_or_ge 8 S.card with h' | h'
    · exact Or.inr ⟨by omega, fun i => hr _⟩
    · exact Or.inl h'

omit [LinearOrder J] [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [NeZero R] in
theorem jetSites_sub (I : Fin m → X ⊕ Y) (S : Finset (Fin m)) (A : Finset (Fin S.card)) :
    jetSites d (I ∘ S.orderEmbOfFin rfl) A =
      jetSites d I (A.map (S.orderEmbOfFin rfl).toEmbedding) := by
  unfold jetSites
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

/-- The size of short histories makes the growth of a short test harmless. -/
theorem growth {B b v : ℝ} {Q : ℕ} (hB : 0 < B) (hQ : 1 ≤ Q) (hv : 0 < v) (hb : 1 ≤ b)
    (hbv : Real.exp (2 / v) ≤ b) (s : ℕ) :
    Real.exp (B * s / logarithmic B Q b) ≤ Real.exp (v / 2 * s) := by
  apply Real.exp_le_exp.mpr
  have hlog : 2 / v ≤ Real.log b := by
    rw [← Real.log_exp (2 / v)]
    exact Real.log_le_log (Real.exp_pos _) hbv
  have hL : 1 ≤ 1 + Real.log b := by linarith [Real.log_nonneg hb]
  have hpow : 2 / v ≤ (1 + Real.log b) ^ Q := by
    calc 2 / v ≤ 1 + Real.log b := by linarith
      _ = (1 + Real.log b) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL hQ
  unfold logarithmic
  have hp : 0 < (1 + Real.log b) ^ Q := by positivity
  rw [mul_div_mul_left _ _ hB.ne', div_le_iff₀ hp]
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h1 : 1 ≤ v / 2 * (1 + Real.log b) ^ Q := by
    rw [div_le_iff₀ hv] at hpow
    linarith
  nlinarith

omit [NeZero R] in
theorem normalizedJet_empty (E : Set d.Word) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (h : 1 ≤ d.Z E r) : d.normalizedJet E r I v ∅ = 1 := by
  unfold StepData.normalizedJet
  rw [subsetJet_comp (d.Z E) r I v ∅ (Fin.elim0 : Fin 0 → Fin m) (fun i => i.elim0)
    (fun i => i.elim0) rfl]
  unfold jointJet jet
  rw [iteratedFDeriv_zero_apply, CompactLocalCentres.normalizedExtension_coe]
  have : splitState (joinState r) = r := rfl
  rw [Function.comp_apply, this]
  exact div_self (by linarith)

end Lists

end

end SigmaModel.HistLog
