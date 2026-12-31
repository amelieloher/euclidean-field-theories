module

public import YMFlow.M2.Proofs.CriticalField.LZ.Fix
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent06

/-!
# l.criticalfield, helper: the expansion of the resolvent as kernel products, and its limits

`PK r k₁ k₂` are the kernels `r`, `r k₁ r`, `r k₂ r + r k₁ r k₁ r` (products `kc`); they are the entries of the
operators `resC` (`entC_resC`). Bounds `WD` uniform in a parameter pass through products and sums (`UB`), and so
do pointwise limits under uniform bounds (`KL`). Dominated convergence on a circle (`tendsto_circleIntegral`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ} {b : ℕ}

/-- The kernels of the expansion of the resolvent. -/
def PK (r k1 k2 : FreeLinkZ b N → FreeLinkZ b N → ℂ) : Fin 3 → FreeLinkZ b N → FreeLinkZ b N → ℂ :=
  ![r, kc r (kc k1 r), kc r (kc k2 r) + kc r (kc k1 (kc r (kc k1 r)))]

theorem entC_resC {r k1 k2 : FreeLinkZ b N → FreeLinkZ b N → ℂ} {S S1 S2 : ℝ} (hr : Lib.Resolvent.RS r S) (h1 : Lib.Resolvent.RS k1 S1)
    (h2 : Lib.Resolvent.RS k2 S2) (k : Fin 3) (p q : FreeLinkZ b N) :
    Lib.Resolvent.entC (resC (Lib.Resolvent.opK r) (Lib.Resolvent.opK k1) (Lib.Resolvent.opK k2) k) p q = PK r k1 k2 k p q := by
  fin_cases k
  · exact Lib.Resolvent.entC_opK hr p q
  · simp only [resC, PK, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, kc]
    simp_rw [Lib.Resolvent.entC_opK_mul hr, Lib.Resolvent.entC_opK_mul h1, Lib.Resolvent.entC_opK hr]
  · simp only [resC, PK, Fin.reduceFinMk, Matrix.cons_val, kc, Lib.Resolvent.entC_add, Pi.add_apply]
    simp only [Lib.Resolvent.entC_opK_mul hr, Lib.Resolvent.entC_opK_mul h1, Lib.Resolvent.entC_opK_mul h2, Lib.Resolvent.entC_opK hr]

/-! ## Uniform bounds -/

/-- A bound `WD` uniform in the parameter. -/
def UB {α : Type} (k : α → FreeLinkZ b N → FreeLinkZ b N → ℂ) : Prop :=
  ∃ (m : ℕ) (C c : ℝ), 0 < c ∧ ∀ a, WD (k a) m C c

theorem UB.kc (hb : 0 < b) {α : Type} {k k' : α → FreeLinkZ b N → FreeLinkZ b N → ℂ} (h : UB k) (h' : UB k') :
    UB fun a => kc (k a) (k' a) := by
  obtain ⟨m, C, c, hc, hk⟩ := h
  obtain ⟨m', C', c', hc', hk'⟩ := h'
  obtain ⟨S, -, hS⟩ := wd_kc (N := N) hb (m := m) (m' := m') hc hc'
  exact ⟨m + m', |C| * |C'| * S, min c c' / 2, by positivity, fun a => (hS (hk a) (hk' a)).2⟩

theorem WD.abs {k : FreeLinkZ b N → FreeLinkZ b N → ℂ} {m : ℕ} {C c : ℝ} (h : WD k m C c) : WD k m |C| c :=
  h.mono (le_abs_self C) le_rfl

theorem WD.add {k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ} {m : ℕ} {C C' c : ℝ} (h : WD k m C c)
    (h' : WD k' m C' c) : WD (k + k') m (|C| + |C'|) c := fun p q => by
  have h1 := h.abs p q
  have h2 := h'.abs p q
  calc ‖(k + k') p q‖ ≤ ‖k p q‖ + ‖k' p q‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul, add_mul]; exact add_le_add h1 h2

theorem UB.add {α : Type} {k k' : α → FreeLinkZ b N → FreeLinkZ b N → ℂ} (h : UB k) (h' : UB k') :
    UB fun a => k a + k' a := by
  obtain ⟨m, C, c, hc, hk⟩ := h
  obtain ⟨m', C', c', hc', hk'⟩ := h'
  refine ⟨max m m', |C| + |C'|, min c c', lt_min hc hc', fun a => ?_⟩
  exact WD.add (((hk a).mono_m (le_max_left _ _)).mono le_rfl (min_le_left _ _))
    (((hk' a).mono_m (le_max_right _ _)).mono le_rfl (min_le_right _ _))

theorem UB.PK (hb : 0 < b) {α : Type} {r k1 k2 : α → FreeLinkZ b N → FreeLinkZ b N → ℂ} (hr : UB r)
    (h1 : UB k1) (h2 : UB k2) (k : Fin 3) : UB fun a => PK (r a) (k1 a) (k2 a) k := by
  fin_cases k
  · exact hr
  · exact hr.kc hb (h1.kc hb hr)
  · exact (hr.kc hb (h2.kc hb hr)).add (hr.kc hb (h1.kc hb (hr.kc hb (h1.kc hb hr))))

theorem UB.norm_le {α : Type} {k : α → FreeLinkZ b N → FreeLinkZ b N → ℂ} (h : UB k) (p q : FreeLinkZ b N) :
    ∃ M : ℝ, ∀ a, ‖k a p q‖ ≤ M := by
  obtain ⟨m, C, c, hc, hk⟩ := h
  refine ⟨|C| * xw b p ^ m, fun a => ((hk a).abs p q).trans ?_⟩
  have he : Real.exp (-(c * dC b p q)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (dC_nonneg b p q)))
  have h0 : 0 ≤ |C| * xw b p ^ m := mul_nonneg (abs_nonneg _) (pow_pos (xw_pos b p) m).le
  calc |C| * xw b p ^ m * Real.exp (-(c * dC b p q)) ≤ |C| * xw b p ^ m * 1 := mul_le_mul_of_nonneg_left he h0
    _ = _ := mul_one _

/-! ## Limits under uniform bounds -/

/-- Pointwise limits under a uniform bound. -/
def KL (kR : ℕ → FreeLinkZ b N → FreeLinkZ b N → ℂ) (k : FreeLinkZ b N → FreeLinkZ b N → ℂ) : Prop :=
  UB kR ∧ ∀ p q, Tendsto (fun R => kR R p q) atTop (𝓝 (k p q))

theorem KL.const {k : FreeLinkZ b N → FreeLinkZ b N → ℂ} {m : ℕ} {C c : ℝ} (hc : 0 < c) (h : WD k m C c) :
    KL (fun _ => k) k :=
  ⟨⟨m, C, c, hc, fun _ => h⟩, fun _ _ => tendsto_const_nhds⟩

theorem KL.kc (hb : 0 < b) {kR k'R : ℕ → FreeLinkZ b N → FreeLinkZ b N → ℂ} {k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ}
    (h : KL kR k) (h' : KL k'R k') : KL (fun R => kc (kR R) (k'R R)) (kc k k') := by
  refine ⟨h.1.kc hb h'.1, fun p q => ?_⟩
  obtain ⟨m, C, c, hc, hk⟩ := h.1
  obtain ⟨m', C', c', hc', hk'⟩ := h'.1
  exact tendsto_kc hb hc hc' hk hk' h.2 h'.2 p q

theorem KL.add {kR k'R : ℕ → FreeLinkZ b N → FreeLinkZ b N → ℂ} {k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ}
    (h : KL kR k) (h' : KL k'R k') : KL (fun R => kR R + k'R R) (k + k') :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩

theorem KL.PK (hb : 0 < b) {r : FreeLinkZ b N → FreeLinkZ b N → ℂ} {k1R k2R : ℕ → FreeLinkZ b N → FreeLinkZ b N → ℂ}
    {k1 k2 : FreeLinkZ b N → FreeLinkZ b N → ℂ} (hr : KL (fun _ => r) r) (h1 : KL k1R k1) (h2 : KL k2R k2)
    (k : Fin 3) : KL (fun R => PK r (k1R R) (k2R R) k) (PK r k1 k2 k) := by
  fin_cases k
  · exact hr
  · exact hr.kc hb (h1.kc hb hr)
  · exact (hr.kc hb (h2.kc hb hr)).add (hr.kc hb (h1.kc hb (hr.kc hb (h1.kc hb hr))))

/-! ## Dominated convergence on a circle -/

theorem tendsto_circleIntegral {g : ℕ → ℂ → ℂ} {g' : ℂ → ℂ} {c : ℂ} {ρ M : ℝ}
    (hint : ∀ R, CircleIntegrable (g R) c ρ) (hb : ∀ R, ∀ z ∈ sphere c |ρ|, ‖g R z‖ ≤ M)
    (hl : ∀ z ∈ sphere c |ρ|, Tendsto (fun R => g R z) atTop (𝓝 (g' z))) :
    Tendsto (fun R => ∮ z in C(c, ρ), g R z) atTop (𝓝 (∮ z in C(c, ρ), g' z)) := by
  unfold circleIntegral
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => |ρ| * M)
    (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun R => ?_) intervalIntegrable_const ?_
  · have h := (hint R).1
    rw [Set.uIoc_of_le h2π]
    have e : (fun θ => deriv (circleMap c ρ) θ • g R (circleMap c ρ θ)) =
        fun θ => (circleMap 0 ρ θ * Complex.I) • g R (circleMap c ρ θ) :=
      funext fun θ => by rw [deriv_circleMap]
    rw [e]
    exact ((continuous_circleMap 0 ρ).mul continuous_const).aestronglyMeasurable.smul h.aestronglyMeasurable
  · refine MeasureTheory.ae_of_all _ fun θ _ => ?_
    rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero]
    exact mul_le_mul_of_nonneg_left (hb R _ (circleMap_mem_sphere' c ρ θ)) (abs_nonneg _)
  · refine MeasureTheory.ae_of_all _ fun θ _ => ?_
    exact (hl _ (circleMap_mem_sphere' c ρ θ)).const_smul _

/-- **The limit of the contour integrals** of `log z` times the expansion of the resolvent. -/
theorem tendsto_aC (hb : 0 < b) {H₀ : FreeLinkZ b N → FreeLinkZ b N → ℝ}
    {hR : ℕ → ℕ → FreeLinkZ b N → FreeLinkZ b N → ℝ} {kinf : ℕ → FreeLinkZ b N → FreeLinkZ b N → ℂ} {c' ρ : ℝ}
    (hρ : 0 < ρ) (hρc : ρ < c') {Cr lr : ℝ} (hlr : 0 < lr)
    (hres : ∀ z ∈ sphere (c' : ℂ) ρ, z ∈ resolventSet ℂ (Lib.Resolvent.opR H₀) ∧
      resolvent (Lib.Resolvent.opR H₀) z = Lib.Resolvent.opK (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H₀) z)) ∧ (∃ S, Lib.Resolvent.RS (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H₀) z)) S) ∧
      WD (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H₀) z)) 0 Cr lr)
    (hkRS : ∀ j R, ∃ S, Lib.Resolvent.RS (fun p q => (hR j R p q : ℂ)) S)
    (hkKL : ∀ j, KL (fun R p q => (hR j R p q : ℂ)) (kinf j)) (p q : FreeLinkZ b N) (k : Fin 3) :
    Tendsto (fun R => aC H₀ (hR 1 R) (hR 2 R) c' ρ p q k) atTop
      (𝓝 ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C((c' : ℂ), ρ), Complex.log z *
        PK (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H₀) z)) (kinf 1) (kinf 2) k p q)) := by
  have hPK : ∀ R, ∀ z ∈ sphere (c' : ℂ) ρ,
      Lib.Resolvent.entC (resC (resolvent (Lib.Resolvent.opR H₀) z) (Lib.Resolvent.opR (hR 1 R)) (Lib.Resolvent.opR (hR 2 R)) k) p q =
        PK (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H₀) z)) (fun p q => (hR 1 R p q : ℂ)) (fun p q => (hR 2 R p q : ℂ)) k p q := by
    intro R z hz
    obtain ⟨-, he, ⟨S, hRS⟩, -⟩ := hres z hz
    obtain ⟨S1, hS1⟩ := hkRS 1 R
    obtain ⟨S2, hS2⟩ := hkRS 2 R
    have h := entC_resC hRS hS1 hS2 k p q
    rw [← he] at h
    exact h
  obtain ⟨Cl, -, hCl⟩ := Lib.Resolvent.exists_log_bound hρc
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, ∀ a : sphere (c' : ℂ) ρ × ℕ,
      ‖PK (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H₀) (a.1 : ℂ))) (fun p q => (hR 1 a.2 p q : ℂ)) (fun p q => (hR 2 a.2 p q : ℂ)) k p q‖
        ≤ Mb := by
    have hr : UB fun a : sphere (c' : ℂ) ρ × ℕ => Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H₀) (a.1 : ℂ)) :=
      ⟨0, Cr, lr, hlr, fun a => (hres a.1 a.1.2).2.2.2⟩
    have hk : ∀ j, UB fun a : sphere (c' : ℂ) ρ × ℕ => fun p q => (hR j a.2 p q : ℂ) := by
      intro j
      obtain ⟨m, C, c, hc, hC⟩ := (hkKL j).1
      exact ⟨m, C, c, hc, fun a => hC a.2⟩
    have hU := UB.PK hb hr (hk 1) (hk 2) k
    exact hU.norm_le p q
  have hρabs : |ρ| = ρ := abs_of_pos hρ
  refine Tendsto.const_mul _ ?_
  refine tendsto_circleIntegral (M := Cl * Mb) (fun R => circleIntegrable_aC hρ hρc (fun z hz => (hres z hz).1) _ _ p q k)
    (fun R z hz => ?_) (fun z hz => ?_)
  · rw [hρabs] at hz
    rw [hPK R z hz, norm_mul]
    exact mul_le_mul (hCl z hz) (hMb (⟨z, hz⟩, R)) (norm_nonneg _) ((norm_nonneg _).trans (hCl z hz))
  · rw [hρabs] at hz
    have hK := (KL.PK hb (KL.const hlr (hres z hz).2.2.2) (hkKL 1) (hkKL 2) k).2 p q
    refine (hK.const_mul (Complex.log z)).congr fun R => ?_
    rw [hPK R z hz]

end YMFlow.M2.Proofs.CriticalField
