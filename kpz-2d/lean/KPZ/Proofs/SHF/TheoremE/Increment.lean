module

public import KPZ.Defs.Bridge
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Sec08.SampledPath.Increments

/-!
# Theorem E(a), Step 2: Gaussian tails of the increments of the sampled path

Source: `paper-shf/sections/07-polymer.tex:52-56` (Step 2 of the proof of Theorem E(a)): "Under
the bridge from `(0,0)` to `(T,0)`, `e·(X_{u'} - X_u)` is centred Gaussian with a variance at most
`u' - u`. By [ALstrong, Lemma 4.2] for this affine function of the path `Y` of the kernel
`K^1_{0,T}(0,0)`, `P_*[|e·(Y_{u'} - Y_u)| > z ((u'-u) A_v(T))^{1/2}] ≤ C e^{-cz²}`."

Here `μ` is any measure on `Ω × Path` with the Gaussian bound of `SampledPathTails` (part 1) for
the affine functionals with mean zero and variance one under `bridge 0 T 0 0` (the hypothesis
`AffineTails`).
* `increment_tail`: `μ[w < |(Y_{b'} - Y_b)_i|] ≤ C e^{-c w²/(ℓA)}` for `0 ≤ b ≤ b' ≤ T`,
  `b' - b ≤ ℓ`, `b' - b < T` (the normalisation of `coordinate_grid_tail` in
  `KPZ.Proofs.Sec08.SampledPath`, with `s = 0`, `t = T`, `x = y = 0`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace KPZ.SHF.TheoremEProof

open KPZ.SampledPath

/-- The Gaussian bound for the affine functionals with mean zero and variance one under the
bridge from `(0, 0)` to `(T, 0)` (part 1 of `SampledPathTails` with `s = 0`, `x = y = 0`). -/
@[expose] public def AffineTails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (Ω × Path)) (T A C c : ℝ) :
    Prop :=
  ∀ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → Plane) (c₀ : ℝ),
    (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫) ∂bridge 0 T 0 0) = 0 →
    (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫) ^ 2 ∂bridge 0 T 0 0) = 1 →
    ∀ z : ℝ, 0 ≤ z →
      μ {p | z * Real.sqrt A < |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫|} ≤
        ENNReal.ofReal (C * Real.exp (-c * z ^ 2))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure (Ω × Path)} {T A C c : ℝ}

/-- **Gaussian tail of an increment of the sampled path.** -/
public theorem increment_tail (hAff : AffineTails μ T A C c) (hT : 0 < T) (hA : 0 < A)
    (hC : 0 ≤ C) (hc : 0 ≤ c) {b b' : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (hb' : b' ≤ T)
    (hlt : b' - b < T) {ℓ : ℝ} (hℓ : b' - b ≤ ℓ) (i : Fin 2) {w : ℝ} (hw : 0 ≤ w) :
    μ {p | w < |p.2 b' i - p.2 b i|} ≤
      ENNReal.ofReal (C * Real.exp (-c * w ^ 2 / (ℓ * A))) := by
  rcases hbb.eq_or_lt with heq | hlt'
  · subst heq
    have : {p : Ω × Path | w < |p.2 b i - p.2 b i|} = ∅ := by
      ext p
      simp only [sub_self, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hw
    rw [this, measure_empty]
    exact bot_le
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (sub_pos.2 hlt') hℓ
  let u : unitInterval := ⟨b / T, div_nonneg hb hT.le, (div_le_one hT).2 (hbb.trans hb')⟩
  let w' : unitInterval := ⟨b' / T, div_nonneg (hb.trans hbb) hT.le, (div_le_one hT).2 hb'⟩
  have huw : u ≤ w' := by
    change b / T ≤ b' / T
    exact div_le_div_of_nonneg_right hbb hT.le
  have hdiff : (w' : ℝ) - u = (b' - b) / T := by
    change b' / T - b / T = (b' - b) / T
    ring
  have hpos : 0 < (w' : ℝ) - u := by
    rw [hdiff]
    exact div_pos (sub_pos.2 hlt') hT
  have hlt₁ : (w' : ℝ) - u < 1 := by
    rw [hdiff, div_lt_one hT]
    exact hlt
  have hcp : ∀ (X : Path) (θ : unitInterval),
      centeredPath 0 T 0 0 X θ = X (θ * T) := by
    intro X θ
    simp [centeredPath]
  set D : Path → ℝ := fun X => centeredPath 0 T 0 0 X w' i - centeredPath 0 T 0 0 X u i
    with hDdef
  have hD : ∀ X, D X = X b' i - X b i := by
    intro X
    simp only [hDdef, hcp]
    change X (b' / T * T) i - X (b / T * T) i = _
    rw [div_mul_cancel₀ _ hT.ne', div_mul_cancel₀ _ hT.ne']
  let V := T * ((w' : ℝ) - u) * (1 - ((w' : ℝ) - u))
  have hV : 0 < V := mul_pos (mul_pos hT hpos) (sub_pos.2 hlt₁)
  have hVle : V ≤ ℓ := by
    calc V ≤ T * ((w' : ℝ) - u) := mul_le_of_le_one_right (by positivity) (by linarith)
      _ = b' - b := by rw [hdiff]; field_simp
      _ ≤ ℓ := hℓ
  set sd := Real.sqrt V with hsddef
  have hsd : 0 < sd := Real.sqrt_pos.2 hV
  obtain ⟨hm, hq⟩ := bridge_centered_increment hT 0 0 u w' huw i
  change (∫ X, D X ∂bridge 0 T 0 0) = 0 at hm
  change (∫ X, D X ^ 2 ∂bridge 0 T 0 0) = (T - 0) * ((w' : ℝ) - u) * (1 - ((w' : ℝ) - u)) at hq
  rw [sub_zero] at hq
  obtain ⟨r, a, b₀, hb₀⟩ := centered_increment_affine 0 T 0 0 (u : ℝ) (w' : ℝ) i sd⁻¹
  change (∀ X : Path, b₀ + ∑ k, ⟪a k, X (r k)⟫ = sd⁻¹ * D X) at hb₀
  have hm' : (∫ X, (b₀ + ∑ k, ⟪a k, X (r k)⟫) ∂bridge 0 T 0 0) = 0 := by
    simp_rw [hb₀, integral_const_mul, hm, mul_zero]
  have hq' : (∫ X, (b₀ + ∑ k, ⟪a k, X (r k)⟫) ^ 2 ∂bridge 0 T 0 0) = 1 := by
    simp_rw [hb₀, mul_pow, integral_const_mul, hq]
    rw [inv_pow, hsddef, Real.sq_sqrt hV.le, inv_mul_cancel₀ hV.ne']
  set q := w / (sd * Real.sqrt A) with hqdef
  have hsA : 0 < sd * Real.sqrt A := mul_pos hsd (Real.sqrt_pos.2 hA)
  have hq0 : 0 ≤ q := div_nonneg hw hsA.le
  have hsub : {p : Ω × Path | w < |p.2 b' i - p.2 b i|} ⊆
      {p | q * Real.sqrt A < |b₀ + ∑ k, ⟪a k, p.2 (r k)⟫|} := by
    intro p hp
    simp only [mem_ofPred_eq] at hp ⊢
    have hqA : q * Real.sqrt A = w / sd := by
      rw [hqdef]
      field_simp
    rw [hb₀, hD, abs_mul, abs_of_pos (inv_pos.2 hsd), hqA, inv_mul_eq_div]
    exact div_lt_div_of_pos_right hp hsd
  refine (measure_mono hsub).trans ((hAff 2 r a b₀ hm' hq' q hq0).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)))
  -- `c w²/(ℓA) ≤ c q² = c w²/(VA)`
  have hq2 : q ^ 2 = w ^ 2 / (V * A) := by
    rw [hqdef, div_pow, mul_pow, hsddef, Real.sq_sqrt hV.le, Real.sq_sqrt hA.le]
  rw [hq2, neg_mul, neg_mul, neg_div, mul_div_assoc, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg w)
    (mul_pos hV hA) (mul_le_mul_of_nonneg_right hVle hA.le)) hc

end KPZ.SHF.TheoremEProof
