module

public import YMFlow.M3.Proofs.Reduction.Base

/-!
# l.reduction, helper: absolute convergence from a chain of decaying factors

`core3`: a family `f` over `T` is absolutely summable (`Sm`) if `|f| ≤ |V₁||V₂||V₃|·A·W^k` with the weight `W` of all its
labels (`IsWt`), where `V₁` decays faster than every power of `D₁`, `V₂` of `D₂` relative to a power of `c·D₁D₂`, `V₃`
of `D₃` relative to a power of `c·D₁D₂D₃`, and `W ≤ (c·D₁D₂D₃)^q`, all on the support `P` of `f`. It is the chain
of the labels from the label in the cell along the decaying vertices and lines (as `core_sm` of l.ward, with three
factors).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

instance : IsScalarTower ℝ Lib.Ward.T3 Lib.Ward.T3 :=
  ⟨fun r a b => Lib.Ward.T3.ext3 (by show r * a 0 * b 0 = r * (a 0 * b 0); ring)
    (by show r * a 0 * b 1 + r * a 1 * b 0 = r * (a 0 * b 1 + a 1 * b 0); ring)
    (by show r * a 0 * b 2 + r * a 1 * b 1 + r * a 2 * b 0 = r * (a 0 * b 2 + a 1 * b 1 + a 2 * b 0); ring)⟩

/-- Removing a factor `D^m` from both sides. -/
theorem step_down {x C c Y D : ℝ} {K m : ℕ} (hD : 0 < D) (h : x * D ^ (K + m) ≤ C * (c * Y * D) ^ m) :
    x * D ^ K ≤ C * (c * Y) ^ m := by
  refine le_of_mul_le_mul_right ?_ (pow_pos hD m)
  calc x * D ^ K * D ^ m = x * D ^ (K + m) := by ring
    _ ≤ C * (c * Y * D) ^ m := h
    _ = C * (c * Y) ^ m * D ^ m := by ring

/-- **Absolute convergence along a chain of three decaying factors.** -/
theorem core3 {T : Type} {W D1 D2 D3 : T → ℝ} (hW : Lib.Ward.IsWt W) {f V1 V2 V3 : T → Lib.Ward.T3} {P : T → Prop} {A c : ℝ}
    {k q : ℕ} (hA : 0 ≤ A) (hc : 1 ≤ c) (h1 : ∀ t, 1 ≤ D1 t) (h2 : ∀ t, 1 ≤ D2 t) (h3 : ∀ t, 1 ≤ D3 t)
    (f0 : ∀ t, ¬P t → f t = 0)
    (hf : ∀ t, P t → Lib.Ward.n3 (f t) ≤ Lib.Ward.n3 (V1 t) * Lib.Ward.n3 (V2 t) * Lib.Ward.n3 (V3 t) * (A * W t ^ k))
    (hV1 : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, P t → Lib.Ward.n3 (V1 t) * D1 t ^ K ≤ C)
    (hV2 : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, P t → Lib.Ward.n3 (V2 t) * D2 t ^ K ≤ C * (c * (D1 t * D2 t)) ^ m)
    (hV3 : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, P t →
      Lib.Ward.n3 (V3 t) * D3 t ^ K ≤ C * (c * (D1 t * D2 t * D3 t)) ^ m)
    (hWb : ∀ t, P t → W t ≤ (c * (D1 t * D2 t * D3 t)) ^ q) : Lib.Ward.Sm f := by
  obtain ⟨m3, hm3⟩ := hV3
  obtain ⟨m2, hm2⟩ := hV2
  set Q := q * (k + 6) with hQ
  obtain ⟨C3, hC3, k3⟩ := hm3 (Q + m3)
  obtain ⟨C2, hC2, k2⟩ := hm2 (Q + m3 + m2)
  obtain ⟨C1, hC1, k1⟩ := hV1 (Q + m3 + m2)
  have hc0 : 0 ≤ c := by linarith
  refine (hW.sm_of (C := A * c ^ Q * (C3 * c ^ m3) * (C2 * c ^ m2) * C1) fun t => ?_).1
  by_cases ht : P t
  · have d1 : 0 < D1 t := by linarith [h1 t]
    have d2 : 0 < D2 t := by linarith [h2 t]
    have d3 : 0 < D3 t := by linarith [h3 t]
    have w := hW.pos t
    have n1 := Lib.Ward.n3_nonneg (V1 t)
    have n2 := Lib.Ward.n3_nonneg (V2 t)
    have n3' := Lib.Ward.n3_nonneg (V3 t)
    -- the third factor
    have e3 : Lib.Ward.n3 (V3 t) * D3 t ^ Q ≤ C3 * (c * (D1 t * D2 t)) ^ m3 :=
      step_down d3 (by simpa only [mul_assoc] using k3 t ht)
    have e3' : Lib.Ward.n3 (V3 t) * D3 t ^ Q ≤ C3 * c ^ m3 * (D1 t ^ m3 * D2 t ^ m3) :=
      e3.trans (le_of_eq (by ring))
    -- the second factor
    have e2 : Lib.Ward.n3 (V2 t) * D2 t ^ (Q + m3) ≤ C2 * (c * D1 t) ^ m2 := step_down d2 (by simpa only [mul_assoc] using k2 t ht)
    have e2' : Lib.Ward.n3 (V2 t) * D2 t ^ (Q + m3) ≤ C2 * c ^ m2 * D1 t ^ m2 := e2.trans (le_of_eq (by ring))
    have eW : W t ^ (k + 6) ≤ c ^ Q * (D1 t ^ Q * D2 t ^ Q * D3 t ^ Q) := by
      calc W t ^ (k + 6) ≤ ((c * (D1 t * D2 t * D3 t)) ^ q) ^ (k + 6) := pow_le_pow_left₀ w.le (hWb t ht) _
        _ = _ := by rw [hQ, pow_mul]; ring
    calc Lib.Ward.n3 (f t) * W t ^ 6 ≤ Lib.Ward.n3 (V1 t) * Lib.Ward.n3 (V2 t) * Lib.Ward.n3 (V3 t) * (A * W t ^ k) * W t ^ 6 :=
          mul_le_mul_of_nonneg_right (hf t ht) (by positivity)
      _ = A * (Lib.Ward.n3 (V1 t) * Lib.Ward.n3 (V2 t) * Lib.Ward.n3 (V3 t)) * W t ^ (k + 6) := by ring
      _ ≤ A * (Lib.Ward.n3 (V1 t) * Lib.Ward.n3 (V2 t) * Lib.Ward.n3 (V3 t)) * (c ^ Q * (D1 t ^ Q * D2 t ^ Q * D3 t ^ Q)) :=
          mul_le_mul_of_nonneg_left eW (by positivity)
      _ = A * c ^ Q * (Lib.Ward.n3 (V1 t) * D1 t ^ Q * (Lib.Ward.n3 (V2 t) * D2 t ^ Q) * (Lib.Ward.n3 (V3 t) * D3 t ^ Q)) := by ring
      _ ≤ A * c ^ Q * (Lib.Ward.n3 (V1 t) * D1 t ^ Q * (Lib.Ward.n3 (V2 t) * D2 t ^ Q) *
          (C3 * c ^ m3 * (D1 t ^ m3 * D2 t ^ m3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3' (by positivity)) (by positivity)
      _ = A * c ^ Q * (C3 * c ^ m3) * (Lib.Ward.n3 (V1 t) * D1 t ^ (Q + m3) * (Lib.Ward.n3 (V2 t) * D2 t ^ (Q + m3))) := by ring
      _ ≤ A * c ^ Q * (C3 * c ^ m3) * (Lib.Ward.n3 (V1 t) * D1 t ^ (Q + m3) * (C2 * c ^ m2 * D1 t ^ m2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2' (by positivity)) (by positivity)
      _ = A * c ^ Q * (C3 * c ^ m3) * (C2 * c ^ m2) * (Lib.Ward.n3 (V1 t) * D1 t ^ (Q + m3 + m2)) := by ring
      _ ≤ A * c ^ Q * (C3 * c ^ m3) * (C2 * c ^ m2) * C1 :=
          mul_le_mul_of_nonneg_left (k1 t ht) (by positivity)
  · rw [f0 t ht, Lib.Ward.n3_zero, zero_mul]
    have := hW.pos t
    positivity

end YMFlow.M3.Proofs.Reduction
