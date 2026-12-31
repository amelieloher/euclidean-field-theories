module

public import YMFlow.Paper.Defs.S11Crit
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import YMFlow.Lib.Graphs.Graphs04
public import YMFlow.Lib.Haar.Haar02

/-!
# l.fixedfield, Step 1: the integral `laplaceIntV` in the coordinates `exp(s z) U₀`

`laplaceIntV K W L_c r β V` is an integral over the free links (the tree links integrate to one; `integral_free`
and `treeOne_eq_extT` are copied from `Proofs/Output/LapInt.lean`), Haar measure is invariant under the right
translation by a field `U₀` which is one on `𝒯`, the chart of Haar measure (`integral_pi_haar`) and the scaling
`y = s z` give, for `β = s^{-2}`,
`laplaceIntV = s^D J(0)^n exp(-β Φ(U₀,V) - Σ_{h≥1} β^{1-h} W_h(U₀)) ∫_{S_s} exp(-Y_s(z)) dz`.
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.Graphs (treeOne_eq_extT)
open YMFlow.Lib.Haar (haarField_map_lr integral_free map_mul_right_haar)
open YMFlow.Lib.Resolvent (treeExt)

namespace YMFlow.M2.Proofs.FixedField.S1

open MeasureTheory Set Metric

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The integrand of `laplaceIntV` as a function of the free links. -/
def lapG (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (r β : ℝ)
    (V : Field (Torus Lc) (SU N)) (x : FreeT K.b (K.fineSide Lc) → SU N) : ℝ :=
  if ∀ f, absSU (x f) ≤ r then
    Real.exp (-(∑ h : Fin (q + 1), β ^ ((1 : ℝ) - h) * (W h).onTorus (treeExt K.b (K.fineSide Lc) x)) -
      β * ∑ e, rho (V e * (K.qLocal (treeExt K.b (K.fineSide Lc) x) e)⁻¹))
  else 0

theorem laplaceIntV_eq_free (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (r β : ℝ) (V : Field (Torus Lc) (SU N)) :
    laplaceIntV K W Lc r β V = ∫ x, lapG K W Lc r β V x ∂(Measure.pi fun _ => haarSU N) := by
  rw [laplaceIntV, ← integral_free K.b (K.fineSide Lc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hiff : (∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ r) ↔
      ∀ f : FreeT K.b (K.fineSide Lc), absSU (U f.1) ≤ r :=
    ⟨fun h f => h f.1 f.2, fun h e he => h ⟨e, he⟩⟩
  simp only [lapG, treeOne_eq_extT]
  by_cases hU : ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ r
  · rw [if_pos hU, if_pos (hiff.1 hU)]
  · rw [if_neg hU, if_neg (fun h => hU (hiff.2 h))]

/-- Right translation of the free links. -/
theorem integral_mulRight_pi {ι : Type} [Fintype ι] (b : ι → SU N) (G : (ι → SU N) → ℝ) :
    ∫ x, G x ∂(Measure.pi fun _ : ι => haarSU N) =
      ∫ x, G (fun f => x f * b f) ∂(Measure.pi fun _ : ι => haarSU N) := by
  haveI := isProbabilityMeasure_haarSU N
  set φ : (ι → SU N) ≃ₜ (ι → SU N) := Homeomorph.piCongrRight fun f => Homeomorph.mulRight (b f)
  have hφ : (⇑φ : (ι → SU N) → (ι → SU N)) = fun x f => x f * b f := rfl
  have hmap : (Measure.pi fun _ : ι => haarSU N).map φ = Measure.pi fun _ : ι => haarSU N := by
    have := haarField_map_lr (ι := ι) (fun g => YMFlow.Lib.Haar.Tree.map_mul_left_haar g)
      (fun g => map_mul_right_haar _ g) (fun _ => 1) b
    rw [hφ]; simpa using this
  have hmp : MeasurePreserving φ (Measure.pi fun _ : ι => haarSU N) (Measure.pi fun _ : ι => haarSU N) :=
    ⟨φ.continuous.measurable, hmap⟩
  rw [← hmp.integral_comp φ.measurableEmbedding G, hφ]

/-- The scaling `y = s z`. -/
theorem integral_scale {κ : Type} [Fintype κ] (F : EuclideanSpace ℝ κ → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ y, F y = s ^ Fintype.card κ * ∫ z, F (s • z) := by
  rw [Measure.integral_comp_smul_of_nonneg volume F s (hR := hs.le), finrank_euclideanSpace, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_pos hs _).ne', one_mul]

end YMFlow.M2.Proofs.FixedField.S1
