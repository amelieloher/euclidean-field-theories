module

public import SigmaModel.Proofs.Cost.ExteriorTwo.RotationCostTrace
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.Cost.ExteriorTwo.ScaleBounds

/-! The child trace moment at each scale of the tensor telescope (L4849–L4857). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostExteriorTwo

open FormCalc CostTraceLow CostTuples

variable {n R L l : ℕ} [NeZero R]

/-- A unit skew rotation on a large cell has its one-form cost bounded by the child trace. -/
theorem rotation_pair_moment (hn : 3 ≤ n) (hL : 2 ≤ L) (hR : L ^ l ∣ R)
    (β : ℝ) (hβ : 0 < β) (B : ℕ → ℝ) (p₀ Cstar s : ℝ)
    (hp₀ : 0 ≤ p₀) (_hC : 0 ≤ Cstar) (hs : 1 ≤ s)
    (hB : ∀ i ≤ l, 1 ≤ B i)
    (hmom : ∀ i ≤ l, ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ i * B i ^ (-p₀)) a (L ^ i))
        (ENNReal.ofReal s) (torusLaw β R R n) ≤ ENNReal.ofReal (B i ^ Cstar * (B i / β)))
    (Q : Finset (Site R R)) (o : Site R R) (hQ : square o (L ^ l) ⊆ Q)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (hN : soNormSq A ≤ 1)
    (m : ℕ) (hm : m ≤ l) :
    eLpNorm (fun η => ‖boxPair β ((L : ℝ) ^ (l - m)) Q
      (rotationOn (square o (L ^ l)) A) η‖ ^ 2) (ENNReal.ofReal s) (torusLaw β R R n) ≤
      ENNReal.ofReal (((n : ℝ) - 1) * ((L : ℝ) ^ l) ^ 2 *
        (B (l - m) ^ Cstar * (B (l - m) / β))) := by
  let u := L ^ l
  let k := l - m
  let v := L ^ k
  let w := L ^ m
  let S := square o u
  have hu : 0 < u := pow_pos (by omega) _
  have hv : 0 < v := pow_pos (by omega) _
  have huv : v * w = u := by
    simp only [v, w, u, ← pow_add, k, Nat.sub_add_cancel hm]
  have hRu : u ≤ R := Nat.le_of_dvd (NeZero.pos R) hR
  have hRv : v ≤ R := (Nat.le_of_dvd hu ⟨w, huv.symm⟩).trans hRu
  let I := Fin w × Fin w
  let c (i : I) := childSquareCorner o v i
  have hchild := child_squares (show v * w ≤ R by rw [huv]; exact hRu) hv o
  have hsub (i : I) : square (c i) v ⊆ Q ∧ square (c i) v ⊆ S := by
    have hi := (hchild.1 i).1
    rw [huv] at hi
    exact ⟨hi.trans hQ, hi⟩
  have hcover : ∀ x ∈ S, ∃ i : I, x ∈ square (c i) v := by simpa only [S, ← huv] using hchild.2.2
  have hcard : S.card = Fintype.card I * v ^ 2 := by
    rw [square_card o hRu]
    change u ^ 2 = (Fintype.card (Fin w × Fin w)) * v ^ 2
    rw [← huv, mul_pow]
    simp [Fintype.card_prod, pow_two, mul_comm]
  let r := (L : ℝ) ^ k * B k ^ (-p₀)
  have hpk : 0 < B k := lt_of_lt_of_le zero_lt_one (hB k (by omega))
  have hr : 0 < r := by dsimp [r]; positivity
  have hh : r ≤ (L : ℝ) ^ k := by
    dsimp [r]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos (hB k (by omega)) (by linarith)
  have hA₀ : 0 ≤ B k ^ Cstar * (B k / β) := by positivity
  have htrace := tracePart_moment CostSub.proof TraceRatioBounds.proof hn hv hRv hβ hr hh
    hs hA₀ Q S I c hchild.2.1 hsub hcover hcard (fun i => hmom k (by omega) (c i))
  have hF := ((boxPair_measurable (by omega : 0 < n) β ((L : ℝ) ^ k) Q
    (rotationOn S A) (rotationOn_continuous S A).measurable).1).pow_const 2
  refine (eLpNorm_mono_ae (g := tracePart (n := n) β ((L : ℝ) ^ k) Q S)
    hF.aestronglyMeasurable (Filter.Eventually.of_forall fun η => ?_)).trans ?_
  · rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (tracePart_nonneg _ _ _ _ _)]
    exact rotation_pair_le_trace (by omega) β _ Q S η A hA hN
  · convert htrace using 2
    rw [square_card o hRu, Nat.cast_pow, Nat.cast_pow]

end SigmaModel.CostExteriorTwo
