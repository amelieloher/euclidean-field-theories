module

public import SigmaModel.Proofs.Cost.Exterior.One
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Cost.LabelOne.Moments

/-! L4814–L4824: the exterior estimate for one fixed coordinate plane. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelOne

open FormCalc CostTuples

local notation "P" => Bg.RotPlane

private theorem rotCost_nonneg {n R : ℕ} {β h : ℝ} (hβ : 0 ≤ β)
    (E : Finset (Site R R)) (A : Matrix (Fin n) (Fin n) ℝ)
    (η : Config (Site R R) n) :
    0 ≤ rotCost (condLaw β E η) (β / h ^ 2) A := by
  apply Real.sInf_nonneg
  rintro c ⟨V, W, _, rfl⟩
  have hV : 0 ≤ twoFormSq (condLaw β E η) V := by
    exact integral_nonneg fun _ => div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  exact div_nonneg (add_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (div_nonneg hβ (sq_nonneg _)) hV)) (Nat.cast_nonneg _)

private theorem plane_cost_le_trace {n R : ℕ} {β h : ℝ} (hβ : 0 ≤ β)
    (a : Site R R) (u : ℕ) (τ : P n) (η : Config (Site R R) n) :
    rotCost (condLaw β (square a u) η) (β / h ^ 2) (planeGen τ.1.1 τ.1.2) ≤
      ((n : ℝ) - 1) * traceRatio β h a u η := by
  have hn : 1 < n := by
    have := τ.2
    omega
  have hd : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [traceRatio, ← mul_div_assoc, mul_div_cancel_left₀ _ hd]
  unfold traceCost
  exact Finset.single_le_sum (f := fun i : Fin n × Fin n =>
    rotCost (condLaw β (square a u) η) (β / h ^ 2) (planeGen i.1 i.2))
    (fun i _ => rotCost_nonneg hβ _ _ _) (show τ.val ∈ planes n by simp [planes, τ.2])

variable {n R : ℕ} [NeZero R] {β r m : ℝ} {Q : Finset (Site R R)}

local notation "Ω" => Config (Site R R) n
local notation "ν" => torusLaw β R R n

/-- A fixed-plane field with one coefficient per disjoint square satisfies the
weighted graph test bound with the square counting norm of those coefficients. -/
theorem exterior_plane {I : Type} [Fintype I]
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) (hr : 0 < r)
    {p h T : ℝ} (hm : 1 < m) (hmp : m < p) (hh : 0 < h) (hhr : h ≤ r)
    (hT : 0 ≤ T) (u : ℕ) (hu : 0 < u) (huR : u ≤ R)
    (o : I → Site R R)
    (hQ : ∀ i, square (o i) u ⊆ Q)
    (hdis : ∀ i j, i ≠ j → Disjoint (square (o i) u) (square (o j) u))
    (htrace : ∀ i, eLpNorm (traceRatio (n := n) β h (o i) u)
      (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (2 * T))
    (τ : P n) (f : I → Ω → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ MemLp (f i) (ENNReal.ofReal (coefficientOrder p m)) ν ∧
      DependsOn (f i) ((square (o i) u : Set (Site R R))ᶜ))
    (v : Ω → ℝ) (hv : IsExteriorWeight ν Q m v)
    (V : Ω → Idx (Site R R) n 1 → ℝ) (D : Ω → Idx (Site R R) n 2 → ℝ)
    (hV : Measurable V) (hD : Measurable D)
    (hgraph : ∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
      IsClass (boxCls β Q D η) (boxArr Q D η) ∧
      WithLp.toLp 2 (boxCls β Q V η, boxCls β Q D η) ∈
        extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1)
    (hNorm : costOneTestNorm β Q V D ≤ 1) :
    let U := fun η J => ∑ i, rotArr (𝕜 := ℝ)
      (fun x => if x ∈ square (o i) u then f i η else 0)
      (fun _ => planeGen τ.1.1 τ.1.2) η J
    |costBoxPairing β Q v U V| ^ 2 ≤
      (u : ℝ) ^ 2 * (2 * ((n : ℝ) - 1) * T) *
        ∑ i, lpNorm (f i) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 := by
  classical
  intro U
  have hn0 : 0 < n := by omega
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn0 β R R
  let e := (Fintype.equivFin I).symm
  let E (i : Fin (Fintype.card I)) := square (o (e i)) u
  have hE (i : Fin (Fintype.card I)) : (E i).Nonempty ∧ E i ⊆ Q :=
    ⟨⟨o (e i), mem_square_coords.mpr ⟨0, hu, 0, hu, by simp [squareCorner]⟩⟩, hQ _⟩
  have hA := Bg.CostSmooth.plane_skew τ.1.1 τ.1.2
  have ha (i : Fin (Fintype.card I)) :
      Measurable (f (e i)) ∧ MemLp (f (e i)) 2 ν ∧
        DependsOn (f (e i)) ((E i : Set (Site R R))ᶜ) :=
    ⟨(hf _).1, (hf _).2.1.mono_exponent (by
      exact ENNReal.ofReal_le_ofReal (coefficientOrder_ge hm hmp) |>.trans' (by norm_num)),
      (hf _).2.2⟩
  have hb := CostOneExterior.proof n R (Fintype.card I) hn hR β r hβ hr Q E hE
    (fun i j hij => hdis _ _ (fun he => hij (e.injective he)))
    (fun _ => h) (fun _ => ⟨hh, hhr⟩) (fun _ => planeGen τ.1.1 τ.1.2)
    (fun _ => hA) (fun i => f (e i)) ha m hm v hv V D hV hD hgraph hNorm
  have hU : (fun η J => ∑ i : Fin (Fintype.card I), rotArr (𝕜 := ℝ)
      (fun x => if x ∈ E i then f (e i) η else 0)
      (fun _ => planeGen τ.1.1 τ.1.2) η J) = U := by
    funext η J
    exact e.sum_comp (fun i : I => rotArr (𝕜 := ℝ)
      (fun x => if x ∈ square (o i) u then f i η else 0)
      (fun _ => planeGen τ.1.1 τ.1.2) η J)
  rw [hU] at hb
  have hvLp : MemLp v (ENNReal.ofReal (m / (m - 1))) ν :=
    memLp_iff.mpr (hv.norm_le.trans_lt ENNReal.one_lt_top)
  have hv1 : lpNorm v (ENNReal.ofReal (m / (m - 1))) ν ≤ 1 := by
    simpa [← toReal_eLpNorm] using ENNReal.toReal_mono ENNReal.one_ne_top hv.norm_le
  have hd : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hcell (i : Fin (Fintype.card I)) :
      ∫ η, v η * f (e i) η ^ 2 *
          rotCost (condLaw β (E i) η) (β / h ^ 2) (planeGen τ.1.1 τ.1.2) ∂ν ≤
        2 * ((n : ℝ) - 1) * T *
          lpNorm (f (e i)) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 := by
    let Z := traceRatio (n := n) β h (o (e i)) u
    have hZLp : MemLp Z (ENNReal.ofReal p) ν :=
      memLp_iff.mpr ((htrace _).trans_lt ENNReal.ofReal_lt_top)
    have hZb : lpNorm Z (ENNReal.ofReal p) ν ≤ 2 * T :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (htrace _))
    obtain ⟨hInt, hBound⟩ := weighted_square hm hmp hvLp hv1 (hf _).2.1 hZLp
    have hmono : ∫ η, v η * f (e i) η ^ 2 *
          rotCost (condLaw β (E i) η) (β / h ^ 2) (planeGen τ.1.1 τ.1.2) ∂ν ≤
        ∫ η, ((n : ℝ) - 1) * (v η * f (e i) η ^ 2 * Z η) ∂ν := by
      apply integral_mono_of_nonneg (.of_forall fun η => ?_)
        (hInt.const_mul _) (.of_forall fun η => ?_)
      · exact mul_nonneg (mul_nonneg (hv.nonneg _) (sq_nonneg _)) (rotCost_nonneg hβ.le _ _ _)
      · have := mul_le_mul_of_nonneg_left (plane_cost_le_trace (h := h) hβ.le (o (e i)) u τ η)
          (mul_nonneg (hv.nonneg η) (sq_nonneg (f (e i) η)))
        dsimp [E, Z] at *
        linarith only [this]
    rw [integral_const_mul] at hmono
    calc
      _ ≤ ((n : ℝ) - 1) * (lpNorm (f (e i)) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 *
          lpNorm Z (ENNReal.ofReal p) ν) := hmono.trans (mul_le_mul_of_nonneg_left hBound hd)
      _ ≤ _ := by
        calc
          _ ≤ ((n : ℝ) - 1) * (lpNorm (f (e i)) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 *
              (2 * T)) := by gcongr
          _ = _ := by ring
  apply hb.trans
  simp only [E, square_card _ huR, Nat.cast_pow]
  rw [Finset.mul_sum]
  rw [← e.sum_comp (fun i => (u : ℝ) ^ 2 *
    (2 * ((n : ℝ) - 1) * T) * lpNorm (f i) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2)]
  exact Finset.sum_le_sum fun i _ => by
    have h := mul_le_mul_of_nonneg_left (hcell i) (sq_nonneg (u : ℝ))
    simpa [mul_assoc] using h

end SigmaModel.CostLabelOne
