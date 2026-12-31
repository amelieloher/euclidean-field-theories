module

public import SigmaModel.Statements.Lift.SquareMatrices
import SigmaModel.Proofs.Lift.RowCancellation.WeightedSum
import SigmaModel.Proofs.Lift.RowCancellation.Remainder
import SigmaModel.Proofs.Obs.Covariance.Prediction
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# LiftRowCancellation (L4184–L4188)
Newton expansion contracts a row with zero mass and first moments by two
powers of the side. Affine reproduction preserves the two cancellations.
-/

public section

namespace SigmaModel
namespace LiftRowCancellation

open ObsTrace ObsTorus PredictionArray

private theorem raw_row_star {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hca : c ≤ a / 2) {g : StepGrid} (hg : g.IsLawful)
    {P : Lattice → Lattice → ℝ}
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x (S : Finset Lattice),
      ∑ Y ∈ S, Real.exp (a * (g.centreDist x Y / g.side)) *
        |latticeDiff ds (fun y => P y Y) x| ≤ b / (g.side : ℝ) ^ ds.length)
    (z x : Lattice) :
    StarLe c (g.index z) (P x) (rowConstant a * b * weight c (euclNorm (x - z))) := by
  classical
  intro S
  have h := translated_row hg ha hc hca (m := 3) (by norm_num) P hrow
    [] (by simp) z x (S.image fun Y => Y - g.index z)
  have hinj : Set.InjOn (fun Y : Lattice => Y - g.index z) S :=
    fun _ _ _ _ h => sub_left_injective h
  rw [Finset.sum_image hinj] at h
  have he (Y : Lattice) : g.index z + (Y - g.index z) = Y := by abel
  simp only [he, latticeDiff, List.length_nil, pow_zero, div_one] at h
  have hL : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (rowConstant_pos ha).le hb.le))
  exact radialWeight_mono 3 hc (div_nonneg (euclNorm_nonneg _) (Nat.cast_nonneg _))
    (div_le_self (euclNorm_nonneg _) hL)

private theorem coord_le_weight {c : ℝ} (hc : 0 ≤ c) (y z : Lattice) (μ : Fin 2) :
    |(y μ : ℝ) - z μ| ≤ weight c (euclNorm (y - z)) := by
  have h := coord_abs_le (y - z) μ
  simp only [Pi.sub_apply, Int.cast_sub] at h
  refine h.trans ?_
  unfold weight
  have hr := euclNorm_nonneg (y - z)
  have hp : euclNorm (y - z) ≤ (1 + euclNorm (y - z)) ^ 3 := by
    nlinarith [sq_nonneg (euclNorm (y - z)), pow_nonneg hr 3]
  exact hp.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

private theorem ordinary_centre (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) (μ : Fin 2) :
    (ordinaryGrid φ L).centre Y μ = ((L : ℝ) - 1) / 2 + (L : ℝ) * (Y μ : ℝ) := by
  fin_cases μ <;> simp [StepGrid.centre, StepGrid.twiceCentre, ordinaryGrid,
    StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem ordinary_coord_row {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {P : Lattice → Lattice → ℝ} (h₀ : ∀ x, HasSum (P x) 1)
    (h₁ : ∀ x μ, HasSum (fun Y => P x Y * (ordinaryGrid φ L).centre Y μ) (x μ))
    (x Z : Lattice) (μ : Fin 2) :
    HasSum (fun Y => P x Y * ((Y μ : ℝ) - Z μ))
      (((x μ : ℝ) - (ordinaryGrid φ L).centre Z μ) / L) := by
  let g := ordinaryGrid φ L
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h := ((h₁ x μ).sub ((h₀ x).mul_right (g.centre Z μ))).mul_right (L : ℝ)⁻¹
  simp only [one_mul, ← div_eq_mul_inv] at h
  convert h using 1
  funext Y
  simp only [g, ordinary_centre]
  field_simp
  ring

private theorem preserve_moments {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) {c : ℝ}
    (hc : 0 ≤ c) {P : Lattice → Lattice → ℝ} (z : Lattice) (f : Lattice → ℝ)
    (hs : Summable (fun p : Lattice × Lattice =>
      weight c (euclNorm (p.2 - (ordinaryGrid φ L).index z)) * |f p.1 * P p.1 p.2|))
    (h₀ : ∀ x, HasSum (P x) 1)
    (h₁ : ∀ x μ, HasSum (fun Y => P x Y * (ordinaryGrid φ L).centre Y μ) (x μ))
    (hm : HasSum f 0) (hm₁ : ∀ μ : Fin 2, HasSum (fun x => f x * ((x μ : ℝ) - z μ)) 0) :
    HasSum (fun Y => ∑' x, f x * P x Y) 0 ∧
      ∀ μ : Fin 2, HasSum (fun Y => (∑' x, f x * P x Y) *
        ((Y μ : ℝ) - (ordinaryGrid φ L).index z μ)) 0 := by
  let g := ordinaryGrid φ L
  let w (Y : Lattice) := weight c (euclNorm (Y - g.index z))
  have hmass := weighted_family_hasSum (F := fun x Y => f x * P x Y) (w := w)
    (v := fun _ => 1) (a := f) (b := 0) hs
    (fun y => by simpa only [abs_one, w] using one_le_weight hc (euclNorm_nonneg (y - g.index z)))
    (fun x => by simpa only [mul_one] using (h₀ x).mul_left (f x)) hm
  refine ⟨by simpa only [mul_one] using hmass, fun μ => ?_⟩
  apply weighted_family_hasSum (F := fun x Y => f x * P x Y) (w := w)
    (v := fun Y => (Y μ : ℝ) - g.index z μ) (b := 0) hs
    (fun y => coord_le_weight hc y (g.index z) μ)
    (a := fun x => f x * (((x μ : ℝ) - g.centre (g.index z) μ) / L))
  · intro x
    simpa only [mul_assoc] using
      (ordinary_coord_row hL h₀ h₁ x (g.index z) μ).mul_left (f x)
  · have h := ((hm₁ μ).add (hm.mul_right ((z μ : ℝ) - g.centre (g.index z) μ))).mul_right
        (L : ℝ)⁻¹
    convert h using 1
    · funext x
      rw [div_eq_mul_inv]
      ring
    · simp

private noncomputable def correctedRow (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (z x Y : Lattice) : ℝ :=
  predArray g P z (x - z) (Y - g.index z) - predLinear g P z (x - z) (Y - g.index z)

private theorem corrected_sum {g : StepGrid} {P : Lattice → Lattice → ℝ}
    {z : Lattice} {f : Lattice → ℝ} (hm : HasSum f 0)
    (hm₁ : ∀ μ : Fin 2, HasSum (fun x => f x * ((x μ : ℝ) - z μ)) 0)
    (Y : Lattice) (hF : Summable (fun x => f x * P x Y)) :
    (∑' x, f x * correctedRow g P z x Y) = ∑' x, f x * P x Y := by
  let l (μ : Fin 2) := latticeDiff [μ] (fun x => P x (g.index z + (Y - g.index z))) z -
    latticeDiff [μ, μ] (fun x => P x (g.index z + (Y - g.index z))) z / 2
  have hlin : HasSum (fun x => f x * predLinear g P z (x - z) (Y - g.index z)) 0 := by
    have h := ((hm₁ 0).mul_right (l 0)).add ((hm₁ 1).mul_right (l 1))
    convert h using 1
    · funext x
      simp only [predLinear, Fin.sum_univ_two, Pi.sub_apply, Int.cast_sub, l]
      ring
    · simp
  have h := (hF.hasSum.sub (hm.mul_right (P z Y))).sub hlin
  have he₁ (x : Lattice) : z + (x - z) = x := by abel
  have he₂ : g.index z + (Y - g.index z) = Y := by abel
  have h' : HasSum (fun x => f x * correctedRow g P z x Y) (∑' x, f x * P x Y) := by
    convert h using 1
    · funext x
      simp only [correctedRow, predArray, he₁, he₂, mul_sub]
    · simp
  exact h'.tsum_eq

private theorem one_step {a b c K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hca : c ≤ a / 2) (hK : 0 < K) {φ : ℝ → ℝ} {L : ℕ}
    (hg : (ordinaryGrid φ L).IsLawful) {P : Lattice → Lattice → ℝ}
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x (S : Finset Lattice),
      ∑ Y ∈ S, Real.exp (a * ((ordinaryGrid φ L).centreDist x Y / L)) *
        |latticeDiff ds (fun y => P y Y) x| ≤ b / (L : ℝ) ^ ds.length)
    (hrem : ∀ z r, StarLe c ((ordinaryGrid φ L).index z)
      (fun Y => predArray (ordinaryGrid φ L) P z r (Y - (ordinaryGrid φ L).index z) -
        predLinear (ordinaryGrid φ L) P z r (Y - (ordinaryGrid φ L).index z))
      (K * weight c (euclNorm r) / (L : ℝ) ^ 2))
    (h₀ : ∀ x, HasSum (P x) 1)
    (h₁ : ∀ x μ, HasSum (fun Y => P x Y * (ordinaryGrid φ L).centre Y μ) (x μ))
    (z : Lattice) (f : Lattice → ℝ) (t : ℝ) (hf : StarLe c z f t)
    (hm : HasSum f 0) (hm₁ : ∀ μ : Fin 2, HasSum (fun x => f x * ((x μ : ℝ) - z μ)) 0) :
    let g := ordinaryGrid φ L
    let r := fun Y => ∑' x, f x * P x Y
    StarLe c (g.index z) r (K * t / (L : ℝ) ^ 2) ∧ HasSum r 0 ∧
      ∀ μ : Fin 2, HasSum (fun Y => r Y * ((Y μ : ℝ) - g.index z μ)) 0 := by
  intro g r
  let w (Y : Lattice) := weight c (euclNorm (Y - g.index z))
  let W (x : Lattice) := weight c (euclNorm (x - z)) * |f x|
  have hW0 (x : Lattice) : 0 ≤ W x :=
    mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (abs_nonneg _)
  have hW := summable_of_sum_le hW0 hf
  have hWt := hW.tsum_le_of_sum_le hf
  have hw (Y : Lattice) : 0 < w Y :=
    zero_lt_one.trans_le (one_le_weight hc (euclNorm_nonneg _))
  have hraw (x : Lattice) (S : Finset Lattice) :
      ∑ Y ∈ S, w Y * |f x * P x Y| ≤ (rowConstant a * b) * W x := by
    have h := raw_row_star ha hb hc hca hg hrow z x S
    simp_rw [abs_mul, mul_left_comm (w _) _, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg (f x))).trans_eq (by dsimp [W]; ring)
  have hs := weighted_family_summable (F := fun x Y => f x * P x Y) (w := w)
    (M := fun x => (rowConstant a * b) * W x) (fun Y => (hw Y).le)
    (hW.mul_left (rowConstant a * b)) hraw
  have hrem' (x : Lattice) (S : Finset Lattice) :
      ∑ Y ∈ S, w Y * |f x * correctedRow g P z x Y| ≤ K / (L : ℝ) ^ 2 * W x := by
    have h := hrem z (x - z) S
    simp_rw [abs_mul, mul_left_comm (w _) _, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg (f x))).trans_eq (by dsimp [W]; ring)
  have hF (Y : Lattice) : Summable (fun x => f x * P x Y) := by
    apply Summable.of_abs
    exact (summable_mul_left_iff (hw Y).ne').mp (hs.prod_symm.prod_factor Y)
  have he (Y : Lattice) := corrected_sum (g := g) hm hm₁ Y (hF Y)
  refine ⟨fun S => ?_, preserve_moments hg.side_pos hc z f hs h₀ h₁ hm hm₁⟩
  have h := weighted_family_bound (F := fun x Y => f x * correctedRow g P z x Y)
    (M := fun x => K / (L : ℝ) ^ 2 * W x) hw (hW.mul_left (K / (L : ℝ) ^ 2)) hrem' S
  simp only [he, tsum_mul_left] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hWt (by positivity)).trans_eq (by ring))

end LiftRowCancellation

open LiftRowCancellation in
theorem LiftRowCancellation.proof : LiftRowCancellation.Stmt := by
  intro A F
  obtain ⟨a, b, L₀, ha, hb, hP⟩ := Prediction.proof A F
  obtain ⟨c₀, K, hc₀, hK, hrem⟩ := second_order_estimate ha hb
  refine ⟨min c₀ (a / 2), K, L₀, lt_min hc₀ (by positivity), hK, ?_⟩
  intro c hc hc₀' φ L _hφ _hL hL₀ g hg κ C hκ hC
  obtain ⟨hker, h₀, h₁⟩ := hP g hg hL₀ κ C hκ hC
  have hrow (ds : List (Fin 2)) (hd : ds.length ≤ 3) (x : Lattice) (S : Finset Lattice) :=
    (((hker ds hd).1 x).1.sum_le_tsum S (fun _ _ => by positivity)).trans ((hker ds hd).1 x).2
  exact one_step ha hb hc.le (hc₀'.trans (min_le_right _ _)) hK hg.lawful hrow
    (hrem c hc (hc₀'.trans (min_le_left _ _)) g hg.lawful (g.pred C) hrow) h₀ h₁

end SigmaModel
