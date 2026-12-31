module

public import KPZ.Proofs.Sec11.Kernels.CutGeometry
import KPZ.Proofs.Foundations.Convexity.SemiconvexCube
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

/-! Interpolation between a four-dimensional lattice of endpoint pairs. -/

open Finset Set

namespace KPZ.KernelEstimates

/-- Assemble the four real coordinates as two planar endpoints. -/
@[expose] public noncomputable def endpointCoordinates : (Fin 4 → ℝ) →ₗ[ℝ] Plane × Plane where
  toFun w := (WithLp.toLp 2 (fun i : Fin 2 => w (i.castAdd 2)),
    WithLp.toLp 2 (fun i : Fin 2 => w (i.natAdd 2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public theorem endpointCoordinates_surjective : Function.Surjective endpointCoordinates := by
  intro z
  refine ⟨Fin.append (fun i => z.1 i) (fun i => z.2 i), ?_⟩
  apply Prod.ext
  · apply WithLp.ofLp_injective
    funext i
    exact Fin.append_left _ _ i
  · apply WithLp.ofLp_injective
    funext i
    exact Fin.append_right _ _ i

public theorem endpointCoordinates_sq (w : Fin 4 → ℝ) :
    ‖(endpointCoordinates w).1‖ ^ 2 + ‖(endpointCoordinates w).2‖ ^ 2 = ∑ i, (w i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add (a := 2) (b := 2)]
  change (∑ i : Fin 2, ‖w (i.castAdd 2)‖ ^ 2) + (∑ i : Fin 2, ‖w (i.natAdd 2)‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs]

private theorem coordinate_bound (w : Fin 4 → ℝ) (i : Fin 4) :
    |w i| ≤ max ‖(endpointCoordinates w).1‖ ‖(endpointCoordinates w).2‖ := by
  refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
  · exact (PiLp.norm_apply_le (endpointCoordinates w).1 j).trans (le_max_left _ _)
  · exact (PiLp.norm_apply_le (endpointCoordinates w).2 j).trans (le_max_right _ _)

public theorem endpointCoordinates_dist {w v : Fin 4 → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, |w i - v i| ≤ a) :
    ‖(endpointCoordinates w).1 - (endpointCoordinates v).1‖ +
      ‖(endpointCoordinates w).2 - (endpointCoordinates v).2‖ ≤ 4 * a := by
  have hh (i : Fin 4) : (w i - v i)^2 ≤ a ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  have hsq :
      ‖(endpointCoordinates (w - v)).1‖ ^ 2 + ‖(endpointCoordinates (w - v)).2‖ ^ 2 ≤ 4 * a ^ 2 := by
    rw [endpointCoordinates_sq]
    exact (sum_le_sum (fun i _ => hh i)).trans_eq (by simp)
  have he (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x ^ 2 + y ^ 2 ≤ 4 * a ^ 2) :
      x + y ≤ 4 * a := by
    have hx' : x ≤ 2 * a := by nlinarith [sq_nonneg y]
    have hy' : y ≤ 2 * a := by nlinarith [sq_nonneg x]
    linarith
  rw [map_sub] at hsq
  exact he _ _ (norm_nonneg _) (norm_nonneg _) hsq

@[expose] public noncomputable def latticeCoords (h : ℝ) (m : Fin 4 → ℤ) : Fin 4 → ℝ :=
  fun i => h * (m i : ℝ)

@[expose] public noncomputable def floorCoords (h : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℤ :=
  fun i => ⌊w i / h⌋

public theorem floorCoords_bounds {h : ℝ} (hh : 0 < h) (w : Fin 4 → ℝ) (i : Fin 4) :
    latticeCoords h (floorCoords h w) i ≤ w i ∧
      w i < latticeCoords h (floorCoords h w) i + h := by
  unfold latticeCoords floorCoords
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hh).1 (Int.floor_le _)
  · have hlt := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (w i / h))
    linarith

@[expose] public noncomputable def grid (K : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K

public theorem grid_card (K : ℕ) : (grid K).card = (2 * K + 1) ^ 4 := by
  have hc : ((Finset.Icc (-(K : ℤ)) K).card : ℤ) = 2 * K + 1 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    ring
  have hc' : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by exact_mod_cast hc
  simp [grid, hc']

public theorem grid_near_floor {h M : ℝ} {K : ℕ} (hh : 0 < h) (hK : M + 2 * h ≤ h * K)
    {w : Fin 4 → ℝ} (hx : ‖(endpointCoordinates w).1‖ < M)
    (hy : ‖(endpointCoordinates w).2‖ < M) (m : Fin 4 → ℤ)
    (hm : ∀ i, |m i - floorCoords h w i| ≤ 1) : m ∈ grid K := by
  apply Fintype.mem_piFinset.2
  intro i
  apply Finset.mem_Icc.2
  have hb := coordinate_bound w i |>.trans_lt (max_lt hx hy)
  have hf := floorCoords_bounds hh w i
  have hi := abs_le.1 (hm i)
  have hlo : -(K : ℝ) ≤ (m i : ℝ) := by
    apply le_of_mul_le_mul_left ?_ hh
    have hh₁ : -(1 : ℝ) ≤ (m i : ℝ) - floorCoords h w i := by exact_mod_cast hi.1
    have hh₂ := mul_le_mul_of_nonneg_left hh₁ hh.le
    change h * (floorCoords h w i : ℝ) ≤ w i ∧ w i < h * (floorCoords h w i : ℝ) + h at hf
    linarith only [hK, hf.2, hh₂, (abs_lt.1 hb).1]
  have hhi : (m i : ℝ) ≤ K := by
    apply le_of_mul_le_mul_left ?_ hh
    have hh₁ : (m i : ℝ) - floorCoords h w i ≤ 1 := by exact_mod_cast hi.2
    have hh₂ := mul_le_mul_of_nonneg_left hh₁ hh.le
    change h * (floorCoords h w i : ℝ) ≤ w i ∧ w i < h * (floorCoords h w i : ℝ) + h at hf
    linarith only [hK, hf.1, hh₂, (abs_lt.1 hb).2, hh]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private theorem interpolation_upper {T h : ℝ} (hT : 0 < T) (hh : 0 < h)
    {f : (Fin 4 → ℝ) → ℝ}
    (hf : ConvexOn ℝ univ fun w => f w + T * ∑ i, (w i) ^ 2)
    (w : Fin 4 → ℝ) (m : Fin 4 → ℤ)
    (hw : ∀ i, latticeCoords h m i ≤ w i ∧ w i ≤ latticeCoords h m i + h)
    (B : ℝ) (hB : ∀ ε : Fin 4 → Bool,
      f (latticeCoords h (fun i => m i + if ε i then 1 else 0)) ≤ B) :
    f w ≤ B + T * h ^ 2 := by
  let c := fun i => latticeCoords h m i + h / 2
  let g := fun w => f w / (2 * T)
  have hg : ConvexOn ℝ univ (fun w => g w + (∑ i, (w i) ^ 2) / 2) := by
    convert hf.smul (inv_nonneg.2 (show 0 ≤ 2 * T by positivity)) using 1
    funext w
    change _ = (2 * T)⁻¹ * (f w + T * ∑ i, (w i) ^ 2)
    unfold g
    field_simp [hT.ne']
  have hc (i : Fin 4) : |w i - c i| ≤ h / 2 := by
    obtain ⟨ha, hb⟩ := hw i
    apply abs_le.2
    dsimp [c]
    constructor <;> linarith
  have hcube := (Foundations.semiconvexCube 4 g hg (h / 2) (by positivity) c w hc).1
  have hvert (ε : Fin 4 → Bool) :
      (fun i => c i + if ε i = true then h / 2 else -(h / 2)) =
        latticeCoords h (fun i => m i + if ε i then 1 else 0) := by
    funext i
    cases he : ε i
    · simp [he, c, latticeCoords]
    · simp [he, c, latticeCoords, mul_add]
      ring
  have hu : (⨆ ε : Fin 4 → Bool, g (fun i => c i + if ε i = true then h / 2 else -(h / 2))) ≤
      B / (2 * T) := by
    apply ciSup_le
    intro ε
    rw [hvert]
    exact div_le_div_of_nonneg_right (hB ε) (by positivity)
  have hp := hcube.trans (add_le_add_left hu _)
  change f w / (2 * T) ≤ _ at hp
  have hp' := (div_le_iff₀ (show 0 < 2 * T by positivity)).1 hp
  calc
    _ ≤ _ := hp'
    _ = _ := by field_simp [hT.ne']; ring

public theorem interpolate_neighbors {T h : ℝ} (hT : 0 < T) (hh : 0 < h)
    {f : (Fin 4 → ℝ) → ℝ} (hf : ConvexOn ℝ univ fun w => f w + T * ∑ i, (w i) ^ 2)
    (w : Fin 4 → ℝ) (D : ℝ)
    (hD : ∀ m : Fin 4 → ℤ, (∀ i, |m i - floorCoords h w i| ≤ 1) →
      |f (latticeCoords h m) - f (latticeCoords h (floorCoords h w))| ≤ D) :
    |f w - f (latticeCoords h (floorCoords h w))| ≤ D + 9 * T * h ^ 2 := by
  let m := floorCoords h w
  let c := latticeCoords h m
  let w' := fun i => 2 * c i - w i
  have hw (i : Fin 4) : c i ≤ w i ∧ w i ≤ c i + h :=
    ⟨(floorCoords_bounds hh w i).1, (floorCoords_bounds hh w i).2.le⟩
  have hw' (i : Fin 4) : latticeCoords h (fun i => m i - 1) i ≤ w' i ∧
      w' i ≤ latticeCoords h (fun i => m i - 1) i + h := by
    obtain ⟨ha, hb⟩ := hw i
    simp only [w', latticeCoords, Int.cast_sub, Int.cast_one, mul_sub, mul_one]
    change c i - h ≤ 2 * c i - w i ∧ 2 * c i - w i ≤ c i - h + h
    constructor <;> linarith
  have hl := interpolation_upper hT hh hf w m hw (f c + D) (by
    intro ε
    have he := hD (fun i => m i + if ε i then 1 else 0) (by
      intro i
      change |m i + (if ε i then 1 else 0) - m i| ≤ 1
      cases ε i <;> simp)
    linarith [(abs_le.1 he).2])
  have hr := interpolation_upper hT hh hf w' (fun i => m i - 1) hw' (f c + D) (by
    intro ε
    have he := hD (fun i => m i - 1 + if ε i then 1 else 0) (by
      intro i
      change |m i - 1 + (if ε i then 1 else 0) - m i| ≤ 1
      cases ε i <;> simp)
    linarith [(abs_le.1 he).2])
  have hm := hf.2 (mem_univ w) (mem_univ w') (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w' = c := by
    funext i
    change 1 / 2 * w i + 1 / 2 * (2 * c i - w i) = c i
    ring
  rw [he] at hm
  have he' : (∑ i, (w i)^2) + (∑ i, (w' i)^2) =
      2 * (∑ i, (c i)^2) + 2 * ∑ i, (w i - c i)^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w']
    ring
  have hsq : ∑ i, (w i - c i)^2 ≤ 4 * h^2 := by
    refine (sum_le_sum (g := fun _ => h^2) (fun i _ => ?_)).trans (by simp)
    exact pow_le_pow_left₀ (sub_nonneg.2 (hw i).1) (by linarith [(hw i).2]) _
  have hmid : 2 * f c ≤ f w + f w' + 2 * T * (∑ i, (w i - c i)^2) := by
    simp only [smul_eq_mul] at hm
    have h := congrArg (T * ·) he'
    linarith only [hm, h]
  have herr := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * T by positivity)
  apply abs_le.2
  constructor <;> nlinarith only [hl, hr, hmid, herr, mul_nonneg hT.le (sq_nonneg h)]

public theorem coordinate_semiconvex {Cw : ℝ} (W : KernelScale Cw) (η : Mollifier) {s t : ℝ}
    (hT : 0 < W.T) (hst : W.T * s + 2 ≤ W.T * t) (ω : W.Ω) :
    ConvexOn ℝ univ fun w =>
      W.landscape η s t (endpointCoordinates w).1 (endpointCoordinates w).2 ω +
        W.T * ∑ i, (w i)^2 := by
  have h := (endpoint_semiconvex (η := η) W hT hst ω).comp_linearMap endpointCoordinates
  rw [Set.preimage_univ] at h
  convert h using 1
  funext w
  exact congrArg (fun q => W.landscape η s t (endpointCoordinates w).1
    (endpointCoordinates w).2 ω + W.T * q) (endpointCoordinates_sq w).symm

end KPZ.KernelEstimates
