module

public import SigmaModel.Proofs.Step.Orbit.ArrayJets
public import SigmaModel.Proofs.Step.Orbit.SampleArrays
public import SigmaModel.Proofs.Step.OrbitSupport.Rotation

/-! The relative prediction can be replaced by its finite near-field row in the
weighted chart jet. The two discarded row errors are charged at both endpoints
(L1833–L1839). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore DensityTransferBound MovedLongAux

private theorem tsum_split_finset {G F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (S : Finset G) [DecidableEq G] (f : G → F) (hf : Summable f) :
    (∑' Y, f Y) = (∑ Y ∈ S, f Y) + ∑' Y, if Y ∈ S then 0 else f Y := by
  let g := fun Y => if Y ∈ S then f Y else 0
  let h := fun Y => if Y ∈ S then (0 : F) else f Y
  have hg : Summable g := summable_of_ne_finset_zero (s := S) fun Y hY => by simp [g, hY]
  have heq : f = g + h := by funext Y; by_cases hY : Y ∈ S <;> simp [g, h, hY]
  have hh : Summable h := by
    have heq' : h = f - g := by funext Y; by_cases hY : Y ∈ S <;> simp [g, h, hY]
    rw [heq']
    exact hf.sub hg
  have htot : (∑' Y, f Y) = (∑' Y, g Y) + ∑' Y, h Y := by
    calc
      _ = ∑' Y, (g Y + h Y) := tsum_congr fun Y => congrFun heq Y
      _ = _ := hg.tsum_add hh
  rw [htot]
  have hs : (∑' Y, g Y) = ∑ Y ∈ S, f Y := by
    rw [tsum_eq_sum (s := S) (fun Y hY => by simp [g, hY])]
    exact Finset.sum_congr rfl fun Y hY => by simp [g, hY]
  rw [hs]

open Classical in
theorem finite_relative_error {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n r : ℕ} (g : StepGrid) (P : Lattice → Lattice → ℝ) (x : Lattice)
    (I S : Finset Lattice) (γ : Bool × Bool × Bool) (w : I → ℝ)
    (e₀ : Sph n) (p : D → Lattice → Amb n) (U : D → Config Lattice n)
    (u B T : ℝ) (hu : 0 < u) (hw : ∀ i, u ≤ w i)
    (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hrow : ∀ y, Summable fun Y => |P y Y|)
    (herr : ∀ y ∈ insert x (I.image (turnAt γ x)),
      LiftFlatScore.JetAt r (fun t => p t y - ∑' Y, P y Y • (U t Y : Amb n)) 0 B)
    (htail : ∀ y ∈ insert x (I.image (turnAt γ x)),
      LiftFlatScore.JetAt r (fun t => ∑' Y,
        (if Y ∈ S.image (fun z => g.index x + z) then 0 else P y Y) • (U t Y : Amb n)) 0 T) :
    let v := fun z t => tang (e₀ : Amb n) (U t (g.index x + z) : Amb n)
    let a := fun t (i : I) =>
      (w i)⁻¹ • tang (e₀ : Amb n) (p t (turnAt γ x i) - p t x)
    let b := fun t (i : I) =>
      (w i)⁻¹ • ∑ z ∈ S, predArray g P x (turnAt γ x i - x) z • v z t
    LiftFlatScore.JetAt r (fun t => a t - b t) 0 (2 * (B + T) / u) := by
  classical
  intro v a b
  let S' := S.image (fun z => g.index x + z)
  let row (y : Lattice) (t : D) := ∑' Y, P y Y • (U t Y : Amb n)
  let near (y : Lattice) (t : D) :=
    ∑ z ∈ S, P y (g.index x + z) • (U t (g.index x + z) : Amb n)
  let tail (y : Lattice) (t : D) := ∑' Y, (if Y ∈ S' then 0 else P y Y) • (U t Y : Amb n)
  have hsplit (y : Lattice) (t : D) : row y t = near y t + tail y t := by
    have hs : Summable (fun Y => P y Y • (U t Y : Amb n)) := by
      apply Summable.of_norm
      simpa only [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one] using hrow y
    have h := tsum_split_finset S' (fun Y => P y Y • (U t Y : Amb n)) hs
    have hnear : (∑ Y ∈ S', P y Y • (U t Y : Amb n)) = near y t := by
      unfold S' near
      exact Finset.sum_image (fun z _ z' _ hzz' => add_left_cancel hzz')
    have htail' : (fun Y => if Y ∈ S' then 0 else P y Y • (U t Y : Amb n)) =
        fun Y => (if Y ∈ S' then 0 else P y Y) • (U t Y : Amb n) := by
      funext Y
      by_cases hY : Y ∈ S' <;> simp [hY]
    rw [hnear, htail'] at h
    exact h
  have hrowerr (y : Lattice) (hy : y ∈ insert x (I.image (turnAt γ x))) :
      LiftFlatScore.JetAt r (fun t => p t y - near y t) 0 (B + T) := by
    have h := (herr y hy).add (htail y hy)
    have he : (fun t => p t y - near y t) = fun t => p t y - row y t + tail y t := by
      funext t
      rw [hsplit]
      abel
    rw [he]
    exact h
  have hL : ‖tangL (e₀ : Amb n)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [one_mul]
    exact tang_norm_le e₀ z
  apply pi_budget (by positivity)
  intro i
  have hi : turnAt γ x i ∈ insert x (I.image (turnAt γ x)) := by
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.property)
  have hx : x ∈ insert x (I.image (turnAt γ x)) := Finset.mem_insert_self _ _
  let y := turnAt γ x i
  let L : Amb n →L[ℝ] Amb n := (w i)⁻¹ • tangL (e₀ : Amb n)
  have hiw : 0 < w i := hu.trans_le (hw i)
  have hL' : ‖L‖ ≤ u⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hiw)]
    exact (mul_le_of_le_one_right (by positivity) hL).trans (inv_anti₀ hu (hw i))
  have h := ((hrowerr y hi).sub (hrowerr x hx)).map L
  have he : (fun t => (a t - b t) i) =
      L ∘ (fun t => (p t y - near y t) - (p t x - near x t)) := by
    funext t
    have hnear : (∑ z ∈ S, predArray g P x (turnAt γ x i - x) z • v z t) =
        tangL (e₀ : Amb n) (near y t - near x t) := by
      simp only [predArray, show x + (turnAt γ x i - x) = y by dsimp [y]; abel,
        sub_smul, Finset.sum_sub_distrib, near, map_sub, map_sum, map_smul, v]
      rfl
    change (a t i - b t i) = _
    dsimp [a, b]
    rw [hnear]
    change (w i)⁻¹ • tangL (e₀ : Amb n) (p t y - p t x) -
      (w i)⁻¹ • tangL (e₀ : Amb n) (near y t - near x t) = _
    rw [show (p t y - near y t) - (p t x - near x t) =
      (p t y - p t x) - (near y t - near x t) by abel]
    simp [L, map_sub, smul_sub]
  rw [he]
  exact h.mono (by
    calc
      _ ≤ u⁻¹ * ((B + T) + (B + T)) := by gcongr
      _ = _ := by ring)

end SigmaModel.Orbit
