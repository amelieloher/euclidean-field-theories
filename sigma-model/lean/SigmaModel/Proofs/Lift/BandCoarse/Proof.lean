module

public import SigmaModel.Statements.Lift.SquareMatrices
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import Mathlib.Tactic.Ring

/-!
# Coarse cell bands for prediction gradients

Proves `LiftBandCoarseMatrices`, e.lift.bands, L4196–L4205.
The normal differences telescope to face sums. Compatibility lets these identities
and the column count descend to any of the finite quotients in the statement.
-/

public section

open scoped Matrix
open Finset

namespace SigmaModel
namespace LiftBandCoarse

noncomputable section

private theorem ordinary_index (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice)
    (μ : Fin 2) : (ordinaryGrid φ L).index x μ = x μ / (L : ℤ) := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs : (ordinaryGrid φ L).slope x μ + (L : ℤ) ^ 2 = L * (2 * x μ + 1) := by
    obtain ⟨a, b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases μ
    · change (ordinaryGrid φ L).slope x 0 + (L : ℤ) ^ 2 = _
      rw [a]
      simp [ordinaryGrid]
      ring
    · change (ordinaryGrid φ L).slope x 1 + (L : ℤ) ^ 2 = _
      rw [b]
      simp [ordinaryGrid]
      ring
  change ((ordinaryGrid φ L).slope x μ + (L : ℤ) ^ 2) / (2 * (L : ℤ) ^ 2) = _
  rw [hs, show 2 * (L : ℤ) ^ 2 = L * (2 * L) by ring,
    Int.mul_ediv_mul_of_pos _ _ hL', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  congr 1
  omega

private theorem ordinary_mat (φ : ℝ → ℝ) (m : ℕ) (z : Lattice) :
    (ordinaryGrid φ m).mat *ᵥ z = m • z := by
  funext μ
  rw [ObsFold.ordinary_mulVec, Pi.smul_apply, nsmul_eq_mul]

private theorem ancestor_pow (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (i m : ℕ) (x : Lattice) :
    ancestor (fun _ => ordinaryGrid φ L) i x m = (ordinaryGrid φ (L ^ m)).index x := by
  induction m with
  | zero =>
    funext μ
    simp [ancestor, ordinary_index]
  | succ m ih =>
    funext μ
    rw [ancestor, ih, ordinary_index φ hL, ordinary_index φ (pow_pos hL _),
      ordinary_index φ (pow_pos hL _), Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _),
      pow_succ, Nat.cast_mul]

private theorem coarse_pow (φ : ℝ → ℝ) (L : ℕ) (X : TorusChain) {n : ℕ}
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) n) (i m : ℕ) (hm : i + m ≤ n) :
    (X.per i).IsCoarse (ordinaryGrid φ (L ^ m)) (X.per (i + m)) := by
  induction m with
  | zero =>
    intro x
    simp only [pow_zero, Nat.add_zero, ordinary_mat, one_nsmul]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  | succ m ih =>
    intro x
    rw [ih (by omega) x]
    have hstep := hX (i + m) (by omega)
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (hstep y).mp hy
      exact ⟨z, hz, by simp [ordinary_mat, pow_succ, mul_smul]⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(ordinaryGrid φ L).mat *ᵥ z, (hstep _).mpr ⟨z, hz, rfl⟩, ?_⟩
      simp [ordinary_mat, pow_succ, mul_smul]

private def offset (μ : Fin 2) (r t : ℤ) : Lattice :=
  fun ν => if ν = μ then r else t

private theorem rev_ne (μ : Fin 2) : μ.rev ≠ μ := by
  fin_cases μ <;> decide

private theorem offset_step (μ : Fin 2) (r t : ℤ) :
    offset μ r t + unitStep μ = offset μ (r + 1) t := by
  funext ν
  by_cases h : ν = μ
  · subst ν
    simp [offset, unitStep]
  · simp [offset, unitStep, h]

private theorem offset_bounds (φ : ℝ → ℝ) {m : ℕ} (hm : 0 < m)
    (x : (ordinaryGrid φ m).block) (ν : Fin 2) : 0 ≤ x.val ν ∧ x.val ν < (m : ℤ) := by
  have hz := congrFun ((ObsFold.mem_block (ordinaryGrid_isLawful φ hm) _).mp x.property) ν
  rw [ordinary_index φ hm] at hz
  change x.val ν / (m : ℤ) = 0 at hz
  have ha : (0 : ℤ) < m := by exact_mod_cast hm
  have he := Int.mul_ediv_add_emod (x.val ν) (m : ℤ)
  rw [hz, mul_zero, zero_add] at he
  rw [← he]
  exact ⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩

private def offsets (φ : ℝ → ℝ) {m : ℕ} (hm : 0 < m) (μ : Fin 2) :
    Fin m × Fin m ≃ (ordinaryGrid φ m).block where
  toFun p := ⟨offset μ p.1.val p.2.val, by
    apply (ObsFold.mem_block (ordinaryGrid_isLawful φ hm) _).mpr
    funext ν
    rw [ordinary_index φ hm]
    unfold offset
    split
    · exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast p.1.isLt)
    · exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast p.2.isLt)⟩
  invFun x :=
    (⟨(x.val μ).toNat, by have := (offset_bounds φ hm x μ).2; omega⟩,
      ⟨(x.val μ.rev).toNat, by have := (offset_bounds φ hm x μ.rev).2; omega⟩)
  left_inv p := Prod.ext (Fin.ext (by simp [offset]))
    (Fin.ext (by simp [offset, rev_ne]))
  right_inv x := by
    apply Subtype.ext
    funext ν
    have hcast (a : Fin 2) : ((x.val a).toNat : ℤ) = x.val a :=
      Int.toNat_of_nonneg (offset_bounds φ hm x a).1
    change offset μ ((x.val μ).toNat : ℤ) ((x.val μ.rev).toNat : ℤ) ν = x.val ν
    rw [hcast, hcast]
    fin_cases μ <;> fin_cases ν <;> rfl

section Cells

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) (φ : ℝ → ℝ) {m : ℕ} (hm : 0 < m)
    (hc : T.IsCoarse (ordinaryGrid φ m) U)

private def cellEquiv (μ : Fin 2) : H × (Fin m × Fin m) ≃ G :=
  (Equiv.prodCongr (Equiv.refl H) (offsets φ hm μ)).trans
    (ObsEnergy.blockSiteEquiv (ordinaryGrid_isLawful φ hm) hc)

private theorem cellEquiv_apply (μ : Fin 2) (Y : H) (r t : Fin m) :
    cellEquiv T U φ hm hc μ (Y, (r, t)) = T.proj (m • U.lift Y + offset μ r.val t.val) := by
  simp only [cellEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    ObsEnergy.blockSiteEquiv_apply, Periods.siteOf, ordinary_mat]
  rfl

private theorem block_cell (μ : Fin 2) (p : H × (Fin m × Fin m)) :
    T.blockOf (ordinaryGrid φ m) U (cellEquiv T U φ hm hc μ p) = p.1 := by
  rcases p with ⟨Y, r, t⟩
  let g := ordinaryGrid φ m
  let q := offsets φ hm μ (r, t)
  have hq := (ObsFold.mem_block (ordinaryGrid_isLawful φ hm) _).mp q.property
  have hp : cellEquiv T U φ hm hc μ (Y, (r, t)) = T.proj (g.mat *ᵥ U.lift Y + q) := by
    rw [cellEquiv_apply, ordinary_mat]
    rfl
  rw [hp, DriftHighPrediction.blockOf_project (ordinaryGrid_isLawful φ hm) hc, add_comm,
    (ordinaryGrid_isLawful φ hm).index_add, hq, zero_add, U.proj_lift]

private theorem normal_offset_zero (μ : Fin 2) (z : Lattice) (Y : H) (r t : Fin m)
    (hz : T.proj z = cellEquiv T U φ hm hc μ (Y, (r, t))) (hd : (m : ℤ) ∣ z μ) :
    r.val = 0 := by
  rw [cellEquiv_apply] at hz
  have he : T.proj (z - (m • U.lift Y + offset μ r.val t.val)) = 0 := by
    rw [map_sub, hz, sub_self]
  obtain ⟨w, _, hw⟩ := (hc _).mp he
  have hcoord := congrFun hw μ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ordinary_mat,
    Pi.mul_apply, offset, ite_true] at hcoord
  change z μ - ((m : ℤ) * U.lift Y μ + (r.val : ℤ)) = (m : ℤ) * w μ at hcoord
  have hEq : (r.val : ℤ) = z μ - (m : ℤ) * (U.lift Y μ + w μ) := by
    linarith only [hcoord, mul_add (m : ℤ) (U.lift Y μ) (w μ)]
  have hdiv : (m : ℤ) ∣ (r.val : ℤ) := by
    rw [hEq]
    exact dvd_sub hd (dvd_mul_right _ _)
  have hmod := Int.emod_eq_zero_of_dvd hdiv
  have hr : (r.val : ℤ) < m := by exact_mod_cast r.isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hr] at hmod
  exact_mod_cast hmod

private theorem face_shift (hc : T.IsCoarse (ordinaryGrid φ m) U) (μ : Fin 2) (Y : H) (t : ℤ) :
    T.proj (m • U.lift Y + offset μ m t) =
      T.proj (m • U.lift (Y + U.step μ) + offset μ 0 t) := by
  have ho : offset μ m t = m • unitStep μ + offset μ 0 t := by
    funext ν
    by_cases h : ν = μ
    · subst ν
      simp [offset, unitStep, nsmul_eq_mul]
    · simp [offset, unitStep, h]
  let z := U.lift Y + unitStep μ
  let w := U.lift (Y + U.step μ)
  have hz : U.proj (z - w) = 0 := by simp [z, w, Periods.step, U.proj_lift]
  have hp := (hc (m • (z - w))).mpr ⟨z - w, hz, ordinary_mat φ m _ |>.symm⟩
  rw [nsmul_sub, map_sub, sub_eq_zero] at hp
  rw [ho, ← add_assoc, ← smul_add, map_add, hp, ← map_add]

end Cells

section Prediction

open DriftHighPrediction

private theorem star_estimates {r B : ℝ} (hr : 0 ≤ r) {a : Lattice} {f : Lattice → ℝ}
    (hf : StarLe r a f B) :
    (Summable (fun z => |f z|) ∧ (∑' z, |f z|) ≤ B) ∧
      ∀ z, |f z| ≤ B * Real.exp (-r * euclNorm (z - a)) := by
  have hfin (S : Finset Lattice) :
      ∑ z ∈ S, Real.exp (r * euclNorm (z - a)) * |f z| ≤ B := by
    refine (sum_le_sum fun z _ => ?_).trans (hf S)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have ha (S : Finset Lattice) : ∑ z ∈ S, |f z| ≤ B :=
    (sum_le_sum fun z _ => le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hr (Real.sqrt_nonneg _)))).trans (hfin S)
  refine ⟨⟨summable_of_sum_le (fun _ => abs_nonneg _) ha,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) ha⟩, fun z => ?_⟩
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
  simpa only [sum_singleton] using hfin {z}

private def envelope {J : Type} [AddCommGroup J] (U : Periods J) (r : ℝ) (a y : J) :=
  ∑' z : {z : Lattice // U.proj z = y - a}, Real.exp (-r * euclNorm z.val)

private theorem envelope_sum {J : Type} [AddCommGroup J] [Fintype J] (U : Periods J)
    {r : ℝ} (hr : 0 < r) (y : J) : ∑ a, envelope U r a y = latticeExpSum r := by
  let f (b : J) := ∑' z : {z : Lattice // U.proj z = b}, Real.exp (-r * euclNorm z.val)
  change (∑ a, f ((Equiv.subLeft y) a)) = _
  rw [(Equiv.subLeft y).sum_comp f, ← tsum_fintype (L := .unconditional J) f]
  exact ((lattice_exp_summable hr).hasSum.tsum_fiberwise U.proj).tsum_eq

private theorem fold_majorant {J : Type} [AddCommGroup J] (U : Periods J)
    {r B : ℝ} (hr : 0 < r) {a : Lattice} {f : Lattice → ℝ}
    (hf : StarLe r a f B) (y : J) :
    |∑' z : {z : Lattice // U.proj z = y}, f z.val| ≤ B * envelope U r (U.proj a) y := by
  let e : {z : Lattice // U.proj z = y} ≃ {z : Lattice // U.proj z = y - U.proj a} :=
    { toFun := fun z => ⟨z.val - a, by rw [map_sub, z.property]⟩
      invFun := fun z => ⟨z.val + a, by rw [map_add, z.property, sub_add_cancel]⟩
      left_inv := fun z => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }
  obtain ⟨⟨hs, _⟩, hle⟩ := star_estimates hr.le hf
  have h := hs.subtype (fun z => U.proj z = y)
  have hw := (lattice_exp_summable hr).subtype (fun z => U.proj z = y - U.proj a)
  calc
    _ ≤ ∑' z : {z : Lattice // U.proj z = y}, |f z.val| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun z : {z : Lattice // U.proj z = y} => f z.val)
        (by simpa only [Real.norm_eq_abs, Function.comp_def] using h)
    _ ≤ ∑' z : {z : Lattice // U.proj z = y}, B * Real.exp (-r * euclNorm (e z).val) :=
      h.tsum_le_tsum (fun z => hle z.val) ((hw.comp_injective e.injective).mul_left _)
    _ = _ := by
      unfold envelope
      rw [tsum_mul_left, e.tsum_eq (fun z => Real.exp (-r * euclNorm z.val))]

end Prediction

section Faces

variable {G H J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]

private def face (T : Periods G) (U : Periods H) (m : ℕ) (μ : Fin 2) (p : H × Fin m) : G :=
  T.proj (m • U.lift p.1 + offset μ 0 p.2.val)

private theorem face_eq_cell (T : Periods G) (U : Periods H) (φ : ℝ → ℝ)
    {m : ℕ} (hm : 0 < m) (hc : T.IsCoarse (ordinaryGrid φ m) U)
    (μ : Fin 2) (p : H × Fin m) :
    face T U m μ p = cellEquiv T U φ hm hc μ (p.1, (⟨0, hm⟩, p.2)) :=
  (cellEquiv_apply T U φ hm hc μ p.1 ⟨0, hm⟩ p.2).symm

private theorem face_injective (T : Periods G) (U : Periods H) (φ : ℝ → ℝ)
    {m : ℕ} (hm : 0 < m) (hc : T.IsCoarse (ordinaryGrid φ m) U) (μ : Fin 2) :
    Function.Injective (face T U m μ) := by
  intro p q hp
  rw [face_eq_cell T U φ hm hc, face_eq_cell T U φ hm hc] at hp
  have h := (cellEquiv T U φ hm hc μ).injective hp
  exact Prod.ext (congrArg (fun (a : H × (Fin m × Fin m)) => a.1) h)
    (congrArg (fun (a : H × (Fin m × Fin m)) => a.2.2) h)

private theorem face_range_subset (T : Periods G) (U : Periods H) (V : Periods J)
    (φ : ℝ → ℝ) {m s : ℕ} (hs : 0 < s) (hV : T.IsCoarse (ordinaryGrid φ s) V)
    (hd : s ∣ m) (μ : Fin 2) (p : H × Fin m) :
    ∃ q : J × Fin s, face T V s μ q = face T U m μ p := by
  let z := m • U.lift p.1 + offset μ 0 p.2.val
  let e := cellEquiv T V φ hs hV μ
  obtain ⟨⟨Y, r, t⟩, he⟩ := e.surjective (T.proj z)
  have hz : (s : ℤ) ∣ z μ := by
    have hm : (s : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hd
    simpa [z, offset, nsmul_eq_mul] using dvd_mul_of_dvd_left hm (U.lift p.1 μ)
  have hr := normal_offset_zero T V φ hs hV μ z Y r t he.symm hz
  have hzero : r = ⟨0, hs⟩ := Fin.ext hr
  subst r
  exact ⟨(Y, t), (face_eq_cell T V φ hs hV μ (Y, t)).trans he⟩

private theorem face_sum_le [Fintype H] [Fintype J] (T : Periods G) (U : Periods H) (V : Periods J)
    (φ : ℝ → ℝ) {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hU : T.IsCoarse (ordinaryGrid φ m) U) (hV : T.IsCoarse (ordinaryGrid φ s) V)
    (hd : s ∣ m) (μ : Fin 2) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ Y, ∑ t, f (face T U m μ (Y, t))) ≤ ∑ Z, ∑ t, f (face T V s μ (Z, t)) := by
  classical
  rw [← Fintype.sum_prod_type (fun p : H × Fin m => f (face T U m μ p)),
    ← Fintype.sum_prod_type (fun p : J × Fin s => f (face T V s μ p)),
    ← sum_image (face_injective T U φ hm hU μ).injOn,
    ← sum_image (face_injective T V φ hs hV μ).injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hf x)
  intro x hx
  obtain ⟨p, _, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq⟩ := face_range_subset T U V φ hs hV hd μ p
  exact mem_image.mpr ⟨q, mem_univ _, hq⟩

end Faces

private def cellAverage {G H : Type} [Fintype G] (a : G → H) :
    Matrix (EdgeOf G) (EdgeOf G) ℝ :=
  open Classical in
  Matrix.of fun e f =>
    if e.2 = f.2 ∧ a e.1 = a f.1 then ((univ.filter fun x => a x = a e.1).card : ℝ)⁻¹
    else 0

private theorem sum_cell {G H : Type} [Fintype G] [Fintype H] {m : ℕ} (a : G → H)
    (e : H × (Fin m × Fin m) ≃ G) (ha : ∀ p, a (e p) = p.1)
    (Y : H) (f : G → ℝ) :
    open Classical in
    ∑ x ∈ univ.filter (fun x => a x = Y), f x = ∑ r, ∑ t, f (e (Y, (r, t))) := by
  classical
  rw [sum_filter, ← e.sum_comp (fun x => if a x = Y then f x else 0), Fintype.sum_prod_type]
  simp only [ha]
  rw [sum_eq_single_of_mem Y (mem_univ _)]
  · simp [Fintype.sum_prod_type]
  · intro Z _ hZ
    simp [hZ]

private theorem grad_mul_apply {G J : Type} [AddCommGroup G] [Fintype G]
    (step : Fin 2 → G) (P : Matrix G J ℝ) (e : EdgeOf G) (y : J) :
    (Matrix.of (gradKer step) * P) e y = P (e.1 + step e.2) y - P e.1 y := by
  classical
  simp [Matrix.mul_apply, gradKer, sub_mul, sum_sub_distrib, ite_mul]

private theorem cell_avg_mul {G H J : Type} [Fintype G] [Fintype H] {m : ℕ} (a : G → H)
    (cell : Fin 2 → H × (Fin m × Fin m) ≃ G) (ha : ∀ μ p, a (cell μ p) = p.1)
    (D : Matrix (EdgeOf G) J ℝ) (e : EdgeOf G) (y : J) :
    (cellAverage a * D) e y =
      ((m : ℝ) ^ 2)⁻¹ * ∑ r, ∑ t, D (cell e.2 (a e.1, (r, t)), e.2) y := by
  classical
  have hcard : ((univ.filter (fun x => a x = a e.1)).card : ℝ) = (m : ℝ) ^ 2 := by
    simpa [sum_const, pow_two, nsmul_eq_mul] using sum_cell a (cell e.2) (ha e.2) (a e.1)
      (fun _ => (1 : ℝ))
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [cellAverage, Matrix.of_apply, hcard, ite_mul, zero_mul]
  have hs (x : G) :
      (∑ μ : Fin 2, if e.2 = μ ∧ a e.1 = a x then ((m : ℝ) ^ 2)⁻¹ * D (x, μ) y else 0) =
        if a x = a e.1 then ((m : ℝ) ^ 2)⁻¹ * D (x, e.2) y else 0 := by
    by_cases hx : a x = a e.1
    · simp [hx, sum_ite_eq]
    · simp [hx, Ne.symm hx]
  simp only [hs, ← sum_filter, ← mul_sum]
  rw [sum_cell a (cell e.2) (ha e.2)]

private theorem finite_kernel_iff {I K : Type} [Fintype I] [Fintype K]
    {M : I → K → ℝ} {R D : ℝ} :
    KernelLe (fun _ _ => 0) 0 M R D ↔
      (∀ x, ∑ y, |M x y| ≤ R) ∧ ∀ y, ∑ x, |M x y| ≤ D := by
  simp [Bg.KernelBound, Real.norm_eq_abs, tsum_fintype, Summable.of_finite]

section Average

variable {G H J : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [Fintype J]
    (T : Periods G) (U : Periods H) (φ : ℝ → ℝ) {m : ℕ} (hm : 0 < m)
    (hc : T.IsCoarse (ordinaryGrid φ m) U)

include hm hc

omit [Fintype J] in
private theorem avg_face_identity (P : Matrix G J ℝ) (e : EdgeOf G) (y : J) :
    (cellAverage (T.blockOf (ordinaryGrid φ m) U) * (Matrix.of (gradKer T.step) * P)) e y =
      ((m : ℝ) ^ 2)⁻¹ *
        ∑ t, (P (face T U m e.2 (T.blockOf (ordinaryGrid φ m) U e.1 + U.step e.2, t)) y -
          P (face T U m e.2 (T.blockOf (ordinaryGrid φ m) U e.1, t)) y) := by
  let Y := T.blockOf (ordinaryGrid φ m) U e.1
  rw [cell_avg_mul _ (cellEquiv T U φ hm hc) (block_cell T U φ hm hc)]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  let f (a : ℕ) := P (T.proj (m • U.lift Y + offset e.2 a t.val)) y
  calc
    _ = ∑ a : Fin m, (f (a.val + 1) - f a.val) := by
      apply sum_congr rfl
      intro a _
      rw [grad_mul_apply, cellEquiv_apply, Periods.step, ← map_add, add_assoc, offset_step]
      simp only [f, Y, Nat.cast_add, Nat.cast_one]
    _ = f m - f 0 :=
      (Fin.sum_univ_eq_sum_range (fun a => f (a + 1) - f a) m).trans (sum_range_sub f m)
    _ = _ := by
      simp only [f, Nat.cast_zero, face]
      rw [face_shift T U φ hc]

private theorem repeat_cell_sum (μ : Fin 2) (f : H → ℝ) :
    (∑ x, ((m : ℝ) ^ 2)⁻¹ * f (T.blockOf (ordinaryGrid φ m) U x)) = ∑ Y, f Y := by
  rw [← (cellEquiv T U φ hm hc μ).sum_comp
    (fun x => ((m : ℝ) ^ 2)⁻¹ * f (T.blockOf (ordinaryGrid φ m) U x))]
  simp only [Fintype.sum_prod_type, block_cell, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, ← pow_two, Nat.cast_pow]
  have hm' : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  apply sum_congr rfl
  intro Y _
  field_simp

private theorem avg_face_bounds (P : Matrix G J ℝ) {B D : ℝ}
    (hrow : ∀ x, ∑ y, |P x y| ≤ B)
    (hface : ∀ μ y, ∑ Y, ∑ t, |P (face T U m μ (Y, t)) y| ≤ D) :
    KernelLe (fun _ _ => 0) 0
      (cellAverage (T.blockOf (ordinaryGrid φ m) U) * (Matrix.of (gradKer T.step) * P))
      (2 * B / m) (4 * D) := by
  let K := cellAverage (T.blockOf (ordinaryGrid φ m) U) * (Matrix.of (gradKer T.step) * P)
  let a := T.blockOf (ordinaryGrid φ m) U
  let w : ℝ := ((m : ℝ) ^ 2)⁻¹
  let q (μ : Fin 2) (Y : H) (t : Fin m) (y : J) :=
    |P (face T U m μ (Y + U.step μ, t)) y| + |P (face T U m μ (Y, t)) y|
  have hw : 0 ≤ w := by positivity
  have he (e : EdgeOf G) (y : J) : |K e y| ≤ w * ∑ t, q e.2 (a e.1) t y := by
    dsimp only [K]
    rw [avg_face_identity T U φ hm hc, abs_mul, abs_of_nonneg hw]
    apply mul_le_mul_of_nonneg_left _ hw
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
    exact abs_sub _ _
  apply finite_kernel_iff.mpr
  constructor
  · intro e
    calc
      _ ≤ ∑ y, w * ∑ t, q e.2 (a e.1) t y := sum_le_sum fun y _ => he e y
      _ = w * ∑ t, ∑ y, q e.2 (a e.1) t y := by rw [← mul_sum, sum_comm]
      _ ≤ w * ∑ _ : Fin m, (B + B) := by
        apply mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) hw
        simp only [q, sum_add_distrib]
        exact add_le_add (hrow _) (hrow _)
      _ = _ := by
        have hm' : (m : ℝ) ≠ 0 := by positivity
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, w]
        field_simp
        ring
  · intro y
    have hμ (μ : Fin 2) : ∑ x, w * ∑ t, q μ (a x) t y ≤ 2 * D := by
      rw [repeat_cell_sum T U φ hm hc μ (fun Y => ∑ t, q μ Y t y)]
      simp only [q, sum_add_distrib]
      have hshift : (∑ Y, ∑ t, |P (face T U m μ (Y + U.step μ, t)) y|) =
          ∑ Y, ∑ t, |P (face T U m μ (Y, t)) y| :=
        Equiv.sum_comp (Equiv.addRight (U.step μ)) (fun Y => ∑ t, |P (face T U m μ (Y, t)) y|)
      rw [hshift, two_mul]
      exact add_le_add (hface μ y) (hface μ y)
    calc
      _ ≤ ∑ e : EdgeOf G, w * ∑ t, q e.2 (a e.1) t y := sum_le_sum fun e _ => he e y
      _ = ∑ μ, ∑ x, w * ∑ t, q μ (a x) t y := by rw [Fintype.sum_prod_type, sum_comm]
      _ ≤ ∑ _ : Fin 2, 2 * D := sum_le_sum fun μ _ => hμ μ
      _ = _ := by simp; ring

end Average

private theorem folded_row_sum {J : Type} [Fintype J] (proj : Lattice → J)
    {r B : ℝ} (hr : 0 ≤ r) {a : Lattice} {f : Lattice → ℝ} (hf : StarLe r a f B) :
    (∑ y, |∑' z : {z : Lattice // proj z = y}, f z.val|) ≤ B := by
  obtain ⟨⟨hs, hb⟩, _⟩ := star_estimates hr hf
  calc
    _ ≤ ∑ y, ∑' z : {z : Lattice // proj z = y}, |f z.val| := by
      apply sum_le_sum
      intro y _
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun z : {z : Lattice // proj z = y} => f z.val)
        (by simpa only [Real.norm_eq_abs, Function.comp_def] using hs.subtype (fun z => proj z = y))
    _ ≤ B := by
      rw [← tsum_fintype (L := .unconditional J)]
      exact (hs.hasSum.tsum_fiberwise proj).tsum_eq.le.trans hb

private theorem average_pred_bound (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (X : TorusChain) (i h j : ℕ) (hjh : j ≤ h)
    (hh : (X.per i).IsCoarse (ordinaryGrid φ (L ^ h)) (X.per (i + h)))
    (hj : (X.per i).IsCoarse (ordinaryGrid φ (L ^ j)) (X.per (i + j)))
    (C : ℕ → Lattice → Lattice → ℝ) {r B : ℝ} (hr : 0 < r)
    (hStar : ∀ x, StarLe r (ancestor (fun _ => ordinaryGrid φ L) i x j)
      (predChain (fun _ => ordinaryGrid φ L) C i j x) B) :
    let g := fun _ => ordinaryGrid φ L
    KernelLe (fun _ _ => 0) 0 (cellAverage (X.liftAncestor g i h) * X.liftGradPred g C i j)
      (2 * B / (L : ℝ) ^ h) (4 * (B * (L : ℝ) ^ j * DriftHighPrediction.latticeExpSum r)) := by
  let g := fun _ : ℕ => ordinaryGrid φ L
  let P := X.liftPred g C i j
  let T := X.per i
  let U := X.per (i + h)
  let V := X.per (i + j)
  let m := L ^ h
  let s := L ^ j
  have hm : 0 < m := pow_pos hL _
  have hs : 0 < s := pow_pos hL _
  have hancestor (l : ℕ) :
      X.liftAncestor g i l = T.blockOf (ordinaryGrid φ (L ^ l)) (X.per (i + l)) := by
    funext x
    simp only [g, T, TorusChain.liftAncestor, Periods.blockOf, ancestor_pow φ hL]
  have hrow (x : X.Grp i) : ∑ y, |P x y| ≤ B :=
    folded_row_sum V.proj hr.le (hStar (T.lift x))
  have hentry (x : X.Grp i) (y : X.Grp (i + j)) :
      |P x y| ≤ B * envelope V r (X.liftAncestor g i j x) y :=
    fold_majorant V hr (hStar (T.lift x)) y
  have hface (μ : Fin 2) (y : X.Grp (i + j)) :
      ∑ Y, ∑ t, |P (face T U m μ (Y, t)) y| ≤
        B * (s : ℝ) * DriftHighPrediction.latticeExpSum r := by
    refine (face_sum_le T U V φ hm hs hh hj (Nat.pow_dvd_pow L hjh) μ
      (fun x => |P x y|) (fun _ => abs_nonneg _)).trans ?_
    calc
      _ ≤ ∑ Y : X.Grp (i + j), ∑ _ : Fin s, B * envelope V r Y y := by
        apply sum_le_sum
        intro Y _
        apply sum_le_sum
        intro t _
        have ha : X.liftAncestor g i j (face T V s μ (Y, t)) = Y := by
          rw [hancestor, face_eq_cell T V φ hs hj, block_cell T V φ hs hj]
        simpa only [ha] using hentry (face T V s μ (Y, t)) y
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [← mul_assoc, mul_comm (s : ℝ) B]
        rw [← mul_sum, envelope_sum V hr]
  change KernelLe (fun _ _ => 0) 0
    (cellAverage (X.liftAncestor g i h) * (Matrix.of (gradKer T.step) * P)) _ _
  simpa only [hancestor h, m, s, Nat.cast_pow] using avg_face_bounds T U φ hm hh P hrow hface

private theorem sub_bounds {I J : Type} [Fintype I] [Fintype J] {M N : Matrix I J ℝ}
    {R₁ R₂ D₁ D₂ : ℝ} (hM : KernelLe (fun _ _ => 0) 0 M R₁ D₁)
    (hN : KernelLe (fun _ _ => 0) 0 N R₂ D₂) :
    KernelLe (fun _ _ => 0) 0 (M - N) (R₁ + R₂) (D₁ + D₂) := by
  have hm := (finite_kernel_iff (M := fun x y => M x y)).mp hM
  have hn := (finite_kernel_iff (M := fun x y => N x y)).mp hN
  apply (finite_kernel_iff (M := fun x y => (M - N) x y)).mpr
  constructor
  · intro x
    calc
      _ ≤ ∑ y, (|M x y| + |N x y|) := sum_le_sum fun y _ => abs_sub _ _
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (hm.1 x) (hn.1 x)
  · intro y
    calc
      _ ≤ ∑ x, (|M x y| + |N x y|) := sum_le_sum fun x _ => abs_sub _ _
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (hm.2 y) (hn.2 y)

private theorem enlarge_bounds {I J : Type} {M : I → J → ℝ} {R r D d : ℝ}
    (hM : KernelLe (fun _ _ => 0) 0 M r d) (hr : r ≤ R) (hd : d ≤ D) :
    KernelLe (fun _ _ => 0) 0 M R D :=
  ⟨fun x => ⟨(hM.1 x).1, (hM.1 x).2.trans hr⟩, fun y => ⟨(hM.2 y).1, (hM.2 y).2.trans hd⟩⟩

end
end LiftBandCoarse

open LiftBandCoarse DriftHighPrediction in
/-- The coarse band estimates, given the bulk row bound of l.obs.trace. -/
theorem LiftBandCoarseMatrices.proof_of (hTrace : TraceRows.Stmt) :
    LiftBandCoarseMatrices.Stmt := by
  intro A F
  obtain ⟨r, B, L₀, hr, hB, _, hTrace⟩ := hTrace A F
  let S := latticeExpSum r
  let M := 4 * B + 8 * (B * S)
  have hS : 0 < S := latticeExpSum_pos hr
  refine ⟨M, L₀, by dsimp [M]; positivity, ?_⟩
  intro φ L _ hL hL₀ g hg κ C hκ hC i k h j X hjh hhk hX
  have hLpos : 0 < L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hStar : ∀ x, StarLe r (ancestor g i x j) (predChain g C i j x) B :=
    hTrace g κ C (fun l => ⟨hg, hL₀, hκ l⟩) hC i j
  have hAvg (m : ℕ) (hhm : h ≤ m) (hmk : m ≤ k) :
      KernelLe (fun _ _ => 0) 0
        (cellAverage (X.liftAncestor g i m) * X.liftGradPred g C i j)
        (M / 2 / (L : ℝ) ^ h) (M / 2 * (L : ℝ) ^ j) := by
    have hm := average_pred_bound φ hLpos X i m j (hjh.trans hhm)
      (coarse_pow φ L X hX i m (by omega)) (coarse_pow φ L X hX i j (by omega)) C hr hStar
    apply enlarge_bounds hm
    · refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hLr hhm)).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp [M]
      linarith only [mul_nonneg hB.le hS.le]
    · have hconst : 4 * (B * S) ≤ M / 2 := by
        dsimp [M]
        linarith only [hB]
      calc
        _ = 4 * (B * S) * (L : ℝ) ^ j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)
  change KernelLe (fun _ _ => 0) 0
    ((if h < k then cellAverage (X.liftAncestor g i h) - cellAverage (X.liftAncestor g i (h + 1))
      else cellAverage (X.liftAncestor g i h)) * X.liftGradPred g C i j)
    (M / (L : ℝ) ^ h) (M * (L : ℝ) ^ j)
  split
  · rename_i hlt
    rw [Matrix.sub_mul]
    convert sub_bounds (hAvg h le_rfl hhk) (hAvg (h + 1) (by omega) (by omega)) using 1 <;> ring
  · apply enlarge_bounds (hAvg h le_rfl hhk)
    · exact div_le_div_of_nonneg_right (by dsimp [M]; linarith only [hB, mul_pos hB hS])
        (by positivity)
    · exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith only [hB, mul_pos hB hS])
        (by positivity)

end SigmaModel
