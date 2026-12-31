module

public import SigmaModel.Statements.Spin.VarianceSum
public import SigmaModel.Proofs.Spin.VarianceImages.RowProduct
public import SigmaModel.Proofs.Spin.VarianceImages.Fiber
import SigmaModel.Proofs.Lift.BandFine.Geometry
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
import SigmaModel.Proofs.Drift.MapRegularity.Localization
import Mathlib.Data.ZMod.ValMinAbs

/-!
# SpinVarianceImages (L3785–L3788)

The propagated covariance decays in the separation of the ancestors. A period fibre
embeds into the coarse lattice, where its nonselected representatives are separated
by half the coarse period. The remaining sum over levels is geometric.
-/

public section

namespace SigmaModel

open ObsTorus
open scoped Matrix

namespace SpinVarianceImage

private theorem covariance_entry {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    {g : ℕ → StepGrid} {P : ℕ → Lattice → Lattice → ℝ} {i : ℕ}
    (hrow : ∀ x, StarLe a (ancestor g 0 x i) (predChain g P 0 i x) K)
    (hP : KernelLe (fun x y => euclNorm (x - y)) a (P i) K K)
    (x y : Lattice) :
    |spinPlanarCov g P i x y| ≤ K ^ 3 *
      Real.exp (-a * euclNorm (ancestor g 0 y i - ancestor g 0 x i)) := by
  let T := predChain g P 0 i
  have hp (u v : Lattice) : |P i u v| ≤ K * Real.exp (-a * euclNorm (v - u)) := by
    have h := ((hP.1 u).1.le_tsum v (fun _ _ => by positivity)).trans (hP.1 u).2
    rw [Real.norm_eq_abs] at h
    rw [← neg_sub u v, euclNorm_neg, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  have hleft (v : Lattice) : |kerMul T (P i) x v| ≤ K * K *
      Real.exp (-a * euclNorm (v - ancestor g 0 x i)) :=
    ObsTrace.star_contract_entry ha.le hK.le (hrow x) (fun u => hp u v)
  unfold spinPlanarCov kerMul
  change |∑' u, (kerMul T (P i) x u) * T y u| ≤ _
  rw [show (fun u => kerMul T (P i) x u * T y u) =
      (fun u => T y u * kerMul T (P i) x u) from funext fun u => mul_comm _ _]
  have h := ObsTrace.star_contract_entry ha.le (mul_nonneg hK.le hK.le) (hrow y)
    (g := fun u => kerMul T (P i) x u) (z := ancestor g 0 x i)
    (fun u => by rw [← neg_sub u (ancestor g 0 x i), euclNorm_neg]; exact hleft u)
  rw [← neg_sub (ancestor g 0 y i) (ancestor g 0 x i), euclNorm_neg] at h
  convert h using 1
  ring

private theorem descendant_coords {d : ℕ} {x : Lattice}
    (hx : x ∈ spinDescendants d 0 none) (μ : Fin 2) :
    0 ≤ x μ ∧ x μ < (d : ℤ) := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  simp only [Pi.zero_apply, mul_zero, zero_add]
  exact ⟨by positivity, by exact_mod_cast (u μ).isLt⟩

private theorem ancestor_coords (φ : ℝ → ℝ) {L m i : ℕ} (hL : 0 < L)
    (hi : i ≤ m) {x : Lattice} (hx : x ∈ spinDescendants (L ^ m) 0 none)
    (μ : Fin 2) :
    0 ≤ ancestor (fun _ => ordinaryGrid φ L) 0 x i μ ∧
      ancestor (fun _ => ordinaryGrid φ L) 0 x i μ < (L ^ (m - i) : ℕ) := by
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hb : x ∈ (ordinaryGrid φ (L ^ m)).block :=
    (ObsGrid.ordinary_mem_block φ (pow_pos hL _) _).mpr (descendant_coords hx)
  have he : ancestor g 0 x m = 0 := by
    rw [LiftBandFine.ancestor_pow φ hL]
    exact (ObsFold.mem_block (ordinaryGrid_isLawful φ (pow_pos hL _)) _).mp hb
  have he' : (ordinaryGrid φ (L ^ (m - i))).index (ancestor g 0 x i) = 0 := by
    rw [← LiftBandFine.ancestor_pow φ hL i (m - i)]
    have h := LiftBandFine.ancestor_add g 0 i (m - i) x
    rw [Nat.zero_add, Nat.add_sub_of_le hi] at h
    exact h.symm.trans he
  have hb' := (ObsFold.mem_block (ordinaryGrid_isLawful φ (pow_pos hL _)) _).mpr he'
  exact (ObsGrid.ordinary_mem_block φ (pow_pos hL _) _).mp hb' μ

private theorem descendant_lift {d R : ℕ} [NeZero R] {x : Lattice}
    (hR : 2 * d ≤ R) (hx : x ∈ spinDescendants d 0 none) :
    (Periods.square R R).lift ((Periods.square R R).proj x) = x := by
  have h (μ : Fin 2) : -(R : ℤ) < x μ * 2 ∧ x μ * 2 ≤ R := by
    have hμ := descendant_coords hx μ
    have hR' : (2 : ℤ) * d ≤ R := by exact_mod_cast hR
    have hr : 0 < (R : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
    omega
  funext μ
  fin_cases μ
  · exact (ZMod.valMinAbs_spec (x 0 : ZMod R) (x 0)).mpr ⟨rfl, h 0⟩
  · exact (ZMod.valMinAbs_spec (x 1 : ZMod R) (x 1)).mpr ⟨rfl, h 1⟩

private theorem period_ancestor (φ : ℝ → ℝ) {L i q : ℕ} (hL : 0 < L)
    {y z : Lattice}
    (hz : (Periods.square (L ^ i * q) (L ^ i * q)).proj z =
      (Periods.square (L ^ i * q) (L ^ i * q)).proj y) :
    ∃ w : Lattice, (Periods.square q q).proj w = 0 ∧
      z = y + (ordinaryGrid φ (L ^ i)).mat *ᵥ w ∧
      ancestor (fun _ => ordinaryGrid φ L) 0 z i =
        ancestor (fun _ => ordinaryGrid φ L) 0 y i + w := by
  let : NeZero (L ^ i) := ⟨(pow_pos hL i).ne'⟩
  have hp : (Periods.square (L ^ i * q) (L ^ i * q)).proj (z - y) = 0 := by
    rw [map_sub, hz, sub_self]
  obtain ⟨w, hw, he⟩ := (ObsFold.square_coarse φ (L ^ i) q _).mp hp
  have he' : z = y + (ordinaryGrid φ (L ^ i)).mat *ᵥ w := by
    rw [← he]
    abel
  refine ⟨w, hw, he', ?_⟩
  rw [he', LiftBandFine.ancestor_pow φ hL, LiftBandFine.ancestor_pow φ hL,
    (ordinaryGrid_isLawful φ (pow_pos hL _)).index_add]

private theorem ancestor_fiber_injective (φ : ℝ → ℝ) {L i q : ℕ} (hL : 0 < L)
    (y : Lattice) :
    Function.Injective (fun z : {z : Lattice //
      (Periods.square (L ^ i * q) (L ^ i * q)).proj z =
        (Periods.square (L ^ i * q) (L ^ i * q)).proj y} =>
      ancestor (fun _ => ordinaryGrid φ L) 0 z.1 i) := by
  intro z z' h
  obtain ⟨w, _, he, ha⟩ := period_ancestor φ hL (z.2.trans z'.2.symm)
  have hw : w = 0 := by
    have h' : ancestor (fun _ => ordinaryGrid φ L) 0 z'.1 i =
        ancestor (fun _ => ordinaryGrid φ L) 0 z'.1 i + w := h.symm.trans ha
    exact (add_right_inj (ancestor (fun _ => ordinaryGrid φ L) 0 z'.1 i)).mp
      (h'.symm.trans (add_zero _).symm)
  apply Subtype.ext
  simpa [hw] using he

private theorem nonzero_period_coord {q : ℕ} {w : Lattice}
    (hw : (Periods.square q q).proj w = 0) (hne : w ≠ 0) :
    ∃ μ : Fin 2, (q : ℝ) ≤ |(w μ : ℝ)| := by
  have hex : ∃ μ : Fin 2, w μ ≠ 0 := by
    by_contra! hc
    exact hne (funext hc)
  obtain ⟨μ, hμ⟩ := hex
  have hc : ((w μ : ℤ) : ZMod q) = 0 := by
    fin_cases μ
    · exact congrArg Prod.fst hw
    · exact congrArg Prod.snd hw
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (w μ) q).mp hc
  have hle : q ≤ (w μ).natAbs := by
    simpa only [Int.natAbs_natCast] using
      Nat.le_of_dvd (Int.natAbs_pos.mpr hμ) (Int.natAbs_dvd_natAbs.mpr hd)
  refine ⟨μ, ?_⟩
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast hle

private theorem other_ancestor_far (φ : ℝ → ℝ) {L m i q : ℕ} (hL : 0 < L)
    (hi : i ≤ m) (hq : 2 * L ^ (m - i) ≤ q) {x y z : Lattice}
    (hx : x ∈ spinDescendants (L ^ m) 0 none)
    (hy : y ∈ spinDescendants (L ^ m) 0 none)
    (hz : (Periods.square (L ^ i * q) (L ^ i * q)).proj z =
      (Periods.square (L ^ i * q) (L ^ i * q)).proj y) (hne : z ≠ y) :
    (q : ℝ) / 2 ≤ euclNorm (ancestor (fun _ => ordinaryGrid φ L) 0 z i -
      ancestor (fun _ => ordinaryGrid φ L) 0 x i) := by
  obtain ⟨w, hw, he, ha⟩ := period_ancestor φ hL hz
  have hwne : w ≠ 0 := by
    intro h
    apply hne
    simpa [h] using he
  obtain ⟨μ, hμ⟩ := nonzero_period_coord hw hwne
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hx' := ancestor_coords φ hL hi hx μ
  have hy' := ancestor_coords φ hL hi hy μ
  have hx₀ : 0 ≤ (ancestor g 0 x i μ : ℝ) := by exact_mod_cast hx'.1
  have hy₀ : 0 ≤ (ancestor g 0 y i μ : ℝ) := by exact_mod_cast hy'.1
  have hx₁ : (ancestor g 0 x i μ : ℝ) < (L : ℝ) ^ (m - i) := by
    exact_mod_cast hx'.2
  have hy₁ : (ancestor g 0 y i μ : ℝ) < (L : ℝ) ^ (m - i) := by
    exact_mod_cast hy'.2
  have hq' : 2 * (L : ℝ) ^ (m - i) ≤ q := by exact_mod_cast hq
  have hg : |(ancestor g 0 y i μ : ℝ) - (ancestor g 0 x i μ : ℝ)| ≤ (q : ℝ) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm := coord_abs_le (ancestor g 0 z i - ancestor g 0 x i) μ
  have htri := abs_sub_le (ancestor g 0 z i μ : ℝ) (ancestor g 0 x i μ : ℝ)
    (ancestor g 0 y i μ : ℝ)
  have hw' : (w μ : ℝ) = (ancestor g 0 z i μ : ℝ) -
      (ancestor g 0 y i μ : ℝ) := by
    have hh := congrFun ha μ
    change ancestor g 0 z i μ = ancestor g 0 y i μ + w μ at hh
    exact_mod_cast (show w μ = ancestor g 0 z i μ - ancestor g 0 y i μ by omega)
  rw [hw'] at hμ
  simp only [Pi.sub_apply, Int.cast_sub] at hnorm
  rw [abs_sub_comm (ancestor g 0 x i μ : ℝ) (ancestor g 0 y i μ : ℝ)] at htri
  change (q : ℝ) / 2 ≤ euclNorm (ancestor g 0 z i - ancestor g 0 x i)
  linarith only [hμ, htri, hg, hnorm]

private theorem descendant_mono {d e : ℕ} (h : d ≤ e) {x : Lattice}
    (hx : x ∈ spinDescendants d 0 none) : x ∈ spinDescendants e 0 none := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  apply Finset.mem_image.mpr
  refine ⟨fun μ => Fin.castLE h (u μ), by simp [spinCellOffsets], ?_⟩
  funext μ
  simp

private theorem level_error (φ : ℝ → ℝ) {L m i t : ℕ} (hL : 0 < L) (ht : 2 ≤ t)
    (hi : i ≤ m) {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    {P : ℕ → Lattice → Lattice → ℝ}
    (hrow : ∀ x, StarLe a (ancestor (fun _ => ordinaryGrid φ L) 0 x i)
      (predChain (fun _ => ordinaryGrid φ L) P 0 i x) K)
    (hP : KernelLe (fun x y => euclNorm (x - y)) a (P i) K K)
    {x y : Lattice} (hx : x ∈ spinDescendants (L ^ m) 0 none)
    (hy : y ∈ spinDescendants (L ^ m) 0 none) :
    |spinPeriodCov (Periods.square (L ^ m * t) (L ^ m * t))
        (fun _ => ordinaryGrid φ L) P i x y -
      spinPlanarCov (fun _ => ordinaryGrid φ L) P i x y| ≤
      Real.exp (-a * ((L : ℝ) ^ (m - i) * t) / 4) *
        (∑' z : Lattice, K ^ 3 * Real.exp (-(a / 2) * euclNorm z)) := by
  let q := L ^ (m - i) * t
  have hq : 2 * L ^ (m - i) ≤ q := by
    dsimp [q]
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ ht
  have hR : L ^ i * q = L ^ m * t := by
    simp only [q, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  have hR₀ : 0 < L ^ m * t := Nat.mul_pos (pow_pos hL _) (by omega)
  let : NeZero (L ^ m * t) := ⟨hR₀.ne'⟩
  have hxLift := descendant_lift (R := L ^ m * t)
    (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ ht) hx
  rw [spinPeriodCov, foldKernel, hxLift, ← hR]
  let g := fun _ : ℕ => ordinaryGrid φ L
  let F := {z : Lattice // (Periods.square (L ^ i * q) (L ^ i * q)).proj z =
    (Periods.square (L ^ i * q) (L ^ i * q)).proj y}
  let y₀ : F := ⟨y, rfl⟩
  let e (z : F) := ancestor g 0 z.1 i - ancestor g 0 x i
  have he : Function.Injective e := by
    intro z z' h
    apply ancestor_fiber_injective φ hL y
    exact sub_left_inj.mp h
  let f (z : F) := spinPlanarCov g P i x z.1
  let W (v : Lattice) := K ^ 3 * Real.exp (-(a / 2) * euclNorm v)
  have hW : Summable W :=
    (DriftMapRegularity.summable_exp_lattice (half_pos ha)).mul_left _
  have hW₀ (v : Lattice) : 0 ≤ W v := by dsimp [W]; positivity
  have hentry (z : F) := covariance_entry ha hK hrow hP x z.1
  have hb (z : F) : |f z| ≤ W (e z) := by
    apply (hentry z).trans
    change K ^ 3 * Real.exp (-a * euclNorm (e z)) ≤ W (e z)
    dsimp only [W]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [mul_nonneg ha.le (euclNorm_nonneg (e z))]
  have ht' (z : F) (hz : z ≠ y₀) :
      |f z| ≤ Real.exp (-a * (q : ℝ) / 4) * W (e z) := by
    have hd := other_ancestor_far φ hL hi hq hx hy z.2
      (fun h => hz (Subtype.ext h))
    apply (hentry z).trans
    change (q : ℝ) / 2 ≤ euclNorm (e z) at hd
    change K ^ 3 * Real.exp (-a * euclNorm (e z)) ≤ _
    calc
      _ ≤ K ^ 3 * Real.exp (-a * (q : ℝ) / 4 - (a / 2) * euclNorm (e z)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_left hd ha.le]
      _ = _ := by dsimp only [W]; rw [sub_eq_add_neg, Real.exp_add]; ring
  have h := tsum_sub_entry_bound e he y₀ hW hW₀ hb (Real.exp_nonneg _) ht'
  simpa only [f, y₀, W, q, Nat.cast_mul, Nat.cast_pow] using h

private theorem pow_ge_succ {L : ℕ} (hL : 2 ≤ L) (h : ℕ) : h + 1 ≤ L ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ]
    have hmul := Nat.mul_le_mul_left (L ^ h) hL
    omega

private theorem level_exp_sum {L m t : ℕ} (hL : 2 ≤ L) (ht : 2 ≤ t)
    {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ Finset.range m, Real.exp (-a * ((L : ℝ) ^ (m - i) * t) / 4)) ≤
      Real.exp (-a * t / 4) / (1 - Real.exp (-a / 4)) := by
  let ρ := Real.exp (-a / 4)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ' : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := summable_geometric_of_lt_one hρ.le hρ'
  have hbound (i : ℕ) (hi : i < m) : Real.exp (-a * ((L : ℝ) ^ (m - i) * t) / 4) ≤
      Real.exp (-a * t / 4) * ρ ^ (m - 1 - i) := by
    have hp : ((m - 1 - i : ℕ) : ℝ) + 1 ≤ (L : ℝ) ^ (m - i) := by
      have h := pow_ge_succ hL (m - i)
      have hle : m - 1 - i + 1 ≤ L ^ (m - i) := by omega
      exact_mod_cast hle
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have hmul := mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ t by positivity)
    have hcross := mul_nonneg (show (0 : ℝ) ≤ (m - 1 - i : ℕ) by positivity)
      (sub_nonneg.mpr ht')
    dsimp [ρ]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hle : (t : ℝ) + (m - 1 - i : ℕ) ≤ (L : ℝ) ^ (m - i) * t := by
      nlinarith only [hmul, hcross]
    nlinarith only [mul_le_mul_of_nonneg_left hle ha.le]
  calc
    _ ≤ ∑ i ∈ Finset.range m, Real.exp (-a * t / 4) * ρ ^ (m - 1 - i) :=
      Finset.sum_le_sum fun i hi => hbound i (Finset.mem_range.mp hi)
    _ = Real.exp (-a * t / 4) * ∑ i ∈ Finset.range m, ρ ^ i := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect (fun h => ρ ^ h)]
    _ ≤ Real.exp (-a * t / 4) * ∑' i : ℕ, ρ ^ i :=
      mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun _ _ => pow_nonneg hρ.le _)) (Real.exp_nonneg _)
    _ = _ := by rw [tsum_geometric_of_lt_one hρ.le hρ']; rfl

end SpinVarianceImage

open SpinVarianceImage in
theorem SpinVarianceImages.proof : SpinVarianceImages.Stmt := by
  intro φ L _ hL A F a K ha hK
  let W := ∑' z : Lattice, K ^ 3 * Real.exp (-(a / 2) * euclNorm z)
  let ρ := Real.exp (-a / 4)
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  have hρ : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨a / 4, (W + 1) / (1 - ρ), by positivity,
    div_pos (by linarith) (sub_pos.mpr hρ), ?_⟩
  dsimp only
  intro κ P _ _ hrow hP j m R hj hm _ hmargin x hx y hy
  have hL₀ : 0 < L := by omega
  obtain ⟨t, rfl⟩ := hm
  have ht : 2 ≤ t := by
    rw [mul_comm 2] at hmargin
    exact (Nat.le_of_mul_le_mul_left hmargin (pow_pos hL₀ m))
  have hx' := descendant_mono (Nat.pow_le_pow_right hL₀ hj) hx
  have hy' := descendant_mono (Nat.pow_le_pow_right hL₀ hj) hy
  have hsum := level_exp_sum hL ht ha (m := m)
  have hR : ((L ^ m * t : ℕ) : ℝ) / (L : ℝ) ^ m = t := by
    rw [Nat.cast_mul, Nat.cast_pow, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by positivity))
  rw [hR]
  calc
    _ ≤ ∑ i ∈ Finset.range m, Real.exp (-a * ((L : ℝ) ^ (m - i) * t) / 4) * W :=
      Finset.sum_le_sum fun i hi =>
        level_error φ hL₀ ht (Finset.mem_range.mp hi).le ha hK (hrow i) (hP i) hx' hy'
    _ = (∑ i ∈ Finset.range m, Real.exp (-a * ((L : ℝ) ^ (m - i) * t) / 4)) * W :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.exp (-a * t / 4) / (1 - ρ)) * W :=
      mul_le_mul_of_nonneg_right hsum hW
    _ ≤ (Real.exp (-a * t / 4) / (1 - ρ)) * (W + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.exp_nonneg _) (by linarith))
    _ = _ := by ring_nf

end SigmaModel
