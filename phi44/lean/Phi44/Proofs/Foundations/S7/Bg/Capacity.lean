module

public import Phi44.Statements.Foundations.S7.CapacityNormalization
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Convex.Laplacian
import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp

/-! The fixed cutoff and the minimum in the capacity of paper lines 1015–1020 and 1056. -/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem coordinate_le_dist {N : ℕ} (x z : TorusSite N) (k : Fin 4) :
    (cdist (x k) (z k) : ℝ) ≤ torusDist x z := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact single_le_sum (f := fun i => (cdist (x i) (z i) : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ k)

private theorem distToBlock_min {b N : ℕ} [NeZero b] [NeZero N]
    (y : TorusSite N) (x : TorusSite (b * N)) :
    ∃ z, inBlock b y z ∧ distToBlock b y x = torusDist x z ∧
      ∀ w, inBlock b y w → distToBlock b y x ≤ torusDist x w := by
  classical
  let B : Finset (TorusSite (b * N)) := univ.filter (inBlock b y)
  have hc : scaleSite b y ∈ B := by
    have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have he : torusDistInf (scaleSite b y) (scaleSite b y) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le (fun k _ => by simp [cdist])
    unfold inBlock
    rw [he, Nat.cast_zero]
    positivity
  obtain ⟨z, hz, hmin⟩ := exists_min_image B (torusDist x) ⟨_, hc⟩
  have hz' := (mem_filter.mp hz).2
  have hleast : IsLeast ((torusDist x) '' {z | inBlock b y z}) (torusDist x z) := by
    refine ⟨⟨z, hz', rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hmin w (mem_filter.mpr ⟨mem_univ _, hw⟩)
  exact ⟨z, hz', hleast.csInf_eq, fun w hw => hleast.csInf_eq.trans_le (hleast.2 ⟨w, hw, rfl⟩)⟩

private theorem blockDistance_lipschitz {b N : ℕ} [NeZero b] [NeZero N]
    (y : TorusSite N) (x x' : TorusSite (b * N)) :
    |distToBlock b y x - distToBlock b y x'| ≤ torusDist x x' := by
  obtain ⟨z, hz, he, hle⟩ := distToBlock_min y x
  obtain ⟨z', hz', he', hle'⟩ := distToBlock_min y x'
  rw [abs_sub_le_iff]
  constructor
  · linarith only [hle z' hz', he', coercive_dist_triangle x x' z']
  · linarith only [hle' z hz, he, coercive_dist_triangle x' x z, coercive_dist_comm x' x]

private theorem cutoff_bounds {b N : ℕ} (y : TorusSite N) (x : TorusSite (b * N)) :
    0 ≤ blockCutoff b y x ∧ blockCutoff b y x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

private theorem cutoff_lipschitz {b N : ℕ} [NeZero b] [NeZero N] (y : TorusSite N)
    (x x' : TorusSite (b * N)) :
    |blockCutoff b y x - blockCutoff b y x'| ≤ torusDist x x' / (3 * b / 4) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  let d : ℝ := torusDist x x' / (3 * b / 4)
  have hd : 0 ≤ d := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  let a : ℝ := (b - distToBlock b y x) / (3 * b / 4)
  let a' : ℝ := (b - distToBlock b y x') / (3 * b / 4)
  have h : |a - a'| ≤ d := by
    dsimp [a, a', d]
    rw [← sub_div, show (b : ℝ) - distToBlock b y x - (b - distToBlock b y x') =
      distToBlock b y x' - distToBlock b y x by ring, abs_div, abs_of_pos (by positivity : 0 < (3 : ℝ) * b / 4),
      abs_sub_comm]
    exact div_le_div_of_nonneg_right (blockDistance_lipschitz y x x') (by positivity)
  have clamp {p q : ℝ} (hp : p ≤ q + d) : min 1 (max 0 p) ≤ min 1 (max 0 q) + d := by
    rw [← min_add_add_right]
    refine min_le_min (le_add_of_nonneg_right hd) ?_
    rw [← max_add_add_right]
    exact max_le_max (by linarith) hp
  rw [abs_sub_le_iff] at h ⊢
  change min 1 (max 0 a) - min 1 (max 0 a') ≤ d ∧
    min 1 (max 0 a') - min 1 (max 0 a) ≤ d
  exact ⟨sub_le_iff_le_add'.mpr (clamp (sub_le_iff_le_add'.mp h.1)),
    sub_le_iff_le_add'.mpr (clamp (sub_le_iff_le_add'.mp h.2))⟩

private theorem neighbor_distance {N : ℕ} [NeZero N] (x : TorusSite N) (k : Fin 4) :
    torusDist (x + unitSite k) x ≤ 1 := by
  rw [torusDist]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num, ?_⟩
  rw [sum_eq_single k]
  · have hc : cdist ((x + unitSite (N := N) k) k) (x k) ≤ 1 := by
      unfold cdist
      exact (min_le_left ..).trans (by
        have hv : (1 : ZMod N).val ≤ 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast]
          exact Nat.mod_le _ _
        simpa [unitSite] using hv)
    have hr : (cdist ((x + unitSite (N := N) k) k) (x k) : ℝ) ≤ 1 := by exact_mod_cast hc
    exact pow_le_pow_left₀ (by positivity) hr 2
  · intro j _ hj
    simp [unitSite, Pi.single_eq_of_ne hj, cdist]
  · simp

private theorem cutoff_card {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) (y : TorusSite N)
    (S : Finset (TorusSite (b * N))) (hS : ∀ x ∈ S, blockCutoff b y x ≠ 0) :
    S.card ≤ (3 * b) ^ 4 := by
  classical
  let r : ℤ := (3 * (b : ℤ) - 1) / 2
  let lift (x : TorusSite (b * N)) (k : Fin 4) := ((x k - scaleSite b y k : ZMod (b * N))).valMinAbs
  have hr (x : TorusSite (b * N)) (hx : x ∈ S) (k : Fin 4) :
      lift x k ∈ Icc (-r) r := by
    have hdist : distToBlock b y x < b := by
      by_contra! h
      exact hS x hx (by
        unfold blockCutoff
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))]
        norm_num)
    obtain ⟨z, hz, hzx, _⟩ := distToBlock_min y x
    have hk : (cdist (z k) (scaleSite b y k) : ℝ) < (b : ℝ) / 2 :=
      (Nat.cast_le.mpr (le_sup (mem_univ k))).trans_lt hz
    have ht : cdist (x k) (scaleSite b y k) ≤
        cdist (x k) (z k) + cdist (z k) (scaleSite b y k) := by
      rw [convex_cdist_eq, convex_cdist_eq, convex_cdist_eq,
        show x k - scaleSite b y k = (x k - z k) + (z k - scaleSite b y k) by abel]
      exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le ..)
    have ht' : (cdist (x k) (scaleSite b y k) : ℝ) ≤
        (cdist (x k) (z k) : ℝ) + (cdist (z k) (scaleSite b y k) : ℝ) := by exact_mod_cast ht
    have hh := coordinate_le_dist x z k
    rw [← hzx] at hh
    have hh' : (2 : ℝ) * cdist (x k) (scaleSite b y k) < 3 * b := by linarith
    have hi : 2 * cdist (x k) (scaleSite b y k) < 3 * b := by exact_mod_cast hh'
    rw [convex_cdist_eq] at hi
    change 2 * (lift x k).natAbs < 3 * b at hi
    rw [mem_Icc]
    dsimp [r]
    omega
  let e : ↥S → (Fin 4 → ↥(Icc (-r) r)) := fun x k => ⟨lift x k, hr x x.2 k⟩
  have he : Function.Injective e := by
    intro x z h
    apply Subtype.ext
    funext k
    exact sub_left_inj.mp (ZMod.injective_valMinAbs (congrArg (fun f => (f k).val) h))
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_coe, Fintype.card_pi] at hc
  simp only [Fintype.card_coe, prod_const, card_univ, Fintype.card_fin] at hc
  rw [Int.card_Icc] at hc
  have hb' : (r + 1 - -r).toNat = 3 * b := by
    obtain ⟨m, hm⟩ := hb
    dsimp [r]
    omega
  rwa [hb'] at hc

private theorem cutoff_energy {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) (y : TorusSite N) :
    (blockCutoff b y) ⬝ᵥ ((-laplacian (b * N) + (((b : ℝ) ^ 2)⁻¹) • 1) *ᵥ (blockCutoff b y)) ≤
      1233 * (b : ℝ) ^ 2 := by
  classical
  let f := blockCutoff b y
  let S := univ.filter fun x => f x ≠ 0
  have hbR : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hc := cutoff_card hb y S (fun x hx => (mem_filter.mp hx).2)
  have hs : (S.card : ℝ) ≤ (3 * (b : ℝ)) ^ 4 := by exact_mod_cast hc
  have hm : (∑ x, f x ^ 2) ≤ (S.card : ℝ) := by
    calc
      _ = ∑ x ∈ S, f x ^ 2 := by
        rw [sum_filter]
        exact sum_congr rfl fun x _ => by by_cases h : f x = 0 <;> simp [h]
      _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum fun x _ =>
        (pow_le_pow_left₀ (cutoff_bounds y x).1 (cutoff_bounds y x).2 2).trans_eq (one_pow _)
      _ = _ := by simp
  have hd (k : Fin 4) : (∑ x, (f (x + unitSite k) - f x) ^ 2) ≤
      (2 * S.card : ℝ) * (1 / (3 * b / 4)) ^ 2 := by
    let T := univ.filter fun x => f (x + unitSite k) ≠ 0
    have hT : T.card = S.card := by
      apply card_bij (fun x _ => x + unitSite k)
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro x _ z _ h
        exact add_right_cancel h
      · intro x hx
        refine ⟨x - unitSite k, mem_filter.mpr ⟨mem_univ _, ?_⟩, sub_add_cancel _ _⟩
        simpa only [sub_add_cancel] using (mem_filter.mp hx).2
    calc
      _ = ∑ x ∈ S ∪ T, (f (x + unitSite k) - f x) ^ 2 := by
        symm
        apply sum_subset (subset_univ _)
        intro x _ hx
        have h : f x = 0 ∧ f (x + unitSite k) = 0 := by
          simpa [S, T] using hx
        simp only [h.1, h.2, sub_self, zero_pow (by decide : 2 ≠ 0)]
      _ ≤ ∑ _ ∈ S ∪ T, (1 / (3 * (b : ℝ) / 4)) ^ 2 := by
        apply sum_le_sum
        intro x _
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        exact (cutoff_lipschitz y (x + unitSite k) x).trans
          (div_le_div_of_nonneg_right (neighbor_distance x k) (by positivity))
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have h := card_union_le (s := S) (t := T)
        rw [hT, ← two_mul] at h
        exact_mod_cast h
  change f ⬝ᵥ _ ≤ _
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
    convex_laplacian_energy, dotProduct]
  rw [show (∑ i, f i * f i) = ∑ i, f i ^ 2 by simp only [pow_two]]
  calc
    _ ≤ (∑ _ : Fin 4, (2 * S.card : ℝ) * (1 / (3 * b / 4)) ^ 2) +
        (((b : ℝ) ^ 2)⁻¹) * S.card :=
      add_le_add (sum_le_sum fun k _ => hd k) (mul_le_mul_of_nonneg_left hm (by positivity))
    _ ≤ 1233 * (b : ℝ) ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      calc
        _ ≤ 4 * (2 * (3 * (b : ℝ)) ^ 4 * (1 / (3 * b / 4)) ^ 2) +
            (((b : ℝ) ^ 2)⁻¹) * (3 * (b : ℝ)) ^ 4 := by gcongr
        _ = _ := by field_simp [hbR.ne']; ring

private theorem objective_minimum {ι : Type*} [Fintype ι] [DecidableEq ι] (A K : Matrix ι ι ℝ)
    (f : ι → ℝ) {a : ℝ} (ha : 0 < a) (hA : ∀ u, 0 ≤ u ⬝ᵥ (A *ᵥ u))
    (hK : ∀ v, a * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (K *ᵥ v)) :
    ∃ u, ∀ v, u ⬝ᵥ (A *ᵥ u) + (u - f) ⬝ᵥ (K *ᵥ (u - f)) ≤
      v ⬝ᵥ (A *ᵥ v) + (v - f) ⬝ᵥ (K *ᵥ (v - f)) := by
  let E (u : ι → ℝ) := u ⬝ᵥ (A *ᵥ u) + (u - f) ⬝ᵥ (K *ᵥ (u - f))
  have hE (u : ι → ℝ) : a * (∑ i, (u - f) i ^ 2) ≤ E u := by linarith only [hA u, hK (u - f)]
  have he : Continuous E := by unfold E dotProduct mulVec; fun_prop
  let r := √(E 0 / a)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  let C := Metric.closedBall f r ∩ {u | E u ≤ E 0}
  have hmem {u : ι → ℝ} (hu : E u ≤ E 0) : u ∈ C := by
    refine ⟨?_, hu⟩
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
    intro i
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) ?_).mpr
    · rw [sq_abs, le_div_iff₀ ha, mul_comm _ a]
      exact (mul_le_mul_of_nonneg_left
        (single_le_sum (fun j _ => sq_nonneg ((u - f) j)) (mem_univ i)) ha.le).trans
        ((hE u).trans hu)
    · exact div_nonneg ((mul_nonneg ha.le (sum_nonneg fun i _ => sq_nonneg ((0 - f) i))).trans
        (hE 0)) ha.le
  have hcompact : IsCompact C :=
    (isCompact_closedBall _ _).inter_right (isClosed_le he continuous_const)
  obtain ⟨u, hu, hmin⟩ := hcompact.exists_isMinOn ⟨0, hmem le_rfl⟩ he.continuousOn
  refine ⟨u, fun v => ?_⟩
  by_cases hv : E v ≤ E 0
  · exact hmin (hmem hv)
  · exact hu.2.trans (le_of_not_ge hv)

public theorem capacityNormalization : CapacityNormalization.Stmt := by
  intro b _ _hb hodd N _ _hEven ϱ δ D w hform
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  let A := D - δ • weightedLaplacian ϱ w
  let a := ((b : ℝ) ^ 2)⁻¹
  let K := -laplacian (b * N) + a • 1
  have hA (u : TorusField (b * N)) : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
    simpa only [zero_mulVec, dotProduct_zero] using hform u
  have hK (v : TorusField (b * N)) : a * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (K *ᵥ v) := by
    unfold K
    rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
      convex_laplacian_energy, dotProduct]
    simp_rw [← pow_two]
    exact le_add_of_nonneg_left (sum_nonneg fun k _ => sum_nonneg fun x _ => sq_nonneg _)
  have ha : 0 < a := by unfold a; positivity
  have hatt : CapacityAttained b ϱ δ D w := by
    intro y
    obtain ⟨u, hu⟩ := objective_minimum A K (blockCutoff b y) ha hA hK
    refine ⟨u, hu, ?_⟩
    unfold capacityWeight
    congr 1
    change sInf (Set.range (capacityObjective b ϱ δ D w y)) = _
    exact (show IsLeast _ (capacityObjective b ϱ δ D w y u) from
      ⟨Set.mem_range_self u, by rintro _ ⟨v, rfl⟩; exact hu v⟩).csInf_eq
  have hscale : 0 ≤ capacityConst / (b : ℝ) ^ 2 := by unfold capacityConst; positivity
  have hbounds (y : TorusSite N) : 0 ≤ capacityWeight b ϱ δ D w y ∧
      capacityWeight b ϱ δ D w y ≤ (1233 : ℝ) / 1250 := by
    obtain ⟨u, hu, hw⟩ := hatt y
    rw [hw]
    constructor
    · apply mul_nonneg hscale
      unfold capacityObjective
      exact add_nonneg (hA u) ((mul_nonneg ha.le (sum_nonneg fun _ _ => sq_nonneg _)).trans (hK _))
    · calc
        _ ≤ capacityConst / (b : ℝ) ^ 2 * capacityObjective b ϱ δ D w y 0 :=
          mul_le_mul_of_nonneg_left (hu 0) hscale
        _ ≤ capacityConst / (b : ℝ) ^ 2 * (1233 * (b : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hscale
          simpa only [capacityObjective, zero_sub, zero_dotProduct, zero_add, mulVec_neg,
            neg_dotProduct, dotProduct_neg, neg_neg] using cutoff_energy hodd y
        _ = _ := by unfold capacityConst; field_simp
  exact ⟨hatt, fun y => ⟨(hbounds y).1, (hbounds y).2.trans (by norm_num)⟩, fun y => (hbounds y).2⟩

end Phi44.Proofs
