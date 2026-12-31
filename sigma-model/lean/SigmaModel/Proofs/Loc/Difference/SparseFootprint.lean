module

public import SigmaModel.Statements.Loc.CoverAssembly
import SigmaModel.Proofs.Loc.SiteSums.Geometry
import SigmaModel.Proofs.Loc.Regions.RegionGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-!
# LocSparseFootprint (L2976–L2988)

Sparsity pays for the mark terms in a connected footprint. Distinct
marked basepoints allow the remaining exponential to be summed by distance.
-/

public section

namespace SigmaModel

open Filter
open scoped BigOperators Topology
open LocSiteSums (graphBall_card graphDist_self graphDist_comm graphDist_triangle
  graphDist_le_of_proj)

private theorem footprint_adj_dist {G : Type} [AddCommGroup G] (T : Periods G)
    {x y : G} (h : T.Adj x y) : T.graphDist x y ≤ 1 := by
  have forward (v : G) (i : Fin 2) : T.graphDist v (v + T.step i) ≤ 1 :=
    (graphDist_le_of_proj T (z := unitStep i) (by simp [Periods.step])).trans
      (by fin_cases i <;> decide)
  obtain ⟨i, rfl | rfl⟩ := h
  · exact forward _ _
  · rw [graphDist_comm]
    exact forward _ _

private theorem distance_lt_footprint_card {G : Type} [AddCommGroup G] (T : Periods G)
    {Q : Finset G} (hQ : T.Connected Q) {x y : G} (hx : x ∈ Q) (hy : y ∈ Q) :
    T.graphDist x y < Q.card := by
  classical
  have hit {z : G}
      (p : Relation.ReflTransGen (fun a b => b ∈ Q ∧ T.Adj a b) x z) :
      ∀ j ≤ T.graphDist x z, ∃ v ∈ Q, T.graphDist x v = j := by
    induction p with
    | refl =>
        intro j hj
        exact ⟨x, hx, by rw [graphDist_self] at hj ⊢; omega⟩
    | @tail a z _ haz ih =>
        intro j hj
        by_cases h : j ≤ T.graphDist x a
        · exact ih j h
        · have hd := graphDist_triangle T x a z
          have ha := footprint_adj_dist T haz.2
          exact ⟨z, haz.1, by omega⟩
  have hsub : Finset.range (T.graphDist x y + 1) ⊆ Q.image (T.graphDist x) := by
    intro j hj
    obtain ⟨v, hv, he⟩ := hit (hQ x hx y hy) j (by simpa using hj)
    exact Finset.mem_image.mpr ⟨v, hv, he⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using hcard

private theorem sparse_thresholds {C E C_M rate P : ℝ}
    (hC : 0 < C) (hCM : 0 < C_M) (hrate : 0 < rate) (hE : 1 ≤ E) (hP : E + 10 < P) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀,
      (C_M * Real.log b ^ 2) ^ 2 ≤ b ∧
      2 * C * b ^ (4 - P) ≤ 1 / 2 ∧
      2 * C * b ^ (E + 5 - P) ≤ rate / (4 * C) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 4 (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < (C_M ^ 2)⁻¹ by positivity)
  have hfirst : ∀ᶠ b : ℝ in atTop, (C_M * Real.log b ^ 2) ^ 2 ≤ b := by
    filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with b hb h1
    simp only [Real.rpow_one, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log b ^ 4 by positivity),
      abs_of_nonneg (zero_le_one.trans h1)] at hb
    have hh := (le_inv_mul_iff₀ (show 0 < C_M ^ 2 by positivity)).mp hb
    convert hh using 1; ring
  have hsecond := (tendsto_rpow_neg_atTop (show 0 < P - 4 by linarith)).eventually_lt_const
    (show 0 < (1 / 2 : ℝ) / (2 * C) by positivity)
  have hthird :=
    (tendsto_rpow_neg_atTop (show 0 < P - (E + 5) by linarith)).eventually_lt_const
      (show 0 < (rate / (4 * C)) / (2 * C) by positivity)
  have hall : ∀ᶠ b : ℝ in atTop,
      (C_M * Real.log b ^ 2) ^ 2 ≤ b ∧ 2 * C * b ^ (4 - P) ≤ 1 / 2 ∧
      2 * C * b ^ (E + 5 - P) ≤ rate / (4 * C) := by
    filter_upwards [hfirst, hsecond, hthird] with b h1 h2 h3
    rw [neg_sub] at h2 h3
    exact ⟨h1, by simpa [mul_comm (2 * C)] using
      (le_div_iff₀ (by positivity : 0 < 2 * C)).mp h2.le, by
      simpa [mul_comm (2 * C)] using (le_div_iff₀ (by positivity : 0 < 2 * C)).mp h3.le⟩
  obtain ⟨B, hB⟩ := eventually_atTop.mp hall
  exact ⟨max 2 B, one_lt_two.trans_le (le_max_left _ _),
    fun b hb => hB b ((le_max_right _ _).trans hb)⟩

private theorem sparse_exponent {C E rate b P m q h k : ℝ}
    (hC : 0 < C) (hrate : 0 < rate) (hb : 0 < b) (hm : 0 < m) (hmb : m ≤ b)
    (hq : 0 ≤ q) (hk : k ≤ 2 * b ^ (-P) * q)
    (hsize : q ≤ C * (m * h + b ^ (4 : ℕ) * k))
    (hsmall : 2 * C * b ^ (4 - P) ≤ 1 / 2)
    (hsmall' : 2 * C * b ^ (E + 5 - P) ≤ rate / (4 * C)) :
    -rate * h + C * b ^ (E + 4) * k ≤ -(rate / (4 * C)) * (q / m) := by
  have h4 : b ^ (4 : ℕ) * b ^ (-P) = b ^ (4 - P) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb]
    norm_num [sub_eq_add_neg]
  have hE4 : b ^ (E + 4) * b ^ (-P) = b ^ (E + 4 - P) := by
    rw [← Real.rpow_add hb, sub_eq_add_neg]
  have hE5 : b ^ (E + 4 - P) * b = b ^ (E + 5 - P) := by
    nth_rw 2 [← Real.rpow_one b]
    rw [← Real.rpow_add hb]
    congr 1
    ring
  have hcost : C * (b ^ (4 : ℕ) * k) ≤ q / 2 := calc
    _ ≤ C * (b ^ (4 : ℕ) * (2 * b ^ (-P) * q)) := by gcongr
    _ = (2 * C * b ^ (4 - P)) * q := by rw [← h4]; ring
    _ ≤ (1 / 2) * q := mul_le_mul_of_nonneg_right hsmall hq
    _ = _ := by ring
  have h₁ : q ≤ 2 * C * m * h := by linarith only [hsize, hcost]
  have h₂ : (2 * C * b ^ (E + 4 - P)) * m ≤ rate / (4 * C) := calc
    _ ≤ (2 * C * b ^ (E + 4 - P)) * b := by gcongr
    _ = 2 * C * b ^ (E + 5 - P) := by rw [← hE5]; ring
    _ ≤ _ := hsmall'
  have h₃ : C * b ^ (E + 4) * k ≤ (rate / (4 * C)) * (q / m) := calc
    _ ≤ C * b ^ (E + 4) * (2 * b ^ (-P) * q) := by gcongr
    _ = (2 * C * b ^ (E + 4 - P)) * q := by rw [← hE4]; ring
    _ = ((2 * C * b ^ (E + 4 - P)) * m) * (q / m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (div_nonneg hq hm.le)
  have h₄ : (rate / (2 * C)) * (q / m) ≤ rate * h := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left h₁ hrate.le using 1; ring
  have he : rate / (2 * C) = 2 * (rate / (4 * C)) := by ring
  rw [he] at h₄
  linarith only [h₃, h₄]

private theorem footprint_exp_tail {a m q r : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hq : m ^ 2 ≤ q) (hr : 0 ≤ r) (hrq : 1 + r ≤ q) :
    Real.exp (-a * (q / m)) ≤ ((Nat.factorial 8 : ℕ) : ℝ) / a ^ 8 * ((1 + r) ^ 4)⁻¹ := by
  have hs : Real.sqrt (1 + r) ≤ q / m := by
    have hroot : Real.sqrt (1 + r) ≤ Real.sqrt q := Real.sqrt_le_sqrt hrq
    have hmroot : m ≤ Real.sqrt q := by
      rw [← Real.sqrt_sq hm.le]
      exact Real.sqrt_le_sqrt hq
    apply (le_div_iff₀ hm).mpr
    calc
      Real.sqrt (1 + r) * m ≤ Real.sqrt q * Real.sqrt q := by gcongr
      _ = q := Real.mul_self_sqrt (by linarith)
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr ha.le))).trans
  have hpow := Real.pow_div_factorial_le_exp (a * Real.sqrt (1 + r)) (by positivity) 8
  have he : (Real.sqrt (1 + r)) ^ 8 = (1 + r) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, he] at hpow
  rw [neg_mul, Real.exp_neg]
  have hpos : 0 < a ^ 8 * (1 + r) ^ 4 / ((Nat.factorial 8 : ℕ) : ℝ) := by positivity
  convert inv_le_inv₀ (Real.exp_pos _) hpos |>.mpr hpow using 1
  field_simp

private noncomputable def footprintShellTotal : ℝ :=
  ∑' r : ℕ, (((r : ℝ) + 1) ^ 2)⁻¹

private theorem footprintShellTotal_nonneg : 0 ≤ footprintShellTotal :=
  tsum_nonneg fun _ => by positivity

private theorem footprint_ball_sum {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (x : G) :
    ∑ y : G, ((1 + (T.graphDist x y : ℝ)) ^ 4)⁻¹ ≤ 9 * footprintShellTotal := by
  classical
  let d := T.graphDist x
  let R := Finset.univ.image d
  have hs : Summable (fun r : ℕ => (((r : ℝ) + 1) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  rw [← Finset.sum_fiberwise_of_maps_to (t := R)
    (fun y _ => Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
    (fun y => ((1 + (d y : ℝ)) ^ 4)⁻¹)]
  calc
    _ ≤ ∑ r ∈ R, 9 * (((r : ℝ) + 1) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun r _ => ?_
      let S : Finset G := Finset.univ.filter (fun y => d y = r)
      have hsub : S ⊆ Finset.univ.filter (fun y => d y ≤ r) := by
        intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.le⟩
      have hcard : (S.card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 2 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (graphBall_card T x r)
      have hcard' : (S.card : ℝ) ≤ 9 * ((r : ℝ) + 1) ^ 2 := by
        refine hcard.trans ?_
        calc
          _ ≤ (3 * ((r : ℝ) + 1)) ^ 2 := by
            gcongr
            linarith [Nat.cast_nonneg (α := ℝ) r]
          _ = _ := by ring
      calc
        _ = (S.card : ℝ) * ((1 + (r : ℝ)) ^ 4)⁻¹ := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_eq_card_nsmul fun y hy => by rw [(Finset.mem_filter.mp hy).2]
        _ ≤ (9 * ((r : ℝ) + 1) ^ 2) * ((1 + (r : ℝ)) ^ 4)⁻¹ := by gcongr
        _ = _ := by
          rw [add_comm (1 : ℝ) (r : ℝ)]
          have hr : 0 < (r : ℝ) + 1 := by positivity
          field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum R fun _ _ => by positivity) (by norm_num)

private theorem sparse_region_cost {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    {b E C rate P : ℝ} {M l : ℕ} {I : Finset (EdgeOf G)} {x : G}
    (hC : 0 < C) (hrate : 0 < rate) (hb : 0 < b) (hM : 1 ≤ M)
    (hMb : (M : ℝ) ^ 2 ≤ b) (hlb : b ^ (2 : ℕ) ≤ (l : ℝ))
    (hsmall : 2 * C * b ^ (4 - P) ≤ 1 / 2)
    (hsmall' : 2 * C * b ^ (E + 5 - P) ≤ rate / (4 * C))
    (hsp : locSparseAt T I b P l x) {Q : Finset G} (hQ : T.Connected Q)
    (hx : x ∈ Q) {v y : G} (hv : v ∈ Q) (hy : y ∈ Q) (hyfar : l ≤ T.graphDist x y)
    {h k : ℕ} (hk : k ≤ 2 * (locMarksIn T I Q).card)
    (hsize : (Q.card : ℝ) ≤ C * ((M : ℝ) ^ 2 * h + b ^ 4 * k)) :
    Real.exp (-rate * h + C * b ^ (E + 4) * k) ≤
      Real.exp (-(rate / (8 * C)) * (l : ℝ) / (M : ℝ) ^ 2) *
        ((Nat.factorial 8 : ℝ) / (rate / (8 * C)) ^ 8) *
          ((1 + (T.graphDist x v : ℝ)) ^ 4)⁻¹ := by
  have hl : l ≤ Q.card := hyfar.trans (distance_lt_footprint_card T hQ hx hy).le
  have hv' : (1 : ℝ) + T.graphDist x v ≤ Q.card := by
    have hn : 1 + T.graphDist x v ≤ Q.card := by
      have := distance_lt_footprint_card T hQ hx hv
      omega
    exact_mod_cast hn
  have hm : 0 < (M : ℝ) ^ 2 := by exact sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  have hk' : (k : ℝ) ≤ 2 * b ^ (-P) * Q.card := by
    have hk₀ : (k : ℝ) ≤ 2 * (locMarksIn T I Q).card := by exact_mod_cast hk
    calc
      _ ≤ _ := hk₀
      _ ≤ 2 * (b ^ (-P) * Q.card) := by gcongr; exact hsp Q hQ hx hl
      _ = _ := by ring
  have hmain := sparse_exponent hC hrate hb hm hMb (Nat.cast_nonneg _) hk' hsize hsmall hsmall'
  let a := rate / (8 * C)
  have ha : 0 < a := by dsimp [a]; positivity
  have hQm : ((M : ℝ) ^ 2) ^ 2 ≤ Q.card :=
    (pow_le_pow_left₀ hm.le hMb _).trans (hlb.trans (by exact_mod_cast hl))
  have hsplit : -(rate / (4 * C)) * (Q.card / (M : ℝ) ^ 2) ≤
      -a * l / (M : ℝ) ^ 2 + -a * (Q.card / (M : ℝ) ^ 2) := by
    have hlq : (l : ℝ) ≤ Q.card := by exact_mod_cast hl
    have he : rate / (4 * C) = 2 * a := by dsimp [a]; ring
    rw [he, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hm.le
    rw [show 2 * rate / (8 * C) = 2 * a by dsimp [a]; ring]
    linarith only [mul_le_mul_of_nonneg_left hlq ha.le]
  refine (Real.exp_le_exp.mpr (hmain.trans hsplit)).trans ?_
  rw [Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (footprint_exp_tail ha hm hQm (Nat.cast_nonneg _) hv') (Real.exp_pos _).le

theorem LocSparseFootprint.proof : LocSparseFootprint.Stmt := by
  classical
  intro C E C_M ε rate hC hE hCM _ _ hrate P hP
  obtain ⟨b₀, hb₀, hthreshold⟩ := sparse_thresholds hC hCM hrate hE hP
  let a := rate / (8 * C)
  let H : ℝ := (Nat.factorial 8 : ℝ) / a ^ 8
  have ha : 0 < a := by dsimp [a]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨a, C * H * (9 * footprintShellTotal + 1), b₀, ha,
    by positivity [footprintShellTotal_nonneg], hb₀, ?_⟩
  intro G _ _ T b M l hb hM hMb hl I A x hsp pts D hx hD hfar
  have hb1 : 1 ≤ b := hb₀.le.trans hb
  have hm : (M : ℝ) ^ 2 ≤ b :=
    (pow_le_pow_left₀ (Nat.cast_nonneg M) hMb _).trans (hthreshold b hb).1
  have hlb : b ^ (2 : ℕ) ≤ (l : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hb1 (by push_cast; linarith)).trans hl
  have hm' : 1 ≤ ⌈b ^ 2⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  obtain ⟨_, _, hgeometry⟩ := LocRegionGeometry.proof
  have hsep := (hgeometry T I ⌈b ^ 2⌉₊ hm').2.1
  let S : Finset (Finset G) := A.filter (fun r => D r ≠ 0)
  have eqSum : ∑ r ∈ S, D r = ∑ r ∈ A, D r := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ => by split <;> simp_all
  have chooseMark (r : ↥S) :
      ∃ e : EdgeOf G, e.1 ∈ (r : Finset G) ∧
        D r ≤ C * Real.exp (-a * (l : ℝ) / (M : ℝ) ^ 2) * H *
          ((1 + (T.graphDist x e.1 : ℝ)) ^ 4)⁻¹ := by
    have hmem := Finset.mem_filter.mp r.2
    obtain ⟨Q, h, k, hQ, hpts, ⟨e, he, her, heQ, heQ'⟩, hk, hsize, hcost⟩ :=
      hD.2 r hmem.1 hmem.2
    have hy : ∃ y ∈ Q, l ≤ T.graphDist x y := by
      rcases hfar with hfar | ⟨y, hy, hxy⟩
      · exact ⟨e.1, heQ, (hfar e he).trans (min_le_left _ _)⟩
      · exact ⟨y, hpts hy, hxy⟩
    obtain ⟨y, hy, hyl⟩ := hy
    refine ⟨e, her, hcost.trans ?_⟩
    have hedecay := sparse_region_cost T hC hrate (zero_lt_one.trans_le hb1)
      hM hm hlb (hthreshold b hb).2.1 (hthreshold b hb).2.2
      hsp hQ (hpts hx) heQ hy hyl hk hsize
    simpa only [a, H, ← mul_assoc] using mul_le_mul_of_nonneg_left hedecay hC.le
  choose mark hmark hcost using chooseMark
  let point : ↥S → G := fun r => (mark r).1
  have hinj : Function.Injective point := by
    intro r s he
    apply Subtype.ext
    by_contra hrs
    have hh := hsep r (Finset.mem_filter.mp r.2).1 s (Finset.mem_filter.mp s.2).1
      hrs (point r) (hmark r) (point s) (hmark s)
    rw [← he, graphDist_self] at hh
    omega
  let F := C * Real.exp (-a * (l : ℝ) / (M : ℝ) ^ 2) * H
  let w (v : G) := ((1 + (T.graphDist x v : ℝ)) ^ 4)⁻¹
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hsum : ∑ r : ↥S, w (point r) ≤ 9 * footprintShellTotal := by
    rw [← Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
      by dsimp [w]; positivity).trans (footprint_ball_sum T x)
  calc
    ∑ r ∈ A, D r = ∑ r : ↥S, D r := by
      rw [← eqSum, Finset.sum_coe_sort]
    _ ≤ ∑ r : ↥S, F * w (point r) := Finset.sum_le_sum fun r _ => hcost r
    _ ≤ F * (9 * footprintShellTotal + 1) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.trans (le_add_of_nonneg_right zero_le_one)) hF
    _ = _ := by dsimp [F]; ring

end SigmaModel
