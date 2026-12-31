module

public import YMFlow.M3.Proofs.Generator.Lev4

/-!
# l.generator, helper: differences of symbols, linear functions, sums of a divergence-free symbol of the order `-5`
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ} {S S' T T' : Type}

theorem ct_neg (l : ℕ) (x : Dir → ℝ) : ct l (-x) = ct l x := by
  unfold ct Lib.Taylor.phi; rw [smul_neg]; exact ContDiffBump.neg _ _

/-- The weights at two points of a bounded distance. -/
theorem wt_near {p : ℝ} {c : ℕ} {U ℓ : ℝ} (hℓ : 1 / 2 ≤ ℓ) (hU : 0 ≤ U) {x y : Dir → ℝ} (h : ‖x - y‖ ≤ U) :
    (1 + ‖y‖) ^ p * Lg ℓ ‖y‖ ^ c ≤ (1 + U) ^ |p| * (1 + Real.log (1 + U)) ^ c * ((1 + ‖x‖) ^ p * Lg ℓ ‖x‖ ^ c) := by
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have h1 : ‖y‖ ≤ ‖x‖ + U := by
    have := norm_sub_le x (x - y); rw [sub_sub_cancel] at this; linarith
  have h2 : ‖x‖ ≤ ‖y‖ + U := by
    have := norm_add_le (x - y) y; rw [sub_add_cancel] at this; linarith
  have e1 : (1 + ‖y‖) ^ p ≤ (1 + U) ^ |p| * (1 + ‖x‖) ^ p := by
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hp
    · rw [abs_of_nonpos hp]
      have h3 : ((1 + U) * (1 + ‖y‖)) ^ p ≤ (1 + ‖x‖) ^ p :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hp
      rw [Real.mul_rpow (by positivity) (by positivity)] at h3
      calc (1 + ‖y‖) ^ p = (1 + U) ^ (-p) * ((1 + U) ^ p * (1 + ‖y‖) ^ p) := by
            rw [← mul_assoc, ← Real.rpow_add (by positivity)]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h0 := one_le_Lg hℓ hx
  have h0' := one_le_Lg hℓ hy
  have hlog : 0 ≤ Real.log (1 + U) := Real.log_nonneg (by linarith)
  have e2 : Lg ℓ ‖y‖ ≤ (1 + Real.log (1 + U)) * Lg ℓ ‖x‖ := by
    have h3 : Real.log (2 + ‖y‖) ≤ Real.log (1 + U) + Real.log (2 + ‖x‖) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    unfold Lg at h0 ⊢; nlinarith
  calc (1 + ‖y‖) ^ p * Lg ℓ ‖y‖ ^ c
      ≤ ((1 + U) ^ |p| * (1 + ‖x‖) ^ p) * ((1 + Real.log (1 + U)) * Lg ℓ ‖x‖) ^ c :=
        mul_le_mul e1 (pow_le_pow_left₀ (by linarith) e2 c) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

section Diff

variable {ι : Type} {ℓ : ι → ℝ} {e : ℝ} {c : ℕ} {f : ι → (Dir → ℝ) → ℝ}

/-- The differences of a symbol have the order one less. -/
theorem Sym.diff (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ e c f) (u : Dir → ℝ) :
    Sym ℓ (e - 1) c (fun i x => f i (x - u) - f i x) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  have hsm : ∀ i, ContDiff ℝ ∞ fun x => f i (x - u) := fun i => (h.smooth i).comp (contDiff_id.sub contDiff_const)
  refine ⟨fun i => (hsm i).sub (h.smooth i),
    fun q => K (q + 1) * ((1 + ‖u‖) ^ |e - (q + 1 : ℕ)| * (1 + Real.log (1 + ‖u‖)) ^ c) * ‖u‖, fun q => ?_, fun i q x => ?_⟩
  · have := hK (q + 1)
    have hlog : 0 ≤ Real.log (1 + ‖u‖) := Real.log_nonneg (by linarith [norm_nonneg u])
    positivity
  have e1 : iteratedFDeriv ℝ q (fun x => f i (x - u) - f i x) x =
      iteratedFDeriv ℝ q (f i) (x - u) - iteratedFDeriv ℝ q (f i) x := by
    rw [fun_iteratedFDeriv_sub_apply ((hsm i).of_le (by exact_mod_cast le_top)).contDiffAt
      ((h.smooth i).of_le (by exact_mod_cast le_top)).contDiffAt, iteratedFDeriv_comp_sub]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ q (f i)) :=
    (h.smooth i).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top q)
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ q (f i))
    (s := Metric.closedBall x ‖u‖) (C := K (q + 1) * ((1 + ‖u‖) ^ |e - (q + 1 : ℕ)| * (1 + Real.log (1 + ‖u‖)) ^ c *
      ((1 + ‖x‖) ^ (e - (q + 1 : ℕ)) * Lg (ℓ i) ‖x‖ ^ c))) (fun z _ => hd z) (fun z hz => ?_) (convex_closedBall _ _)
    (Metric.mem_closedBall_self (norm_nonneg u)) (show x - u ∈ _ by simp)
  · rw [e1]
    refine key.trans (le_of_eq ?_)
    rw [sub_sub_cancel_left, norm_neg, show e - 1 - (q : ℝ) = e - ((q + 1 : ℕ) : ℝ) by push_cast; ring]
    ring
  · rw [norm_fderiv_iteratedFDeriv]
    refine (hb i (q + 1) z).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (wt_near (hℓ i) (norm_nonneg u) ?_) (hK _)
    rw [← dist_eq_norm, dist_comm]; exact Metric.mem_closedBall.1 hz

/-- A linear function is a symbol of the order one. -/
theorem Sym.lin (ℓ : ι → ℝ) (A : (Dir → ℝ) →L[ℝ] ℝ) : Sym ℓ 1 0 (fun _ : ι => fun x => A x) := by
  refine ⟨fun _ => A.contDiff, fun _ => ‖A‖, fun _ => norm_nonneg _, fun i q x => ?_⟩
  have hx := norm_nonneg x
  rw [pow_zero, mul_one]
  rcases q with _ | _ | q
  · rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one]
    exact (A.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  · rw [zero_add, norm_iteratedFDeriv_one, A.fderiv]; simp
  · have e1 : iteratedFDeriv ℝ (q + 2) (fun x => A x) x = 0 := by
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv (n := q + 1)]
      have : fderiv ℝ (fun x => A x) = fun _ => A := funext fun x => A.fderiv
      rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q), Pi.zero_apply, norm_zero]
    rw [show q + 1 + 1 = q + 2 from rfl, e1, norm_zero]; positivity

end Diff

/-! ## The difference of a truncated kernel -/

/-- The differences of the truncated family. -/
def dtf (f : Fam N T T') (u : Pt ℤ) (L : ℕ) : Fam N T T' := fun τ τ' α β x => tf f L τ τ' α β (x - ptR u) - tf f L τ τ' α β x

theorem kk_dtf (a : Lbl S T) (a' : Lbl S' T') (f : Fam N T T') (u : Pt ℤ) (L : ℕ) (s : S) (s' : S') :
    kk a a' (tf f L) s (a'.sh u s') - kk a a' (tf f L) s s' = kk a a' (dtf f u L) s s' := by
  funext α β
  show tf f L _ _ α β (a.pos s - a'.pos (a'.sh u s')) - tf f L _ _ α β (a.pos s - a'.pos s') = _
  rw [a'.pos_sh, a'.ty_sh, ← sub_sub]; rfl

theorem dtf_tf (f : Fam N T T') {u : Pt ℤ} (hu : ‖ptR u‖ ≤ 1) (L : ℕ) (τ : T) (τ' : T') (α β : LieIdx N) (x : Dir → ℝ) :
    dtf f u L τ τ' α β x = ct (L + 2) x * dtf f u L τ τ' α β x := by
  by_cases hx : ‖x‖ ≤ 2 ^ (L + 2)
  · rw [ct_one hx, one_mul]
  · have hl := one_le_two_pow' L
    rw [pow_add] at hx
    have h1 : ‖x‖ ≤ ‖x - ptR u‖ + ‖ptR u‖ := by simpa using norm_add_le (x - ptR u) (ptR u)
    have : dtf f u L τ τ' α β x = 0 := by
      unfold dtf tf
      rw [ct_zero (by linarith), ct_zero (by linarith), zero_mul, zero_mul, sub_zero]
    rw [this, mul_zero]

theorem l1c_dtf [Fintype T] (a : Lbl S T) (a' : Lbl S' T') {ℓ e : ℝ} {c : ℕ} {f : Fam N T T'} (hℓ : 1 / 2 ≤ ℓ)
    (h : Fs ℓ e c f) (he : -3 ≤ e) {δ : ℝ} (hδ : 0 < δ) {u : Pt ℤ} (hu : ‖ptR u‖ ≤ 1) :
    L1c (e + 3 + δ) fun L => kk a a' (dtf f u L) := by
  let f' : Fam N (ℕ × T) T' := fun p => dtf f u p.1 p.2
  have hf' : Fs ℓ (e - 1) c f' := by
    have h1 := ((h.cutoff (sym_ct fun _ => ℓ)).diff (fun _ => hℓ) (ptR u)).comp
      fun p : (ℕ × T) × T' × LieIdx N × LieIdx N => ((p.1.2, p.2), p.1.1)
    exact h1
  obtain ⟨K, hK, hb⟩ := box_tr hℓ hf' (by linarith) hδ
  refine ⟨Fintype.card T * (K * 4 ^ (e + 3 + δ)), by positivity, fun L s' α β => ?_⟩
  obtain ⟨h1, h2⟩ := sum_lbl (u := fun s => |kk a a' (dtf f u L) s s' α β|) a f' (L + 2) (a'.eq s').1 1 (fun t => (L, t))
    (fun _ => a'.ty s') α β (fun t => a.off t - a'.off (a'.ty s')) (fun t => off_sub a a' _ _) fun z t => by
      show |dtf f u L (a.ty _) (a'.ty s') α β (a.pos _ - a'.pos s')| = _
      rw [a.ty_mk, a.pos_mk, dtf_tf f hu]
      have e0 : ptR ((a'.eq s').1 + ((1 : ℤˣ) : ℤ) • z) + a.off t - a'.pos s' = ptR z + (a.off t - a'.off (a'.ty s')) := by
        unfold Lbl.pos
        funext i
        simp [ptR, Lbl.ty]
        ring
      rw [e0]; rfl
  refine ⟨h1, ?_⟩
  rw [h2]
  refine (Finset.sum_le_sum fun t _ => hb (L + 2) _ _ α β _ (off_sub a a' _ _)).trans (le_of_eq ?_)
  have e2 : ((2 : ℝ) ^ (L + 2)) ^ (e - 1 + 4 + δ) = 4 ^ (e + 3 + δ) * ((2 : ℝ) ^ L) ^ (e + 3 + δ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), pow_add, show e - 1 + 4 + δ = e + 3 + δ by ring]
    congr 1; ring
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e2]; ring

/-! ## The sums of a divergence-free symbol -/

section ZeroSum

variable {ι : Type} {ℓ : ι → ℝ} {c : ℕ} {h : ι → Dir → (Dir → ℝ) → ℝ}

/-- Half of the unit vector. -/
def hf (k : Dir) : Dir → ℝ := (1 / 2 : ℝ) • Pi.single k 1

theorem norm_hf (k : Dir) : ‖hf k‖ = 1 / 2 := by
  rw [hf, norm_smul, norm_unit, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]

theorem hf_add (k : Dir) : hf k + hf k = Pi.single k 1 := by
  unfold hf; rw [← add_smul]; norm_num

/-- The test function `x_k` in the box. -/
def tst (l : ℕ) (k : Dir) (x : Dir → ℝ) : ℝ := ct l x * x k

theorem tst_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ l (k j : Dir) x, |tst l k (x - Pi.single j 1) - tst l k x| ≤ K := by
  have h0 : ∀ k : Dir, Sym (fun _ : Unit × ℕ => (1 / 2 : ℝ)) 1 0 (fun p => tst p.2 k) := fun k => by
    have h1 := (Sym.lin (ι := Unit) (fun _ => (1 / 2 : ℝ))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) k)).cutoff (sym_ct fun _ => (1 / 2 : ℝ))
    exact h1
  choose K hK hb using fun p : Dir × Dir => ((h0 p.1).diff (fun _ => le_rfl) (Pi.single p.2 1)).abs_le
  refine ⟨∑ p, K p, Finset.sum_nonneg fun p _ => hK p, fun l k j x => ?_⟩
  have h2 := hb (k, j) ((), l) x
  rw [sub_self, Real.rpow_zero, mul_one, pow_zero, mul_one] at h2
  exact h2.trans (Finset.single_le_sum (f := K) (fun p _ => hK p) (Finset.mem_univ (k, j)))

/-- The remainder in the summation by parts. -/
def rst (l : ℕ) (k j : Dir) (u : Pt ℤ) : ℝ :=
  tst l k (ptR u - Pi.single j 1) - tst l k (ptR u) + if j = k then ct l (ptR u - hf k) else 0

theorem rst_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ l (k j : Dir) (u : Pt ℤ), |rst l k j u| ≤ K * ((2 : ℝ) ^ l)⁻¹ * (1 + ‖ptR u - hf j‖) := by
  obtain ⟨K, hK, hb⟩ := tst_bd
  refine ⟨2 * (K + 1), by positivity, fun l k j u => ?_⟩
  have hl := two_pow_pos' l
  have hl1 := one_le_two_pow' l
  have hn := norm_nonneg (ptR u - hf j)
  by_cases hu : ‖ptR u‖ + 1 ≤ 2 ^ l
  · have h1 : ‖ptR u - Pi.single j 1‖ ≤ 2 ^ l := (norm_sub_le _ _).trans (by rw [norm_unit]; exact hu)
    have h2 : ‖ptR u - hf k‖ ≤ 2 ^ l := (norm_sub_le _ _).trans (by rw [norm_hf]; linarith)
    have : rst l k j u = 0 := by
      unfold rst tst
      rw [ct_one h1, ct_one (by linarith : ‖ptR u‖ ≤ 2 ^ l), ct_one h2, one_mul, one_mul, Pi.sub_apply]
      by_cases hj : j = k
      · subst hj; rw [if_pos rfl, Pi.single_eq_same]; ring
      · rw [if_neg hj, Pi.single_eq_of_ne (Ne.symm hj)]; ring
    rw [this, abs_zero]; positivity
  · have h1 : |rst l k j u| ≤ K + 1 := by
      refine (abs_add_le _ _).trans (add_le_add (hb l k j _) ?_)
      split_ifs
      · exact abs_ct_le _ _
      · rw [abs_zero]; exact zero_le_one
    have h2 : ‖ptR u‖ ≤ ‖ptR u - hf j‖ + ‖hf j‖ := by simpa using norm_add_le (ptR u - hf j) (hf j)
    rw [norm_hf] at h2
    have h3 : (2 : ℝ) ^ l ≤ 2 * (1 + ‖ptR u - hf j‖) := by linarith
    refine h1.trans ?_
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hl]
    nlinarith

/-- The summation by parts. -/
theorem by_parts {g : Dir → (Dir → ℝ) → ℝ}
    (hz : ∀ u : Pt ℤ, ∑ j, (g j (ptR u + hf j) - g j (ptR u - hf j)) = 0) (l : ℕ) (k : Dir) :
    ∑ u ∈ Bx l, ct l (ptR u - hf k) * g k (ptR u - hf k) = ∑ j, ∑ u ∈ Bx l, rst l k j u * g j (ptR u - hf j) := by
  have h1 : ∀ w : Dir → ℝ, ‖w‖ ≤ 1 → ∀ u ∉ Bx l, ct l (ptR u + w) = 0 := fun w hw u hu =>
    ct_zero (le_of_not_ge fun h => hu (mem_Bx_of hw h))
  have h1' : ∀ u ∉ Bx l, tst l k (ptR u) = 0 := fun u hu => by
    have := h1 0 (by rw [norm_zero]; exact zero_le_one) u hu
    rw [add_zero] at this; rw [tst, this, zero_mul]
  have h1'' : ∀ j, ∀ u ∉ Bx l, tst l k (ptR u - Pi.single j 1) = 0 := fun j u hu => by
    have := h1 (-Pi.single j 1) (by rw [norm_neg, norm_unit]) u hu
    rw [← sub_eq_add_neg] at this; rw [tst, this, zero_mul]
  have h1c : ∀ u ∉ Bx l, ct l (ptR u - hf k) = 0 := fun u hu => by
    have := h1 (-hf k) (by rw [norm_neg, norm_hf]; norm_num) u hu
    rwa [← sub_eq_add_neg] at this
  -- the two sums of the test function
  have hs1 : ∀ j, Summable fun u : Pt ℤ => tst l k (ptR u) * g j (ptR u + hf j) := fun j =>
    summable_of_ne_finset_zero (s := Bx l) fun u hu => by rw [h1' u hu, zero_mul]
  have hs2 : ∀ j, Summable fun u : Pt ℤ => tst l k (ptR u) * g j (ptR u - hf j) := fun j =>
    summable_of_ne_finset_zero (s := Bx l) fun u hu => by rw [h1' u hu, zero_mul]
  have e1 : ∀ j, ∑' u : Pt ℤ, tst l k (ptR u) * g j (ptR u + hf j) =
      ∑ u ∈ Bx l, tst l k (ptR u - Pi.single j 1) * g j (ptR u - hf j) := fun j => by
    rw [← (Equiv.subRight (unit j : Pt ℤ)).tsum_eq]
    refine (tsum_congr fun u => ?_).trans (tsum_eq_sum fun u hu => by rw [h1'' j u hu, zero_mul])
    have : ptR ((Equiv.subRight (unit j : Pt ℤ)) u) = ptR u - Pi.single j 1 := by
      rw [← ptR_unit]; exact ptR_sub' u (unit j)
    rw [this, ← hf_add j]
    congr 2; abel
  have e2 : ∀ j, ∑' u : Pt ℤ, tst l k (ptR u) * g j (ptR u - hf j) = ∑ u ∈ Bx l, tst l k (ptR u) * g j (ptR u - hf j) :=
    fun j => tsum_eq_sum fun u hu => by rw [h1' u hu, zero_mul]
  have e3 : ∑ j, (∑ u ∈ Bx l, tst l k (ptR u - Pi.single j 1) * g j (ptR u - hf j) -
      ∑ u ∈ Bx l, tst l k (ptR u) * g j (ptR u - hf j)) = 0 := by
    simp only [← e1, ← e2]
    rw [← Finset.sum_congr rfl fun j _ => (hs1 j).tsum_sub (hs2 j),
      ← Summable.tsum_finsetSum fun j _ => (hs1 j).sub (hs2 j)]
    refine (tsum_congr fun u => ?_).trans tsum_zero
    rw [← mul_zero (tst l k (ptR u)), ← hz u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
  have e4 : ∀ j, ∑ u ∈ Bx l, rst l k j u * g j (ptR u - hf j) =
      (∑ u ∈ Bx l, tst l k (ptR u - Pi.single j 1) * g j (ptR u - hf j) -
        ∑ u ∈ Bx l, tst l k (ptR u) * g j (ptR u - hf j)) +
      if j = k then ∑ u ∈ Bx l, ct l (ptR u - hf k) * g k (ptR u - hf k) else 0 := fun j => by
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [rst, if_pos rfl]; ring
    · rw [if_neg hj, add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [rst, if_neg hj]; ring
  rw [Finset.sum_congr rfl fun j _ => e4 j, Finset.sum_add_distrib, e3, zero_add, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]

/-- The sums of a divergence-free symbol of the order `-5` are small. -/
theorem zero_sum (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (hh : Sym (fun p : ι × Dir => ℓ p.1) (-5) c (fun p => h p.1 p.2))
    (hz : ∀ i (u : Pt ℤ), ∑ j, (h i j (ptR u + hf j) - h i j (ptR u - hf j)) = 0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i k l,
      |∑ u ∈ Bx l, ct l (ptR u - hf k) * h i k (ptR u - hf k)| ≤ K * ((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ (c + 1) := by
  obtain ⟨K, hK, hb⟩ := hh.box_abs (fun p : ι × Dir => hℓ p.1) 1 (by norm_num)
  obtain ⟨K', hK', hb'⟩ := rst_bd
  refine ⟨Fintype.card Dir * (K' * K), by positivity, fun i k l => ?_⟩
  have hl := two_pow_pos' l
  have h1 : ∀ j, ∑ u ∈ Bx l, (1 + ‖ptR u - hf j‖) * |h i j (ptR u - hf j)| ≤ K * Lg (ℓ i) (2 ^ l) ^ (c + 1) := fun j => by
    have := hb (i, j) (-hf j) l (by rw [norm_neg, norm_hf]; norm_num)
    simp only [pow_one, ← sub_eq_add_neg] at this
    rwa [show (-5 : ℝ) + (1 : ℕ) + 4 = 0 by norm_num, Real.rpow_zero, mul_one] at this
  rw [by_parts (hz i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => K' * ((2 : ℝ) ^ l)⁻¹ * (K * Lg (ℓ i) (2 ^ l) ^ (c + 1))) fun j _ => ?_).trans (le_of_eq ?_))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 j) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb' l k j u) (abs_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ZeroSum

end YMFlow.M3.Proofs.Generator
