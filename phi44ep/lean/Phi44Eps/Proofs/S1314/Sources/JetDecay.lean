module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Proofs.S1314.Sources.Interpolate
import Phi44Eps.Proofs.S9.Transfer.ValueBound
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The decay of the derivatives of every order

Paper `paper/phi44eps.tex`, lines 5160–5165: "converge absolutely". Let all norms `[T]_{n,R}`, `n ≥ 1`, be finite. By (e.src.point) a derivative of order `n` with `j` directions at the site `y` and the others at fixed sites grows at most like
`|y|^{40 n}`, and the derivatives of the orders two and three with the directions `δ_x, δ_y` and `δ_x, δ_y, δ_z` decay. By the interpolation of `PowerBound.chain` the derivatives of every order `n + 1`, `n + 2` with `n` fixed directions and the
directions `δ_y`, `δ_y, δ_z` decay like powers of `|y|`, `|z|`.
-/

public section

open Set
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

/-- The value of the derivative of a function of the source at the functions `δ_x`, for `x` in a list. -/
@[expose] noncomputable def listValue (T : SourceJet) (h : Field) (l : List Site) : ℝ := T l.length h (deltas l.get)

theorem listValue_ofFn (T : SourceJet) (h : Field) {n : ℕ} (x : Fin n → Site) : listValue T h (List.ofFn x) = T n h (deltas x) := by
  have key {m : ℕ} (e : m = n) (y : Fin m → Site) (hy : ∀ i, y i = x (Fin.cast e i)) : T m h (deltas y) = T n h (deltas x) := by
    subst e
    exact congrArg _ (congrArg _ (funext hy))
  exact key (List.length_ofFn) _ fun i => List.get_ofFn x i

private theorem exists_perm {n : ℕ} {x y : Fin n → Site} (h : (List.ofFn x).Perm (List.ofFn y)) : ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  let f (z : Fin n → Site) : Fin n → ℕ := fun i => Encodable.encode (z i)
  have h1 : (List.ofFn (f x ∘ Tuple.sort (f x))).Perm (List.ofFn (f y ∘ Tuple.sort (f y))) := by
    refine ((Tuple.sort (f x)).ofFn_comp_perm (f x)).trans (List.Perm.trans ?_ ((Tuple.sort (f y)).ofFn_comp_perm (f y)).symm)
    have h2 := h.map Encodable.encode
    rwa [List.map_ofFn, List.map_ofFn] at h2
  have h2 := List.ofFn_injective (h1.eq_of_pairwise' (Tuple.monotone_sort (f x)).sortedLE_ofFn.pairwise (Tuple.monotone_sort (f y)).sortedLE_ofFn.pairwise)
  refine ⟨(Tuple.sort (f x)).symm.trans (Tuple.sort (f y)), funext fun i => ?_⟩
  have h3 := congrFun h2 ((Tuple.sort (f x)).symm i)
  simp only [Function.comp, Equiv.apply_symm_apply] at h3
  exact Encodable.encode_injective h3

variable {T : SourceJet}

theorem listValue_perm (hT : IsSourceJet T) {h : Field} (hh : IsSource h) {l l' : List Site} (hl : l ≠ []) (hp : l.Perm l') : listValue T h l = listValue T h l' := by
  obtain ⟨n, x, rfl⟩ : ∃ (n : ℕ) (x : Fin n → Site), l = List.ofFn x := ⟨l.length, l.get, (List.ofFn_get l).symm⟩
  have hlen : l'.length = n := by rw [← hp.length_eq, List.length_ofFn]
  subst hlen
  have hn : 1 ≤ l'.length := by
    by_contra h0
    have h1 : l' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1
    exact hl hp.eq_nil
  have h2 := exists_perm (x := x) (y := l'.get) (by rw [List.ofFn_get]; exact hp)
  obtain ⟨σ, hσ⟩ := h2
  rw [listValue_ofFn, hσ]
  exact hT.symm _ hn h hh (deltas l'.get) (fun i => Set.toFinite _ |>.subset Pi.support_single_subset) σ

/-- The derivative in the direction `δ_u`. -/
theorem hasDerivAt_listValue (hT : IsSourceJet T) {h : Field} (hh : IsSource h) {l : List Site} (hl : l ≠ []) (u : Site) :
    HasDerivAt (fun t : ℝ => listValue T (h + t • (Pi.single u 1 : Field)) l) (listValue T h (u :: l)) 0 := by
  obtain ⟨n, x, rfl⟩ : ∃ (n : ℕ) (x : Fin n → Site), l = List.ofFn x := ⟨l.length, l.get, (List.ofFn_get l).symm⟩
  have hn : 1 ≤ n := by
    by_contra h0
    obtain rfl : n = 0 := by omega
    exact hl (List.ofFn_zero)
  have h1 := hT.deriv n hn h hh (deltas x) (fun i => (Set.finite_singleton _).subset Pi.support_single_subset) (Pi.single u 1) ((Set.finite_singleton _).subset Pi.support_single_subset)
  have h2 : (Fin.snoc (α := fun _ => Field) (deltas x) (Pi.single u 1) : Fin (n + 1) → Field) = deltas (Fin.snoc (α := fun _ => Site) x u) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [deltas]
    · simp [deltas]
  have h3 : List.ofFn (Fin.snoc (α := fun _ => Site) x u) = List.ofFn x ++ [u] := by
    rw [List.ofFn_succ_last]
    simp
  simp only [listValue_ofFn]
  refine h1.congr_deriv ?_
  rw [h2, ← listValue_ofFn T h, h3]
  exact listValue_perm hT hh (by simp) (List.perm_append_singleton _ _)

/-! ### The bounds by the norms -/

variable {ε R : ℝ}

/-- The polynomial bound: the points are at most `K P` away from the origin. -/
private theorem exists_crude (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 1 ≤ R) (hT : IsSourceJet T) (hfin : ∀ n, 1 ≤ n → jetNorm ε R T n < ⊤) {n : ℕ} (hn : 1 ≤ n) (K : ℝ) (x₀ : Site) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, GrowsBy A h → ∀ l : List Site, l.length = n → x₀ ∈ l → ∀ P : ℝ, 1 ≤ P → (∀ z ∈ l, siteWeight z ≤ K * P) → |listValue T h l| ≤ C * P ^ (40 * n) := by
  obtain ⟨C, hC, h1⟩ := exists_value_bound hε hR hn (jetNorm ε R T n).toReal
  have hw0 := siteWeight_pos x₀
  refine ⟨C * A ^ (40 * n) * (siteWeight x₀ * (1 + 2 * |K|)) ^ (40 * n), by positivity, fun h hh l hl hx P hP hz => ?_⟩
  subst hl
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hx
  have h2 := h1 R ⟨hR, le_rfl⟩ T (fun h hh => hT.linear _ hn h hh) (ENNReal.ofReal_toReal (hfin _ hn).ne).ge A hA h hh l.get i
  rw [hi] at h2
  have hD : 0 ≤ siteDiam l.get := Metric.diam_nonneg
  have hD1 : siteDiam l.get ≤ 2 * (|K| * P) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have h3 (i : Fin l.length) : ‖siteToSpace (l.get i)‖ ≤ |K| * P := by
      have h4 := hz _ (List.get_mem l i)
      rw [siteWeight, siteNorm] at h4
      have h5 := mul_le_mul_of_nonneg_right (le_abs_self K) (zero_le_one.trans hP)
      linarith
    exact (dist_le_norm_add_norm _ _).trans (by linarith [h3 i, h3 j])
  have h3 : siteWeight x₀ * (1 + siteDiam l.get) ≤ siteWeight x₀ * (1 + 2 * |K|) * P := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    linarith
  have h4 : ((1 + siteDiam l.get) ^ 400)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  refine h2.trans ?_
  rw [mul_assoc (C * A ^ _), ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_of_le_one_right (by positivity) h4).trans (pow_le_pow_left₀ (by positivity) h3 _)

/-- The decay for the orders at most three. -/
private theorem exists_decay (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 1 ≤ R) (hT : IsSourceJet T) (hfin : ∀ n, 1 ≤ n → jetNorm ε R T n < ⊤) {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) (x₀ : Site) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, GrowsBy A h → ∀ l : List Site, l.length = n → x₀ ∈ l → ∃ D : ℝ, 1 ≤ D ∧ (∀ z ∈ l, siteWeight z ≤ siteWeight x₀ * D) ∧ |listValue T h l| ≤ C * (D ^ 280)⁻¹ := by
  obtain ⟨C, hC, h1⟩ := exists_value_bound hε hR hn (jetNorm ε R T n).toReal
  have hw0 := siteWeight_pos x₀
  refine ⟨C * A ^ (40 * n) * siteWeight x₀ ^ (40 * n), by positivity, fun h hh l hl hx => ?_⟩
  subst hl
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hx
  have h2 := h1 R ⟨hR, le_rfl⟩ T (fun h hh => hT.linear _ hn h hh) (ENNReal.ofReal_toReal (hfin _ hn).ne).ge A hA h hh l.get i
  rw [hi] at h2
  have hD : 0 ≤ siteDiam l.get := Metric.diam_nonneg
  refine ⟨1 + siteDiam l.get, by linarith, fun z hz => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hz
    rw [← hi]
    exact weight_le_diam l.get i j
  · refine h2.trans ?_
    rw [mul_pow, mul_assoc (siteWeight x₀ ^ _), ← mul_assoc (C * A ^ _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hD1 : 1 ≤ 1 + siteDiam l.get := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hD1 (by omega)

/-! ### Interpolation -/

section

variable (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 1 ≤ R) (hT : IsSourceJet T) (hfin : ∀ n, 1 ≤ n → jetNorm ε R T n < ⊤)

private theorem exists_weight_bound (l : List Site) : ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ l, siteWeight z ≤ K := by
  induction l with
  | nil => exact ⟨1, le_rfl, fun z hz => by simp at hz⟩
  | cons a l ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨max K (siteWeight a), hK.trans (le_max_left _ _), fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact le_max_right _ _
    · exact (h z hz).trans (le_max_left _ _)

include hε hR hT hfin

/-- The polynomial bound as a `PowerBound`. -/
private theorem powerBound_crude {Y : Type*} {N : Y → ℝ} (hN : ∀ y, 1 ≤ N y) (f : Y → List Site) {n : ℕ} (hn : ∀ y, (f y).length = n) (hf : ∀ y, ∀ z ∈ f y, siteWeight z ≤ N y) {l : List Site} (hl : l ≠ []) :
    PowerBound N (fun y h => listValue T h (f y ++ l)) (40 * n + 40 * l.length) := fun A hA => by
  obtain ⟨K, hK, h1⟩ := exists_weight_bound l
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil l hl
  have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
  obtain ⟨C, hC, h2⟩ := exists_crude hε hR hT hfin (n := n + l.length) (by omega) K x₀ hA
  refine ⟨C, hC, fun y h hh => (h2 h hh _ (by rw [List.length_append, hn]) (List.mem_append_right _ hx₀) (N y) (hN y) fun z hz => ?_).trans_eq ?_⟩
  · rcases List.mem_append.1 hz with hz | hz
    · exact (hf y z hz).trans (le_mul_of_one_le_left (zero_le_one.trans (hN y)) hK)
    · exact (h1 z hz).trans (le_mul_of_one_le_right (zero_le_one.trans hK) (hN y))
  · rw [← Real.rpow_natCast]
    congr 2
    push_cast
    ring

omit hε hR hfin in
private theorem derivAlong_replicate {Y : Type*} (u : Y → Site) {f : Y → List Site} (hf : ∀ y, f y ≠ []) (j : ℕ) :
    DerivAlong u (fun y h => listValue T h (List.replicate j (u y) ++ f y)) fun y h => listValue T h (List.replicate (j + 1) (u y) ++ f y) :=
  fun y _ hh => hasDerivAt_listValue hT hh (by simp [hf y]) (u y)

/-- One far site: the power of the growth does not depend on the number of the other sites. -/
private theorem powerBound_one {l : List Site} (hl : l ≠ []) : PowerBound siteWeight (fun y h => listValue T h (y :: l)) 41 := by
  refine PowerBound.chain (u := id) (s := 40) (a := 0) (M := 40 * l.length) one_le_weight (by norm_num) (Φ := fun j y h => listValue T h (List.replicate j y ++ l)) (derivAlong_replicate hT id fun _ => hl) ?_ (fun j => ?_) (by norm_num)
  · intro A hA
    obtain ⟨C, hC, h1⟩ := powerBound_crude (Y := Unit) (N := fun _ => 1) hε hR hT hfin (fun _ => le_rfl) (fun _ => []) (n := 0) (fun _ => rfl) (fun _ z hz => by simp at hz) hl A hA
    refine ⟨C, hC, fun y h hh => ?_⟩
    simpa using h1 () h hh
  · refine powerBound_crude hε hR hT hfin one_le_weight (fun y => List.replicate j y) (fun y => List.length_replicate) (fun y z hz => ?_) hl
    rw [List.eq_of_mem_replicate hz]

omit hε hR hT hfin in
private theorem one_le_pair (p : Site × Site) : 1 ≤ siteWeight p.1 * siteWeight p.2 := one_le_mul_of_one_le_of_one_le (one_le_weight _) (one_le_weight _)

/-- Two far sites. -/
private theorem powerBound_two {l : List Site} (hl : l ≠ []) : PowerBound (fun p : Site × Site => siteWeight p.1 * siteWeight p.2) (fun p h => listValue T h ([p.1, p.2] ++ l)) 82 := by
  have hw1 (p : Site × Site) : siteWeight p.1 ≤ siteWeight p.1 * siteWeight p.2 := le_mul_of_one_le_right (siteWeight_pos _).le (one_le_weight _)
  have hw2 (p : Site × Site) : siteWeight p.2 ≤ siteWeight p.1 * siteWeight p.2 := le_mul_of_one_le_left (siteWeight_pos _).le (one_le_weight _)
  refine PowerBound.chain (u := Prod.fst) (s := 40) (a := 41) (M := 40 + 40 * l.length) one_le_pair (by norm_num) (Φ := fun j p h => listValue T h (List.replicate j p.1 ++ p.2 :: l)) (derivAlong_replicate hT Prod.fst fun _ => List.cons_ne_nil _ _) ?_ (fun j => ?_) (by norm_num)
  · intro A hA
    obtain ⟨C, hC, h1⟩ := powerBound_one hε hR hT hfin hl A hA
    exact ⟨C, hC, fun p h hh => (h1 p.2 h hh).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (siteWeight_pos _).le (hw2 p) (by norm_num)) hC)⟩
  · have h1 := powerBound_crude hε hR hT hfin one_le_pair (fun p => List.replicate j p.1 ++ [p.2]) (n := j + 1) (fun p => by simp) (fun p z hz => ?_) hl
    · refine (PowerBound.mono one_le_pair h1 (by push_cast; linarith)).congr fun p h => ?_
      rw [List.append_assoc]
      rfl
    · rcases List.mem_append.1 hz with hz | hz
      · rw [List.eq_of_mem_replicate hz]
        exact hw1 p
      · rw [List.mem_singleton.1 hz]
        exact hw2 p

omit hε hR hfin in
/-- With an upper bound for every number of fixed sites, the decay for one fixed site gives that for every number. -/
private theorem powerBound_all {Y : Type*} {N : Y → ℝ} (hN : ∀ y, 1 ≤ N y) {f : Y → List Site} {a M : ℝ} (hM : ∀ l, l ≠ [] → PowerBound N (fun y h => listValue T h (f y ++ l)) M) (ha : ∀ x, PowerBound N (fun y h => listValue T h (f y ++ [x])) a) {l : List Site} (hl : l ≠ []) :
    ∀ {e : ℝ}, a < e → PowerBound N (fun y h => listValue T h (f y ++ l)) e := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    intro e he
    by_cases h0 : l = []
    · subst h0
      exact (ha x).mono hN he.le
    · have hne (y : Y) : f y ++ l ≠ [] := by simp [h0]
      have h1 := PowerBound.chain (u := fun _ => x) (s := 0) (a := (a + e) / 2) (M := M) (e := e) hN le_rfl (Φ := fun j y h => listValue T h (List.replicate j x ++ (f y ++ l))) (derivAlong_replicate hT (fun _ => x) hne) (ih h0 (by linarith)) (fun j => ?_) (by linarith)
      · refine h1.congr_source fun y h hh => ?_
        exact listValue_perm hT hh (by simp) (List.perm_middle (l₁ := f y) (l₂ := l) (a := x)).symm
      · rw [zero_mul, zero_add]
        refine (hM (List.replicate j x ++ l) (by simp [h0])).congr_source fun y h hh => ?_
        refine listValue_perm hT hh (by simp [h0]) ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right l

omit hε hR hT hfin in
private theorem inv_le_of_le {x y w : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ w * x) : x⁻¹ ≤ w * y⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ hy, inv_mul_le_iff₀ hx, mul_comm]
  exact h

/-- **The decay in one direction**, for every number of fixed directions. -/
theorem decay_one {l : List Site} (hl : l ≠ []) : PowerBound siteWeight (fun y h => listValue T h (y :: l)) (-270) := by
  refine powerBound_all hT one_le_weight (f := fun y => [y]) (a := -280) (M := 41) (fun l hl => powerBound_one hε hR hT hfin hl) (fun x A hA => ?_) hl (by norm_num)
  obtain ⟨C, hC, h1⟩ := exists_decay hε hR hT hfin (n := 2) (by norm_num) (by norm_num) x hA
  have hw := siteWeight_pos x
  refine ⟨C * siteWeight x ^ 280, by positivity, fun y h hh => ?_⟩
  obtain ⟨D, hD, h2, h3⟩ := h1 h hh [y, x] rfl (by simp)
  refine h3.trans ?_
  have hy := siteWeight_pos y
  have h4 := pow_le_pow_left₀ hy.le (h2 y (by simp)) 280
  rw [mul_pow] at h4
  have e : siteWeight y ^ (-280 : ℝ) = (siteWeight y ^ 280)⁻¹ := by
    rw [Real.rpow_neg hy.le]
    norm_cast
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact inv_le_of_le (by positivity) (by positivity) h4

/-- **The decay in two directions**, for every number of fixed directions. -/
theorem decay_two {l : List Site} (hl : l ≠ []) : PowerBound (fun p : Site × Site => siteWeight p.1 * siteWeight p.2) (fun p h => listValue T h (p.1 :: p.2 :: l)) (-130) := by
  refine powerBound_all hT one_le_pair (f := fun p : Site × Site => [p.1, p.2]) (a := -140) (M := 82) (fun l hl => powerBound_two hε hR hT hfin hl) (fun x A hA => ?_) hl (by norm_num)
  obtain ⟨C, hC, h1⟩ := exists_decay hε hR hT hfin (n := 3) (by norm_num) le_rfl x hA
  have hw := siteWeight_pos x
  refine ⟨C * siteWeight x ^ 280, by positivity, fun p h hh => ?_⟩
  obtain ⟨D, hD, h2, h3⟩ := h1 h hh [p.1, p.2, x] rfl (by simp)
  refine h3.trans ?_
  have hy : 0 < siteWeight p.1 * siteWeight p.2 := one_pos.trans_le (one_le_pair p)
  have h4 := pow_le_pow_left₀ hy.le (mul_le_mul (h2 p.1 (by simp)) (h2 p.2 (by simp)) (siteWeight_pos _).le (by positivity)) 140
  have h5 : (siteWeight x * D * (siteWeight x * D)) ^ 140 = siteWeight x ^ 280 * D ^ 280 := by
    rw [← sq, ← pow_mul, show 2 * 140 = 280 by norm_num, mul_pow]
  rw [h5] at h4
  have e : (siteWeight p.1 * siteWeight p.2) ^ (-140 : ℝ) = ((siteWeight p.1 * siteWeight p.2) ^ 140)⁻¹ := by
    rw [Real.rpow_neg hy.le]
    norm_cast
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact inv_le_of_le (by positivity) (by positivity) h4

end

end Phi44Eps.Proofs.SourceFlow
