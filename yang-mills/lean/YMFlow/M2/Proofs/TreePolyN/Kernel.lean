module

public import YMFlow.M2.Proofs.TreePolyN.Series
public import YMFlow.M2.Proofs.TreePolyN.Taylor
public import YMFlow.M2.Statements.Common
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor13

/-!
# TreePolyN: `(P∘𝒲)_k` is a polynomial (12:81)

On fields with coordinates in a finite set `Z`, `(P∘𝒲)_k(A) = Σ_{m ≤ k+d} Σ_{w ∈ Z^m} c_m(w) Π_j A(w_j)`
with `c_m(w) = Σ_y P_{m-k}(y) Θ_{y,k}(w)` (`compW_polyRep`), so the Taylor kernels of `TreePolyN.Taylor`
apply: `compWPoly P k` evaluates to `(P∘𝒲)_k`, has degree at most `d + k`, symmetric kernels and the
parity of `j + k` (`compWPoly_props`); it vanishes for constant `P` and `k ≥ 1` (`compWPoly_const`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-! ## Words of tuples -/

/-- The word of a tuple of slots. -/
def word {m : ℕ} (w : Fin m → Lib.Taylor.Slot N) : Word N := FreeMonoid.ofList (List.ofFn w)

theorem wt_word (ψ : Lib.Taylor.Slot N → ℝ) {m : ℕ} (w : Fin m → Lib.Taylor.Slot N) : wt ψ (word w) = ∏ j, ψ (w j) := by
  rw [wt_apply, word, FreeMonoid.toList_ofList, List.map_ofFn, List.prod_ofFn]
  rfl

theorem word_injective {m : ℕ} : Function.Injective (word (N := N) (m := m)) := fun _ _ h =>
  List.ofFn_injective (FreeMonoid.ofList.injective h)

theorem mem_image_word [DecidableEq (Word N)] {m : ℕ} (Z : Finset (Lib.Taylor.Slot N)) (u : Word N) (hl : u.length = m)
    (hZ : ∀ x ∈ u.toList, x ∈ Z) : u ∈ (Fintype.piFinset (fun _ : Fin m => Z)).image word := by
  classical
  subst hl
  refine Finset.mem_image.2 ⟨fun j => u.toList.get j, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro j
    exact hZ _ (List.get_mem _ _)
  · show FreeMonoid.ofList (List.ofFn fun j => u.toList.get j) = u
    rw [List.ofFn_get]
    rfl

/-- The value of a homogeneous word polynomial at coordinates vanishing off `Z`. -/
theorem ev_hom_piFinset {m : ℕ} {κ : KR N} (h : Hom m κ) (ψ : Lib.Taylor.Slot N → ℝ) (Z : Finset (Lib.Taylor.Slot N))
    (hψ : ∀ x ∉ Z, ψ x = 0) :
    ev ψ κ = ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Z), κ.coeff (word w) * ∏ j, ψ (w j) := by
  classical
  set I := (Fintype.piFinset (fun _ : Fin m => Z)).image word with hI
  have himg : ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Z), κ.coeff (word w) * ∏ j, ψ (w j) =
      ∑ u ∈ I, wt ψ u • κ.coeff u := by
    rw [hI, Finset.sum_image (fun a _ b _ hab => word_injective hab)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wt_word, smul_eq_mul, mul_comm]
  rw [himg, ev_eq_sum]
  have h1 : ∑ u ∈ κ.coeff.support, wt ψ u • κ.coeff u =
      ∑ u ∈ κ.coeff.support ∪ I, wt ψ u • κ.coeff u :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu' => by
      rw [Finsupp.notMem_support_iff.1 hu', smul_zero]
  have h2 : ∑ u ∈ I, wt ψ u • κ.coeff u = ∑ u ∈ κ.coeff.support ∪ I, wt ψ u • κ.coeff u :=
    Finset.sum_subset Finset.subset_union_right fun u hu hu' => by
      rcases Finset.mem_union.1 hu with hs | hs
      · have : ∃ x ∈ u.toList, x ∉ Z := by
          by_contra hc
          push Not at hc
          exact hu' (mem_image_word Z u (h u hs) hc)
        obtain ⟨x, hx, hxZ⟩ := this
        rw [wt_apply, List.prod_eq_zero (List.mem_map.2 ⟨x, hx, hψ x hxZ⟩), zero_smul]
      · exact absurd hs hu'
  rw [h1, h2]

/-! ## Sizes in the distance of the links -/

/-- The largest distance of the links of a tuple from the origin. -/
def rad {l : ℕ} (y : Fin l → Lib.Taylor.Slot N) : ℕ := tupleRadius fun i => (y i).1

theorem abs_le_rad {l : ℕ} (y : Fin l → Lib.Taylor.Slot N) (i : Fin l) (a : Dir) : |(y i).1.1 a| ≤ (rad y : ℤ) := by
  have h1 : ((y i).1.1 a).natAbs ≤ pdist (y i).1.1 0 := by
    unfold pdist
    have := Finset.le_sup (f := fun a => CoordAbs.cabs ((y i).1.1 a - (0 : Pt ℤ) a)) (mem_univ a)
    simp only [Pi.zero_apply, sub_zero] at this ⊢
    exact this
  have h2 : pdist (y i).1.1 0 ≤ rad y := by
    unfold rad tupleRadius
    exact Finset.le_sup (f := fun i => pdist ((fun i => (y i).1) i).1 0) (mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h1.trans h2

/-- The size of the loop weights at distance `r`. -/
def lam (N r : ℕ) : ℝ := 4 * (K0 N + 1) * (8 * r + 9)

theorem lam_pos (r : ℕ) : 0 < lam N r := by
  unfold lam
  have := K0_nonneg (N := N)
  positivity

theorem wt_one (u : Word N) : wt (fun _ => (1 : ℝ)) u = 1 := by
  rw [wt_apply, List.map_const', List.prod_replicate, one_pow]

/-- The unweighted size of `Θ_{y,K}`. -/
theorem Th_N1_le {l : ℕ} (y : Fin l → Lib.Taylor.Slot N) (K : ℕ) :
    Nw (fun _ => (1 : ℝ)) (Th y K) ≤ CL N ^ l * lam N (rad y) ^ (K + l) := by
  have hlam := lam_pos (N := N) (rad y)
  set t := (lam N (rad y))⁻¹ with htd
  have ht : 0 < t := inv_pos.2 hlam
  have hσ : ∀ i, sigL (fun x : Lib.Taylor.Slot N => t * (fun _ => (1 : ℝ)) x) (y i).1.1 (y i).1.2 ≤ 1 / 4 := by
    intro i
    refine (sigL_const (c := t) (fun _ => by simp only [mul_one]; exact ht.le) ht.le
      (fun _ => by simp) _ _ (rad y) fun a => abs_le_rad y i a).trans ?_
    have hK := K0_nonneg (N := N)
    have hr : (0 : ℝ) < 8 * rad y + 9 := by positivity
    rw [htd, lam]
    rw [show K0 N * ((4 * (K0 N + 1) * (8 * (rad y : ℝ) + 9))⁻¹ * (8 * rad y + 9)) =
      K0 N / (4 * (K0 N + 1)) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hs, hle⟩ := Th_sum_le (fun _ => zero_le_one) ht y hσ
  have h1 : t ^ K * Nw (fun _ => (1 : ℝ)) (Th y K) ≤ (CL N / t) ^ l :=
    (hs.le_tsum K fun j _ => mul_nonneg (pow_nonneg ht.le j) (Nw_nonneg (fun _ => zero_le_one) _)).trans hle
  have htK : 0 < t ^ K := pow_pos ht K
  rw [← mul_le_mul_iff_of_pos_left htK]
  refine h1.trans (le_of_eq ?_)
  rw [htd, div_inv_eq_mul, mul_pow, inv_pow, pow_add]
  field_simp

theorem abs_coeff_le (κ : KR N) (u : Word N) : |κ.coeff u| ≤ Nw (fun _ => (1 : ℝ)) κ := by
  by_cases hu : u ∈ κ.coeff.support
  · unfold Nw
    have := Finset.single_le_sum (f := fun w => ‖κ.coeff w‖ * wt (fun _ => (1 : ℝ)) w)
      (fun w _ => mul_nonneg (norm_nonneg _) (by rw [wt_one]; exact zero_le_one)) hu
    simpa [wt_one] using this
  · rw [Finsupp.notMem_support_iff.1 hu, abs_zero]
    exact Nw_nonneg (fun _ => zero_le_one) _

/-! ## The coefficients of `(P∘𝒲)_k` -/

/-- `Σ_y P_l(y) Θ_{y,k}(u)`. -/
def cWl (P : ZPoly N) (k l : ℕ) (u : Word N) : ℝ :=
  ∑' y : Fin l → Lib.Taylor.Slot N, P l y * (Th y k).coeff u

/-- The coefficients `c_m(w)` of `(P∘𝒲)_k`. -/
def cW (P : ZPoly N) (k m : ℕ) (w : Fin m → Lib.Taylor.Slot N) : ℝ :=
  if k ≤ m then cWl P k (m - k) (word w) else 0

/-- Polynomial growth of the coefficients of `P`. -/
def Growth (P : ZPoly N) : Prop :=
  ∀ l n : ℕ, Summable fun y : Fin l → Lib.Taylor.Slot N => |P l y| * (8 * (rad y : ℝ) + 9) ^ n

theorem Growth.summable {P : ZPoly N} (hP : Growth P) (l : ℕ) :
    Summable fun y : Fin l → Lib.Taylor.Slot N => |P l y| := by
  simpa using hP l 0

theorem abs_Th_coeff_le {l : ℕ} (y : Fin l → Lib.Taylor.Slot N) (k : ℕ) (u : Word N) :
    |(Th y k).coeff u| ≤ CL N ^ l * (4 * (K0 N + 1)) ^ (k + l) * (8 * (rad y : ℝ) + 9) ^ (k + l) := by
  refine (abs_coeff_le _ u).trans ((Th_N1_le y k).trans (le_of_eq ?_))
  rw [lam, mul_pow, mul_assoc]

theorem cWl_summable {P : ZPoly N} (hP : Growth P) (k l : ℕ) (u : Word N) :
    Summable fun y : Fin l → Lib.Taylor.Slot N => P l y * (Th y k).coeff u := by
  refine Summable.of_norm_bounded ((hP l (k + l)).mul_left (CL N ^ l * (4 * (K0 N + 1)) ^ (k + l)))
    fun y => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |P l y| * |(Th y k).coeff u| ≤
        |P l y| * (CL N ^ l * (4 * (K0 N + 1)) ^ (k + l) * (8 * (rad y : ℝ) + 9) ^ (k + l)) :=
        mul_le_mul_of_nonneg_left (abs_Th_coeff_le y k u) (abs_nonneg _)
    _ = _ := by ring

/-- A finitely supported field has a positive radius of expansion at every link. -/
theorem fin_weight (A : Field ℤ (Lie N)) (hA : {e | A e ≠ 0}.Finite) :
    ∃ t : ℝ, 0 < t ∧ ∀ (z : Pt ℤ) (i : Dir), sigL (fun x => t * |Lib.Taylor.coord A x|) z i ≤ 1 / 4 := by
  classical
  set S := ∑ f ∈ hA.toFinset, ‖A f‖ with hSd
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hK := K0_nonneg (N := N)
  set t := (12 * (K0 N + 1) * (S + 1))⁻¹ with htd
  have ht : 0 < t := by positivity
  refine ⟨t, ht, fun z i => ?_⟩
  have h1 := sigL_le (fun x => mul_nonneg ht.le (abs_nonneg (Lib.Taylor.coord A x))) (g := fun e => t * ‖A e‖)
    (fun e β => mul_le_mul_of_nonneg_left (Lib.Taylor.abs_coord_le A (e, β)) ht.le) z i
  have h2 := sum_loopL_le z i (fun e => t * ‖A e‖) (fun f => mul_nonneg ht.le (norm_nonneg _))
    hA.toFinset fun f hf => by
      have : A f = 0 := by
        by_contra h
        exact hf (hA.mem_toFinset.2 h)
      simp [this]
  rw [← Finset.mul_sum] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans ?_)
  rw [← hSd, htd]
  rw [show K0 N * (3 * ((12 * (K0 N + 1) * (S + 1))⁻¹ * S)) = K0 N * S / (4 * (K0 N + 1) * (S + 1)) by
    field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem support_finite_of_coord (A : Field ℤ (Lie N)) (Z : Finset (Lib.Taylor.Slot N))
    (hZ : ∀ x ∉ Z, Lib.Taylor.coord A x = 0) : {e | A e ≠ 0}.Finite := by
  classical
  refine (Z.image Prod.fst).finite_toSet.subset fun e he => ?_
  simp only [Set.mem_setOf_eq] at he
  by_contra h
  apply he
  rw [← (lieBasis N).sum_repr' (A e)]
  refine Finset.sum_eq_zero fun β _ => ?_
  have : Lib.Taylor.coord A (e, β) = 0 := hZ _ fun hm => h (Finset.mem_image.2 ⟨_, hm, rfl⟩)
  rw [show inner ℝ (lieBasis N β) (A e) = Lib.Taylor.coord A (e, β) from rfl, this, zero_smul]

/-- `(P∘𝒲)_k` is given by the coefficients `cW P k`. -/
theorem compW_polyRep {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) (hP : Growth P) (k : ℕ) :
    Lib.Taylor.PolyRep (compW P k) (k + d) (cW P k) := by
  classical
  intro Z A hZ
  obtain ⟨t, ht, hσ⟩ := fin_weight A (support_finite_of_coord A Z hZ)
  rw [(analytic_compW hd hP.summable A (φ := fun x => |Lib.Taylor.coord A x|) (fun _ => abs_nonneg _)
    (fun _ => le_refl _) ht (fun _ _ _ _ => hσ _ _)).2 k, aK_eq_sum hd]
  have e1 : ∀ l, ∑' y : Fin l → Lib.Taylor.Slot N, P l y * ev (Lib.Taylor.coord A) (Th y k) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin (k + l) => Z), cW P k (k + l) w * ∏ j, Lib.Taylor.coord A (w j) := by
    intro l
    simp only [ev_hom_piFinset (Th_hom _ k) (Lib.Taylor.coord A) Z hZ, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun w _ => ?_]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [cW, if_pos (Nat.le_add_right k l)]
      rw [Nat.add_sub_cancel_left, cWl, ← tsum_mul_right]
      exact tsum_congr fun y => by ring
    · have := (cWl_summable hP k l (word w)).mul_right (∏ j, Lib.Taylor.coord A (w j))
      exact this.congr fun y => by ring
  simp only [e1]
  rw [show k + d + 1 = k + (d + 1) from rfl]
  conv_rhs => rw [Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := range k) fun m hm => ?_, zero_add]
  rw [mem_range] at hm
  exact Finset.sum_eq_zero fun w _ => by simp [cW, if_neg (show ¬ k ≤ m by omega)]

/-- The properties of `compWPoly P k` in (i). -/
theorem compWPoly_props {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) (hP : Growth P) (k : ℕ) :
    (∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → compW P k A = (compWPoly P k).eval A) ∧
      (compWPoly P k).DegLE (d + k) ∧ (compWPoly P k).IsSymm ∧
      (∀ j : ℕ, M2.ZPolyParity P j → M2.ZPolyParity (compWPoly P k) (j + k)) := by
  classical
  have hG := compW_polyRep hd hP k
  refine ⟨fun A hA => (tk_eval hG A hA).symm, ?_, ?_, ?_⟩
  · intro m hm
    funext z
    show taylorKernelZ (compW P k) m z = 0
    rw [Lib.Taylor.tk_kernel hG, if_neg (by omega)]
  · intro m s σ
    show taylorKernelZ (compW P k) m (s ∘ σ) = taylorKernelZ (compW P k) m s
    rw [Lib.Taylor.tk_kernel hG, Lib.Taylor.tk_kernel hG]
    split_ifs
    · congr 1
      rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => cW P k m (s ∘ τ))]
      rfl
    · rfl
  · intro j hj m hm
    funext z
    show taylorKernelZ (compW P k) m z = 0
    rw [Lib.Taylor.tk_kernel hG]
    split_ifs
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
      unfold cW
      split_ifs with hkm
      · have hP0 : P (m - k) = 0 := hj (m - k) (by
          rw [Nat.odd_iff] at hm ⊢
          omega)
        simp [cWl, hP0]
      · rfl
    · rfl

/-- A constant polynomial composed with `𝒲` has no terms of positive order. -/
theorem compWPoly_const {P : ZPoly N} (hd : P.DegLE 0) {k : ℕ} (hk : 1 ≤ k) : compWPoly P k = 0 := by
  have hc : ∀ A : Field ℤ (Lie N), compW P k A = 0 := by
    intro A
    have e : (fun s => P.eval (Wfill s A)) = fun _ => ∑' y : Fin 0 → Lib.Taylor.Slot N, P 0 y := by
      funext s
      rw [eval_eq_sum hd]
      simp
    unfold compW taylorCoeff
    rw [e, iteratedDeriv_const, if_neg (by omega), zero_div]
  have hc' : compW P k = fun _ => 0 := funext hc
  funext m z
  show taylorKernelZ (compW P k) m z = 0
  unfold taylorKernelZ
  rw [hc']
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

end YMFlow.M2.Proofs.TreePolyN
