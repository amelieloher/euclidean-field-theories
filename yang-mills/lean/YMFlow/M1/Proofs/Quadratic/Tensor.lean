module

public import YMFlow.M1.Proofs.Quadratic.Moments
public import YMFlow.M1.Proofs.Quadratic.Grad
public import YMFlow.Lib.Misc.Misc10

/-!
# Quadratic: the second moment of a symmetric kernel which vanishes on gradients

`Q_{ii'}(k) = ∑_z F((0,i),(z,i')) (k·d)²` equals `α (|k|² δ_{ii'} - k_i k_{i'})`, `α = Aten F 0 0 1 1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

variable {F : Kern}

theorem dn_nonneg (d : Dir → ℝ) : 0 ≤ dn d := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_dot_le (k d : Dir → ℝ) : |Lib.Misc.dot k d| ≤ (∑ a, |k a|) * dn d := by
  unfold Lib.Misc.dot dn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a => |k a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _)

theorem adm_dotpow (k cf s : Dir → ℝ) (n : ℕ) (hn : n ≤ 4) :
    Adm fun j d => cf j * (Lib.Misc.dot k d + s j) ^ n := by
  set κ := ∑ a, |k a|
  set S := ∑ a, |s a|
  set B := ∑ a, |cf a|
  have hκ : 0 ≤ κ := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨B * (κ + S) ^ n, by positivity, fun j d => ?_⟩
  have hd := dn_nonneg d
  have h1 : |cf j| ≤ B := Finset.single_le_sum (f := fun a => |cf a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)
  have h2 : |s j| ≤ S := Finset.single_le_sum (f := fun a => |s a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)
  have h3 : |Lib.Misc.dot k d + s j| ≤ (κ + S) * (1 + dn d) := by
    refine (abs_add_le _ _).trans ?_
    have := abs_dot_le k d
    nlinarith
  rw [abs_mul, abs_pow]
  calc |cf j| * |Lib.Misc.dot k d + s j| ^ n ≤ B * ((κ + S) * (1 + dn d)) ^ n := by gcongr
    _ = B * (κ + S) ^ n * (1 + dn d) ^ n := by rw [mul_pow]; ring
    _ ≤ B * (κ + S) ^ n * (1 + dn d) ^ 4 := by
        gcongr
        linarith

theorem adm_ite (i' : Dir) {g : Dir → (Dir → ℝ) → ℝ} (hg : Adm g) :
    Adm fun j d => if j = i' then g j d else 0 := by
  obtain ⟨C, hC0, hC⟩ := hg
  refine ⟨C, hC0, fun j d => ?_⟩
  show |if j = i' then g j d else 0| ≤ _
  split_ifs
  · exact hC j d
  · simp only [abs_zero]
    have := dn_nonneg d
    positivity

theorem adm_dd (b c : Dir) : Adm fun _ d => d b * d c := by
  refine ⟨1, zero_le_one, fun j d => ?_⟩
  have hb : |d b| ≤ dn d := Finset.single_le_sum (f := fun a => |d a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ b)
  have hc : |d c| ≤ dn d := Finset.single_le_sum (f := fun a => |d a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ c)
  have := dn_nonneg d
  rw [abs_mul, one_mul]
  calc |d b| * |d c| ≤ dn d * dn d := by gcongr
    _ ≤ (1 + dn d) ^ 4 := by nlinarith [sq_nonneg (dn d), sq_nonneg (1 + dn d), mul_nonneg this this]

theorem adm_const (c : Dir → ℝ) : Adm fun j _ => c j := by
  have := adm_dotpow 0 c 0 0 (by norm_num)
  simpa using this

theorem dot_dv (c : Dir → ℝ) (x : Pt ℤ) (i j : Dir) :
    Lib.Misc.dot c (dv ((0 : Pt ℤ), i) (x, j)) = Lib.Misc.lin c x + c j / 2 - c i / 2 := by
  unfold Lib.Misc.dot dv mid Lib.Misc.lin
  simp [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite]
  ring

theorem lin_unit (c : Dir → ℝ) (x : Pt ℤ) (j : Dir) : Lib.Misc.lin c (x + unit j) = Lib.Misc.lin c x + c j := by
  unfold Lib.Misc.lin
  simp [unit, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite]

/-- The zeroth moments vanish. -/
theorem mom_const_zero (hV : F.VanishesOnGrad) (hF : F.norm4 ≠ ⊤) (i : Dir) (c : Dir → ℝ) :
    mom F (0, i) (fun j _ => c j) = 0 := by
  have h1 := adm_dotpow c (fun _ => 1) (fun j => c j / 2 + c i / 2) 1 (by norm_num)
  have h2 := adm_dotpow c (fun _ => 1) (fun j => - (c j / 2) + c i / 2) 1 (by norm_num)
  have hg := grad_moment hV hF (0, i) _ _ h1 h2 (Lib.Misc.lin c) (fun x j => by
      rw [dot_dv, lin_unit]
      ring) (fun x j => by
      rw [dot_dv]
      ring)
  have e : (fun j d => (fun _ => (1 : ℝ)) j * (Lib.Misc.dot c d + (c j / 2 + c i / 2)) ^ 1) =
      fun j d => ((fun _ => (1 : ℝ)) j * (Lib.Misc.dot c d + (- (c j / 2) + c i / 2)) ^ 1) + c j := by
    funext j d; ring
  rw [e, mom_add hF h2 (adm_const c)] at hg
  linarith

/-- The cubic test function gives `∑_{i'} k_{i'} Q_{ii'}(k) = 0`. -/
theorem mom_cubic_zero (hV : F.VanishesOnGrad) (hF : F.norm4 ≠ ⊤) (i : Dir) (k : Dir → ℝ) :
    mom F (0, i) (fun j d => k j * Lib.Misc.dot k d ^ 2) = 0 := by
  have h1 := adm_dotpow k (fun _ => 1) (fun j => k j / 2) 3 (by norm_num)
  have h2 := adm_dotpow k (fun _ => 1) (fun j => - (k j / 2)) 3 (by norm_num)
  have h3 : Adm (fun j d => k j * Lib.Misc.dot k d ^ 2) := by
    simpa using adm_dotpow k k 0 2 (by norm_num)
  have hg := grad_moment hV hF (0, i) _ _ h1 h2 (fun x => (Lib.Misc.lin k x - k i / 2) ^ 3) (fun x j => by
      rw [dot_dv, lin_unit]
      ring) (fun x j => by
      rw [dot_dv]
      ring)
  have e : (fun j d => (fun _ => (1 : ℝ)) j * (Lib.Misc.dot k d + k j / 2) ^ 3) =
      fun j d => ((fun j d => (fun _ => (1 : ℝ)) j * (Lib.Misc.dot k d + - (k j / 2)) ^ 3) j d +
        (fun j d => 3 * (k j * Lib.Misc.dot k d ^ 2)) j d) + (fun j d => 1 / 4 * k j ^ 3) j d := by
    funext j d; ring
  rw [e, mom_add hF (h2.add (h3.smul 3)) ((adm_const fun j => k j ^ 3).smul (1 / 4)),
    mom_add hF h2 (h3.smul 3)] at hg
  have m1 := mom_smul (F := F) 3 (fun j d => k j * Lib.Misc.dot k d ^ 2) (0, i)
  have m2 := mom_smul (F := F) (1 / 4) (fun j (_ : Dir → ℝ) => k j ^ 3) (0, i)
  have h0 := mom_const_zero hV hF i (fun j => k j ^ 3)
  rw [m1, m2] at hg
  linarith

/-- `Q_{ii'}(k) = ∑_{b,c} k_b k_c A_{ii'bc}` as a moment. -/
theorem Aten_Q (hF : F.norm4 ≠ ⊤) (i i' : Dir) (k : Dir → ℝ) :
    ∑ b, ∑ c, k b * k c * Aten F i i' b c =
      mom F (0, i) (fun j d => if j = i' then Lib.Misc.dot k d ^ 2 else 0) := by
  have hA : ∀ b c : Dir, Adm fun j d => (k b * k c) * (if j = i' then d b * d c else 0) :=
    fun b c => (adm_ite i' (adm_dd b c)).smul _
  have hB : ∀ b : Dir, Adm fun j d => ∑ c, (k b * k c) * (if j = i' then d b * d c else 0) :=
    fun b => Adm.sum _ _ fun c _ => hA b c
  have e1 : ∀ b c : Dir, k b * k c * Aten F i i' b c =
      mom F (0, i) (fun j d => (k b * k c) * (if j = i' then d b * d c else 0)) := by
    intro b c
    rw [mom_smul]; rfl
  have e2 : ∀ b : Dir, ∑ c, k b * k c * Aten F i i' b c =
      mom F (0, i) (fun j d => ∑ c, (k b * k c) * (if j = i' then d b * d c else 0)) := by
    intro b
    rw [mom_sum hF _ _ fun c _ => hA b c]
    exact Finset.sum_congr rfl fun c _ => e1 b c
  simp only [e2]
  rw [← mom_sum hF _ _ fun b _ => hB b]
  refine mom_congr _ fun j d => ?_
  by_cases hj : j = i'
  · simp only [hj, if_true]
    unfold Lib.Misc.dot
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  · simp [hj]

theorem Aten_grad (hV : F.VanishesOnGrad) (hF : F.norm4 ≠ ⊤) (i : Dir) (k : Dir → ℝ) :
    ∑ i', k i' * ∑ b, ∑ c, k b * k c * Aten F i i' b c = 0 := by
  have hA : ∀ i' : Dir, Adm fun j d => k i' * (if j = i' then Lib.Misc.dot k d ^ 2 else 0) := by
    intro i'
    refine (adm_ite i' ?_).smul _
    simpa using adm_dotpow k (fun _ => 1) 0 2 (by norm_num)
  have e1 : ∀ i' : Dir, k i' * ∑ b, ∑ c, k b * k c * Aten F i i' b c =
      mom F (0, i) (fun j d => k i' * (if j = i' then Lib.Misc.dot k d ^ 2 else 0)) := by
    intro i'
    rw [Aten_Q hF, mom_smul]
  simp only [e1]
  rw [← mom_sum hF _ _ fun i' _ => hA i']
  refine Eq.trans ?_ (mom_cubic_zero hV hF i k)
  refine mom_congr _ fun j d => ?_
  simp [mul_ite]

/-- The second moment tensor is `α (|k|² δ - k kᵀ)`. -/
theorem Aten_formula (hS : F.SymInv) (hT : F.TransInv) (hV : F.VanishesOnGrad) (hF : F.norm4 ≠ ⊤)
    (i i' : Dir) (k : Dir → ℝ) :
    ∑ b, ∑ c, k b * k c * Aten F i i' b c =
      Aten F 0 0 1 1 * ((if i = i' then ∑ a, k a ^ 2 else 0) - k i * k i') :=
  Q_formula (Aten F) (fun i i' b c h => Aten_zero hS hT i i' b c h)
    (fun τ i i' b c => Aten_perm hS hT τ i i' b c) (fun i i' b c => Aten_comm i i' b c)
    (fun i k => Aten_grad hV hF i k) i i' k

end YMFlow.M1.Quadratic
