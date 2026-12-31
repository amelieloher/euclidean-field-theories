module

public import SigmaModel.Proofs.Del.SampleMollification.Interpolant
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Lattice bounds in a window of one sample
The chord and second difference bounds of `DelSampleMollification.Stmt`
(P2:L4461–4466), read at integer offsets from the centre, and the comparison of an
integral of a function of the cell with the sum over the cells.
-/

@[expose] public section

namespace SigmaModel.DelSampleMollification

open Compact Stiff Del MeasureTheory Set

noncomputable section

variable {R : ℕ}

/-- All bonds at offsets of size at most M have difference at most δ. -/
def Flat (o : Site R R) (q : Spins R 3) (M : ℤ) (δ : ℝ) : Prop :=
  ∀ i j : ℤ, |i| ≤ M → |j| ≤ M → ∀ a, ‖diff q a (node o i j)‖ ≤ δ

theorem node_mem_ball (o : Site R R) {i j : ℤ} {r : ℕ} (hi : |i| ≤ r) (hj : |j| ≤ r) :
    node o i j ∈ Compact.ball o r := by
  rw [abs_le] at hi hj
  unfold Compact.ball square
  refine Finset.mem_image.mpr ⟨((i+r).toNat, (j+r).toNat), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · have h : ∀ k : ℤ, -(r:ℤ) ≤ k → (((k+r).toNat : ℕ) : ZMod R) = (k : ZMod R) + r := by
      intro k hk
      have : (((k+r).toNat : ℕ) : ℤ) = k+r := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast (R := ZMod R), this]
      push_cast
      rfl
    rw [h i hi.1, h j hj.1]
    refine Prod.ext ?_ ?_
    · simp [node]
    · simp [node]

theorem flat_of_chordWindow [NeZero R] {o : Site R R} {q : Spins R 3} {N : ℕ} {M : ℤ}
    {δ : ℝ} (h : chordWindow o N δ q) (hM : M ≤ N) : Flat o q M δ := by
  intro i j hi hj a
  have := h (node o i j, a) (node_mem_ball o (hi.trans hM) (hj.trans hM))
  have e : step R R a = latticeStep a := by fin_cases a <;> simp [step, latticeStep]
  rw [chord, Bond.tip, norm_sub_rev] at this
  simpa only [diff, e] using this

theorem Flat.norm_sub_le {o : Site R R} {q : Spins R 3} {M : ℤ} {δ : ℝ}
    (h : Flat o q M δ) {i j m n : ℤ} (hi : |i| ≤ M) (hj : |j| ≤ M) (hm : |m| ≤ M)
    (hn : |n| ≤ M) :
    ‖(q (node o i j) : Amb 3) - q (node o m n)‖ ≤ (|(i:ℝ)-m| + |(j:ℝ)-n|) * δ := by
  rw [abs_le] at hi hj hm hn
  have h1 : ‖(q (node o i j) : Amb 3) - q (node o m j)‖ ≤ |(i:ℝ)-m| * δ := by
    refine norm_sub_le_of_increments (fun k => (q (node o k j) : Amb 3)) (lo := -M) (hi := M)
      (fun k k1 k2 => ?_) hm.1 hm.2 hi.1 hi.2
    have := h k j (abs_le.mpr ⟨k1, k2.le⟩) (abs_le.mpr hj) 0
    rwa [diff, ← node_right] at this
  have h2 : ‖(q (node o m j) : Amb 3) - q (node o m n)‖ ≤ |(j:ℝ)-n| * δ := by
    refine norm_sub_le_of_increments (fun k => (q (node o m k) : Amb 3)) (lo := -M) (hi := M)
      (fun k k1 k2 => ?_) hn.1 hn.2 hj.1 hj.2
    have := h m k (abs_le.mpr hm) (abs_le.mpr ⟨k1, k2.le⟩) 1
    rwa [diff, ← node_top] at this
  have := norm_sub_le_norm_sub_add_norm_sub (q (node o i j) : Amb 3) (q (node o m j))
    (q (node o m n))
  linarith

/-- The squared second differences at one site. -/
def secondSq (q : Spins R 3) (t : Site R R) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    ‖(q (t+latticeStep a+latticeStep b) : Amb 3) - q (t+latticeStep a) -
      q (t+latticeStep b) + q t‖^2

/-- The second differences around the cell (m, n). -/
def localSecond (o : Site R R) (q : Spins R 3) (m n : ℤ) : ℝ :=
  ∑ d ∈ Finset.Icc (-1 : ℤ) 2 ×ˢ Finset.Icc (-1 : ℤ) 2, secondSq q (node o (m+d.1) (n+d.2))

theorem secondSq_nonneg (q : Spins R 3) (t : Site R R) : 0 ≤ secondSq q t :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem localSecond_nonneg (o : Site R R) (q : Spins R 3) (m n : ℤ) :
    0 ≤ localSecond o q m n := Finset.sum_nonneg fun _ _ => secondSq_nonneg _ _

private theorem norm_increment_le (o : Site R R) (q : Spins R 3) {m n k l : ℤ}
    (hk1 : m-1 ≤ k) (hk2 : k ≤ m+2) (hl1 : n-1 ≤ l) (hl2 : l ≤ n+2) (a b : Fin 2) :
    ‖diff q a (node o k l+latticeStep b) - diff q a (node o k l)‖ ≤
      Real.sqrt (localSecond o q m n) := by
  refine Real.le_sqrt_of_sq_le ?_
  have e : diff q a (node o k l+latticeStep b) - diff q a (node o k l) =
      (q (node o k l+latticeStep a+latticeStep b) : Amb 3) - q (node o k l+latticeStep a) -
        q (node o k l+latticeStep b) + q (node o k l) := by
    rw [diff, diff, add_right_comm (node o k l) (latticeStep b)]
    abel
  rw [e]
  have h1 : ‖(q (node o k l+latticeStep a+latticeStep b) : Amb 3) -
      q (node o k l+latticeStep a) - q (node o k l+latticeStep b) + q (node o k l)‖^2 ≤
      secondSq q (node o k l) := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖(q (node o k l+latticeStep a+latticeStep b) :
      Amb 3) - q (node o k l+latticeStep a) - q (node o k l+latticeStep b) +
        q (node o k l)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  refine h1.trans ?_
  have hmem : (k-m, l-n) ∈ Finset.Icc (-1 : ℤ) 2 ×ˢ Finset.Icc (-1 : ℤ) 2 := by
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun d : ℤ × ℤ => secondSq q (node o (m+d.1) (n+d.2)))
    (fun _ _ => secondSq_nonneg _ _) hmem)
  simp only [add_sub_cancel]

theorem norm_diff_sub_le (o : Site R R) (q : Spins R 3) {m n i j i' j' : ℤ}
    (hi1 : m-1 ≤ i) (hi2 : i ≤ m+2) (hj1 : n-1 ≤ j) (hj2 : j ≤ n+2)
    (hi1' : m-1 ≤ i') (hi2' : i' ≤ m+2) (hj1' : n-1 ≤ j') (hj2' : j' ≤ n+2) (a : Fin 2) :
    ‖diff q a (node o i' j') - diff q a (node o i j)‖ ≤
      6 * Real.sqrt (localSecond o q m n) := by
  set E := Real.sqrt (localSecond o q m n) with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have three : ∀ (c x y : ℤ), c-1 ≤ x → x ≤ c+2 → c-1 ≤ y → y ≤ c+2 → |(y:ℝ)-x| ≤ 3 := by
    intro c x y a b c d
    have : |y-x| ≤ 3 := abs_le.mpr (by omega)
    exact_mod_cast this
  have h1 : ‖diff q a (node o i' j) - diff q a (node o i j)‖ ≤ 3*E := by
    refine (norm_sub_le_of_increments (fun k => diff q a (node o k j)) (lo := m-1) (hi := m+2)
      (B := E) (fun k k1 k2 => ?_) hi1 hi2 hi1' hi2').trans
      (mul_le_mul_of_nonneg_right (three m i i' hi1 hi2 hi1' hi2') hE0)
    rw [node_right]
    exact norm_increment_le o q k1 k2.le hj1 hj2 a 0
  have h2 : ‖diff q a (node o i' j') - diff q a (node o i' j)‖ ≤ 3*E := by
    refine (norm_sub_le_of_increments (fun k => diff q a (node o i' k)) (lo := n-1) (hi := n+2)
      (B := E) (fun k k1 k2 => ?_) hj1 hj2 hj1' hj2').trans
      (mul_le_mul_of_nonneg_right (three n j j' hj1 hj2 hj1' hj2') hE0)
    rw [node_top]
    exact norm_increment_le o q hi1' hi2' k1 k2.le a 1
  have := norm_sub_le_norm_sub_add_norm_sub (diff q a (node o i' j'))
    (diff q a (node o i' j)) (diff q a (node o i j))
  linarith

theorem sum_localSecond_le [NeZero R] (o : Site R R) (q : Spins R 3) {M : ℤ} {N : ℕ}
    (hN : M+2 ≤ N) (hR : 2*M < R) :
    ∑ k ∈ Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M, localSecond o q k.1 k.2 ≤
      16 * secondDifferenceSq o N q := by
  have hsd : secondDifferenceSq o N q = ∑ x ∈ Compact.ball o N, secondSq q x := rfl
  unfold localSecond
  rw [Finset.sum_comm, hsd]
  refine (Finset.sum_le_card_nsmul _ _ (∑ x ∈ Compact.ball o N, secondSq q x)
    fun d hd => ?_).trans (le_of_eq ?_)
  swap
  · simp
  simp only [Finset.mem_product, Finset.mem_Icc] at hd
  have cancel : ∀ x y : ℤ, -M ≤ x → x ≤ M → -M ≤ y → y ≤ M → (x : ZMod R) = y → x = y := by
    intro x y a b c e h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr (by omega))
    omega
  have inj : Set.InjOn (fun k : ℤ × ℤ => node o (k.1+d.1) (k.2+d.2))
      (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M : Finset (ℤ × ℤ)) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc] at hx hy
    simp only [node, add_right_inj, Prod.mk.injEq, Int.cast_add, add_left_inj] at h ⊢
    exact Prod.ext (cancel _ _ hx.1.1 hx.1.2 hy.1.1 hy.1.2 h.1)
      (cancel _ _ hx.2.1 hx.2.2 hy.2.1 hy.2.2 h.2)
  rw [← Finset.sum_image (f := secondSq q) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
    fun _ _ _ => secondSq_nonneg _ _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  simp only [Finset.mem_product, Finset.mem_Icc] at hk
  exact node_mem_ball o (abs_le.mpr (by omega)) (abs_le.mpr (by omega))

private theorem volume_cell {g : ℝ} (hg : 0 < g) (k : Fin 2 → ℤ) :
    volume ((WithLp.ofLp : E2 → Fin 2 → ℝ) ⁻¹'
      univ.pi fun i => Ico (g*k i) (g*(k i+1))) = ENNReal.ofReal (g^2) := by
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico, Fin.prod_univ_two]
  rw [sq, ENNReal.ofReal_mul hg.le]
  congr 2 <;> ring

/-- A function below a function of the cell has integral at most the sum over cells. -/
theorem setIntegral_le_sum_cells {g : ℝ} (hg : 0 < g) {S : Set E2} (hS : MeasurableSet S)
    {M : ℤ} (hM : ∀ y ∈ S, ∀ i, |y i| ≤ g*M) {F : ℤ → ℤ → ℝ} (hF : ∀ m n, 0 ≤ F m n)
    {f : E2 → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hf : ∀ᵐ y, y ∈ S → f y ≤ F ⌊y 0/g⌋ ⌊y 1/g⌋) :
    ∫ y in S, f y ≤ g^2 * ∑ k ∈ Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M, F k.1 k.2 := by
  set T := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M with hT
  let c : ℤ × ℤ → Set E2 := fun k => (WithLp.ofLp : E2 → Fin 2 → ℝ) ⁻¹'
    univ.pi fun i => Ico (g*(![k.1, k.2] i)) (g*(![k.1, k.2] i+1))
  have cm : ∀ k, MeasurableSet (c k) := fun k =>
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (WithLp.measurable_ofLp _ _)
  have cv : ∀ k, volume (c k) = ENNReal.ofReal (g^2) := fun k => volume_cell hg _
  have ci : ∀ k, Integrable ((c k).indicator fun _ => F k.1 k.2) volume := fun k =>
    (integrable_indicator_iff (cm k)).mpr
      (integrableOn_const (by rw [cv]; exact ENNReal.ofReal_ne_top))
  have si : Integrable (fun y => ∑ k ∈ T, (c k).indicator (fun _ => F k.1 k.2) y) volume :=
    integrable_finsetSum _ fun k _ => ci k
  have le : f ≤ᵐ[volume.restrict S]
      fun y => ∑ k ∈ T, (c k).indicator (fun _ => F k.1 k.2) y := by
    rw [Filter.EventuallyLE, ae_restrict_iff' hS]
    filter_upwards [hf] with y hy hyS
    refine (hy hyS).trans ?_
    set k : ℤ × ℤ := (⌊y 0/g⌋, ⌊y 1/g⌋) with hk
    have range : ∀ i : Fin 2, ⌊y i/g⌋ ∈ Finset.Icc (-M) M := by
      intro i
      have h := abs_le.mp (hM y hyS i)
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor, le_div_iff₀ hg]; push_cast; linarith [h.1]
      · have : y i/g ≤ (M:ℝ) := by rw [div_le_iff₀ hg]; linarith [h.2]
        exact (Int.floor_mono this).trans_eq (Int.floor_intCast _)
    have hmem : k ∈ T := Finset.mem_product.mpr ⟨range 0, range 1⟩
    have hyk : y ∈ c k := by
      intro i _
      have key : ∀ t : ℝ, t ∈ Ico (g*⌊t/g⌋) (g*(⌊t/g⌋+1)) := by
        intro t
        have a := (le_div_iff₀ hg).mp (Int.floor_le (t/g))
        have b := (div_lt_iff₀ hg).mp (Int.lt_floor_add_one (t/g))
        exact ⟨by linarith, by linarith⟩
      fin_cases i
      · exact key (y 0)
      · exact key (y 1)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun k => (c k).indicator (fun _ => F k.1 k.2) y)
      (fun _ _ => indicator_nonneg (fun _ _ => hF _ _) _) hmem)
    rw [indicator_of_mem hyk]
  have h1 := integral_mono_of_nonneg (μ := volume.restrict S)
    (Filter.Eventually.of_forall hf0) si.integrableOn le
  refine h1.trans ((setIntegral_le_integral si (Filter.Eventually.of_forall fun y =>
    Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => hF _ _) _)).trans_eq ?_)
  rw [integral_finsetSum _ fun k _ => ci k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (cm k), Measure.real, cv,
    ENNReal.toReal_ofReal (sq_nonneg g), smul_eq_mul]

end

end SigmaModel.DelSampleMollification
