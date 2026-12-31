module

public import SigmaModel.Defs.Stiff.Comparison
public import SigmaModel.Proofs.Stiff.GridStrip.Bump
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Compact.GridFacts.Lift
import SigmaModel.Proofs.Pred.Distance.CutGeometry
import SigmaModel.Proofs.Pred.Distance.PlaneGeometry

/-!
# Averaging weights of a cut grid and of the aligned equal partition (towards `GridStrip`)

P2:L2912–2921. The lifted block `W` is a product of two intervals, so its average factorises into
line weights. Against the equal partition aligned at the block `Y` the weights differ in `ℓ¹` by
`C (1 + |W - Y|₁) / L`, and they agree when `|W - Y|₁` is smaller than `u(Y) - L`.
-/

public section

namespace SigmaModel.GridStrip

open Compact CompactGridFacts SigmaModel.Pred SigmaModel.Stiff

/-- First fine coordinate of the lifted block with coordinate `m`. -/
@[expose] noncomputable def start (g : Grid) (m : ℤ) : ℤ :=
  (m / (g.coarse : ℤ)) * g.fine + axisStart g.L g.remainder (m % (g.coarse : ℤ)).toNat

/-- Width of the lifted block with coordinate `m`. -/
@[expose] def wd (g : Grid) (m : ℤ) : ℕ := g.width (m % (g.coarse : ℤ)).toNat

theorem blockStart_apply (g : Grid) (Y : Lattice) (j : Fin 2) :
    blockStart g Y j = start g (Y j) := rfl

theorem wd_eq (g : Grid) (m : ℤ) :
    wd g m = g.L ∨ wd g m = g.L + 1 := by
  unfold wd Grid.width
  split <;> omega

private theorem start_quot (g : Grid) (q : ℤ) (t : ℕ) (ht : t < g.coarse) :
    start g (q * g.coarse + t) = q * g.fine + axisStart g.L g.remainder t := by
  have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
  have htz : (t : ℤ) < g.coarse := by exact_mod_cast ht
  have h1 : (q * g.coarse + t) / (g.coarse : ℤ) = q := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hc.ne',
      Int.ediv_eq_zero_of_lt (by positivity) htz, zero_add]
  have h2 : (q * g.coarse + t) % (g.coarse : ℤ) = t := by
    rw [add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by positivity) htz]
  rw [start, h1, h2, Int.toNat_natCast]

private theorem decomp (g : Grid) (m : ℤ) :
    ∃ q : ℤ, ∃ t : ℕ, t < g.coarse ∧ m = q * g.coarse + t ∧ (m % (g.coarse : ℤ)).toNat = t := by
  have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
  have h0 := Int.emod_nonneg m hc.ne'
  have h1 := Int.emod_lt_of_pos m hc
  refine ⟨m / g.coarse, (m % (g.coarse : ℤ)).toNat, by omega, ?_, rfl⟩
  rw [Int.toNat_of_nonneg h0]
  exact (Int.ediv_mul_add_emod m g.coarse).symm

theorem start_add_one {g : Grid} (hg : g.Legal) (m : ℤ) :
    start g (m + 1) = start g m + wd g m := by
  obtain ⟨q, t, ht, hm, hmt⟩ := decomp g m
  have hs : start g m = q * g.fine + axisStart g.L g.remainder t := by
    rw [hm]
    exact start_quot g q t ht
  have hw : wd g m = g.width t := by rw [wd, hmt]
  rw [hs, hw]
  by_cases h : t + 1 < g.coarse
  · have he : m + 1 = q * g.coarse + ((t + 1 : ℕ) : ℤ) := by rw [hm]; push_cast; ring
    rw [he, start_quot g q (t + 1) h, start_succ]
    push_cast
    ring
  · have hc : t + 1 = g.coarse := by omega
    have he : m + 1 = (q + 1) * g.coarse + ((0 : ℕ) : ℤ) := by
      have : (g.coarse : ℤ) = t + 1 := by exact_mod_cast hc.symm
      rw [hm, this]
      push_cast
      ring
    rw [he, start_quot g (q + 1) 0 (NeZero.pos g.coarse)]
    have h0 : axisStart g.L g.remainder 0 = 0 := by simp [axisStart]
    have hend := axisStart_end hg
    rw [← hc, start_succ] at hend
    have hend' : (axisStart g.L g.remainder t : ℤ) + g.width t = g.fine := by
      exact_mod_cast hend
    rw [h0]
    push_cast
    linarith

theorem start_strictMono {g : Grid} (hg : g.Legal) : StrictMono (start g) := by
  apply strictMono_int_of_lt_succ
  intro m
  rw [start_add_one hg]
  have hL := hg.2.1
  have := wd_eq g m
  omega

theorem liftAxis_start {g : Grid} (hg : g.Legal) (x : ℤ) :
    start g (g.liftAxis x) ≤ x ∧ x < start g (g.liftAxis x) + wd g (g.liftAxis x) := by
  have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  have h0 := Int.emod_nonneg x hf.ne'
  have h1 := Int.emod_lt_of_pos x hf
  let u := (x % (g.fine : ℤ)).toNat
  have hu : (u : ℤ) = x % (g.fine : ℤ) := Int.toNat_of_nonneg h0
  have huf : u < g.fine := by omega
  have ht := axisIndex_lt hg huf
  have hi := axisIndex_interval (L := g.L) (r := g.remainder) (x := u)
    (by have := hg.2.1; omega)
  rw [← start_add_one hg]
  have he : g.liftAxis x =
      (x / (g.fine : ℤ)) * g.coarse + axisIndex g.L g.remainder u := rfl
  have hq := Int.ediv_mul_add_emod x (g.fine : ℤ)
  rw [start_add_one hg]
  have hw : wd g (g.liftAxis x) = g.width (axisIndex g.L g.remainder u) := by
    have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
    rw [wd, he, add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht), Int.toNat_natCast]
  rw [hw, he, start_quot g _ _ ht]
  rw [start_succ] at hi
  have hi1 : (axisStart g.L g.remainder (axisIndex g.L g.remainder u) : ℤ) ≤ u := by
    exact_mod_cast hi.1
  have hi2 : (u : ℤ) < axisStart g.L g.remainder (axisIndex g.L g.remainder u) +
      g.width (axisIndex g.L g.remainder u) := by exact_mod_cast hi.2
  omega

theorem liftAxis_eq_iff {g : Grid} (hg : g.Legal) (x m : ℤ) :
    g.liftAxis x = m ↔ start g m ≤ x ∧ x < start g m + wd g m := by
  constructor
  · rintro rfl
    exact liftAxis_start hg x
  · intro h
    have h' := liftAxis_start hg x
    rw [← start_add_one hg] at h h'
    have hm := start_strictMono hg
    have h1 : m < g.liftAxis x + 1 := hm.lt_iff_lt.mp (h.1.trans_lt h'.2)
    have h2 : g.liftAxis x < m + 1 := hm.lt_iff_lt.mp (h'.1.trans_lt h.2)
    omega

private theorem line_support {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    {x m : ℤ} (h : g.liftAxis x ≠ m) : rawLine φ (wd g m) (x - start g m) = 0 := by
  have hw : 0 < wd g m := by
    have := hg.2.1
    have := wd_eq g m
    omega
  refine rawLine_eq_zero hφ hw ?_
  rw [Ne, liftAxis_eq_iff hg] at h
  omega

private theorem raw_block {φ : ℝ → ℝ} {g : Grid} (hg : g.Legal) {W x : Lattice}
    (h : g.liftIndex x = W) :
    g.raw φ ((W 0 : ZMod g.coarse), (W 1 : ZMod g.coarse))
        ((x 0 : ZMod g.fine), (x 1 : ZMod g.fine)) =
      rawLine φ (wd g (W 0)) (x 0 - start g (W 0)) *
        rawLine φ (wd g (W 1)) (x 1 - start g (W 1)) := by
  have hidx : g.index ((x 0 : ZMod g.fine), (x 1 : ZMod g.fine)) =
      ((W 0 : ZMod g.coarse), (W 1 : ZMod g.coarse)) := by
    have := Pred.Distance.liftIndex_proj g x
    rw [h] at this
    exact this.symm
  have hco (j : Fin 2) : g.coord (W j : ZMod g.coarse).val (x j : ZMod g.fine).val =
      (((x j - start g (W j) : ℤ) : ℝ) - ((wd g (W j) : ℝ) - 1) / 2) / wd g (W j) := by
    have hY : (W j : ZMod g.coarse).val = (W j % (g.coarse : ℤ)).toNat := by
      have := ZMod.val_intCast (n := g.coarse) (W j)
      omega
    have hX : ((x j : ZMod g.fine).val : ℤ) = x j % (g.fine : ℤ) :=
      ZMod.val_intCast (n := g.fine) (x j)
    have hj : g.liftAxis (x j) = W j := congrFun h j
    have hq : W j / (g.coarse : ℤ) = x j / (g.fine : ℤ) := by
      have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
      have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
      have hu : (x j % (g.fine : ℤ)).toNat < g.fine := by
        have := Int.emod_lt_of_pos (x j) hf
        have := Int.emod_nonneg (x j) hf.ne'
        omega
      have ht := axisIndex_lt hg hu
      rw [← hj, Grid.liftAxis, add_comm, Int.add_mul_ediv_right _ _ hc.ne',
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ht), zero_add]
    have hstart : ((x j : ZMod g.fine).val : ℤ) -
        axisStart g.L g.remainder (W j % (g.coarse : ℤ)).toNat = x j - start g (W j) := by
      rw [hX, start, hq]
      have := Int.ediv_mul_add_emod (x j) (g.fine : ℤ)
      omega
    rw [Grid.coord, hY, ← hstart]
    push_cast
    rfl
  rw [Grid.raw, ite_eq_left hidx]
  unfold rawLine
  rw [hco 0, hco 1]

private theorem tsum_pair (a b : ℤ → ℝ) (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ t, 0 ≤ b t) :
    Summable (fun x : Lattice => a (x 0) * b (x 1)) ∧
      ∑' x : Lattice, a (x 0) * b (x 1) = (∑' t, a t) * ∑' t, b t := by
  have hs : Summable (fun p : ℤ × ℤ => a p.1 * b p.2) :=
    ha.mul_of_nonneg hb ha0 hb0
  refine ⟨(finTwoArrowEquiv ℤ).summable_iff.mpr hs, ?_⟩
  refine ((finTwoArrowEquiv ℤ).tsum_eq (fun p : ℤ × ℤ => a p.1 * b p.2)).trans ?_
  exact (ha.tsum_mul_tsum hb hs).symm

private theorem shifted_summable {f : ℤ → ℝ} (hf : Summable f) (s : ℤ) :
    Summable (fun t => f (t - s)) := (Equiv.subRight s).summable_iff.mpr hf

private theorem shifted_tsum (f : ℤ → ℝ) (s : ℤ) : ∑' t, f (t - s) = ∑' t, f t :=
  (Equiv.subRight s).tsum_eq f

/-- The lifted average of a cut grid is a product of two line weights. -/
theorem liftQ_eq {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    (W x : Lattice) :
    g.liftQ φ W x = lineWeight φ (wd g (W 0)) (x 0 - start g (W 0)) *
      lineWeight φ (wd g (W 1)) (x 1 - start g (W 1)) := by
  have hw (j : Fin 2) : 10 ≤ wd g (W j) := by
    have := wd_eq g (W j)
    omega
  let q : ZMod g.coarse × ZMod g.coarse := ((W 0 : ZMod g.coarse), (W 1 : ZMod g.coarse))
  let k := (∑ z, g.raw φ q z)⁻¹
  let a (j : Fin 2) (t : ℤ) := rawLine φ (wd g (W j)) (t - start g (W j))
  have ha (j : Fin 2) : Summable (a j) :=
    shifted_summable (summable_rawLine hφ (by have := hw j; omega)) _
  have hat (j : Fin 2) : ∑' t, a j t = massLine φ (wd g (W j)) :=
    shifted_tsum (rawLine φ (wd g (W j))) _
  have hfac (y : Lattice) : g.liftQ φ W y = k * (a 0 (y 0) * a 1 (y 1)) := by
    by_cases h : g.liftIndex y = W
    · rw [Grid.liftQ, ite_eq_left h]
      change g.raw φ q _ / ∑ z, g.raw φ q z = _
      rw [raw_block hg h]
      exact div_eq_inv_mul _ _
    · rw [Grid.liftQ, ite_eq_right h]
      have h' : g.liftAxis (y 0) ≠ W 0 ∨ g.liftAxis (y 1) ≠ W 1 := by
        by_contra hn
        push Not at hn
        apply h
        funext j
        fin_cases j
        · exact hn.1
        · exact hn.2
      rcases h' with h' | h'
      · rw [show a 0 (y 0) = 0 from line_support hφ hg h', zero_mul, mul_zero]
      · rw [show a 1 (y 1) = 0 from line_support hφ hg h', mul_zero, mul_zero]
  have hsum : ∑' y : Lattice, g.liftQ φ W y = 1 :=
    ((CompactLiftGrid.proof φ hφ g hg hL).2.1 W).2.tsum_eq
  rw [tsum_congr hfac, tsum_mul_left,
    (tsum_pair (a 0) (a 1) (ha 0) (ha 1) (fun _ => rawLine_nonneg hφ _)
      (fun _ => rawLine_nonneg hφ _)).2, hat, hat] at hsum
  rw [hfac x]
  have h0 := (massLine_pos hφ (hw 0)).ne'
  have h1 := (massLine_pos hφ (hw 1)).ne'
  have hk : k = (massLine φ (wd g (W 0)))⁻¹ * (massLine φ (wd g (W 1)))⁻¹ := by
    rw [← mul_inv]
    exact eq_inv_of_mul_eq_one_left hsum
  rw [hk]
  unfold lineWeight
  change _ = a 0 (x 0) / _ * (a 1 (x 1) / _)
  ring

/-- Shift of the block start of a grid against the equal partition. -/
@[expose] noncomputable def defect (g : Grid) (m : ℤ) : ℤ := start g m - g.L * m

private theorem defect_step {g : Grid} (hg : g.Legal) (m : ℤ) :
    defect g m ≤ defect g (m + 1) ∧ defect g (m + 1) ≤ defect g m + 1 := by
  have h := start_add_one hg m
  have := wd_eq g m
  unfold defect
  rw [h, mul_add, mul_one]
  omega

private theorem defect_add {g : Grid} (hg : g.Legal) (m : ℤ) (k : ℕ) :
    defect g m ≤ defect g (m + k) ∧ defect g (m + k) ≤ defect g m + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := defect_step hg (m + k)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    omega

theorem defect_lipschitz {g : Grid} (hg : g.Legal) (a b : ℤ) :
    |defect g a - defect g b| ≤ |a - b| := by
  rcases le_total a b with h | h
  · have hd := defect_add hg a (b - a).toNat
    rw [show a + ((b - a).toNat : ℤ) = b by omega] at hd
    rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (by omega : (0 : ℤ) ≤ b - a),
      abs_of_nonneg (by omega : (0 : ℤ) ≤ defect g b - defect g a)]
    omega
  · have hd := defect_add hg b (a - b).toNat
    rw [show b + ((a - b).toNat : ℤ) = a by omega] at hd
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ a - b),
      abs_of_nonneg (by omega : (0 : ℤ) ≤ defect g a - defect g b)]
    omega

/-- Away from the cut there are no long intervals. -/
theorem regular_of_far {g : Grid} (hg : g.Legal) {m a : ℤ} {u : ℕ}
    (hu : u ≤ min (m % (g.coarse : ℤ)).toNat (g.coarse - (m % (g.coarse : ℤ)).toNat))
    (ha : |a - m| + g.L < u) : wd g a = g.L ∧ defect g a = defect g m := by
  have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
  have h0 := Int.emod_nonneg m hc.ne'
  have h1 := Int.emod_lt_of_pos m hc
  have hr : g.remainder < g.L := hg.2.2.2.1
  have hwd (b : ℤ) (hb : |b - m| + g.L < u) : wd g b = g.L := by
    have hb' := abs_le.mp (le_refl |b - m|)
    have hy : (u : ℤ) ≤ m % (g.coarse : ℤ) ∧ (u : ℤ) ≤ g.coarse - m % (g.coarse : ℤ) := by
      omega
    have he : b % (g.coarse : ℤ) = m % (g.coarse : ℤ) + (b - m) := by
      have : b = (m % (g.coarse : ℤ) + (b - m)) + (m / (g.coarse : ℤ)) * g.coarse := by
        have := Int.ediv_mul_add_emod m (g.coarse : ℤ)
        omega
      conv_lhs => rw [this]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    unfold wd Grid.width
    rw [ite_eq_right (by omega), add_zero]
  refine ⟨hwd a ha, ?_⟩
  have hconst (b : ℤ) (hb : |b - m| + g.L < u) : defect g (b + 1) = defect g b := by
    unfold defect
    rw [start_add_one hg, hwd b hb]
    ring
  have hup (k : ℕ) (hk : (k : ℤ) + g.L < u) : defect g (m + k) = defect g m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hconst, ih (by omega)]
      rw [add_sub_cancel_left, Nat.abs_cast]
      omega
  have hdown (k : ℕ) (hk : (k : ℤ) + g.L < u) : defect g (m - k) = defect g m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : m - ((k + 1 : ℕ) : ℤ) + 1 = m - k := by push_cast; ring
      rw [← ih (by omega), ← he, hconst]
      rw [show m - ((k + 1 : ℕ) : ℤ) - m = -((k + 1 : ℕ) : ℤ) by ring, abs_neg, Nat.abs_cast]
      exact hk
  rcases le_total m a with h | h
  · have he : m + ((a - m).toNat : ℤ) = a := by omega
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ a - m)] at ha
    rw [← he]
    exact hup _ (by omega)
  · have he : m - ((m - a).toNat : ℤ) = a := by omega
    rw [abs_of_nonpos (by omega : a - m ≤ 0)] at ha
    rw [← he]
    exact hdown _ (by omega)

/-- The average of the equal partition aligned at the block `Y`. -/
@[expose] noncomputable def alignedQ (g gbar : Grid) (φ : ℝ → ℝ) (Y W x : Lattice) : ℝ :=
  gbar.liftQ φ W (x - (blockStart g Y - g.L • Y))

private theorem equal_start {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) (m : ℤ) :
    start g m = g.L * m ∧ wd g m = g.L := by
  have hw (b : ℤ) : wd g b = g.L := by
    unfold wd Grid.width
    rw [hr]
    simp
  have h0 : defect g 0 = 0 := by simp [defect, start, axisStart]
  have hconst (b : ℤ) : defect g (b + 1) = defect g b := by
    unfold defect
    rw [start_add_one hg, hw b]
    ring
  have h : defect g m = 0 := by
    induction m using Int.induction_on with
    | zero => exact h0
    | succ k ih => rw [hconst, ih]
    | pred k ih =>
      rw [← ih, ← hconst (-(k : ℤ) - 1)]
      congr 1
      ring
  refine ⟨?_, hw m⟩
  unfold defect at h
  omega

theorem liftQ_equal {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    (hr : g.remainder = 0) (W x : Lattice) :
    g.liftQ φ W x = lineWeight φ g.L (x 0 - g.L * W 0) * lineWeight φ g.L (x 1 - g.L * W 1) := by
  rw [liftQ_eq hφ hg hL, (equal_start hg hr (W 0)).1, (equal_start hg hr (W 0)).2,
    (equal_start hg hr (W 1)).1, (equal_start hg hr (W 1)).2]

theorem alignedQ_eq {φ : ℝ → ℝ} (hφ : IsBump φ) {g gbar : Grid} (hb : gbar.Legal)
    (hL : 10 ≤ gbar.L) (hr : gbar.remainder = 0) (he : gbar.L = g.L) (Y W x : Lattice) :
    alignedQ g gbar φ Y W x =
      lineWeight φ g.L (x 0 - (g.L * W 0 + defect g (Y 0))) *
        lineWeight φ g.L (x 1 - (g.L * W 1 + defect g (Y 1))) := by
  have h (j : Fin 2) : (x - (blockStart g Y - g.L • Y)) j - gbar.L * W j =
      x j - (g.L * W j + defect g (Y j)) := by
    rw [he]
    simp only [Pi.sub_apply, nsmul_eq_mul, blockStart_apply, defect, Pi.mul_apply,
      Pi.natCast_apply]
    ring
  rw [alignedQ, liftQ_equal hφ hb hL hr, h 0, h 1, he]

private theorem product_variation (a a' b b' : ℤ → ℝ) (ha : Summable a) (ha' : Summable a')
    (hb : Summable b) (hb' : Summable b') (ha'0 : ∀ t, 0 ≤ a' t) (hb0 : ∀ t, 0 ≤ b t) :
    Summable (fun x : Lattice => |a (x 0) * b (x 1) - a' (x 0) * b' (x 1)|) ∧
      ∑' x : Lattice, |a (x 0) * b (x 1) - a' (x 0) * b' (x 1)| ≤
        (∑' t, |a t - a' t|) * (∑' t, b t) + (∑' t, a' t) * ∑' t, |b t - b' t| := by
  have h1 := tsum_pair (fun t => |a t - a' t|) b (ha.sub ha').abs hb (fun _ => abs_nonneg _) hb0
  have h2 := tsum_pair a' (fun t => |b t - b' t|) ha' (hb.sub hb').abs ha'0
    (fun _ => abs_nonneg _)
  have hle (x : Lattice) : |a (x 0) * b (x 1) - a' (x 0) * b' (x 1)| ≤
      |a (x 0) - a' (x 0)| * b (x 1) + a' (x 0) * |b (x 1) - b' (x 1)| := by
    have he : a (x 0) * b (x 1) - a' (x 0) * b' (x 1) =
        (a (x 0) - a' (x 0)) * b (x 1) + a' (x 0) * (b (x 1) - b' (x 1)) := by ring
    rw [he]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hb0 _), abs_of_nonneg (ha'0 _)]
  have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (h1.1.add h2.1)
  refine ⟨hs, (hs.tsum_le_tsum hle (h1.1.add h2.1)).trans_eq ?_⟩
  rw [h1.1.tsum_add h2.1, h1.2, h2.2]

/-- The averaging row of a cut grid against the aligned equal row, in `ℓ¹`. -/
theorem liftQ_variation {φ : ℝ → ℝ} (hφ : IsBump φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g gbar : Grid, g.Legal → gbar.Legal → 10 ≤ g.L → gbar.L = g.L →
      gbar.remainder = 0 → ∀ Y W : Lattice,
      Summable (fun x => |g.liftQ φ W x - alignedQ g gbar φ Y W x|) ∧
      (∑' x, |g.liftQ φ W x - alignedQ g gbar φ Y W x|) ≤
        C * (1 + stepNorm (W - Y)) / g.L := by
  obtain ⟨C, hC, hv⟩ := lineWeight_variation hφ
  refine ⟨2 * C, by positivity, fun g gbar hg hb hL he hr Y W => ?_⟩
  have hLr : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  let δ (j : Fin 2) : ℤ := defect g (W j) - defect g (Y j)
  let c (j : Fin 2) : ℤ := g.L * W j + defect g (Y j)
  have hst (j : Fin 2) : start g (W j) = c j + δ j := by
    simp only [c, δ, defect]
    ring
  let a (j : Fin 2) (t : ℤ) := lineWeight φ (wd g (W j)) (t - c j - δ j)
  let a' (j : Fin 2) (t : ℤ) := lineWeight φ g.L (t - c j)
  have hwj (j : Fin 2) : 10 ≤ wd g (W j) := by
    have := wd_eq g (W j)
    omega
  have hsa (j : Fin 2) : Summable (a j) := by
    have h := shifted_summable (summable_lineWeight hφ
      (show 0 < wd g (W j) by have := hwj j; omega)) (c j + δ j)
    exact h.congr fun t => by simp only [a, sub_add_eq_sub_sub]
  have hsa' (j : Fin 2) : Summable (a' j) :=
    shifted_summable (summable_lineWeight hφ (show 0 < g.L by omega)) _
  have hma (j : Fin 2) : ∑' t, a j t = 1 := by
    have h : ∑' t, a j t = ∑' t, lineWeight φ (wd g (W j)) (t - (c j + δ j)) :=
      tsum_congr fun t => by simp only [a, sub_add_eq_sub_sub]
    rw [h, shifted_tsum, tsum_lineWeight hφ (hwj j)]
  have hma' (j : Fin 2) : ∑' t, a' j t = 1 := by
    have h : ∑' t, a' j t = ∑' t, lineWeight φ g.L t := shifted_tsum (lineWeight φ g.L) (c j)
    rw [h, tsum_lineWeight hφ hL]
  have hd (j : Fin 2) : ∑' t, |a j t - a' j t| ≤ C * (1 + |(δ j : ℝ)|) / g.L := by
    have h := (hv g.L (wd g (W j)) hL (wd_eq g (W j)) (δ j)).2
    refine le_of_eq_of_le ?_ h
    exact (Equiv.subRight (c j)).tsum_eq
      (fun t => |lineWeight φ (wd g (W j)) (t - δ j) - lineWeight φ g.L t|)
  have hfun : (fun x => |g.liftQ φ W x - alignedQ g gbar φ Y W x|) =
      fun x : Lattice => |a 0 (x 0) * a 1 (x 1) - a' 0 (x 0) * a' 1 (x 1)| := by
    funext x
    rw [liftQ_eq hφ hg hL, alignedQ_eq hφ hb (by omega) hr he, hst 0, hst 1]
    simp only [a, a', c, sub_add_eq_sub_sub]
  have h := product_variation (a 0) (a' 0) (a 1) (a' 1) (hsa 0) (hsa' 0) (hsa 1) (hsa' 1)
    (fun _ => lineWeight_nonneg hφ _) (fun _ => lineWeight_nonneg hφ _)
  rw [hfun]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [hma, hma', mul_one, one_mul]
  refine (add_le_add (hd 0) (hd 1)).trans ?_
  have hδ (j : Fin 2) : |(δ j : ℝ)| ≤ |((W j - Y j : ℤ) : ℝ)| := by
    exact_mod_cast defect_lipschitz hg (W j) (Y j)
  have hn : |((W 0 - Y 0 : ℤ) : ℝ)| + |((W 1 - Y 1 : ℤ) : ℝ)| = stepNorm (W - Y) := by
    simp only [stepNorm, Pi.sub_apply, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hLr.le
  have h0 := hδ 0
  have h1 := hδ 1
  have hsum : |(δ 0 : ℝ)| + |(δ 1 : ℝ)| ≤ stepNorm (W - Y) := by
    rw [← hn]
    exact add_le_add h0 h1
  nlinarith [mul_le_mul_of_nonneg_left hsum hC.le,
    mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) (stepNorm (W - Y)))]

/-- Far from the cut the two rows agree. -/
theorem liftQ_aligned_eq {φ : ℝ → ℝ} (hφ : IsBump φ) {g gbar : Grid} (hg : g.Legal)
    (hb : gbar.Legal) (hL : 10 ≤ g.L) (he : gbar.L = g.L) (hr : gbar.remainder = 0)
    {Y W : Lattice}
    (hfar : stepNorm (W - Y) + g.L <
      cutDistance ((Periods.square g.coarse g.coarse).proj Y))
    (x : Lattice) : g.liftQ φ W x = alignedQ g gbar φ Y W x := by
  have hv (m : ℤ) : (m : ZMod g.coarse).val = (m % (g.coarse : ℤ)).toNat := by
    have := ZMod.val_intCast (n := g.coarse) m
    omega
  let u := cutDistance ((Periods.square g.coarse g.coarse).proj Y)
  have hu : u = min (min (Y 0 : ZMod g.coarse).val (g.coarse - (Y 0 : ZMod g.coarse).val))
      (min (Y 1 : ZMod g.coarse).val (g.coarse - (Y 1 : ZMod g.coarse).val)) :=
    Pred.Distance.cutDistance_val _
  rw [hv, hv] at hu
  have hreg (j : Fin 2) : wd g (W j) = g.L ∧ defect g (W j) = defect g (Y j) := by
    refine regular_of_far hg (u := u) ?_ ?_
    · rw [hu]
      fin_cases j
      · exact min_le_left _ _
      · exact min_le_right _ _
    · have hj : |W j - Y j| ≤ (stepNorm (W - Y) : ℤ) := by
        rw [← Int.natCast_natAbs, Nat.cast_le]
        unfold stepNorm
        fin_cases j <;> simp
      have : (stepNorm (W - Y) : ℤ) + g.L < u := by exact_mod_cast hfar
      omega
  have hst (j : Fin 2) : start g (W j) = g.L * W j + defect g (Y j) := by
    rw [← (hreg j).2, defect]
    ring
  rw [liftQ_eq hφ hg hL, alignedQ_eq hφ hb (by omega) hr he, hst 0, hst 1, (hreg 0).1,
    (hreg 1).1]

end SigmaModel.GridStrip
