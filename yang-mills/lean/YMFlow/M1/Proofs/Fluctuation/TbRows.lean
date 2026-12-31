module

public import YMFlow.M1.Proofs.Fluctuation.Coercive
public import YMFlow.M1.Proofs.Fluctuation.Decay
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Rows and columns of `T̄` and of `T̄*T̄` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- A bound for the number of fine links read at a coarse link. -/
def readCard (p : BlockParams) : ℕ :=
  ((Fintype.piFinset fun _ : Fin p.r => centredCube p.b) ×ˢ Finset.range p.b).card +
    2 * (ballLinks (p.R₀ * p.b)).card

theorem card_readSet_le (p : BlockParams) (f : Link ℤ) : (Lib.Resolvent.readSet p f).card ≤ readCard p := by
  unfold Lib.Resolvent.readSet readCard
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le
    ((((Fintype.piFinset fun _ : Fin p.r => centredCube p.b) ×ˢ Finset.range p.b).image
      (fun cj => (coarseZ p.b f.1 + ∑ k, cj.1 k + (cj.2 : ℤ) • unit f.2, f.2))))
    ((ballLinks (p.R₀ * p.b)).image (fun g => (g.1 + coarseZ p.b f.tgt, g.2)))
  have h2 := Finset.card_image_le (s := (Fintype.piFinset fun _ : Fin p.r => centredCube p.b) ×ˢ
    Finset.range p.b) (f := fun cj => (coarseZ p.b f.1 + ∑ k, cj.1 k + (cj.2 : ℤ) • unit f.2, f.2))
  have h3 := Finset.card_image_le (s := ballLinks (p.R₀ * p.b))
    (f := fun g : Link ℤ => (g.1 + coarseZ p.b f.tgt, g.2))
  have h4 := Finset.card_image_le (s := ballLinks (p.R₀ * p.b))
    (f := fun g : Link ℤ => (g.1 + coarseZ p.b f.1, g.2))
  omega

/-- The number of coarse links of `colSet`. -/
def colCard (p : BlockParams) : ℕ := (2 * (Lib.Resolvent.RT p + p.b) + 1) ^ 4 * 4

theorem card_colSet (p : BlockParams) (e : Link ℤ) : (Lib.Resolvent.colSet p e).card = colCard p := by
  unfold Lib.Resolvent.colSet colCard
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fin]
  have h : ∀ l : Dir, (Lib.Misc.cellOf p.b e.1 l + ((Lib.Resolvent.RT p + p.b : ℕ) : ℤ) + 1 -
      (Lib.Misc.cellOf p.b e.1 l - ((Lib.Resolvent.RT p + p.b : ℕ) : ℤ))).toNat = 2 * (Lib.Resolvent.RT p + p.b) + 1 := fun l => by
    omega
  simp only [Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The rows of `T̄`. -/
theorem TbKern_row (p : BlockParams) :
    Lib.Misc.RowB p.TbKern (readCard p * Lib.Resolvent.Ct p) := fun f => by
  have hz : ∀ e ∉ Lib.Resolvent.readSet p f, |p.TbKern f e| = 0 := fun e he => by
    rw [Lib.Resolvent.TbKern_eq_zero p he, abs_zero]
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  calc ∑ e ∈ Lib.Resolvent.readSet p f, |p.TbKern f e| ≤ ∑ _e ∈ Lib.Resolvent.readSet p f, Lib.Resolvent.Ct p :=
        Finset.sum_le_sum fun e _ => Lib.Resolvent.abs_TbKern_le p f e
    _ = (Lib.Resolvent.readSet p f).card * Lib.Resolvent.Ct p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ readCard p * Lib.Resolvent.Ct p := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_readSet_le p f) (Lib.Resolvent.Ct_nonneg p)

/-- The columns of `T̄`. -/
theorem TbKern_col (p : BlockParams) (hb : 1 ≤ p.b) :
    Lib.Misc.RowB (Lib.Misc.ktr p.TbKern) (colCard p * Lib.Resolvent.Ct p) := fun e => by
  have hz : ∀ f ∉ Lib.Resolvent.colSet p e, |Lib.Misc.ktr p.TbKern e f| = 0 := fun f hf => by
    simp only [Lib.Misc.ktr]
    by_contra h
    exact hf (Lib.Resolvent.mem_colSet p hb fun h' => h (by rw [h', abs_zero]))
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  calc ∑ f ∈ Lib.Resolvent.colSet p e, |Lib.Misc.ktr p.TbKern e f| ≤ ∑ _f ∈ Lib.Resolvent.colSet p e, Lib.Resolvent.Ct p :=
        Finset.sum_le_sum fun f _ => Lib.Resolvent.abs_TbKern_le p f e
    _ = colCard p * Lib.Resolvent.Ct p := by rw [Finset.sum_const, nsmul_eq_mul, card_colSet]

/-! ## `T̄*T̄` -/

/-- The kernel of `T̄*T̄`. -/
def ttk (p : BlockParams) : Kern := fun e e' => ∑' f, p.TbKern f e * p.TbKern f e'

theorem ttk_eq_sum (p : BlockParams) (hb : 1 ≤ p.b) (e e' : Link ℤ) :
    ttk p e e' = ∑ f ∈ Lib.Resolvent.colSet p e, p.TbKern f e * p.TbKern f e' := by
  unfold ttk
  rw [tsum_eq_sum]
  intro f hf
  rw [Lib.Resolvent.TbKern_col_zero p hb e f hf, zero_mul]

theorem ttk_symm (p : BlockParams) (e e' : Link ℤ) : ttk p e e' = ttk p e' e := by
  unfold ttk
  exact tsum_congr fun f => mul_comm _ _

theorem Mker_eq (p : BlockParams) (K : Kern) : Mker p K = K + ttk p := rfl

/-- The row bound of `T̄*T̄`. -/
def SttB (p : BlockParams) : ℝ := colCard p * Lib.Resolvent.Ct p * (readCard p * Lib.Resolvent.Ct p)

theorem ttk_row (p : BlockParams) (hb : 1 ≤ p.b) : Lib.Misc.RowB (ttk p) (SttB p) := fun e => by
  have hrow := TbKern_row p
  have hpt : ∀ e', |ttk p e e'| ≤ ∑ f ∈ Lib.Resolvent.colSet p e, |p.TbKern f e| * |p.TbKern f e'| := by
    intro e'
    rw [ttk_eq_sum p hb]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun f _ => abs_mul _ _
  have hs : Summable fun e' => ∑ f ∈ Lib.Resolvent.colSet p e, |p.TbKern f e| * |p.TbKern f e'| :=
    summable_sum fun f _ => (hrow f).1.mul_left _
  have h1 : Summable fun e' => |ttk p e e'| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hs
  refine ⟨h1, (Summable.tsum_le_tsum hpt h1 hs).trans ?_⟩
  rw [Summable.tsum_finsetSum fun f _ => (hrow f).1.mul_left _]
  calc ∑ f ∈ Lib.Resolvent.colSet p e, ∑' e', |p.TbKern f e| * |p.TbKern f e'|
      = ∑ f ∈ Lib.Resolvent.colSet p e, |p.TbKern f e| * ∑' e', |p.TbKern f e'| :=
        Finset.sum_congr rfl fun f _ => tsum_mul_left
    _ ≤ ∑ _f ∈ Lib.Resolvent.colSet p e, Lib.Resolvent.Ct p * (readCard p * Lib.Resolvent.Ct p) :=
        Finset.sum_le_sum fun f _ => mul_le_mul (Lib.Resolvent.abs_TbKern_le p f e) (hrow f).2
          (tsum_nonneg fun _ => abs_nonneg _) (Lib.Resolvent.Ct_nonneg p)
    _ = SttB p := by rw [Finset.sum_const, nsmul_eq_mul, card_colSet, SttB]; ring

theorem SttB_nonneg (p : BlockParams) : 0 ≤ SttB p := by
  have := Lib.Resolvent.Ct_nonneg p
  unfold SttB; positivity

theorem ttk_col (p : BlockParams) (hb : 1 ≤ p.b) : Lib.Misc.RowB (Lib.Misc.ktr (ttk p)) (SttB p) := fun e => by
  have h := ttk_row p hb e
  simp only [Lib.Misc.ktr]
  simp only [ttk_symm p _ e]
  exact h

/-- The range of `T̄*T̄`. -/
theorem ttk_range (p : BlockParams) {e e' : Link ℤ} (h : ttk p e e' ≠ 0) :
    ldist e e' ≤ 2 * Lib.Resolvent.RT p := by
  unfold ttk at h
  obtain ⟨f, hf⟩ : ∃ f, p.TbKern f e * p.TbKern f e' ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h (by simp [hc])
  have h1 := Lib.Resolvent.TbKern_ne_zero_dist p (left_ne_zero_of_mul hf)
  have h2 := Lib.Resolvent.TbKern_ne_zero_dist p (right_ne_zero_of_mul hf)
  have h3 := pdist_triangle e.1 (coarseZ p.b f.1) e'.1
  have h4 : pdist (coarseZ p.b f.1) e'.1 = pdist e'.1 (coarseZ p.b f.1) :=
    ldist_comm ((coarseZ p.b f.1), 0) (e'.1, 0)
  unfold ldist
  omega

end YMFlow.M1.Fluctuation
