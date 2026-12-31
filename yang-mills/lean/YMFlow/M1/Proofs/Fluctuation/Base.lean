module

public import YMFlow.M1.Proofs.Fluctuation.Paths
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor10

/-!
# The local identity of Step 1 (helper of Fluctuation)

For a link `(r,i)` of the cell of the origin, the field `P_r + 1_{(r,i)} - P_{r+e_i}` (inside the
cell) or `P_r + 1_{(r,i)} - P'_{r'} - T̄row_{(0,i)}` (leaving the cell) is divergence free, hence
`curl* G` with `G` in a box (Statement 4.8); for a field `A` vanishing on the tree this gives
`A_{(r,i)} = Σ_q G(q) curl A(q) + [leaving] (T̄A)_{(0,i)}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- `T̄∇φ = ∇(φ(b·))` on real fields. -/
def TbGrad (p : BlockParams) : Prop :=
  ∀ φ : Pt ℤ → ℝ, p.Tb (grad φ) = grad fun y => φ (coarseZ p.b y)

/-- The half side of the box of Step 1. -/
def Rb (p : BlockParams) : ℕ := Lib.Resolvent.RT p + 2 * p.b + 1

/-- The plaquettes with all links (with both end points) in the box `[-R,R]⁴`. -/
def plaqBox (R : ℕ) : Finset (Plaq ℤ) := by
  classical
  exact ((Fintype.piFinset fun _ : Dir => Finset.Icc (-(R : ℤ)) R) ×ˢ Finset.univ).filter
    fun q : Plaq ℤ => ∀ k, (∀ l, -(R : ℤ) ≤ (q.links k).1 l ∧ (q.links k).1 l ≤ R) ∧
      (∀ l, -(R : ℤ) ≤ (q.links k).tgt l ∧ (q.links k).tgt l ≤ R)

theorem mem_ballLinks_of {R : ℕ} {e : Link ℤ} (h : ∀ l, |e.1 l| ≤ (R : ℤ)) : e ∈ ballLinks R := by
  unfold ballLinks
  refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun l => ?_, Finset.mem_univ _⟩
  have := h l
  rw [abs_le] at this
  exact Finset.mem_Icc.2 this

theorem cell_mem_ball {b R : ℕ} {e : Link ℤ} (hR : b ≤ R) (h : Lib.Taylor.InCell b e.1) : e ∈ ballLinks R :=
  mem_ballLinks_of fun l => by
    have := h l
    rw [abs_le]; constructor <;> omega

theorem readSet_sub_ball (p : BlockParams) (i : Dir) {R : ℕ} (hR : Lib.Resolvent.RT p ≤ R) :
    Lib.Resolvent.readSet p ((0 : Pt ℤ), i) ⊆ ballLinks R := fun e he => by
  have h := Lib.Resolvent.readSet_dist p he
  refine mem_ballLinks_of fun l => ?_
  have := Lib.LatticeSym.abs_le_of_pdist_le h l
  simp only [coarseZ, Pi.zero_apply, mul_zero, sub_zero] at this
  exact this.trans (by exact_mod_cast hR)

/-- The base field. -/
def baseF (p : BlockParams) (r : Pt ℤ) (i : Dir) (e : Link ℤ) : ℝ :=
  pathF r (e.1 - 0, e.2) + (if e = (r, i) then 1 else 0) -
    (if r i + 1 < p.b then pathF (r + unit i) (e.1 - 0, e.2)
      else pathF (r + unit i - coarseZ p.b (unit i)) (e.1 - coarseZ p.b (unit i), e.2) +
        p.TbKern ((0 : Pt ℤ), i) e)

theorem inCell_succ {b : ℕ} {r : Pt ℤ} (hr : Lib.Taylor.InCell b r) (i : Dir) (h : r i + 1 < b) :
    Lib.Taylor.InCell b (r + unit i) := by
  intro l
  simp only [Pi.add_apply, unit, Pi.single_apply]
  by_cases hl : l = i
  · subst hl; simp only [if_true]; have := (hr l).1; omega
  · simp only [hl, if_false, add_zero]; exact hr l

theorem inCell_wrap {b : ℕ} {r : Pt ℤ} (hr : Lib.Taylor.InCell b r) (i : Dir) (h : ¬ r i + 1 < b) :
    Lib.Taylor.InCell b (r + unit i - coarseZ b (unit i)) := by
  intro l
  simp only [Pi.add_apply, Pi.sub_apply, unit, Pi.single_apply, coarseZ]
  by_cases hl : l = i
  · subst hl; simp only [if_true, mul_one]
    have h1 := (hr l).1; have h2 := (hr l).2
    constructor <;> omega
  · simp only [hl, if_false, add_zero, mul_zero, sub_zero]; exact hr l

/-- The pairing of the base field with a field. -/
theorem pair_baseF (p : BlockParams) {r : Pt ℤ} (hr : Lib.Taylor.InCell p.b r) (i : Dir) (A : Field ℤ ℝ) :
    ∑ e ∈ ballLinks (Rb p), baseF p r i e * A e =
      Lib.Taylor.pathSum r (fun g => A (g.1 + 0, g.2)) + A (r, i) -
        (if r i + 1 < p.b then Lib.Taylor.pathSum (r + unit i) (fun g => A (g.1 + 0, g.2))
          else Lib.Taylor.pathSum (r + unit i - coarseZ p.b (unit i))
                         (fun g => A (g.1 + coarseZ p.b (unit i), g.2)) + p.Tb A ((0 : Pt ℤ), i)) := by
  have hbR : p.b ≤ Rb p := by unfold Rb; omega
  have hb2 : 2 * p.b ≤ Rb p := by unfold Rb; omega
  have hS0 : ∀ (r' : Pt ℤ), Lib.Taylor.InCell p.b r' → ∀ α, ∀ t < (r' α).toNat,
      ((Lib.Taylor.pathL r' α t).1 + 0, (Lib.Taylor.pathL r' α t).2) ∈ ballLinks (Rb p) := by
    intro r' hr' α t ht
    simp only [add_zero]
    exact cell_mem_ball (e := Lib.Taylor.pathL r' α t) hbR (Lib.Taylor.pathL_coord hr' α t ht)
  unfold baseF
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [pair_pathF _ r 0 (hS0 r hr), pair_ind _ _ (cell_mem_ball (e := (r, i)) hbR hr)]
  congr 1
  split_ifs with h
  · exact pair_pathF _ _ 0 (hS0 _ (inCell_succ hr i h)) A
  · simp only [add_mul, Finset.sum_add_distrib]
    rw [pair_TbKern p _ _ (readSet_sub_ball p i (by unfold Rb; omega))]
    congr 1
    refine pair_pathF _ _ _ (fun α t ht => ?_) A
    have hc := Lib.Taylor.pathL_coord (inCell_wrap hr i h) α t ht
    refine mem_ballLinks_of fun l => ?_
    have := hc l
    simp only [Pi.add_apply, coarseZ, Lib.Misc.unit_apply]
    rw [abs_le]
    split_ifs <;> constructor <;> nlinarith

theorem pathF_shift_zero (S : Finset (Link ℤ)) (r v : Pt ℤ)
    (hS : ∀ α, ∀ t < (r α).toNat, ((Lib.Taylor.pathL r α t).1 + v, (Lib.Taylor.pathL r α t).2) ∈ S) {e : Link ℤ}
    (he : e ∉ S) : pathF r (e.1 - v, e.2) = 0 := by
  unfold pathF
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun t ht => ?_
  rw [if_neg]
  intro h
  apply he
  have := hS α t (Finset.mem_range.1 ht)
  rw [← h] at this
  simpa using this

theorem ball_mono {R R' : ℕ} (h : R ≤ R') : ballLinks R ⊆ ballLinks R' := fun e he => by
  refine mem_ballLinks_of fun l => ?_
  unfold ballLinks at he
  have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 he).1 l)
  rw [abs_le]; constructor <;> omega

/-- The base field vanishes outside the ball of radius `Rb`. -/
theorem baseF_eq_zero (p : BlockParams) {r : Pt ℤ} (hr : Lib.Taylor.InCell p.b r) (i : Dir) {e : Link ℤ}
    (he : e ∉ ballLinks (Rb p)) : baseF p r i e = 0 := by
  have hbR : p.b ≤ Rb p := by unfold Rb; omega
  have hb2 : 2 * p.b ≤ Rb p := by unfold Rb; omega
  have hS0 : ∀ (r' : Pt ℤ), Lib.Taylor.InCell p.b r' → ∀ α, ∀ t < (r' α).toNat,
      ((Lib.Taylor.pathL r' α t).1 + 0, (Lib.Taylor.pathL r' α t).2) ∈ ballLinks (Rb p) := by
    intro r' hr' α t ht
    simp only [add_zero]
    exact cell_mem_ball (e := Lib.Taylor.pathL r' α t) hbR (Lib.Taylor.pathL_coord hr' α t ht)
  unfold baseF
  rw [pathF_shift_zero _ r 0 (hS0 r hr) he]
  have hne : e ≠ (r, i) := fun h => he (h ▸ cell_mem_ball (e := (r, i)) hbR hr)
  rw [if_neg hne]
  split_ifs with h
  · rw [pathF_shift_zero _ _ 0 (hS0 _ (inCell_succ hr i h)) he]; ring
  · have hT : p.TbKern ((0 : Pt ℤ), i) e = 0 :=
      Lib.Resolvent.TbKern_eq_zero p fun h' => he (readSet_sub_ball p i (by unfold Rb; omega) h')
    rw [hT, pathF_shift_zero (ballLinks (Rb p)) _ _ (fun α t ht => ?_) he]
    · ring
    · have hc := Lib.Taylor.pathL_coord (inCell_wrap hr i h) α t ht
      refine mem_ballLinks_of fun l => ?_
      have := hc l
      simp only [Pi.add_apply, coarseZ, Lib.Misc.unit_apply]
      rw [abs_le]
      split_ifs <;> constructor <;> nlinarith

theorem grad_shift (φ : Pt ℤ → ℝ) (v : Pt ℤ) :
    (fun g : Link ℤ => grad φ (g.1 + v, g.2)) = grad fun x => φ (x + v) := by
  funext g
  simp only [grad, Link.tgt]
  congr 2
  abel

/-- The base field is orthogonal to the gradients. -/
theorem pair_baseF_grad (p : BlockParams) (hg : TbGrad p) {r : Pt ℤ} (hr : Lib.Taylor.InCell p.b r) (i : Dir)
    (φ : Pt ℤ → ℝ) : ∑ e ∈ ballLinks (Rb p), baseF p r i e * grad φ e = 0 := by
  rw [pair_baseF p hr i, grad_shift, grad_shift]
  have hr0 : ∀ r' : Pt ℤ, Lib.Taylor.InCell p.b r' → ∀ l, 0 ≤ r' l := fun r' h l => (h l).1
  rw [pathSum_grad r (hr0 r hr)]
  simp only [add_zero]
  split_ifs with h
  · rw [pathSum_grad _ (hr0 _ (inCell_succ hr i h))]
    simp only [grad, Link.tgt]
    ring
  · rw [pathSum_grad _ (hr0 _ (inCell_wrap hr i h)), hg]
    simp only [grad, Link.tgt, zero_add]
    have e2 : coarseZ p.b 0 = 0 := by funext l; simp [coarseZ]
    rw [e2, sub_add_cancel]
    ring

/-- For a field vanishing on the tree the pairing is `A_{(r,i)} - [leaving] (T̄A)_{(0,i)}`. -/
theorem pair_baseF_tree (p : BlockParams) {r : Pt ℤ} (hr : Lib.Taylor.InCell p.b r) (i : Dir) (A : Field ℤ ℝ)
    (hA : ∀ e, inTree p.b e → A e = 0) :
    ∑ e ∈ ballLinks (Rb p), baseF p r i e * A e =
      A (r, i) - (if r i + 1 < p.b then 0 else p.Tb A ((0 : Pt ℤ), i)) := by
  have hA' : ∀ v : Pt ℤ, ∀ e, inTree p.b e → A (e.1 + coarseZ p.b v, e.2) = 0 :=
    fun v e he => hA _ ((Lib.Graphs.inTree_shift p.b e v).2 he)
  have h0 : (fun g : Link ℤ => A (g.1 + 0, g.2)) = A := by funext g; simp
  rw [pair_baseF p hr i, h0, pathSum_eq_zero p.b r hr A hA]
  split_ifs with h
  · rw [pathSum_eq_zero p.b _ (inCell_succ hr i h) A hA]; ring
  · rw [pathSum_eq_zero p.b _ (inCell_wrap hr i h) _ (hA' (unit i))]; ring

/-- **The local identity**: `A_{(r,i)} = Σ_q G(q) curl A(q) + [leaving] (T̄A)_{(0,i)}` for the fields
vanishing on the tree, with `G` supported on the plaquettes of a fixed box. -/
theorem base_identity (p : BlockParams) (hg : TbGrad p) (hcyc : Cycles.For ℝ) {r : Pt ℤ}
    (hr : Lib.Taylor.InCell p.b r) (i : Dir) :
    ∃ G : Plaq ℤ → ℝ, ∀ A : Field ℤ ℝ, (∀ e, inTree p.b e → A e = 0) →
      A (r, i) = ∑ q ∈ plaqBox (Rb p + 1), G q * curl A q +
        (if r i + 1 < p.b then 0 else p.Tb A ((0 : Pt ℤ), i)) := by
  classical
  set R := Rb p + 1
  have hdiv : divergence (baseF p r i) = 0 :=
    divergence_eq_zero _ _ (fun e he => baseF_eq_zero p hr i he) (pair_baseF_grad p hg hr i)
  have hsupp : ∀ e, ¬ ((∀ l, (fun _ => -(R : ℤ)) l ≤ e.1 l ∧ e.1 l ≤ (fun _ => (R : ℤ)) l) ∧
      (∀ l, (fun _ => -(R : ℤ)) l ≤ e.tgt l ∧ e.tgt l ≤ (fun _ => (R : ℤ)) l)) →
      baseF p r i e = 0 := by
    intro e he
    refine baseF_eq_zero p hr i fun hb => he ⟨fun l => ?_, fun l => ?_⟩
    · unfold ballLinks at hb
      have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hb).1 l)
      constructor <;> simp only [R] <;> push_cast <;> omega
    · unfold ballLinks at hb
      have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hb).1 l)
      have h3 := Lib.Misc.abs_unit_le e.2 l
      rw [abs_le] at h3
      simp only [Link.tgt, Pi.add_apply]
      constructor <;> simp only [R] <;> push_cast <;> omega
  obtain ⟨G, hG, hFG⟩ := hcyc (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) (fun _ => by omega)
    (baseF p r i) hsupp hdiv
  refine ⟨G, fun A hA => ?_⟩
  have hGP : ∀ q ∉ plaqBox R, G q = 0 := by
    intro q hq
    refine hG q fun hin => hq ?_
    unfold plaqBox
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun l => ?_,
      Finset.mem_univ _⟩, fun k => ⟨fun l => hin k |>.1 l, fun l => hin k |>.2 l⟩⟩
    have := (hin 0).1 l
    simpa [Plaq.links] using this
  have hPS : ∀ q ∈ plaqBox R, ∀ k, q.links k ∈ ballLinks R := by
    intro q hq k
    have := (Finset.mem_filter.1 hq).2 k
    exact mem_ballLinks_of fun l => abs_le.2 (this.1 l)
  have h1 := pair_curlStar (ballLinks R) (plaqBox R) G hGP hPS A
  rw [← hFG] at h1
  have h2 : ∑ e ∈ ballLinks R, baseF p r i e * A e = ∑ e ∈ ballLinks (Rb p), baseF p r i e * A e :=
    (Finset.sum_subset (ball_mono (by omega)) fun e _ he => by
      rw [baseF_eq_zero p hr i he, zero_mul]).symm
  rw [h2, pair_baseF_tree p hr i A hA] at h1
  linarith

end YMFlow.M1.Fluctuation
