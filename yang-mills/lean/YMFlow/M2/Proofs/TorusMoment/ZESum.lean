module

public import YMFlow.M2.Proofs.TorusMoment.ZE
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.FlowData
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# The kernel of the terms `E_X` on `ℤ⁴`: summability and rows

For fixed links `l, l'` only finitely many terms `(σ, X, e₀, y)` have a nonzero block: `σ(lift e + y) = l`
fixes `y`. The row `(0,i) → (z,i')` of the kernel is a finite sum over `(σ, X, e₀, e, e')`, the
translation `y` being fixed by `σ(lift e + y) = (0,i)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem lamL_add (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (e : Link (Torus L)) :
    lamL σ e₀ y e = ((lamL σ e₀ 0 e).1 + Lib.LatticeSym.ap σ y, σ.1 e.2) := by
  unfold lamL
  refine Prod.ext ?_ ?_
  · rw [Lib.LatticeSym.lk_base, Lib.LatticeSym.lk_base, Lib.LatticeSym.ap_add, Lib.LatticeSym.ap_add, Lib.LatticeSym.ap_zero']
    simp only [add_zero]
    abel
  · rw [Lib.LatticeSym.linkMap_snd]

theorem y_of_lamL {σ : PointSym} {e₀ : Link (Torus L)} {y : Pt ℤ} {e : Link (Torus L)} {l : Link ℤ}
    (h : lamL σ e₀ y e = l) :
    y = (Lib.LatticeSym.linkMap (inversePointSym σ) l).1 - (liftNear e₀ e).1 := by
  have h1 := congrArg (Lib.LatticeSym.linkMap (inversePointSym σ)) h
  unfold lamL at h1
  rw [Lib.LatticeSym.lk_inv_lk] at h1
  rw [← h1]
  simp

/-- The translation which brings the torus link `e` to the origin. -/
def y0 (σ : PointSym) (e₀ e : Link (Torus L)) : Pt ℤ :=
  Lib.LatticeSym.ap (inversePointSym σ) (-(lamL σ e₀ 0 e).1)

/-- The difference of the images of `e'` and `e`. -/
def dlt (σ : PointSym) (e₀ e e' : Link (Torus L)) : Pt ℤ := (lamL σ e₀ 0 e').1 - (lamL σ e₀ 0 e).1

theorem lamL_y0 (σ : PointSym) (e₀ e e' : Link (Torus L)) :
    lamL σ e₀ (y0 σ e₀ e) e' = (dlt σ e₀ e e', σ.1 e'.2) := by
  rw [lamL_add, y0, Lib.LatticeSym.ap_inv_ap, dlt, sub_eq_add_neg]

theorem lamC_ne_y0 {σ : PointSym} {e₀ : Link (Torus L)} {y : Pt ℤ} (e : Link (Torus L)) (i : Dir)
    (hy : y ≠ y0 σ e₀ e) : lamC σ e₀ y ((0 : Pt ℤ), i) e = 0 := by
  unfold lamC
  rw [if_neg]
  intro h
  apply hy
  rw [lamL_add] at h
  have h1 : (lamL σ e₀ 0 e).1 + Lib.LatticeSym.ap σ y = 0 := congrArg Prod.fst h
  have h2 : Lib.LatticeSym.ap σ y = -(lamL σ e₀ 0 e).1 := eq_neg_of_add_eq_zero_right h1
  rw [y0, ← h2, Lib.LatticeSym.ap_ap_inv]

theorem lamC_y0_zero (σ : PointSym) (e₀ e : Link (Torus L)) (i : Dir) :
    lamC σ e₀ (y0 σ e₀ e) ((0 : Pt ℤ), i) e = if σ.1 e.2 = i then Lib.LatticeSym.sg σ (0, e.2) else 0 := by
  unfold lamC
  rw [lamL_y0, dlt, sub_self]
  simp only [Prod.mk.injEq, true_and]
  rfl

theorem lamC_y0_ne (σ : PointSym) (e₀ e e' : Link (Torus L)) (z : Pt ℤ) (i' : Dir)
    (hz : z ≠ dlt σ e₀ e e') : lamC σ e₀ (y0 σ e₀ e) (z, i') e' = 0 := by
  unfold lamC
  rw [lamL_y0, if_neg]
  intro h
  exact hz (congrArg Prod.fst h).symm

theorem lamC_y0_dlt (σ : PointSym) (e₀ e e' : Link (Torus L)) (i' : Dir) :
    lamC σ e₀ (y0 σ e₀ e) (dlt σ e₀ e e', i') e' =
      if σ.1 e'.2 = i' then Lib.LatticeSym.sg σ (0, e'.2) else 0 := by
  unfold lamC
  rw [lamL_y0]
  simp only [Prod.mk.injEq, true_and]
  rfl

theorem summable_single {β M : Type*} [AddCommMonoid M] [TopologicalSpace M] (f : β → M) (b : β) (h : ∀ x, x ≠ b → f x = 0) : Summable f :=
  summable_of_ne_finset_zero (s := {b}) fun x hx => h x (by simpa using hx)

/-! ## The index set and the kernel -/

variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}
variable (d : AdmissibleData N c C Cj L α H) {ι : Type} [Fintype ι]
  (Xf : ι → Finset (Link (Torus L))) (κf : ι → ℝ)

/-- The scalar kernel of the term `q = ((σ, a), (e₀, y))`. -/
def kq (q : (PointSym × ι) × (Link (Torus L) × Pt ℤ)) (l l' : Link ℤ) : ℝ :=
  kE d (κf q.1.2) (Xf q.1.2) q.1.1 q.2.1 q.2.2 l l'

theorem exists_of_kE {κ : ℝ} {X : Finset (Link (Torus L))} {σ : PointSym} {e₀ : Link (Torus L)}
    {y : Pt ℤ} {l l' : Link ℤ} (h : kE d κ X σ e₀ y l l' ≠ 0) : ∃ e, lamL σ e₀ y e = l := by
  unfold kE at h
  split_ifs at h with he
  · obtain ⟨e, -, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    obtain ⟨e', -, h''⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    refine ⟨e, ?_⟩
    by_contra hc
    apply h''
    simp [lamC, hc]
  · exact absurd rfl h

theorem summable_of_kq (l l' : Link ℤ) (f : (PointSym × ι) × (Link (Torus L) × Pt ℤ) → ℝ)
    (hf : ∀ q, f q ≠ 0 → kq d Xf κf q l l' ≠ 0) : Summable f := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.univ.image
    (fun r : (PointSym × ι) × (Link (Torus L) × Link (Torus L)) =>
      ((r.1, (r.2.1, (Lib.LatticeSym.linkMap (inversePointSym r.1.1) l).1 - (liftNear r.2.1 r.2.2).1)) :
        (PointSym × ι) × (Link (Torus L) × Pt ℤ)))) fun q hq => ?_
  by_contra h
  obtain ⟨⟨σ, a⟩, e₀, y⟩ := q
  obtain ⟨e, he⟩ := exists_of_kE d (hf _ h)
  dsimp only at he
  have hy := y_of_lamL he
  subst hy
  exact hq (Finset.mem_image.2 ⟨((σ, a), (e₀, e)), Finset.mem_univ _, rfl⟩)

/-- The row `(0,i) → (z,i')` of the kernel, a finite sum. -/
def rowE (i i' : Dir) (z : Pt ℤ) : ℝ :=
  ∑ σ : PointSym, ∑ a : ι, ∑ e₀ : Link (Torus L),
    if e₀ ∈ Xf a then κf a * ∑ e, ∑ e', lamC σ e₀ (y0 σ e₀ e) ((0 : Pt ℤ), i) e *
      lamC σ e₀ (y0 σ e₀ e) (z, i') e' * hX d (Xf a) e e' else 0

theorem tsum_y (σ : PointSym) (e₀ e e' : Link (Torus L)) (i : Dir) (l' : Link ℤ) (h : ℝ) :
    ∑' y : Pt ℤ, lamC σ e₀ y ((0 : Pt ℤ), i) e * lamC σ e₀ y l' e' * h =
      lamC σ e₀ (y0 σ e₀ e) ((0 : Pt ℤ), i) e * lamC σ e₀ (y0 σ e₀ e) l' e' * h :=
  tsum_eq_single _ fun y hy => by rw [lamC_ne_y0 e i hy, zero_mul, zero_mul]

theorem summable_y (σ : PointSym) (e₀ e e' : Link (Torus L)) (i : Dir) (l' : Link ℤ) (h : ℝ) :
    Summable fun y : Pt ℤ => lamC σ e₀ y ((0 : Pt ℤ), i) e * lamC σ e₀ y l' e' * h :=
  summable_single _ (y0 σ e₀ e) fun y hy => by rw [lamC_ne_y0 e i hy, zero_mul, zero_mul]

theorem tsum_kE_y (κ : ℝ) (X : Finset (Link (Torus L))) (σ : PointSym) (e₀ : Link (Torus L))
    (i i' : Dir) (z : Pt ℤ) :
    ∑' y : Pt ℤ, kE d κ X σ e₀ y ((0 : Pt ℤ), i) (z, i') =
      if e₀ ∈ X then κ * ∑ e, ∑ e', lamC σ e₀ (y0 σ e₀ e) ((0 : Pt ℤ), i) e *
        lamC σ e₀ (y0 σ e₀ e) (z, i') e' * hX d X e e' else 0 := by
  unfold kE
  split_ifs with he
  · rw [tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum fun e _ => summable_sum fun e' _ => summable_y σ e₀ e e' i _ _]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Summable.tsum_finsetSum fun e' _ => summable_y σ e₀ e e' i _ _]
    exact Finset.sum_congr rfl fun e' _ => tsum_y σ e₀ e e' i _ _
  · exact tsum_zero

theorem tsum_kq_row (i i' : Dir) (z : Pt ℤ) :
    ∑' q, kq d Xf κf q ((0 : Pt ℤ), i) (z, i') = rowE d Xf κf i i' z := by
  have hs : Summable fun q => kq d Xf κf q ((0 : Pt ℤ), i) (z, i') :=
    summable_of_kq d Xf κf _ _ _ fun q h => h
  rw [hs.tsum_prod, tsum_fintype (L := SummationFilter.unconditional _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun a _ => ?_
  rw [(hs.prod_factor (σ, a)).tsum_prod, tsum_fintype (L := SummationFilter.unconditional _)]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  exact tsum_kE_y d (κf a) (Xf a) σ e₀ i i' z

theorem summable_rowE (i i' : Dir) (f : Pt ℤ → ℝ) (hf : ∀ z, f z ≠ 0 → rowE d Xf κf i i' z ≠ 0) :
    Summable f := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.univ.image
    (fun r : PointSym × (Link (Torus L) × Link (Torus L) × Link (Torus L)) =>
      dlt r.1 r.2.1 r.2.2.1 r.2.2.2)) fun z hz => ?_
  by_contra h
  have h1 := hf z h
  unfold rowE at h1
  obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨a, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨e₀, -, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  split_ifs at h4 with he
  · obtain ⟨e, -, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h4)
    obtain ⟨e', -, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
    apply hz
    by_cases hd : z = dlt σ e₀ e e'
    · exact Finset.mem_image.2 ⟨(σ, (e₀, e, e')), Finset.mem_univ _, hd.symm⟩
    · exact absurd (by rw [lamC_y0_ne σ e₀ e e' z i' hd, mul_zero, zero_mul]) h6
  · exact h4 rfl

end YMFlow.M2.Proofs.TorusMoment
