module

public import YMFlow.M456.Proofs.GaussianEnergy.Trace
import YMFlow.Lib.Gaussian.PH1
public import YMFlow.Lib.Gaussian.PH2

/-!
# x.gaussianenergy, helper: the trace sums with `𝒦𝔮`

For `𝔮` supported in a finite set `S`, symmetric and vanishing on gradients, and `Γ = scalarCov C`:
`T(a, 𝒦𝔮) = Σ_{x,y} a(x,y) (h(x,y) + h(y,x))`, `h(x,y) = Σ_{w ∈ S} 𝔮(y,w)Γ(w,x)`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ}

/-- `h(x,y) = Σ_{w ∈ S} 𝔮(y,w)Γ(w,x)`. -/
@[expose] def hcon (C : Kern) (S : Finset (Link ℤ × LieIdx N)) (q : LMat N) : LMat N :=
  fun x y => ∑ w ∈ S, q y w * scalarCov C w x

theorem SuppIn.bound {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) :
    ∀ x y, |q x y| ≤ ∑ p ∈ S ×ˢ S, |q p.1 p.2| := by
  intro x y
  by_cases h : q x y = 0
  · rw [h, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · have hm : (x, y) ∈ S ×ˢ S := Finset.mem_product.2 (hq x y h)
    exact Finset.single_le_sum (f := fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |q p.1 p.2|)
      (fun _ _ => abs_nonneg _) hm

theorem abs_hcon_le {C : Kern} {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (x y : Link ℤ × LieIdx N) :
    |hcon C S q x y| ≤ ∑ _w ∈ S, (∑ p ∈ S ×ˢ S, |q p.1 p.2|) * M := by
  unfold hcon
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hq.bound _ _) (Lib.Gaussian.abs_scalarCov_le hM hCb _ _) (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- A sum against a matrix supported in `S × S` is a finite sum. -/
theorem tsum_supp_eq {S : Finset (Link ℤ × LieIdx N)} {a : LMat N} (ha : SuppIn S a) (F : LMat N) :
    ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), a p.1 p.2 * F p.1 p.2 =
      ∑ x ∈ S, ∑ y ∈ S, a x y * F x y := by
  rw [tsum_eq_sum (s := S ×ˢ S), Finset.sum_product]
  intro p hp
  have : a p.1 p.2 = 0 := by
    by_contra h
    exact hp (Finset.mem_product.2 (ha _ _ h))
  rw [this, zero_mul]

theorem SuppIn.absSummable {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) : q.AbsSummable := by
  refine summable_of_ne_finset_zero (s := S ×ˢ S) fun p hp => ?_
  have : q p.1 p.2 = 0 := by
    by_contra h
    exact hp (Finset.mem_product.2 (hq _ _ h))
  rw [this, abs_zero]

theorem summable_calK {K : Kern} (hKr : ∀ e, Summable fun f => |K e f|) (hKs : K.IsSymm)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) :
    Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |calK K q p.1 p.2| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun p => by rw [Lib.Gaussian.calK_eq_add]; exact abs_add_le _ _)
    ((summable_kq hKr hKs hq).add (summable_qk hKr hq))

/-- `T(a, 𝒦𝔮) = Σ_{x,y} a(x,y)(h(x,y) + h(y,x))`. -/
theorem trT_calK {C K : Kern} (hkey : KeyId C K) {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    (hCs : ∀ x y : Link ℤ × LieIdx N, scalarCov C x y = scalarCov C y x) (hKr : ∀ e, Summable fun f => |K e f|) (hKs : K.IsSymm)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (hs : q.IsSymm) (hv : q.VanishesOnGrad)
    {a : LMat N} (ha : Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |a p.1 p.2|) :
    trT (scalarCov C) a (calK K q) = ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
      a p.1 p.2 * (hcon C S q p.1 p.2 + hcon C S q p.2 p.1) := by
  have hΓ := Lib.Gaussian.abs_scalarCov_le (N := N) hM hCb
  rw [trT_eq_inner hΓ ha (summable_calK hKr hKs hq)]
  refine tsum_congr fun p => ?_
  congr 1
  have h1 := summable_inner hΓ (summable_kq hKr hKs hq) p.1 p.2
  have h2 := summable_inner hΓ (summable_qk hKr hq) p.1 p.2
  calc ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        scalarCov C p.2 r.1 * calK K q r.1 r.2 * scalarCov C r.2 p.1
      = ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
          (scalarCov C p.2 r.1 * Lib.Gaussian.kq K q r.1 r.2 * scalarCov C r.2 p.1 +
            scalarCov C p.2 r.1 * Lib.Gaussian.qk K q r.1 r.2 * scalarCov C r.2 p.1) :=
        tsum_congr fun r => by rw [Lib.Gaussian.calK_eq_add]; ring
    _ = _ := by
        rw [h1.tsum_add h2, inner_kq hkey hM hCb hKr hKs hq hs hv, inner_qk hkey hM hCb hCs hKr hKs hq hv]
        unfold hcon
        congr 1
        exact Finset.sum_congr rfl fun z _ => by rw [hCs, hs, mul_comm]

/-- For `a` symmetric and supported in `S × S`: `Σ a(x,y)(h(x,y) + h(y,x)) = 2Σ_{x,y,w} a(x,y)𝔮(x,w)Γ(y,w)`. -/
theorem tsum_supp_hcon {C : Kern} (hCs : ∀ x y : Link ℤ × LieIdx N, scalarCov C x y = scalarCov C y x) {S : Finset (Link ℤ × LieIdx N)}
    {q : LMat N} {a : LMat N} (ha : SuppIn S a) (has : a.IsSymm) :
    ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), a p.1 p.2 * (hcon C S q p.1 p.2 + hcon C S q p.2 p.1) =
      2 * ∑ x ∈ S, ∑ y ∈ S, ∑ w ∈ S, a x y * q x w * scalarCov C y w := by
  rw [tsum_supp_eq ha (fun x y => hcon C S q x y + hcon C S q y x)]
  have e1 : ∑ x ∈ S, ∑ y ∈ S, a x y * hcon C S q x y = ∑ x ∈ S, ∑ y ∈ S, ∑ w ∈ S, a x y * q x w * scalarCov C y w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    unfold hcon
    rw [Finset.mul_sum, has]
    exact Finset.sum_congr rfl fun w _ => by rw [hCs]; ring
  have e2 : ∑ x ∈ S, ∑ y ∈ S, a x y * hcon C S q y x = ∑ x ∈ S, ∑ y ∈ S, ∑ w ∈ S, a x y * q x w * scalarCov C y w := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    unfold hcon
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [hCs w y]; ring
  simp only [mul_add, Finset.sum_add_distrib, e1, e2]
  ring

theorem hcon_right {C : Kern} {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q)
    (x : Link ℤ × LieIdx N) {y : Link ℤ × LieIdx N} (hy : y ∉ S) : hcon C S q x y = 0 :=
  Finset.sum_eq_zero fun w _ => by rw [hq.left hy, zero_mul]

theorem qk_left {K : Kern} {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q)
    {x : Link ℤ × LieIdx N} (hx : x ∉ S) (y : Link ℤ × LieIdx N) : Lib.Gaussian.qk K q x y = 0 := by
  rw [qk_eq_sum K hq]
  exact Finset.sum_eq_zero fun f _ => by rw [hq.left hx, zero_mul]

/-- `(𝔮K)(x,y) = Σ_{x' ∈ S} 𝔮(x,x')K(x',y)`, `K` on each component. -/
theorem qk_eq_scalar (K : Kern) {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q)
    (x y : Link ℤ × LieIdx N) : Lib.Gaussian.qk K q x y = ∑ x' ∈ S, q x x' * scalarCov K x' y := by
  have h : ∑' x', q x x' * scalarCov K x' y = ∑ x' ∈ S, q x x' * scalarCov K x' y :=
    tsum_eq_sum fun x' hx' => by rw [hq.right x hx', zero_mul]
  rw [← h, tsum_scalarCov_right]
  rfl

theorem summable_mul_hcon {C : Kern} {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) {b : LMat N}
    (hb : Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |b p.1 p.2|) :
    Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => b p.1 p.2 * hcon C S q p.1 p.2 :=
  Summable.of_norm_bounded (hb.mul_right _) fun p => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_hcon_le hM hCb hq _ _) (abs_nonneg _)

/-- `Σ_{x,y} (K𝔮)(x,y) h(x,y) = Σ_{w,y ∈ S} 𝔮(y,w)𝔮(w,y)`. -/
theorem tsum_kq_hcon {C K : Kern} (hkey : KeyId C K) {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    (hKr : ∀ e, Summable fun f => |K e f|) (hKs : K.IsSymm) {S : Finset (Link ℤ × LieIdx N)} {q : LMat N}
    (hq : SuppIn S q) (hs : q.IsSymm) (hv : q.VanishesOnGrad) :
    ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), Lib.Gaussian.kq K q p.1 p.2 * hcon C S q p.1 p.2 =
      ∑ w ∈ S, ∑ y ∈ S, q y w * q w y := by
  have hk := summable_kq hKr hKs hq
  have hsw : ∀ w, Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) =>
      Lib.Gaussian.kq K q p.1 p.2 * (q p.2 w * scalarCov C w p.1) := fun w =>
    Summable.of_norm_bounded (hk.mul_right ((∑ p ∈ S ×ˢ S, |q p.1 p.2|) * M)) fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hq.bound _ _) (Lib.Gaussian.abs_scalarCov_le hM hCb _ _)
        (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)
  unfold hcon
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun w _ => hsw w]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h' := (Equiv.prodComm (Link ℤ × LieIdx N) (Link ℤ × LieIdx N)).summable_iff.2 (hsw w)
  simp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at h'
  rw [← (Equiv.prodComm (Link ℤ × LieIdx N) (Link ℤ × LieIdx N)).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  have hfin : ∑' y, q y w * q w y = ∑ y ∈ S, q y w * q w y :=
    tsum_eq_sum fun y hy => by rw [hq.left hy, zero_mul]
  rw [h'.tsum_prod, ← hfin]
  refine tsum_congr fun y => ?_
  dsimp only
  rw [← contract_kq hkey hq hs hv w y, ← tsum_mul_left]
  exact tsum_congr fun x => by ring

/-- `Σ_{x,y} (𝔮K)(x,y) h(x,y)` is the finite sum over `x, y ∈ S`. -/
theorem tsum_qk_hcon {C K : Kern} {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) :
    ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), Lib.Gaussian.qk K q p.1 p.2 * hcon C S q p.1 p.2 =
      ∑ x ∈ S, ∑ y ∈ S, ∑ x' ∈ S, ∑ w ∈ S, q x x' * scalarCov K x' y * q y w * scalarCov C w x := by
  rw [tsum_eq_sum (s := S ×ˢ S), Finset.sum_product]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [qk_eq_scalar K hq, hcon, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  · intro p hp
    by_cases h1 : p.1 ∈ S
    · have h2 : p.2 ∉ S := fun h2 => hp (Finset.mem_product.2 ⟨h1, h2⟩)
      rw [hcon_right hq _ h2, mul_zero]
    · rw [qk_left hq h1, zero_mul]

/-- `T(𝒦𝔮, 𝒦𝔮) = 2(Σ 𝔮(y,w)𝔮(w,y) + Σ 𝔮(x,x')K(x',y)𝔮(y,w)Γ(w,x))`. -/
theorem trT_calK_self {C K : Kern} (hkey : KeyId C K) {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    (hCs : ∀ x y : Link ℤ × LieIdx N, scalarCov C x y = scalarCov C y x) (hKr : ∀ e, Summable fun f => |K e f|) (hKs : K.IsSymm)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (hs : q.IsSymm) (hv : q.VanishesOnGrad) :
    trT (scalarCov C) (calK K q) (calK K q) = 2 * ((∑ w ∈ S, ∑ y ∈ S, q y w * q w y) +
      ∑ x ∈ S, ∑ y ∈ S, ∑ x' ∈ S, ∑ w ∈ S, q x x' * scalarCov K x' y * q y w * scalarCov C w x) := by
  have hg := summable_calK hKr hKs hq
  have h1 := summable_mul_hcon hM hCb hq hg
  have h2 := (Equiv.prodComm (Link ℤ × LieIdx N) (Link ℤ × LieIdx N)).summable_iff.2 h1
  simp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at h2
  have h2' : Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) =>
      calK K q p.1 p.2 * hcon C S q p.2 p.1 := h2.congr fun p => by rw [Lib.Gaussian.calK_symm hKs hs]
  have hsw : ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), calK K q p.1 p.2 * hcon C S q p.2 p.1 =
      ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), calK K q p.1 p.2 * hcon C S q p.1 p.2 := by
    rw [← (Equiv.prodComm (Link ℤ × LieIdx N) (Link ℤ × LieIdx N)).tsum_eq]
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact tsum_congr fun p => by rw [Lib.Gaussian.calK_symm hKs hs]
  have hsplit : ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), calK K q p.1 p.2 * hcon C S q p.1 p.2 =
      (∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), Lib.Gaussian.kq K q p.1 p.2 * hcon C S q p.1 p.2) +
        ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), Lib.Gaussian.qk K q p.1 p.2 * hcon C S q p.1 p.2 := by
    rw [← (summable_mul_hcon hM hCb hq (summable_kq hKr hKs hq)).tsum_add
      (summable_mul_hcon hM hCb hq (summable_qk hKr hq))]
    exact tsum_congr fun p => by rw [Lib.Gaussian.calK_eq_add, add_mul]
  rw [trT_calK hkey hM hCb hCs hKr hKs hq hs hv hg]
  simp only [mul_add]
  rw [h1.tsum_add h2', hsw, hsplit, tsum_kq_hcon hkey hM hCb hKr hKs hq hs hv, tsum_qk_hcon hq]
  ring

end YMFlow.M456.Proofs.GaussianEnergy
