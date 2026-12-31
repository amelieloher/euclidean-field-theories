module

public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.Gaussian.PH2

/-!
# x.gaussianenergy, helper: the contractions `Γ·(K𝔮) = 𝔮`, `(𝔮K)·Γ = 𝔮` (13:312)

The two halves of `𝒦𝔮 = K𝔮 + 𝔮K` (`kq`, `qk`), their finite-sum forms for a finitely supported `𝔮`, their absolute
summability, and the contractions with `Γ = scalarCov C`, from the identity `Σ_x C(e,x)(Ku)(x) = u(e)` on the
finitely supported fields orthogonal to the gradients (hypothesis `hkey`, proved in `Fourier.lean`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ}

/-- A matrix supported in `S × S`. -/
@[expose] def SuppIn (S : Finset (Link ℤ × LieIdx N)) (q : LMat N) : Prop := ∀ x y, q x y ≠ 0 → x ∈ S ∧ y ∈ S

theorem SuppIn.left {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (h : SuppIn S q) {x : Link ℤ × LieIdx N}
    (hx : x ∉ S) (y : Link ℤ × LieIdx N) : q x y = 0 := by
  by_contra h'
  exact hx (h x y h').1

theorem SuppIn.right {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (h : SuppIn S q) (x : Link ℤ × LieIdx N)
    {y : Link ℤ × LieIdx N} (hy : y ∉ S) : q x y = 0 := by
  by_contra h'
  exact hy (h x y h').2

/-- The finite set of the links of `S`. -/
@[expose] def linksOf (S : Finset (Link ℤ × LieIdx N)) : Finset (Link ℤ) := S.image Prod.fst

theorem mem_linksOf {S : Finset (Link ℤ × LieIdx N)} {f : Link ℤ} {a : LieIdx N} (h : (f, a) ∈ S) :
    f ∈ linksOf S :=
  Finset.mem_image_of_mem Prod.fst h

theorem kq_eq_sum (K : Kern) {q : LMat N} {S : Finset (Link ℤ × LieIdx N)} (hq : SuppIn S q)
    (x y : Link ℤ × LieIdx N) : Lib.Gaussian.kq K q x y = ∑ f ∈ linksOf S, K x.1 f * q (f, x.2) y := by
  unfold Lib.Gaussian.kq
  refine tsum_eq_sum fun f hf => ?_
  rw [hq.left (fun h => hf (mem_linksOf h)), mul_zero]

theorem qk_eq_sum (K : Kern) {q : LMat N} {S : Finset (Link ℤ × LieIdx N)} (hq : SuppIn S q)
    (x y : Link ℤ × LieIdx N) : Lib.Gaussian.qk K q x y = ∑ f ∈ linksOf S, q x (f, y.2) * K f y.1 := by
  unfold Lib.Gaussian.qk
  refine tsum_eq_sum fun f hf => ?_
  rw [hq.right x (fun h => hf (mem_linksOf h)), zero_mul]

private theorem summable_fin_supp {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (f : Link ℤ) :
    Summable fun v : LieIdx N × (Link ℤ × LieIdx N) => |q (f, v.1) v.2| := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.univ ×ˢ S) fun v hv => ?_
  have : v.2 ∉ S := fun h => hv (Finset.mem_product.2 ⟨Finset.mem_univ _, h⟩)
  rw [hq.right _ this, abs_zero]

private theorem summable_fin_supp' {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (f : Link ℤ) :
    Summable fun v : (Link ℤ × LieIdx N) × LieIdx N => |q v.1 (f, v.2)| := by
  classical
  refine summable_of_ne_finset_zero (s := S ×ˢ Finset.univ) fun v hv => ?_
  have : v.1 ∉ S := fun h => hv (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
  rw [hq.left this, abs_zero]

/-- `K𝔮` is absolutely summable. -/
theorem summable_kq {K : Kern} (hKr : ∀ e, Summable fun f => |K e f|) (hKs : K.IsSymm)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) :
    Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |Lib.Gaussian.kq K q p.1 p.2| := by
  have hf : ∀ f, Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) =>
      |K p.1.1 f| * |q (f, p.1.2) p.2| := fun f => by
    have h := Summable.mul_of_nonneg ((hKr f).congr fun x => by rw [hKs f x])
      (summable_fin_supp hq f) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    exact (Equiv.prodAssoc (Link ℤ) (LieIdx N) (Link ℤ × LieIdx N)).summable_iff.2 h
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
    (summable_sum (s := linksOf S) fun f _ => hf f)
  rw [kq_eq_sum K hq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun f _ => abs_mul _ _))

/-- `𝔮K` is absolutely summable. -/
theorem summable_qk {K : Kern} (hKr : ∀ e, Summable fun f => |K e f|)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) :
    Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |Lib.Gaussian.qk K q p.1 p.2| := by
  let e : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) ≃ Link ℤ × ((Link ℤ × LieIdx N) × LieIdx N) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun z => (z.2.1, (z.1, z.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hf : ∀ f, Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) =>
      |q p.1 (f, p.2.2)| * |K f p.2.1| := fun f => by
    have h := Summable.mul_of_nonneg (hKr f) (summable_fin_supp' hq f) (fun _ => abs_nonneg _)
      (fun _ => abs_nonneg _)
    exact (e.summable_iff.2 h).congr fun p => mul_comm _ _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
    (summable_sum (s := linksOf S) fun f _ => hf f)
  rw [qk_eq_sum K hq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun f _ => abs_mul _ _))

/-- The identity `Σ_x C(e,x)(Ku)(x) = u(e)` on the finitely supported fields orthogonal to the gradients. -/
@[expose] def KeyId (C K : Kern) : Prop :=
  ∀ (u : Field ℤ ℝ) (L : Finset (Link ℤ)), (∀ e ∉ L, u e = 0) →
    (∀ φ : Pt ℤ →₀ ℝ, ∑' e, u e * gradFin φ e = 0) → ∀ e, ∑' x, C e x * K.act u x = u e

private theorem tsum_scalarCov_left (C : Kern) (F : Link ℤ × LieIdx N → ℝ) (w : Link ℤ × LieIdx N) :
    ∑' x, scalarCov C w x * F x = ∑' x₁, C w.1 x₁ * F (x₁, w.2) := by
  classical
  have hinj : Function.Injective fun x₁ : Link ℤ => ((x₁, w.2) : Link ℤ × LieIdx N) :=
    fun a b h => (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · simp [scalarCov]
  · intro x hx
    refine ⟨x.1, Prod.ext rfl ?_⟩
    by_contra h
    have h' : w.2 ≠ x.2 := fun e => h (by simpa using e)
    exact hx (by simp [scalarCov, h'])

theorem tsum_scalarCov_right (C : Kern) (F : Link ℤ × LieIdx N → ℝ) (z : Link ℤ × LieIdx N) :
    ∑' y, F y * scalarCov C y z = ∑' y₁, F (y₁, z.2) * C y₁ z.1 := by
  classical
  have hinj : Function.Injective fun y₁ : Link ℤ => ((y₁, z.2) : Link ℤ × LieIdx N) :=
    fun a b h => (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · simp [scalarCov]
  · intro y hy
    refine ⟨y.1, Prod.ext rfl ?_⟩
    by_contra h
    have h' : y.2 ≠ z.2 := fun e => h (by simpa using e.symm)
    exact hy (by simp [scalarCov, h'])

/-- The contraction `Σ_x Γ(w,x)(K𝔮)(x,y) = 𝔮(w,y)` (`C_mK_m = Π`, `Π𝔮 = 𝔮`). -/
theorem contract_kq {C K : Kern} (hkey : KeyId C K) {S : Finset (Link ℤ × LieIdx N)} {q : LMat N}
    (hq : SuppIn S q) (hs : q.IsSymm) (hv : q.VanishesOnGrad) (w y : Link ℤ × LieIdx N) :
    ∑' x, scalarCov C w x * Lib.Gaussian.kq K q x y = q w y := by
  rw [tsum_scalarCov_left]
  have h := hkey (fun f => q (f, w.2) y) (linksOf S)
    (fun f hf => hq.left (fun h => hf (mem_linksOf h)) y)
    (fun φ => by simpa only [hs _ y] using hv φ y w.2) w.1
  exact h

/-- The contraction `Σ_y (𝔮K)(x,y)Γ(y,z) = 𝔮(x,z)`. -/
theorem contract_qk {C K : Kern} (hkey : KeyId C K) (hCs : ∀ x y : Link ℤ × LieIdx N, scalarCov C x y = scalarCov C y x) (hKs : K.IsSymm)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (hv : q.VanishesOnGrad)
    (x z : Link ℤ × LieIdx N) :
    ∑' y, Lib.Gaussian.qk K q x y * scalarCov C y z = q x z := by
  rw [tsum_scalarCov_right]
  have h := hkey (fun f => q x (f, z.2)) (linksOf S)
    (fun f hf => hq.right x (fun h => hf (mem_linksOf h))) (fun φ => hv φ x z.2) z.1
  refine Eq.trans (tsum_congr fun y₁ => ?_) h
  have hC := hCs (y₁, z.2) z
  simp only [scalarCov, if_true] at hC
  rw [mul_comm, hC]
  unfold Lib.Gaussian.qk Kern.act
  congr 1
  exact tsum_congr fun f => by rw [hKs, smul_eq_mul, mul_comm]

end YMFlow.M456.Proofs.GaussianEnergy
