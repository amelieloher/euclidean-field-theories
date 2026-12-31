module

public import YMFlow.M456.Proofs.GaussianEnergy.Contract
import YMFlow.Lib.Gaussian.PH1
public import YMFlow.Lib.Gaussian.PH2

/-!
# x.gaussianenergy, helper: the trace sums `T(a,b) = Σ a(x,y)Γ(y,z)b(z,w)Γ(w,x)` with `b = K𝔮, 𝔮K`

With `Γ = scalarCov C` bounded and the contractions of `Contract.lean`, `T(a, K𝔮)` and `T(a, 𝔮K)` reduce to
`Σ_{x,y} a(x,y) Σ_{w ∈ S} 𝔮(y,w)Γ(w,x)` and `Σ_{x,y} a(x,y) Σ_{z ∈ S} Γ(y,z)𝔮(z,x)`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ}

/-- `T(a,b) = Σ a(x,y)Γ(y,z)b(z,w)Γ(w,x)`, the trace of the covariance formula. -/
@[expose] def trT (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) (a b : LMat N) : ℝ :=
  ∑' t : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
    a t.1.1 t.1.2 * Γ t.1.2 t.2.1 * b t.2.1 t.2.2 * Γ t.2.2 t.1.1

theorem summable_trT {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} {M : ℝ} (hΓ : ∀ x y, |Γ x y| ≤ M)
    {a b : LMat N} (ha : Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |a p.1 p.2|)
    (hb : Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |b p.1 p.2|) :
    Summable fun t : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) =>
      a t.1.1 t.1.2 * Γ t.1.2 t.2.1 * b t.2.1 t.2.2 * Γ t.2.2 t.1.1 := by
  refine Summable.of_norm_bounded ((Summable.mul_of_nonneg ha hb (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _)).mul_right (M ^ 2)) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have h1 := hΓ t.1.2 t.2.1
  have h2 := hΓ t.2.2 t.1.1
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  have := mul_le_mul h1 h2 (abs_nonneg _) hM
  calc |a t.1.1 t.1.2| * |Γ t.1.2 t.2.1| * |b t.2.1 t.2.2| * |Γ t.2.2 t.1.1|
      = (|a t.1.1 t.1.2| * |b t.2.1 t.2.2|) * (|Γ t.1.2 t.2.1| * |Γ t.2.2 t.1.1|) := by ring
    _ ≤ (|a t.1.1 t.1.2| * |b t.2.1 t.2.2|) * M ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left this (by positivity)

/-- Reduction of `T(a,b)` to the inner sums `Σ_{z,w} Γ(y,z)b(z,w)Γ(w,x)`. -/
theorem trT_eq_inner {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} {M : ℝ} (hΓ : ∀ x y, |Γ x y| ≤ M)
    {a b : LMat N} (ha : Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |a p.1 p.2|)
    (hb : Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |b p.1 p.2|) :
    trT Γ a b = ∑' p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
      a p.1 p.2 * ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), Γ p.2 r.1 * b r.1 r.2 * Γ r.2 p.1 := by
  unfold trT
  rw [(summable_trT hΓ ha hb).tsum_prod]
  refine tsum_congr fun p => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun r => by ring

theorem summable_inner {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} {M : ℝ} (hΓ : ∀ x y, |Γ x y| ≤ M)
    {b : LMat N} (hb : Summable fun p : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |b p.1 p.2|)
    (x y : Link ℤ × LieIdx N) :
    Summable fun r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => Γ y r.1 * b r.1 r.2 * Γ r.2 x := by
  refine Summable.of_norm_bounded (hb.mul_right (M ^ 2)) fun r => ?_
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΓ x y)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |Γ y r.1| * |b r.1 r.2| * |Γ r.2 x| = |b r.1 r.2| * (|Γ y r.1| * |Γ r.2 x|) := by ring
    _ ≤ |b r.1 r.2| * M ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hΓ _ _) (hΓ _ _) (abs_nonneg _) hM) (abs_nonneg _)

/-- The inner sum for `b = K𝔮`: `Σ_{z,w} Γ(y,z)(K𝔮)(z,w)Γ(w,x) = Σ_{w ∈ S} 𝔮(y,w)Γ(w,x)`. -/
theorem inner_kq {C K : Kern} (hkey : KeyId C K) {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    (hKr : ∀ e, Summable fun f => |K e f|) (hKs : K.IsSymm) {S : Finset (Link ℤ × LieIdx N)} {q : LMat N}
    (hq : SuppIn S q) (hs : q.IsSymm) (hv : q.VanishesOnGrad) (x y : Link ℤ × LieIdx N) :
    ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), scalarCov C y r.1 * Lib.Gaussian.kq K q r.1 r.2 * scalarCov C r.2 x
      = ∑ w ∈ S, q y w * scalarCov C w x := by
  have hG := summable_inner (Lib.Gaussian.abs_scalarCov_le (N := N) hM hCb) (summable_kq hKr hKs hq) x y
  have hG' := (Equiv.prodComm (Link ℤ × LieIdx N) (Link ℤ × LieIdx N)).summable_iff.2 hG
  simp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hG'
  rw [← (Equiv.prodComm (Link ℤ × LieIdx N) (Link ℤ × LieIdx N)).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hG'.tsum_prod]
  calc ∑' w, ∑' z, scalarCov C y (w, z).2 * Lib.Gaussian.kq K q (w, z).2 (w, z).1 * scalarCov C (w, z).1 x
      = ∑' w, q y w * scalarCov C w x := by
        refine tsum_congr fun w => ?_
        dsimp only
        rw [tsum_mul_right, contract_kq hkey hq hs hv]
    _ = ∑ w ∈ S, q y w * scalarCov C w x := tsum_eq_sum fun w hw => by rw [hq.right _ hw, zero_mul]

/-- The inner sum for `b = 𝔮K`: `Σ_{z,w} Γ(y,z)(𝔮K)(z,w)Γ(w,x) = Σ_{z ∈ S} Γ(y,z)𝔮(z,x)`. -/
theorem inner_qk {C K : Kern} (hkey : KeyId C K) {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    (hCs : ∀ x y : Link ℤ × LieIdx N, scalarCov C x y = scalarCov C y x) (hKr : ∀ e, Summable fun f => |K e f|) (hKs : K.IsSymm)
    {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (hv : q.VanishesOnGrad)
    (x y : Link ℤ × LieIdx N) :
    ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), scalarCov C y r.1 * Lib.Gaussian.qk K q r.1 r.2 * scalarCov C r.2 x
      = ∑ z ∈ S, scalarCov C y z * q z x := by
  have hG := summable_inner (Lib.Gaussian.abs_scalarCov_le (N := N) hM hCb) (summable_qk hKr hq) x y
  have hG' : Summable fun r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) =>
      scalarCov C y r.1 * (Lib.Gaussian.qk K q r.1 r.2 * scalarCov C r.2 x) := by
    simpa only [mul_assoc] using hG
  calc ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), scalarCov C y r.1 * Lib.Gaussian.qk K q r.1 r.2 * scalarCov C r.2 x
      = ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
          scalarCov C y r.1 * (Lib.Gaussian.qk K q r.1 r.2 * scalarCov C r.2 x) := tsum_congr fun r => mul_assoc _ _ _
    _ = ∑' z, scalarCov C y z * q z x := by
        rw [hG'.tsum_prod]
        refine tsum_congr fun z => ?_
        dsimp only
        rw [tsum_mul_left, contract_qk hkey hCs hKs hq hv]
    _ = ∑ z ∈ S, scalarCov C y z * q z x := tsum_eq_sum fun z hz => by rw [hq.left hz, mul_zero]

end YMFlow.M456.Proofs.GaussianEnergy
