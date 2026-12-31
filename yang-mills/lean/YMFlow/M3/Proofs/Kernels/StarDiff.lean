module

public import YMFlow.M3.Proofs.Kernels.Star

/-!
# l.kernels, helper: errors gain two orders

If `q - q̊` is two orders better than `q̊` at each order (`q₀ - q̊₀ ∈ S⁴`, `q₁ - q̊₁ ∈ S²`, `q₂ - q̊₂ ∈ S⁰`), then so is
`g - g̊`: `g₀ - g̊₀ ∈ S⁰`, `g₁ - g̊₁ ∈ S^{-2}`, `g₂ - g̊₂ ∈ S^{-4}` (bilinearity of `M₁`, `M₂` on `Om`).
-/

@[expose] public section

noncomputable section

open Set Filter

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Kernels

section Diff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma IsSy.cast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {f : (Dir → ℝ) → F}
    (h : IsSy a f) (e : a = b) : IsSy b f := e ▸ h

lemma IsSy.differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ} {f : (Dir → ℝ) → F}
    (h : IsSy a f) {k : Dir → ℝ} (hk : k ∈ Om) : DifferentiableAt ℝ f k :=
  (h.1.differentiableOn (by simp) k hk).differentiableAt (isOpen_Om.mem_nhds hk)

lemma pdM_sub {a b : ℝ} {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : IsSy a σ) (hτ : IsSy b τ) (c : Dir) :
    EqOn (pdM c fun k => σ k - τ k) (fun k => pdM c σ k - pdM c τ k) Om := fun k hk => by
  have h := fderiv_fun_sub (hσ.differentiableAt hk) (hτ.differentiableAt hk)
  exact congrArg (fun L => L (Pi.single c 1)) h

omit [Fintype ι] [DecidableEq ι] in
lemma pdM_congr {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (h : EqOn σ τ Om) (c : Dir) : EqOn (pdM c σ) (pdM c τ) Om :=
  fun k hk => by
    simp only [pdM]
    rw [(eventuallyEq_of_mem (isOpen_Om.mem_nhds hk) h).fderiv_eq]

lemma pdM_sub2 {a b : ℝ} {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : IsSy a σ) (hτ : IsSy b τ) (c c' : Dir) :
    EqOn (pdM c' (pdM c fun k => σ k - τ k)) (fun k => pdM c' (pdM c σ) k - pdM c' (pdM c τ) k) Om :=
  fun _ hk => (pdM_congr (pdM_sub hσ hτ c) c' hk).trans (pdM_sub (hσ.pdM c) (hτ.pdM c) c' hk)

lemma M1_sub (Am : Matrix ι ι ℂ) {a b a' b' : ℝ} {σ σ' τ τ' : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : IsSy a σ)
    (hσ' : IsSy a' σ') (hτ : IsSy b τ) (hτ' : IsSy b' τ') :
    EqOn (fun k => M1 Am σ τ k - M1 Am σ' τ' k)
      (fun k => M1 Am (fun k => σ k - σ' k) τ k + M1 Am σ' (fun k => τ k - τ' k) k) Om := fun k hk => by
  simp only [M1]
  rw [pdM_sub hσ hσ' 0 hk, pdM_sub hσ hσ' 1 hk, pdM_sub hτ hτ' 0 hk, pdM_sub hτ hτ' 1 hk]
  noncomm_ring

lemma M2_sub (Am : Matrix ι ι ℂ) {a b a' b' : ℝ} {σ σ' τ τ' : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : IsSy a σ)
    (hσ' : IsSy a' σ') (hτ : IsSy b τ) (hτ' : IsSy b' τ') :
    EqOn (fun k => M2 Am σ τ k - M2 Am σ' τ' k)
      (fun k => M2 Am (fun k => σ k - σ' k) τ k + M2 Am σ' (fun k => τ k - τ' k) k) Om := fun k hk => by
  simp only [M2]
  rw [pdM_sub2 hσ hσ' 0 0 hk, pdM_sub2 hσ hσ' 1 1 hk, pdM_sub2 hσ hσ' 1 0 hk, pdM_sub2 hτ hτ' 0 0 hk,
    pdM_sub2 hτ hτ' 1 1 hk, pdM_sub2 hτ hτ' 1 0 hk]
  simp only [smul_sub, mul_sub, sub_mul, mul_add]
  abel_nf

/-- Products: `FJ - F'J' = (F - F')J + F'(J - J')`. -/
lemma isSy_mul_diff {f j : ℝ} {F F' J J' : (Dir → ℝ) → Matrix ι ι ℂ} (hd : IsSy (f + 2) fun k => F k - F' k)
    (hF' : IsSy f F') (hJ : IsSy j J) (hJd : IsSy (j + 2) fun k => J k - J' k) :
    IsSy (f + j + 2) fun k => F k * J k - F' k * J' k := by
  have h1 := hd.mul hJ
  have h2 := hF'.mul hJd
  rw [show f + 2 + j = f + j + 2 by ring] at h1
  rw [show f + (j + 2) = f + j + 2 by ring] at h2
  exact (h1.add h2).congr fun k _ => by noncomm_ring

lemma isSy_M1_diff (Am : Matrix ι ι ℂ) {a b : ℝ} {σ σ' τ τ' : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : IsSy a σ)
    (hσ' : IsSy a σ') (hd : IsSy (a + 2) fun k => σ k - σ' k) (hτ : IsSy b τ) (hτ' : IsSy b τ')
    (he : IsSy (b + 2) fun k => τ k - τ' k) : IsSy (a + b) fun k => M1 Am σ τ k - M1 Am σ' τ' k := by
  have h1 := isSy_M1 Am hd hτ
  have h2 := isSy_M1 Am hσ' he
  rw [show a + 2 + b - 2 = a + b by ring] at h1
  rw [show a + (b + 2) - 2 = a + b by ring] at h2
  exact (h1.add h2).congr fun k hk => (M1_sub Am hσ hσ' hτ hτ' hk).symm

lemma isSy_M2_diff (Am : Matrix ι ι ℂ) {a b : ℝ} {σ σ' τ τ' : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : IsSy a σ)
    (hσ' : IsSy a σ') (hd : IsSy (a + 2) fun k => σ k - σ' k) (hτ : IsSy b τ) (hτ' : IsSy b τ')
    (he : IsSy (b + 2) fun k => τ k - τ' k) : IsSy (a + b - 2) fun k => M2 Am σ τ k - M2 Am σ' τ' k := by
  have h1 := isSy_M2 Am hd hτ
  have h2 := isSy_M2 Am hσ' he
  rw [show a + 2 + b - 4 = a + b - 2 by ring] at h1
  rw [show a + (b + 2) - 4 = a + b - 2 by ring] at h2
  exact (h1.add h2).congr fun k hk => (M2_sub Am hσ hσ' hτ hτ' hk).symm

lemma inverse_sub {x y : Matrix ι ι ℂ} (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse x - Ring.inverse y = Ring.inverse x * (y - x) * Ring.inverse y := by
  rw [mul_sub, sub_mul, Ring.inverse_mul_cancel _ hx, one_mul, mul_assoc, Ring.mul_inverse_cancel _ hy, mul_one]

/-- **Errors gain two orders.** -/
theorem sym_diff (Am : Matrix ι ι ℂ) {q0 q1 q2 r0 r1 r2 : (Dir → ℝ) → Matrix ι ι ℂ} (hq : SymData q0 q1 q2)
    (hr : SymData r0 r1 r2) (hr2 : IsSy (-2) r2) (h0 : IsSy 4 fun k => q0 k - r0 k)
    (h1 : IsSy 2 fun k => q1 k - r1 k) (h2 : IsSy 0 fun k => q2 k - r2 k) :
    (IsSy 0 fun k => g0 q0 k - g0 r0 k) ∧ (IsSy (-2) fun k => g1 Am q0 q1 k - g1 Am r0 r1 k) ∧
      IsSy (-4) fun k => g2 Am q0 q1 q2 k - g2 Am r0 r1 r2 k := by
  have hq1 := hq.isSy_g1 (Am := Am)
  have hr1 := hr.isSy_g1 (Am := Am)
  obtain ⟨hq0, hq1', hq2, hqu, hqg⟩ := hq
  obtain ⟨hr0, hr1', hr2', hru, hrg⟩ := hr
  have d0 : IsSy 0 fun k => g0 q0 k - g0 r0 k := by
    have := (hqg.mul ((h0.neg).congr fun k _ => (neg_sub (q0 k) (r0 k)))).mul hrg
    rw [show (-2 : ℝ) + 4 + -2 = 0 by norm_num] at this
    exact this.congr fun k hk => (inverse_sub (hqu k hk) (hru k hk)).symm
  have d0' : IsSy (-2 + 2) fun k => g0 q0 k - g0 r0 k := d0.cast (by norm_num)
  -- order one
  have x1 := isSy_mul_diff (h1.cast (by norm_num : (2 : ℝ) = 0 + 2)) hr1' hqg d0'
  have x2 := isSy_M1_diff Am hq0 hr0 (h0.cast (by norm_num : (4 : ℝ) = 2 + 2)) hqg hrg d0'
  have X : IsSy (-2 + 2) fun k => (q1 k * g0 q0 k + M1 Am q0 (g0 q0) k) - (r1 k * g0 r0 k + M1 Am r0 (g0 r0) k) :=
    ((x1.cast (by norm_num)).add (x2.cast (by norm_num))).congr fun k _ => by abel_nf
  have hX' : IsSy (-2) fun k => q1 k * g0 q0 k + M1 Am q0 (g0 q0) k :=
    (((hq1'.mul hqg).cast (by norm_num)).add ((isSy_M1 Am hq0 hqg).cast (by norm_num)))
  have d1 : IsSy (-2) fun k => g1 Am q0 q1 k - g1 Am r0 r1 k :=
    ((isSy_mul_diff d0' hrg hX' X).neg.cast (by norm_num)).congr fun k _ => by simp only [g1]; abel_nf
  refine ⟨d0, d1, ?_⟩
  -- order two
  have d1' : IsSy (-4 + 2) fun k => g1 Am q0 q1 k - g1 Am r0 r1 k := d1.cast (by norm_num)
  have y1 := isSy_mul_diff (h2.cast (by norm_num : (0 : ℝ) = -2 + 2)) hr2 hqg d0'
  have y2 := isSy_mul_diff (h1.cast (by norm_num : (2 : ℝ) = 0 + 2)) hr1' hq1 d1'
  have y3 := isSy_M1_diff Am hq1' hr1' (h1.cast (by norm_num : (2 : ℝ) = 0 + 2)) hqg hrg d0'
  have y4 := isSy_M1_diff Am hq0 hr0 (h0.cast (by norm_num : (4 : ℝ) = 2 + 2)) hq1 hr1 d1'
  have y5 := isSy_M2_diff Am hq0 hr0 (h0.cast (by norm_num : (4 : ℝ) = 2 + 2)) hqg hrg d0'
  have Y : IsSy (-4 + 2) fun k => (q2 k * g0 q0 k + q1 k * g1 Am q0 q1 k + M1 Am q1 (g0 q0) k +
      M1 Am q0 (g1 Am q0 q1) k + M2 Am q0 (g0 q0) k) - (r2 k * g0 r0 k + r1 k * g1 Am r0 r1 k +
      M1 Am r1 (g0 r0) k + M1 Am r0 (g1 Am r0 r1) k + M2 Am r0 (g0 r0) k) :=
    (((((y1.cast (by norm_num)).add (y2.cast (by norm_num))).add (y3.cast (by norm_num))).add
      (y4.cast (by norm_num))).add (y5.cast (by norm_num))).congr fun k _ => by abel_nf
  have hY : IsSy (-4) fun k => q2 k * g0 q0 k + q1 k * g1 Am q0 q1 k + M1 Am q1 (g0 q0) k +
      M1 Am q0 (g1 Am q0 q1) k + M2 Am q0 (g0 q0) k :=
    (((((hq2.mul hqg).mono (by norm_num)).add ((hq1'.mul hq1).mono (by norm_num))).add
      ((isSy_M1 Am hq1' hqg).mono (by norm_num))).add ((isSy_M1 Am hq0 hq1).mono (by norm_num))).add
      ((isSy_M2 Am hq0 hqg).mono (by norm_num))
  exact ((isSy_mul_diff d0' hrg hY Y).neg.cast (by norm_num)).congr fun k _ => by simp only [g2]; abel_nf

end Diff

end YMFlow.M3.Proofs.Kernels
