module

public import YMFlow.M3.Proofs.Vertex.Lin

/-!
# l.vertex, helper: the part of `Φ̂'''` linear in `k` at `t = 0`

`L(k) = Σ_x Fθ_k` is linear in `k`, unchanged by a common shift of the momenta and by permutations of the slots. With
`D = L - P𝔠` on `k₀+k₁+k₂ = 0` the gauge identity is `Σ_i (k₀)_i D(i;k₀,k₁,k₂) = 0`. For `k = (u,v,-u-v)` subtract the case `v = 0`:
`Σ_i u_i D(i;0,v,-v) = 0` for every `u`, so `D(0,v,-v) = 0`; the exchange of the slots `0, 1` gives `D(v,0,-v) = 0`, so `D = 0`
(`lin_part`). `hat_linear` is clause (ii).
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## `L` -/

/-- `L(k) = Σ_x Fθ_k`. -/
def Lf (W : LocalTerms N c Cj) (X : Lie N) (i : Fin 3 → Dir) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) : ℝ :=
  ∑' x, F0 W X (i 0) (i 1) (i 2) Y x * theta k (tri (0, i 0) (i 1) (i 2) x)

/-- The mean of the momenta. -/
def kbar (k : Fin 3 → Dir → ℝ) : Dir → ℝ := fun a => (k 0 a + k 1 a + k 2 a) / 3

theorem theta_qf (k : Fin 3 → Dir → ℝ) (i₀ i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) :
    theta k (tri (0, i₀) i₁ i₂ x) = qf (k 1 - kbar k) (k 2 - kbar k) i₁ i₂ x -
      ∑ a, ((k 1 - kbar k) a + (k 2 - kbar k) a) * midpt (0, i₀) a := by
  unfold theta qf
  rw [Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : centre3 (tri (0, i₀) i₁ i₂ x) a =
      (1 / 3 : ℝ) * (midpt (0, i₀) a + midpt (x.1, i₁) a + midpt (x.2, i₂) a) := by
    simp only [centre3, Pi.smul_apply, Fin.sum_univ_three, Pi.add_apply, smul_eq_mul]
    rfl
  rw [hc]
  show k 0 a * (midpt (0, i₀) a - _) + k 1 a * (midpt (x.1, i₁) a - _) + k 2 a * (midpt (x.2, i₂) a - _) = _
  simp only [Pi.sub_apply, kbar]
  ring

theorem F0_theta (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i : Fin 3 → Dir) (k : Fin 3 → Dir → ℝ)
    (Y : Fin 3 → Lie N) :
    Summable fun x => F0 W X (i 0) (i 1) (i 2) Y x * theta k (tri (0, i 0) (i 1) (i 2) x) := by
  refine ((F0_affine W hX (i 0) (i 1) (i 2) Y (k 1 - kbar k) (k 2 - kbar k)).sub
    ((F0_summable W hX (i 0) (i 1) (i 2) Y).mul_right
      (∑ a, ((k 1 - kbar k) a + (k 2 - kbar k) a) * midpt (0, i 0) a))).congr fun x => ?_
  rw [theta_qf]; ring

/-- `Q(k₁,k₂) = Σ_x F(x)(k₁·m₁+k₂·m₂)`. -/
def Qf (W : LocalTerms N c Cj) (X : Lie N) (i : Fin 3 → Dir) (Y : Fin 3 → Lie N) (k₁ k₂ : Dir → ℝ) : ℝ :=
  ∑' x, F0 W X (i 0) (i 1) (i 2) Y x * qf k₁ k₂ (i 1) (i 2) x

theorem Lf_eq (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i : Fin 3 → Dir) (k : Fin 3 → Dir → ℝ)
    (Y : Fin 3 → Lie N) :
    Lf W.toLocalTerms X i k Y = Qf W.toLocalTerms X i Y (k 1 - kbar k) (k 2 - kbar k) := by
  set C := ∑ a, ((k 1 - kbar k) a + (k 2 - kbar k) a) * midpt (0, i 0) a
  have e : ∀ x, F0 W.toLocalTerms X (i 0) (i 1) (i 2) Y x * theta k (tri (0, i 0) (i 1) (i 2) x) =
      F0 W.toLocalTerms X (i 0) (i 1) (i 2) Y x * qf (k 1 - kbar k) (k 2 - kbar k) (i 1) (i 2) x -
        F0 W.toLocalTerms X (i 0) (i 1) (i 2) Y x * C := fun x => by rw [theta_qf]; ring
  unfold Lf Qf
  rw [tsum_congr e, (F0_affine W.toLocalTerms hX _ _ _ Y _ _).tsum_sub
    ((F0_summable W.toLocalTerms hX _ _ _ Y).mul_right C), tsum_mul_right, F0_sum, zero_mul, sub_zero]

theorem Qf_add (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i : Fin 3 → Dir) (Y : Fin 3 → Lie N)
    (k₁ k₂ k₁' k₂' : Dir → ℝ) :
    Qf W X i Y (k₁ + k₁') (k₂ + k₂') = Qf W X i Y k₁ k₂ + Qf W X i Y k₁' k₂' := by
  unfold Qf
  rw [← (F0_affine W hX _ _ _ Y k₁ k₂).tsum_add (F0_affine W hX _ _ _ Y k₁' k₂')]
  refine tsum_congr fun x => ?_
  rw [← mul_add]
  congr 1
  unfold qf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, Pi.add_apply]; ring

/-! ## The derivative at `k = 0` -/

theorem theta_smul (s : ℝ) (k : Fin 3 → Dir → ℝ) (e : Fin 3 → Link ℤ) : theta (s • k) e = s * theta k e := by
  unfold theta
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The derivative of `s ↦ Φ̂'''(sk)` at `0`. -/
theorem hat_deriv (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i : Fin 3 → Dir) (k : Fin 3 → Dir → ℝ)
    (Y : Fin 3 → Lie N) :
    HasDerivAt (fun s : ℝ => Phi3hat W X 0 (0, i 0) (i 1) (i 2) (s • k) Y) (Complex.I * ((Lf W X i k Y : ℝ) : ℂ)) 0 := by
  let F := F0 W X (i 0) (i 1) (i 2) Y
  let θ := fun x => theta k (tri (0, i 0) (i 1) (i 2) x)
  let g : Pt ℤ × Pt ℤ → ℝ → ℂ := fun x s => (F x : ℂ) * Complex.exp (Complex.I * ((s * θ x : ℝ) : ℂ))
  let g' : Pt ℤ × Pt ℤ → ℝ → ℂ := fun x s =>
    (F x : ℂ) * (Complex.exp (Complex.I * ((s * θ x : ℝ) : ℂ)) * (Complex.I * (θ x : ℂ)))
  have hn : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r => by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hg : ∀ x s, HasDerivAt (g x) (g' x s) s := by
    intro x s
    have h1 : HasDerivAt (fun s : ℝ => s * θ x) (θ x) s := by simpa using (hasDerivAt_id s).mul_const (θ x)
    exact ((h1.ofReal_comp.const_mul Complex.I).cexp).const_mul _
  have hb : ∀ x s, ‖g' x s‖ ≤ |F x * θ x| := fun x s => by
    simp only [g']
    rw [norm_mul, norm_mul, norm_mul, hn, Complex.norm_I, Complex.norm_real, Complex.norm_real, one_mul, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have h0 : Summable fun x => g x 0 := by
    refine Summable.of_norm (((F0_summable W hX (i 0) (i 1) (i 2) Y).abs).congr fun x => ?_)
    simp only [g]
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := hasDerivAt_tsum (F0_theta W hX i k Y).abs hg hb h0 0
  have e1 : (fun s : ℝ => Phi3hat W X 0 (0, i 0) (i 1) (i 2) (s • k) Y) = fun s => ∑' x, g x s := by
    funext s
    rw [Phi3hat_eq]
    exact tsum_congr fun x => by rw [hatT, theta_smul]; rfl
  have e2 : ∑' x, g' x 0 = Complex.I * ((Lf W X i k Y : ℝ) : ℂ) := by
    rw [Lf, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [g', F, θ]
    rw [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul]
    ring
  rw [e1, ← e2]
  exact h

/-- `L` is invariant under the exchange of the slots. -/
theorem Lf_perm (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (σ : Equiv.Perm (Fin 3)) (i : Fin 3 → Dir)
    (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) : Lf W X (i ∘ σ) (k ∘ σ) (Y ∘ σ) = Lf W X i k Y := by
  have h1 := hat_deriv W hX (i ∘ σ) (k ∘ σ) (Y ∘ σ)
  have h2 := hat_deriv W hX i k Y
  have e : (fun s : ℝ => Phi3hat W X 0 (0, (i ∘ σ) 0) ((i ∘ σ) 1) ((i ∘ σ) 2) (s • (k ∘ σ)) (Y ∘ σ)) =
      fun s : ℝ => Phi3hat W X 0 (0, i 0) (i 1) (i 2) (s • k) Y :=
    funext fun s => hat_perm W X 0 0 i (s • k) Y σ
  rw [e] at h1
  exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero (h1.unique h2)

/-! ## The polynomial -/

/-- The polynomial of (ii), expanded. -/
def P3 (i : Fin 3 → Dir) (k : Fin 3 → Dir → ℝ) : ℝ :=
  (if i 0 = i 2 then k 0 (i 1) - k 2 (i 1) else 0) + (if i 1 = i 2 then k 2 (i 0) - k 1 (i 0) else 0) +
    if i 0 = i 1 then k 1 (i 2) - k 0 (i 2) else 0

theorem perm3_sum (f : Equiv.Perm (Fin 3) → ℝ) : ∑ σ, f σ = f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) +
    f (Equiv.swap 1 2) + f (finRotate 3) + f (finRotate 3)⁻¹ := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, finRotate 3, (finRotate 3)⁻¹} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem perm_poly (i : Fin 3 → Dir) (k : Fin 3 → Dir → ℝ) (r : ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (if i (σ 0) = i (σ 2) then k (σ 0) (i (σ 1)) else 0) * r = P3 i k * r := by
  have s0 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := by decide
  have s1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have s2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have s3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have s4 : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  have s5 : Equiv.Perm.sign (finRotate 3)⁻¹ = 1 := by decide
  have v1 : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧ Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have v2 : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧ Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have v3 : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧ Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have v4 : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide
  have v5 : (finRotate 3)⁻¹ 0 = 2 ∧ (finRotate 3)⁻¹ 1 = 0 ∧ (finRotate 3)⁻¹ 2 = 1 := by decide
  rw [perm3_sum]
  simp only [s0, s1, s2, s3, s4, s5, v1.1, v1.2.1, v1.2.2, v2.1, v2.2.1, v2.2.2, v3.1, v3.2.1, v3.2.2, v4.1, v4.2.1,
    v4.2.2, v5.1, v5.2.1, v5.2.2, Equiv.Perm.one_apply, P3, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    eq_comm (a := i 2), eq_comm (a := i 1) (b := i 0)]
  split_ifs <;> ring

theorem P3_shift (i : Fin 3 → Dir) (k : Fin 3 → Dir → ℝ) :
    P3 i k = P3 i ![-((k 1 - kbar k) + (k 2 - kbar k)), k 1 - kbar k, k 2 - kbar k] := by
  have h0 : ∀ a, (-((k 1 - kbar k) + (k 2 - kbar k))) a = k 0 a - kbar k a := fun a => by
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, kbar]; ring
  unfold P3
  show _ = (if i 0 = i 2 then (-((k 1 - kbar k) + (k 2 - kbar k))) (i 1) - (k 2 - kbar k) (i 1) else 0) +
    (if i 1 = i 2 then (k 2 - kbar k) (i 0) - (k 1 - kbar k) (i 0) else 0) +
    if i 0 = i 1 then (k 1 - kbar k) (i 2) - (-((k 1 - kbar k) + (k 2 - kbar k))) (i 2) else 0
  simp only [h0, Pi.sub_apply, sub_sub_sub_cancel_right]

theorem P3_contr (i₁ i₂ : Dir) (k₁ k₂ : Dir → ℝ) :
    ∑ j, (k₁ j + k₂ j) * P3 ![j, i₁, i₂] ![-(k₁ + k₂), k₁, k₂] =
      ((∑ a, k₂ a ^ 2) - ∑ a, k₁ a ^ 2) * (if i₁ = i₂ then 1 else 0) + k₁ i₁ * k₁ i₂ - k₂ i₁ * k₂ i₂ := by
  have h : ∀ j, (k₁ j + k₂ j) * P3 ![j, i₁, i₂] ![-(k₁ + k₂), k₁, k₂] =
      (if j = i₂ then (k₁ j + k₂ j) * (-(k₁ i₁ + k₂ i₁) - k₂ i₁) else 0) +
      (k₂ j ^ 2 - k₁ j ^ 2) * (if i₁ = i₂ then 1 else 0) +
      (if j = i₁ then (k₁ j + k₂ j) * (k₁ i₂ + (k₁ i₂ + k₂ i₂)) else 0) := by
    intro j
    show (k₁ j + k₂ j) * ((if j = i₂ then (-(k₁ + k₂)) i₁ - k₂ i₁ else 0) + (if i₁ = i₂ then k₂ j - k₁ j else 0) +
      if j = i₁ then k₁ i₂ - (-(k₁ + k₂)) i₂ else 0) = _
    simp only [Pi.neg_apply, Pi.add_apply]
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
    Finset.sum_sub_distrib]
  ring

theorem cfrak_swap01 (Y₀ Y₁ Y₂ : Lie N) : cfrak Y₁ Y₀ Y₂ = -cfrak Y₀ Y₁ Y₂ := by
  have h : Lib.SUChart.br Y₁ Y₀ = -Lib.SUChart.br Y₀ Y₁ := Lib.SUChart.lie_ext (by rw [Lib.SUChart.br_mat, Lib.SUChart.lie_mat_neg, Lib.SUChart.br_mat, neg_sub])
  rw [cfrak, cfrak, Lib.SUChart.adLie_eq, Lib.SUChart.adLie_eq, Lib.SUChart.inner_br, Lib.SUChart.inner_br Y₁, h, inner_neg_left, neg_neg]

/-! ## Uniqueness -/

/-- `D = L - P𝔠` at `(-(k₁+k₂), k₁, k₂)`. -/
def Dq (W : LocalTerms N c Cj) (X : Lie N) (i : Fin 3 → Dir) (Y : Fin 3 → Lie N) (k₁ k₂ : Dir → ℝ) : ℝ :=
  Qf W X i Y k₁ k₂ - P3 i ![-(k₁ + k₂), k₁, k₂] * cfrak (Y 0) (Y 1) (Y 2)

theorem Dq_add (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i : Fin 3 → Dir) (Y : Fin 3 → Lie N)
    (k₁ k₂ k₁' k₂' : Dir → ℝ) :
    Dq W X i Y (k₁ + k₁') (k₂ + k₂') = Dq W X i Y k₁ k₂ + Dq W X i Y k₁' k₂' := by
  have h : P3 i ![-((k₁ + k₁') + (k₂ + k₂')), k₁ + k₁', k₂ + k₂'] =
      P3 i ![-(k₁ + k₂), k₁, k₂] + P3 i ![-(k₁' + k₂'), k₁', k₂'] := by
    simp only [P3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.add_apply]
    split_ifs <;> ring
  unfold Dq
  rw [Qf_add W hX, h]
  ring

theorem Dq_swap (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i : Fin 3 → Dir) (Y : Fin 3 → Lie N)
    (k₁ k₂ : Dir → ℝ) :
    Dq W.toLocalTerms X (i ∘ Equiv.swap 0 1) (Y ∘ Equiv.swap 0 1) (-(k₁ + k₂)) k₂ = Dq W.toLocalTerms X i Y k₁ k₂ := by
  have v1 : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧ Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hQ : ∀ (i : Fin 3 → Dir) (Y : Fin 3 → Lie N) (k : Fin 3 → Dir → ℝ), kbar k = 0 →
      Lf W.toLocalTerms X i k Y = Qf W.toLocalTerms X i Y (k 1) (k 2) := fun i Y k h => by
    rw [Lf_eq W hX, h, sub_zero, sub_zero]
  have h1 := hQ i Y ![-(k₁ + k₂), k₁, k₂] (funext fun a => by
    show ((-(k₁ + k₂)) a + k₁ a + k₂ a) / 3 = 0
    rw [Pi.neg_apply, Pi.add_apply]; ring)
  have h2 := hQ (i ∘ Equiv.swap 0 1) (Y ∘ Equiv.swap 0 1) (![-(k₁ + k₂), k₁, k₂] ∘ Equiv.swap 0 1) (funext fun a => by
    show (k₁ a + (-(k₁ + k₂)) a + k₂ a) / 3 = 0
    rw [Pi.neg_apply, Pi.add_apply]; ring)
  rw [Lf_perm W.toLocalTerms hX, h1] at h2
  have h3 : Qf W.toLocalTerms X i Y k₁ k₂ =
      Qf W.toLocalTerms X (i ∘ Equiv.swap 0 1) (Y ∘ Equiv.swap 0 1) (-(k₁ + k₂)) k₂ := h2
  unfold Dq
  rw [← h3]
  have h4 : P3 (i ∘ Equiv.swap 0 1) ![-(-(k₁ + k₂) + k₂), -(k₁ + k₂), k₂] = -P3 i ![-(k₁ + k₂), k₁, k₂] := by
    simp only [P3, Function.comp_apply, v1.1, v1.2.1, v1.2.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.add_apply, eq_comm (a := i 1) (b := i 0)]
    split_ifs <;> ring
  simp only [h4, Function.comp_apply, v1.1, v1.2.1, v1.2.2]
  rw [cfrak_swap01]
  ring

/-- **`D = 0`.** -/
theorem Dq_zero (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ = 1)
    (hlin : ∀ (i₁ i₂ : Dir) (Y : Fin 3 → Lie N) (k₁ k₂ : Dir → ℝ),
      ∑ i, (k₁ i + k₂ i) * ∑' x, F0 W.toLocalTerms X i i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x =
        cfrak (Y 0) (Y 1) (Y 2) * (((∑ a, k₂ a ^ 2) - ∑ a, k₁ a ^ 2) * (if i₁ = i₂ then 1 else 0) +
          k₁ i₁ * k₁ i₂ - k₂ i₁ * k₂ i₂))
    (i : Fin 3 → Dir) (Y : Fin 3 → Lie N) (k₁ k₂ : Dir → ℝ) : Dq W.toLocalTerms X i Y k₁ k₂ = 0 := by
  have hc : ∀ (i₁ i₂ : Dir) (Y : Fin 3 → Lie N) (k₁ k₂ : Dir → ℝ),
      ∑ j, (k₁ j + k₂ j) * Dq W.toLocalTerms X ![j, i₁, i₂] Y k₁ k₂ = 0 := by
    intro i₁ i₂ Y k₁ k₂
    have h1 := hlin i₁ i₂ Y k₁ k₂
    rw [← P3_contr] at h1
    unfold Dq
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    refine sub_eq_zero.2 (Eq.trans ?_ (h1.trans (mul_comm _ _)))
    rfl
  have hv : ∀ (i : Fin 3 → Dir) (Y : Fin 3 → Lie N) (v : Dir → ℝ), Dq W.toLocalTerms X i Y v (-v) = 0 := by
    intro i Y v
    have h1 := hc (i 1) (i 2) Y (0 + v) (Pi.single (i 0) 1 + -v)
    have h2 := hc (i 1) (i 2) Y 0 (Pi.single (i 0) 1)
    have e : ∀ j, (0 + v) j + (Pi.single (i 0) (1 : ℝ) + -v : Dir → ℝ) j = (Pi.single (i 0) (1 : ℝ) : Dir → ℝ) j :=
      fun j => by simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply]; ring
    have e' : ∀ j, (0 : Dir → ℝ) j + (Pi.single (i 0) (1 : ℝ) : Dir → ℝ) j = (Pi.single (i 0) (1 : ℝ) : Dir → ℝ) j :=
      fun j => by rw [Pi.zero_apply, zero_add]
    simp only [e'] at h2
    have h3 : ∑ j, (Pi.single (i 0) (1 : ℝ) : Dir → ℝ) j * (Dq W.toLocalTerms X ![j, i 1, i 2] Y 0 (Pi.single (i 0) 1) +
        Dq W.toLocalTerms X ![j, i 1, i 2] Y v (-v)) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      rw [e, Dq_add W.toLocalTerms hX]
    rw [Finset.sum_congr rfl fun j _ => mul_add _ _ _, Finset.sum_add_distrib, h2, zero_add] at h3
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
    have hi : (![i 0, i 1, i 2] : Fin 3 → Dir) = i := by funext m; fin_cases m <;> rfl
    rwa [hi] at h3
  have h0 : Dq W.toLocalTerms X i Y 0 (k₁ + k₂) = 0 := by
    have h := hv (i ∘ Equiv.swap 0 1) (Y ∘ Equiv.swap 0 1) (-(k₁ + k₂))
    rw [neg_neg] at h
    have h2 := Dq_swap W hX i Y 0 (k₁ + k₂)
    rw [zero_add] at h2
    rw [← h2, h]
  have h := Dq_add W.toLocalTerms hX i Y 0 (k₁ + k₂) k₁ (-k₁)
  rw [h0, hv, zero_add, add_zero] at h
  rw [← h]
  congr 1
  abel

/-- **The linear part.** -/
theorem lin_part (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ = 1)
    (hlin : ∀ (i₁ i₂ : Dir) (Y : Fin 3 → Lie N) (k₁ k₂ : Dir → ℝ),
      ∑ i, (k₁ i + k₂ i) * ∑' x, F0 W.toLocalTerms X i i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x =
        cfrak (Y 0) (Y 1) (Y 2) * (((∑ a, k₂ a ^ 2) - ∑ a, k₁ a ^ 2) * (if i₁ = i₂ then 1 else 0) +
          k₁ i₁ * k₁ i₂ - k₂ i₁ * k₂ i₂))
    (i : Fin 3 → Dir) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) :
    Lf W.toLocalTerms X i k Y = P3 i k * cfrak (Y 0) (Y 1) (Y 2) := by
  rw [Lf_eq W hX, P3_shift]
  exact sub_eq_zero.1 (Dq_zero W hX hlin i Y _ _)

end YMFlow.M3.Proofs.Vertex
