module

public import YMFlow.M3.Proofs.Vertex.Sum

/-!
# l.vertex, helper: the Fourier transform `Φ̂'''`

Termwise Taylor coefficients (`hat_coeff`), independence of `e₀` (`hat_base`), permutations of the slots (`hat_perm`),
`Φ̂'''(0) = 0` (`hat_zero`), and the invariance under a common shift of the momenta (`hat_add`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The three links `e₀, (x, i₁), (x', i₂)`. -/
def tri (e₀ : Link ℤ) (i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) : Fin 3 → Link ℤ := ![e₀, (x.1, i₁), (x.2, i₂)]

/-- The phase `Σ_b k_b·(m_b - y)`. -/
def theta (k : Fin 3 → Dir → ℝ) (e : Fin 3 → Link ℤ) : ℝ := ∑ b, ∑ a, k b a * (midpt (e b) a - centre3 e a)

/-- The summand of `Φ̂'''`. -/
def hatT (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N)
    (e : Fin 3 → Link ℤ) : ℂ := (Phi3 W X t e Y : ℂ) * Complex.exp (Complex.I * ((theta k e : ℝ) : ℂ))

theorem Phi3hat_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) :
    Phi3hat W X t e₀ i₁ i₂ k Y = ∑' x, hatT W X t k Y (tri e₀ i₁ i₂ x) := rfl

/-! ## The exact symmetries -/

theorem theta_shL (k : Fin 3 → Dir → ℝ) (u : Pt ℤ) (e : Fin 3 → Link ℤ) :
    theta k (fun m => Lib.Misc.tl u (e m)) = theta k e := by
  unfold theta
  simp only [Lib.Ward.centre3_shL, Lib.Taylor.midpt_shL_Ward, Pi.add_apply, add_sub_add_right_eq_sub]

theorem theta_perm (k : Fin 3 → Dir → ℝ) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → Link ℤ) :
    theta (k ∘ σ) (e ∘ σ) = theta k e := by
  unfold theta
  rw [centre3_perm]
  exact Equiv.sum_comp σ fun b => ∑ a, k b a * (midpt (e b) a - centre3 e a)

theorem theta_add (k : Fin 3 → Dir → ℝ) (v : Dir → ℝ) (e : Fin 3 → Link ℤ) :
    theta (fun b => k b + v) e = theta k e := by
  have h : ∑ b : Fin 3, ∑ a, v a * (midpt (e b) a - centre3 e a) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [centre3, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  unfold theta
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h, add_zero]

theorem hatT_shL (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N)
    (u : Pt ℤ) (e : Fin 3 → Link ℤ) : hatT W X t k Y (fun m => Lib.Misc.tl u (e m)) = hatT W X t k Y e := by
  unfold hatT; rw [Lib.Ward.Phi3_shL, theta_shL]

theorem hatT_perm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N)
    (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → Link ℤ) :
    hatT W X t (k ∘ σ) (Y ∘ σ) (e ∘ σ) = hatT W X t k Y e := by
  unfold hatT; rw [Phi3_perm, theta_perm]

/-- **Clause (the common shift of the momenta).** -/
theorem hat_add (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (k : Fin 3 → Dir → ℝ) (v : Dir → ℝ) (Y : Fin 3 → Lie N) :
    Phi3hat W X t e₀ i₁ i₂ (fun b => k b + v) Y = Phi3hat W X t e₀ i₁ i₂ k Y := by
  rw [Phi3hat_eq, Phi3hat_eq]
  exact tsum_congr fun x => by unfold hatT; rw [theta_add]

theorem tri_shL (u : Pt ℤ) (e₀ : Link ℤ) (i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) :
    tri (Lib.Misc.tl u e₀) i₁ i₂ (x.1 + u, x.2 + u) = fun m => Lib.Misc.tl u (tri e₀ i₁ i₂ x m) := by
  funext m; fin_cases m <;> rfl

theorem hat_shL (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (u : Pt ℤ) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) :
    Phi3hat W X t (Lib.Misc.tl u e₀) i₁ i₂ k Y = Phi3hat W X t e₀ i₁ i₂ k Y := by
  rw [Phi3hat_eq, Phi3hat_eq, ← (Equiv.prodCongr (Equiv.addRight u) (Equiv.addRight u)).tsum_eq]
  refine tsum_congr fun x => ?_
  have h : tri (Lib.Misc.tl u e₀) i₁ i₂ ((Equiv.prodCongr (Equiv.addRight u) (Equiv.addRight u)) x) =
      fun m => Lib.Misc.tl u (tri e₀ i₁ i₂ x m) := tri_shL u e₀ i₁ i₂ x
  rw [h, hatT_shL]

/-- **Clause (independence of `e₀`, given its direction).** -/
theorem hat_base (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e₀ e₀' : Link ℤ) (i₁ i₂ : Dir)
    (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) (h : e₀'.2 = e₀.2) :
    Phi3hat W X t e₀' i₁ i₂ k Y = Phi3hat W X t e₀ i₁ i₂ k Y := by
  have e : e₀' = Lib.Misc.tl (e₀'.1 - e₀.1) e₀ := Prod.ext (by simp [Lib.Misc.tl]) h
  rw [e, hat_shL]

/-! ## Permutations -/

/-- The base points `(p, x, x')`. -/
def ext3 (p : Pt ℤ) (x : Pt ℤ × Pt ℤ) : Fin 3 → Pt ℤ := ![p, x.1, x.2]

/-- Translate the slot `0` to `p`. -/
def nrm (p : Pt ℤ) (z : Fin 3 → Pt ℤ) : Pt ℤ × Pt ℤ := (z 1 + (p - z 0), z 2 + (p - z 0))

theorem ext3_nrm (p : Pt ℤ) (z : Fin 3 → Pt ℤ) (b : Fin 3) : ext3 p (nrm p z) b = z b + (p - z 0) := by
  fin_cases b
  · exact (add_sub_cancel (z 0) p).symm
  · rfl
  · rfl

theorem nrm_ext3 (p : Pt ℤ) (x : Pt ℤ × Pt ℤ) : nrm p (ext3 p x) = x := by
  simp [nrm, ext3]

theorem nrm_add (p u : Pt ℤ) (z : Fin 3 → Pt ℤ) : nrm p (fun b => z b + u) = nrm p z := by
  unfold nrm
  refine Prod.ext ?_ ?_ <;> (simp only; abel)

theorem nrm_nrm (p : Pt ℤ) (σ τ : Equiv.Perm (Fin 3)) (h : ∀ b, τ (σ b) = b) (x : Pt ℤ × Pt ℤ) :
    nrm p (ext3 p (nrm p (ext3 p x ∘ τ)) ∘ σ) = x := by
  have e : ext3 p (nrm p (ext3 p x ∘ τ)) ∘ σ = fun b => ext3 p x b + (p - (ext3 p x ∘ τ) 0) := by
    funext b
    rw [Function.comp_apply, ext3_nrm, Function.comp_apply, h]
  rw [e, nrm_add, nrm_ext3]

/-- The bijection of the base points given by a permutation of the slots. -/
def permE (p : Pt ℤ) (σ : Equiv.Perm (Fin 3)) : Pt ℤ × Pt ℤ ≃ Pt ℤ × Pt ℤ where
  toFun x := nrm p (ext3 p x ∘ σ)
  invFun x := nrm p (ext3 p x ∘ σ.symm)
  left_inv x := nrm_nrm p σ.symm σ (fun b => σ.apply_symm_apply b) x
  right_inv x := nrm_nrm p σ σ.symm (fun b => σ.symm_apply_apply b) x

/-- **Clause (permutations of the slots).** -/
theorem hat_perm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ) (i : Fin 3 → Dir)
    (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) (σ : Equiv.Perm (Fin 3)) :
    Phi3hat W X t (p, i (σ 0)) (i (σ 1)) (i (σ 2)) (k ∘ σ) (Y ∘ σ) =
      Phi3hat W X t (p, i 0) (i 1) (i 2) k Y := by
  have h : ∀ (i : Fin 3 → Dir) x, tri (p, i 0) (i 1) (i 2) x = fun b => (ext3 p x b, i b) := fun i x => by
    funext b; fin_cases b <;> rfl
  rw [Phi3hat_eq, Phi3hat_eq, ← (permE p σ).tsum_eq]
  refine tsum_congr fun x => ?_
  have e1 : tri (p, i (σ 0)) (i (σ 1)) (i (σ 2)) (permE p σ x) =
      fun m => Lib.Misc.tl (p - ext3 p x (σ 0)) (((fun b => (ext3 p x b, i b)) ∘ σ) m) := by
    refine (h (i ∘ σ) _).trans ?_
    funext b
    exact Prod.ext (ext3_nrm p _ b) rfl
  rw [e1, hatT_shL, hatT_perm, h i x]

/-! ## The value at `k = 0` -/

/-- The base point of the inverted link. -/
def invPt (i : Dir) : Pt ℤ ≃ Pt ℤ where
  toFun x := -x - unit i
  invFun x := -x - unit i
  left_inv x := by show -(-x - unit i) - unit i = x; abel
  right_inv x := by show -(-x - unit i) - unit i = x; abel

/-- **Clause `Φ̂'''(0) = 0`**, for every `t`. -/
theorem hat_zero (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (Y : Fin 3 → Lie N) : Phi3hat W.toLocalTerms X t e₀ i₁ i₂ 0 Y = 0 := by
  have h1 : Phi3hat W.toLocalTerms X t (Lib.Torus.flipLink e₀) i₁ i₂ 0 Y = -Phi3hat W.toLocalTerms X t e₀ i₁ i₂ 0 Y := by
    rw [Phi3hat_eq, Phi3hat_eq, ← tsum_neg, ← (Equiv.prodCongr (invPt i₁) (invPt i₂)).tsum_eq]
    refine tsum_congr fun x => ?_
    have h : tri (Lib.Torus.flipLink e₀) i₁ i₂ ((Equiv.prodCongr (invPt i₁) (invPt i₂)) x) =
        fun m => Lib.Torus.flipLink (tri e₀ i₁ i₂ x m) := by
      funext m; fin_cases m <;> rfl
    have h0 : ∀ e, theta 0 e = 0 := fun e => by simp [theta]
    unfold hatT
    rw [h, Phi3_linkInv, h0, h0]
    push_cast; ring
  rw [hat_base W.toLocalTerms X t e₀ (Lib.Torus.flipLink e₀) i₁ i₂ 0 Y rfl] at h1
  exact self_eq_neg.1 h1

/-! ## Termwise Taylor coefficients -/

theorem tay_shift_le (f : ℝ → ℝ) {M : ℝ} (hM : ∀ t₀, Lib.Taylor.t3n (Lib.Taylor.tay fun s => f (t₀ + s)) ≤ M) {n : ℕ} (hn : n ≤ 2) (t : ℝ) :
    ‖iteratedFDeriv ℝ n f t‖ ≤ 2 * M := by
  have h1 := (Lib.Taylor.abs_le_t3n (Lib.Taylor.tay fun s => f (t + s)) ⟨n, by omega⟩).trans (hM t)
  have e : iteratedDeriv n (fun s => f (t + s)) 0 = iteratedDeriv n f t := by
    rw [iteratedDeriv_comp_const_add]; simp
  simp only [Lib.Taylor.tay, taylorCoeff, e, abs_div, Nat.abs_cast] at h1
  have hf : (n.factorial : ℝ) ≤ 2 := by
    have : n.factorial ≤ Nat.factorial 2 := Nat.factorial_le hn
    exact_mod_cast this
  have hf0 : (0 : ℝ) < n.factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hM0 : 0 ≤ M := (Lib.Taylor.t3n_nonneg _).trans (hM t)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  rw [div_le_iff₀ hf0] at h1
  nlinarith

/-- The data of `main_bound` in the form used below: a summable majorant of the derivatives up to the order two. -/
theorem jet_majorant (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (Y : Fin 3 → Lie N) : ∃ V : Pt ℤ × Pt ℤ → ℝ, Summable V ∧ ∀ n ≤ 2, ∀ x t,
      ‖iteratedFDeriv ℝ n (fun t => Phi3 W X t (tri e₀ i₁ i₂ x) Y) t‖ ≤ V x := by
  obtain ⟨a, C, ha, -, h⟩ := main_bound W
  obtain ⟨B, hB, hs, -, hj⟩ := h e₀
  have hBs : Summable B := by
    refine Summable.of_nonneg_of_le hB (fun q => ?_) hs
    refine le_mul_of_one_le_left (hB q) (Real.one_le_exp ?_)
    have h1 : ∀ v, 0 ≤ enorm4 v := fun v => Real.sqrt_nonneg _
    have := h1 (midpt q.1 - midpt e₀); have := h1 (midpt q.2 - midpt e₀)
    positivity
  let J : Pt ℤ × Pt ℤ → Link ℤ × Link ℤ := fun x => ((x.1, i₁), (x.2, i₂))
  have hJ : Function.Injective J := fun x y h => by
    simp only [J, Prod.mk.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  refine ⟨fun x => 2 * (B (J x) * (‖Y 0‖ * ‖Y 1‖ * ‖Y 2‖)),
    ((hBs.comp_injective hJ).mul_right _).mul_left 2, fun n hn x t => ?_⟩
  exact tay_shift_le (fun t => Phi3 W X t (tri e₀ i₁ i₂ x) Y) (fun t₀ => hj X hX Y t₀ (J x)) hn t

theorem Phi3_summable (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (t : ℝ) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (Y : Fin 3 → Lie N) : Summable fun x => ‖Phi3 W X t (tri e₀ i₁ i₂ x) Y‖ := by
  obtain ⟨V, hV, hb⟩ := jet_majorant W hX e₀ i₁ i₂ Y
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hV
  simpa using hb 0 (by norm_num) x t

theorem hatT_summable (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (t : ℝ) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) : Summable fun x => hatT W X t k Y (tri e₀ i₁ i₂ x) := by
  refine Summable.of_norm ((Phi3_summable W hX t e₀ i₁ i₂ Y).congr fun x => ?_)
  rw [hatT, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

theorem hatT_re (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N)
    (e : Fin 3 → Link ℤ) : (hatT W X t k Y e).re = Real.cos (theta k e) * Phi3 W X t e Y := by
  rw [hatT, mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]

theorem hatT_im (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N)
    (e : Fin 3 → Link ℤ) : (hatT W X t k Y e).im = Real.sin (theta k e) * Phi3 W X t e Y := by
  rw [hatT, mul_comm Complex.I, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_comm]

/-- The coefficients of a sum with bounded factors. -/
theorem coeff_factor (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (Y : Fin 3 → Lie N) (g : Pt ℤ × Pt ℤ → ℝ) (hg : ∀ x, |g x| ≤ 1) {n : ℕ} (hn : n ≤ 2) :
    taylorCoeff n (fun t => ∑' x, g x * Phi3 W X t (tri e₀ i₁ i₂ x) Y) =
      ∑' x, taylorCoeff n (fun t => Phi3 W X t (tri e₀ i₁ i₂ x) Y) * g x := by
  obtain ⟨V, hV, hb⟩ := jet_majorant W hX e₀ i₁ i₂ Y
  rw [(Lib.Taylor.taylorCoeff_tsum_Ward (fun x t => g x * Phi3 W X t (tri e₀ i₁ i₂ x) Y) (fun _ => V)
    (fun x => contDiff_const.mul (contDiff_Phi3 W X _ Y)) (fun _ _ => hV) (fun m x t hm => ?_) n hn).1]
  · exact tsum_congr fun x => by rw [Lib.Taylor.taylorCoeff_const_mul, mul_comm]
  · have h1 := hb m hm x t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h1 ⊢
    rw [iteratedDeriv_const_mul_field, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg x)).trans h1

/-- **Clause (the coefficients of `tʲ` of `Φ̂'''`).** -/
theorem hat_coeff (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (j : Fin 3) (e₀ : Link ℤ) (i₁ i₂ : Dir)
    (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) :
    Summable (fun x => |taylorCoeff j (fun t => Phi3 W X t (tri e₀ i₁ i₂ x) Y)|) ∧
    taylorCoeff j (fun t => (Phi3hat W X t e₀ i₁ i₂ k Y).re) =
      ∑' x, taylorCoeff j (fun t => Phi3 W X t (tri e₀ i₁ i₂ x) Y) * Real.cos (theta k (tri e₀ i₁ i₂ x)) ∧
    taylorCoeff j (fun t => (Phi3hat W X t e₀ i₁ i₂ k Y).im) =
      ∑' x, taylorCoeff j (fun t => Phi3 W X t (tri e₀ i₁ i₂ x) Y) * Real.sin (theta k (tri e₀ i₁ i₂ x)) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨V, hV, hb⟩ := jet_majorant W hX e₀ i₁ i₂ Y
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun x => (Lib.Taylor.abs_taylorCoeff_le_norm _ _).trans (hb j hj x 0)) hV
  · have e : (fun t => (Phi3hat W X t e₀ i₁ i₂ k Y).re) = fun t =>
        ∑' x, Real.cos (theta k (tri e₀ i₁ i₂ x)) * Phi3 W X t (tri e₀ i₁ i₂ x) Y := funext fun t => by
      rw [Phi3hat_eq, Complex.re_tsum (hatT_summable W hX t e₀ i₁ i₂ k Y)]
      exact tsum_congr fun x => hatT_re W X t k Y _
    rw [e]
    exact coeff_factor W hX e₀ i₁ i₂ Y _ (fun x => Real.abs_cos_le_one _) hj
  · have e : (fun t => (Phi3hat W X t e₀ i₁ i₂ k Y).im) = fun t =>
        ∑' x, Real.sin (theta k (tri e₀ i₁ i₂ x)) * Phi3 W X t (tri e₀ i₁ i₂ x) Y := funext fun t => by
      rw [Phi3hat_eq, Complex.im_tsum (hatT_summable W hX t e₀ i₁ i₂ k Y)]
      exact tsum_congr fun x => hatT_im W X t k Y _
    rw [e]
    exact coeff_factor W hX e₀ i₁ i₂ Y _ (fun x => Real.abs_sin_le_one _) hj

end YMFlow.M3.Proofs.Vertex
