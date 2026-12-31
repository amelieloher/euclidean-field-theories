module

public import YMFlow.M2.Proofs.GaugeStep.Qmap
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Taylor.Taylor11

/-!
# The gauge maps of a term and their derivatives (l.gauge, helper)

For `t > 0`, a field `A`, a function `φ` and `σ ∈ ℝ`, on the support `S` of a term `q`:
`z_f = (σtφ(f.1), tA_f, σtφ(f.tgt))`, `Ψ_f = t⁻¹F(z_f)`, and on `ℝ × (S → 𝔰𝔲(N))`
`Q(s,h)_f = t⁻¹F(z_f + (stφ(f.1), th_f, stφ(f.tgt))) - Ψ_f`. Then `G_q^{Ψ}(Q(s,h)) = G_q^{A}(h)` near `0`
(`Qs_loc`), `Q(0) = 0`, and the derivatives of `Q` at `0` in the directions `(1,0)`, `(0, X at e)` and
`(0, Y|_S)` are computed link by link (`d1S`, …, `d3AAA`). With `σ = 0`, `Ψ = A` (`Psi_zero`).
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-! ## Definitions -/

/-- `(0, tX, 0)`. -/
@[expose] def mid (t : ℝ) (X : Lie N) : E3 N := ((0 : Lie N), t • X, (0 : Lie N))

/-- `(tφ(f.1), 0, tφ(f.tgt))`. -/
@[expose] def wv (t : ℝ) (φ : Pt ℤ → Lie N) (f : Link ℤ) : E3 N :=
  (t • φ f.1, (0 : Lie N), t • φ f.tgt)

/-- `z_f = (σtφ(f.1), tA_f, σtφ(f.tgt))`. -/
@[expose] def zs (t σ : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (f : Link ℤ) : E3 N :=
  ((σ * t) • φ f.1, t • A f, (σ * t) • φ f.tgt)

/-- `Ψ_f = t⁻¹F(z_f)`. -/
@[expose] def Psi (t σ : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) : Field ℤ (Lie N) :=
  fun f => t⁻¹ • lnk (zs t σ A φ f)

/-- `(s, h) ↦ (stφ(i.1), th_i, stφ(i.tgt))`. -/
@[expose] def L1 (t : ℝ) (φ : Pt ℤ → Lie N) (S : Finset (Link ℤ)) (i : S) :
    (ℝ × (S → Lie N)) →L[ℝ] E3 N :=
  (ContinuousLinearMap.fst ℝ ℝ (S → Lie N)).smulRight (wv t φ i) +
    ((ContinuousLinearMap.inr ℝ (Lie N) (Lie N × Lie N)).comp
      ((ContinuousLinearMap.inl ℝ (Lie N) (Lie N)).comp
        (t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Lie N) i))).comp
      (ContinuousLinearMap.snd ℝ ℝ (S → Lie N))

/-- The gauge map of the term. -/
@[expose] def Qs (t σ : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (S : Finset (Link ℤ)) :
    ℝ × (S → Lie N) → S → Lie N :=
  Qm t⁻¹ (fun i : S => zs t σ A φ i) (L1 t φ S) (fun i => Psi t σ A φ i)

/-- `t⁻¹D^kF(z_f)[…]`, `k = 1, 2, 3`. -/
@[expose] def K1 (t σ : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (f : Link ℤ) (U : E3 N) : Lie N :=
  t⁻¹ • iteratedFDeriv ℝ 1 lnk (zs t σ A φ f) ![U]

@[expose] def K2 (t σ : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (f : Link ℤ) (U V : E3 N) :
    Lie N :=
  t⁻¹ • iteratedFDeriv ℝ 2 lnk (zs t σ A φ f) ![U, V]

@[expose] def K3 (t σ : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (f : Link ℤ) (U V W : E3 N) :
    Lie N :=
  t⁻¹ • iteratedFDeriv ℝ 3 lnk (zs t σ A φ f) ![U, V, W]

/-- The directions. -/
@[expose] def dS (S : Finset (Link ℤ)) : ℝ × (S → Lie N) := (1, 0)

@[expose] def dA (S : Finset (Link ℤ)) (e : Link ℤ) (X : Lie N) : ℝ × (S → Lie N) := (0, atL S e X)

@[expose] def dY (S : Finset (Link ℤ)) (Y : Field ℤ (Lie N)) : ℝ × (S → Lie N) := (0, Lib.Misc.rT S Y)

/-! ## Elementary facts -/

theorem mid_zero (t : ℝ) : mid t (0 : Lie N) = 0 := by
  simp [mid]

theorem atL_val (S : Finset (Link ℤ)) (e : Link ℤ) (X : Lie N) (i : S) :
    atL S e X i = if (i : Link ℤ) = e then X else 0 := by
  rw [atL_apply]
  simp only [Lib.Misc.rT, atLink, Pi.single_apply]

theorem L1_apply (t : ℝ) (φ : Pt ℤ → Lie N) (S : Finset (Link ℤ)) (i : S) (s : ℝ) (h : S → Lie N) :
    L1 t φ S i (s, h) = s • wv t φ i + mid t (h i) := by
  simp [L1, mid]

theorem L1_dS (t : ℝ) (φ : Pt ℤ → Lie N) (S : Finset (Link ℤ)) (i : S) :
    L1 t φ S i (dS S) = wv t φ i := by
  rw [dS, L1_apply, one_smul, Pi.zero_apply, mid_zero, add_zero]

theorem L1_dA (t : ℝ) (φ : Pt ℤ → Lie N) (S : Finset (Link ℤ)) (i : S) (e : Link ℤ) (X : Lie N) :
    L1 t φ S i (dA S e X) = if (i : Link ℤ) = e then mid t X else 0 := by
  rw [dA, L1_apply, zero_smul, zero_add, atL_val]
  split_ifs
  · rfl
  · exact mid_zero t

theorem L1_dY (t : ℝ) (φ : Pt ℤ → Lie N) (S : Finset (Link ℤ)) (i : S) (Y : Field ℤ (Lie N)) :
    L1 t φ S i (dY S Y) = mid t (Y i) := by
  rw [dY, L1_apply, zero_smul, zero_add]
  rfl

theorem eq_atL_of {S : Finset (Link ℤ)} (w : S → Lie N) (e : Link ℤ) (Y : Lie N)
    (h1 : ∀ i : S, (i : Link ℤ) = e → w i = Y) (h0 : ∀ i : S, (i : Link ℤ) ≠ e → w i = 0) :
    w = atL S e Y := by
  funext i
  rw [atL_val]
  split_ifs with hi
  · exact h1 i hi
  · exact h0 i hi

/-! ## The gauge map -/

section Gauge

variable {c₁ : ℝ} (h : SUF N c₁) (t σ : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N)
  (S : Finset (Link ℤ))

include h

omit h in
theorem zs_lt (h : SUF N c₁) (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6) (i : S) : ‖zs t σ A φ i‖ < c₁ / 3 := by
  have hc1 : 0 < c₁ := h.log.1
  linarith [hz i]

theorem Qs_contDiffAt (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6) : ContDiffAt ℝ 3 (Qs t σ A φ S) 0 :=
  Qm_contDiffAt h _ _ _ _ (zs_lt t σ A φ S h hz)

omit h in
theorem Qs_zero : Qs t σ A φ S 0 = 0 :=
  Qm_zero t⁻¹ _ (L1 t φ S) _ fun _ => rfl

theorem Qs_iter (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6) {k : ℕ} (hk1 : k ≠ 0) (hk : k ≤ 3)
    (v : Fin k → ℝ × (S → Lie N)) (i : S) :
    iteratedFDeriv ℝ k (Qs t σ A φ S) 0 v i =
      t⁻¹ • iteratedFDeriv ℝ k lnk (zs t σ A φ i) (fun j => L1 t φ S i (v j)) :=
  Qm_iter h _ _ _ _ (zs_lt t σ A φ S h hz) hk1 hk v i

/-- With `σ = 0` the field `Ψ` is `A`. -/
theorem Psi_zero (ht : 0 < t) (hA : ∀ f, t * ‖A f‖ < c₁) : Psi t 0 A φ = A := by
  funext f
  have hb : ‖t • A f‖ < c₁ := by rw [norm_smul, Real.norm_of_nonneg ht.le]; exact hA f
  simp only [Psi, zs, zero_mul, zero_smul]
  rw [lnk_mid h hb, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- **The local gauge identity.** -/
theorem Qs_loc (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (ht : t = β ^ (-(1 : ℝ) / 2))
    (htp : 0 < t) (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6) :
    (Lib.Taylor.Gt R q (Lib.Misc.supp q) (Psi t σ A φ) ∘ Qs t σ A φ (Lib.Misc.supp q)) =ᶠ[𝓝 0]
      (Lib.Taylor.Gt R q (Lib.Misc.supp q) A ∘ Prod.snd) := by
  have hc1 : 0 < c₁ := h.log.1
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ × (Lib.Misc.supp q → Lie N)), ∀ i : Lib.Misc.supp q, ‖L1 t φ (Lib.Misc.supp q) i x‖ < c₁ / 6 := by
    refine Filter.eventually_all.2 fun i => ?_
    have hcont : Continuous fun x => ‖L1 t φ (Lib.Misc.supp q) i x‖ := (L1 t φ (Lib.Misc.supp q) i).continuous.norm
    have h0 : ‖L1 t φ (Lib.Misc.supp q) i 0‖ < c₁ / 6 := by rw [map_zero, norm_zero]; positivity
    exact hcont.continuousAt.eventually (gt_mem_nhds h0)
  filter_upwards [hev] with x hx
  obtain ⟨s, y⟩ := x
  simp only [Function.comp_apply]
  have hβ : β ^ (-(1 : ℝ) / 2) ≠ 0 := ht ▸ htp.ne'
  have e1 : Qs t σ A φ (Lib.Misc.supp q) (s, y) =
      Qm (β ^ (-(1 : ℝ) / 2))⁻¹ (fun i : Lib.Misc.supp q => zs t σ A φ i) (L1 t φ (Lib.Misc.supp q))
        (fun i => Psi t σ A φ i) (s, y) := by rw [← ht]; rfl
  rw [e1]
  refine Gt_Qm h R q _ _ (Psi t σ A φ) A (s, y) y (((σ + s) * t) • φ) hβ (fun i => ?_) (fun i => ?_)
  · rw [L1_apply, ← ht]
    simp only [zs, wv, mid, Pi.smul_apply]
    ext <;> simp <;> module
  · calc ‖zs t σ A φ i + L1 t φ (Lib.Misc.supp q) i (s, y)‖
        ≤ ‖zs t σ A φ i‖ + ‖L1 t φ (Lib.Misc.supp q) i (s, y)‖ := norm_add_le _ _
      _ < c₁ / 6 + c₁ / 6 := add_lt_add_of_le_of_lt (hz i) (hx i)
      _ = c₁ / 3 := by ring

end Gauge

/-- The third derivative of `G ∘ snd`. -/
theorem iter_snd {S : Finset (Link ℤ)} {G : (S → Lie N) → ℝ} (hG : ContDiff ℝ 3 G)
    (u v w : ℝ × (S → Lie N)) :
    iteratedFDeriv ℝ 3 (G ∘ Prod.snd) 0 ![u, v, w] = iteratedFDeriv ℝ 3 G 0 ![u.2, v.2, w.2] := by
  have h := (ContinuousLinearMap.snd ℝ ℝ (S → Lie N)).iteratedFDeriv_comp_right hG 0 (i := 3) le_rfl
  have e : (G ∘ Prod.snd : ℝ × (S → Lie N) → ℝ) = G ∘ ContinuousLinearMap.snd ℝ ℝ (S → Lie N) := rfl
  rw [e, h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  congr 1
  funext j
  fin_cases j <;> rfl

end YMFlow.M2.Proofs.GaugeStep
