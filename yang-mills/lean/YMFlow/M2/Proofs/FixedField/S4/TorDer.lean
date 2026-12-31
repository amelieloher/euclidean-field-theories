module

public import YMFlow.M2.Proofs.FixedField.S4.TorT
public import YMFlow.M2.Proofs.FixedField.S4.Mix
public import YMFlow.M2.Proofs.FixedField.S4.Faa

/-!
# l.fixedfield, helper: the derivatives of the torus Schur complement

`TL(V) = Tz(per U_*(V), per V, 𝒞^T(V) ∘ πT)` on a torus (`TL_exp`: at `V = e^B` it is the right side of
`tor_env`). Its derivatives at `1` along torus links `fsT`, `Ys` are `Λ(J_F)` for `F(V) = Φ(U_*(V), V)`, the
directions `tdirs` (the `t`-directions, then the two coarse directions `u_g`, `u'_{g'}`) on the links
`L0 = {g, g'} ∪ fsT` (`tor_der`): by `tor_env` near `0`, `iter_mixed` and `faa`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1 S2 S3

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

section Defs

variable (K W) (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))

/-- `F(V) = Φ(U_*(V), V)`. -/
def FL (V : Field (Torus Lc) (SU N)) : ℝ := torusPhi K (W 0) (Ustar V) V

/-- The torus Schur complement `TL(V) = Tz(per U_*(V), per V, 𝒞^T(V) ∘ πT)`. -/
def TL (FI : FreeIx K.b N) (y y' : Pt ℤ) (a a' : CellIdx 1 N) (V : Field (Torus Lc) (SU N)) : ℝ :=
  Tz K y y' a a' (periodic (K.fineSide Lc) (Ustar V)) (periodic Lc V) fun qq =>
    CfieldT K (W 0) V (Ustar V) (projF (hbF K Lc) (FI.e (qq.1.1.1, qq.1.2)))
      (projF (hbF K Lc) (FI.e (qq.2.1.1, qq.2.2)))

theorem TL_exp (FI : FreeIx K.b N) (y y' : Pt ℤ) (a a' : CellIdx 1 N) (B : Field (Torus Lc) (Lie N)) :
    TL K W Ustar FI y y' a a' (expField B) =
      Tz K y y' a a' (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B))
        (xT K W Ustar FI y y' B) := rfl

theorem Gc_eq_FL (A : Field (Torus Lc) (Lie N)) : Gc K W Ustar A = FL K W Ustar (expField A) := rfl

end Defs

theorem expMul_one_eq {R : Type} (B : Field R (Lie N)) : expMul B 1 = expField B := by
  funext e
  simp [expMul, expField]

section Dirs

variable {n : ℕ}

/-- The directions: `(0, Y_i at fs_i)` for `i < n`, then `(u at g, 0)`, `(u' at g', 0)`. -/
def tdirs (g g' : Link (Torus Lc)) (u u' : Lie N) (fsT : Fin n → Link (Torus Lc)) (Ys : Fin n → Lie N) :
    Fin (n + 2) → Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N) :=
  Fin.snoc (α := fun _ => Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N))
    (Fin.snoc (α := fun _ => Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N))
      (fun i => ((0 : Field (Torus Lc) (Lie N)), atLink (fsT i) (Ys i))) (atLink g u, 0)) (atLink g' u', 0)

/-- The links of the directions. -/
def L0 (g g' : Link (Torus Lc)) (fsT : Fin n → Link (Torus Lc)) : Finset (Link (Torus Lc)) :=
  insert g (insert g' (Finset.univ.image fsT))

/-- `σ ↦ (Σ σ_k x_k, Σ σ_k y_k)` on all links. -/
def linF (dirs : Fin (n + 2) → Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N)) :
    (Fin (n + 2) → ℝ) →L[ℝ] Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N) :=
  (∑ k, (ContinuousLinearMap.proj k).smulRight (dirs k).1).prod
    (∑ k, (ContinuousLinearMap.proj k).smulRight (dirs k).2)

theorem linF_apply (dirs : Fin (n + 2) → Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N))
    (σ : Fin (n + 2) → ℝ) : linF dirs σ = (∑ k, σ k • (dirs k).1, ∑ k, σ k • (dirs k).2) := by
  simp only [linF, ContinuousLinearMap.prod_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

theorem jbL_cc (t : Fin n → ℝ) (b : ℝ × ℝ) (i : Fin n) :
    (jn n t + bL n b) (Fin.castSucc (Fin.castSucc i)) = t i := by
  have h1 : (Fin.castSucc (Fin.castSucc i) : Fin (n + 2)) ≠ Fin.castSucc (Fin.last n) := by
    rw [Ne, Fin.ext_iff]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
  have h2 : (Fin.castSucc (Fin.castSucc i) : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    rw [Ne, Fin.ext_iff]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
  simp [jn, bL, h1, h2]

theorem jbL_n (t : Fin n → ℝ) (b : ℝ × ℝ) : (jn n t + bL n b) (Fin.castSucc (Fin.last n)) = b.1 := by
  have h2 : (Fin.castSucc (Fin.last n) : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    rw [Ne, Fin.ext_iff]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
  simp [jn, bL, h2]

theorem jbL_last (t : Fin n → ℝ) (b : ℝ × ℝ) : (jn n t + bL n b) (Fin.last (n + 1)) = b.2 := by
  have h2 : (Fin.last (n + 1) : Fin (n + 2)) ≠ Fin.castSucc (Fin.last n) := by
    rw [Ne, Fin.ext_iff]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
  simp [jn, bL, h2]

variable (g g' : Link (Torus Lc)) (u u' : Lie N) (fsT : Fin n → Link (Torus Lc)) (Ys : Fin n → Lie N)

theorem linF_tdirs (σ : Fin (n + 2) → ℝ) :
    linF (tdirs g g' u u' fsT Ys) σ = (bF g g' u u' (σ (Fin.castSucc (Fin.last n)), σ (Fin.last (n + 1))),
      ∑ i, σ (Fin.castSucc (Fin.castSucc i)) • atLink (fsT i) (Ys i)) := by
  rw [linF_apply]
  simp [tdirs, bF, Fin.sum_univ_castSucc]

theorem tdirs_supp : ∀ k l, l ∉ L0 g g' fsT →
    (tdirs g g' u u' fsT Ys k).1 l = 0 ∧ (tdirs g g' u u' fsT Ys k).2 l = 0 := by
  intro k l hl
  simp only [L0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hl
  obtain ⟨hg, hg', hf⟩ := hl
  refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun i => ?_) k) k
  · simp [tdirs, atLink, hg']
  · simp [tdirs, atLink, hg]
  · simp [tdirs, atLink, Ne.symm (hf i)]

end Dirs

section Main

variable {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {H : HaarChart N}
  {δ C r r' cH ρ : ℝ}

/-- The extension by zero as a continuous linear map. -/
def extL (L₀ : Finset (Link (Torus Lc))) : (L₀ → Lie N) →L[ℝ] Field (Torus Lc) (Lie N) :=
  ContinuousLinearMap.pi fun e => if h : e ∈ L₀ then ContinuousLinearMap.proj (⟨e, h⟩ : L₀) else 0

theorem extL_apply (L₀ : Finset (Link (Torus Lc))) (C' : L₀ → Lie N) : extL L₀ C' = extendZero L₀ C' := by
  funext e
  simp only [extL, ContinuousLinearMap.pi_apply, extendZero]
  split_ifs <;> rfl

/-- **The derivatives of the torus Schur complement**, as `Λ` of the jets of `F = Φ(U_*(·), ·)`. -/
theorem tor_der (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hr : 0 < r)
    (hr' : 0 < r') (hcH : 0 < cH) (hrδ2 : 3 * C ^ 2 * r ≤ δ) (hrρ : r < ρ)
    {y y' : Pt ℤ} {a a' : CellIdx 1 N} (FI : FreeIx K.b N)
    (hS1 : SwapOK K (y, a.2.1) (lieBasis N a.2.2) ρ) (hS2 : SwapOK K (y', a'.2.1) (lieBasis N a'.2.2) ρ)
    (hL : 2 * DK K < ((K.fineSide Lc : ℕ+) : ℤ)) (hyy : ∀ j, |y j - y' j| < ((Lc : ℕ+) : ℤ))
    {n : ℕ} (hn : n + 2 ≤ 6) (fsT : Fin n → Link (Torus Lc)) (Ys : Fin n → Lie N) :
    dirDeriv (coarseChart (TL K W Ustar FI y y' a a') 1) 0 fsT Ys =
      Lam (jetF (FL K W Ustar)) (L0 (projLink Lc (y, a.2.1)) (projLink Lc (y', a'.2.1)) fsT)
        (tdirs (projLink Lc (y, a.2.1)) (projLink Lc (y', a'.2.1)) (lieBasis N a.2.2) (lieBasis N a'.2.2) fsT Ys) := by
  set g := projLink Lc (y, a.2.1)
  set g' := projLink Lc (y', a'.2.1)
  set u := lieBasis N a.2.2
  set u' := lieBasis N a'.2.2
  set dirs := tdirs g g' u u' fsT Ys with hdirs
  set L₀ := L0 g g' fsT
  have hrδ : 3 * C * r ≤ δ := by
    have h1 := hR.one_le_C
    have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
    linarith
  have hG6 := contDiffAt_Gc hN hR hT hrδ hr'
  have hG : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Gc K W Ustar) 0 :=
    hG6.of_le (by exact_mod_cast hn)
  set Ψ : (Fin (n + 2) → ℝ) → ℝ := fun σ => Gc K W Ustar (Bch (linF dirs σ)) with hΨdef
  have hΨ : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) Ψ 0 := by
    have hB : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (fun σ => Bch (linF dirs σ)) 0 :=
      cdComp (contDiffAt_Bch (n + 2)) (linF dirs).contDiff.contDiffAt (map_zero _)
    exact cdComp hG hB (by rw [map_zero]; exact Bch_zero)
  -- the `t`-slice of `TL`, near `0`
  set Bt : (Fin n → ℝ) → Field (Torus Lc) (Lie N) := fun t => ∑ i, t i • atLink (fsT i) (Ys i) with hBt
  have hBt0 : Tendsto Bt (𝓝 0) (𝓝 0) := by
    have hc : Continuous Bt := by
      simp only [hBt]
      fun_prop
    simpa [hBt] using hc.tendsto 0
  have hpsi : ∀ t b, Ψ (jn n t + bL n b) = Gc K W Ustar (βc g g' u u' (Bt t) b) := by
    intro t b
    simp only [hΨdef, hdirs, linF_tdirs, jbL_cc, jbL_n, jbL_last, βc, hBt]
  have hev : (fun t : Fin n → ℝ => coarseChart (TL K W Ustar FI y y' a a') 1
      (0 + ∑ i, t i • atLink (fsT i) (Ys i))) =ᶠ[𝓝 0]
      fun t => fderiv ℝ (fun b => fderiv ℝ (fun b => Ψ (jn n t + bL n b)) b (0, 1)) 0 (1, 0) := by
    filter_upwards [hBt0.eventually (tor_env hN hR hT hr hr' hcH hrδ2 hrρ FI hS1 hS2 hL hyy)] with t ht
    simp only [hpsi]
    rw [ht, ← TL_exp]
    simp only [coarseChart, zero_add, expMul_one_eq, hBt]
  have h1 : dirDeriv (coarseChart (TL K W Ustar FI y y' a a') 1) 0 fsT Ys =
      iteratedFDeriv ℝ (n + 2) Ψ 0 (fun i => Pi.single i 1) := by
    unfold dirDeriv
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    exact iter_mixed Ψ hΨ
  rw [h1]
  -- `Ψ` is `GLf F L₀ ∘ Bch ∘ linD`, near `0` equal to `phiD F dirs`
  have hs := tdirs_supp g g' u u' fsT Ys
  have hfun : Ψ = fun σ => GLf (FL K W Ustar) L₀ (Bch (linD L₀ dirs σ)) := by
    funext σ
    simp only [hΨdef, GLf, Gc_eq_FL]
    congr 1
    funext e
    simp only [expMul, expField, extendZero, Pi.one_apply, mul_one]
    by_cases he : e ∈ L₀
    · rw [dif_pos he, linD_apply, linF_apply]
      simp [Bch, Finset.sum_apply, Pi.smul_apply]
    · rw [dif_neg he, linF_apply]
      have h1 : (∑ k, σ k • (dirs k).1) e = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [show (dirs k).1 e = 0 from (hs k e he).1, smul_zero]
      have h2 : (∑ k, σ k • (dirs k).2) e = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [show (dirs k).2 e = 0 from (hs k e he).2, smul_zero]
      simp only [Bch]
      rw [h1, h2, Prod.mk_zero_zero, bchL_zero]
  have hGL : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (GLf (FL K W Ustar) L₀) 0 := by
    have h := cdComp hG (extL L₀).contDiff.contDiffAt (map_zero _)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun C' => ?_)
    simp only [GLf, extL_apply, Gc_eq_FL, expMul_one_eq]
  rw [hfun, ← ((phiD_eventually (FL K W Ustar) L₀ dirs hs).iteratedFDeriv ℝ (n + 2)).eq_of_nhds]
  exact faa (FL K W Ustar) L₀ dirs hs hGL

end Main

end YMFlow.M2.Proofs.FixedField.S4
