module

public import YMFlow.M3.Proofs.Retained.ZVert
public import YMFlow.M3.Proofs.Retained.TorM

/-!
# x.retained, stage E9: the kernels and vertices of the tori in the classes of `Lim`

`V2_ker`, `V3_v3`, `V4_v4`: the vertices `V2t`, `V3t`, `V4t` of the torus identities along a sequence of tori. `CJt_ker`: the propagator
`CJt` is the tree propagator `𝒢^𝒯` at the critical field, and it converges to its value on `ℤ⁴`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Matrix
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

/-! ## Derivatives as multilinear maps -/

section Gen

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : X → ℝ) (x : X)

theorem D2_it (u v : X) : D2 F x u v = iteratedFDeriv ℝ 2 F x ![u, v] := by
  rw [iteratedFDeriv_two_apply]; rfl

theorem D3_it (u v w : X) : D3 F x u v w = iteratedFDeriv ℝ 3 F x ![u, v, w] := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl

theorem D4_it (u v w t : X) : D4 F x u v w t = iteratedFDeriv ℝ 4 F x ![u, v, w, t] := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl

end Gen

/-- A permutation of the labels. -/
theorem VL.perm {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} {S : Sys L I J} {d : ℕ} {V : ∀ m, (Fin d → J m) → T3} {V' : (Fin d → I) → T3}
    (h : VL S V V') (σ : Fin d ≃ Fin d) : VL S (fun m is => V m fun r => is (σ r)) fun is => V' fun r => is (σ r) where
  bd := by
    obtain ⟨κ, hκ, h1⟩ := h.bd
    refine ⟨κ, hκ, fun θ hθ => ?_⟩
    obtain ⟨C, hC, h2⟩ := h1 θ hθ
    refine ⟨C, hC, h2.mono fun m hm is => (hm _).trans (le_of_eq ?_)⟩
    have e1 : npS S m (fun r => is (σ r)) = npS S m is := Equiv.sum_comp σ fun r => S.nT m (is r)
    have e2 : ndS S m (fun r => is (σ r)) = ndS S m is := by
      unfold ndS
      refine (Finset.sum_congr rfl fun r _ => Equiv.sum_comp σ fun r' => dT S S m (is (σ r)) (is r')).trans ?_
      exact Equiv.sum_comp σ fun r => ∑ r', dT S S m (is r) (is r')
    rw [e1, e2]
  lim is := h.lim fun r => is (σ r)

section One

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {Lc : ℕ+} {ρ : ℝ}
  {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} {A : Field (Torus Lc) (Lie N)}

theorem V2t_VT (b a : JT K Lc) : V2t K W0 cc A b a = VT K W0 cc A fun r => ![b, a] (Equiv.swap 0 1 r) := by
  unfold V2t VT
  refine congrArg tT (funext fun s => (D2_it _ _ _ _).trans (congrArg _ (funext fun r => ?_)))
  fin_cases r <;> rfl

theorem V3t_VT (i a b : JT K Lc) : V3t K W0 cc A i a b = VT K W0 cc A fun r => ![i, a, b] (Equiv.swap 1 2 r) := by
  unfold V3t VT
  refine congrArg tT (funext fun s => (D3_it _ _ _ _ _).trans (congrArg _ (funext fun r => ?_)))
  fin_cases r <;> rfl

theorem V4t_VT (i j a b : JT K Lc) : V4t K W0 cc A i j a b = VT K W0 cc A fun r => ![i, j, a, b] (Equiv.swap 2 3 r) := by
  unfold V4t VT
  refine congrArg tT (funext fun s => (D4_it _ _ _ _ _ _).trans (congrArg _ (funext fun r => ?_)))
  fin_cases r <;> rfl

/-- The free Hessian in the joint chart is the Hessian of the critical point. -/
theorem nM_crit (H : HaarChart N) (O : LgOk N ρ) {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} {B₀ : Field (Torus Lc) (Lie N)}
    (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hB : ∀ f, ‖B₀ f‖ < ρ)
    (hR : ∀ f : Link (Torus Lc), ContDiffAt ℝ (2 : ℕ) (RG K f.2) (0, bas K Lc y₀ B₀ f)) :
    nM (eF K Lc) (Phs K W0 y₀ B₀) 0 = (critHessT K W0 (expField B₀) (expField (extL K.b (K.fineSide Lc) y₀))).submatrix
      (freeEquiv K.b (K.fineSide Lc) N).symm (freeEquiv K.b (K.fineSide Lc) N).symm := by
  funext i j
  show D2 (Phs K W0 y₀ B₀) 0 (eF K Lc j) (eF K Lc i) = _
  rw [D2_symm (Phs_sm (W0 := W0) (by norm_num) H O hy hB hR), D2_it]
  have h := phs_fine (W0 := W0) (d := 2) H O hy hB (by norm_num) hR
    (js := ![((i.1.1, i.2) : FLabT (K.fineSide Lc) N), (j.1.1, j.2)]) (fun r => by
      fin_cases r
      · exact i.1.2
      · exact j.1.2)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (h.trans ?_)
  · fin_cases r <;> rfl
  · refine congrArg₂ (dirDeriv (fun B => torusPhi K W0 (expMul B (expField (extL K.b (K.fineSide Lc) y₀))) (expField B₀)) 0) ?_ ?_
    · funext r; fin_cases r <;> rfl
    · funext r; fin_cases r <;> rfl

end One

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ} {ρ : ℝ}

/-! ## The vertices -/

section Vert

variable {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop}

theorem V2_ker {V' : (Fin 2 → JLab N) → T3} (hV : VL (jSys K hL) (fun m (is : Fin 2 → JT K (Lc m)) => VT K W0 (cc m) (A m) is) V') :
    KerL (jSys K hL) (fun m => V2t K W0 (cc m) (A m)) fun b a => V' fun r => ![b, a] (Equiv.swap 0 1 r) := by
  have e : (fun m => V2t K W0 (cc m) (A m)) = fun m b a => VT K W0 (cc m) (A m) fun r => ![b, a] (Equiv.swap 0 1 r) :=
    funext fun m => funext fun b => funext fun a => V2t_VT b a
  rw [e]
  exact (hV.perm (Equiv.swap 0 1)).ker

theorem V3_v3 {V' : (Fin 3 → JLab N) → T3} (hV : VL (jSys K hL) (fun m (is : Fin 3 → JT K (Lc m)) => VT K W0 (cc m) (A m) is) V') :
    V3L (jSys K hL) (fun m => V3t K W0 (cc m) (A m)) fun i a b => V' fun r => ![i, a, b] (Equiv.swap 1 2 r) := by
  have e : (fun m => V3t K W0 (cc m) (A m)) = fun m i a b => VT K W0 (cc m) (A m) fun r => ![i, a, b] (Equiv.swap 1 2 r) :=
    funext fun m => funext fun i => funext fun a => funext fun b => V3t_VT i a b
  rw [e]
  exact (hV.perm (Equiv.swap 1 2)).v3

theorem V4_v4 {V' : (Fin 4 → JLab N) → T3} (hV : VL (jSys K hL) (fun m (is : Fin 4 → JT K (Lc m)) => VT K W0 (cc m) (A m) is) V') :
    V4L (jSys K hL) (fun m => V4t K W0 (cc m) (A m)) fun i j a b => V' fun r => ![i, j, a, b] (Equiv.swap 2 3 r) := by
  have e : (fun m => V4t K W0 (cc m) (A m)) = fun m i j a b => VT K W0 (cc m) (A m) fun r => ![i, j, a, b] (Equiv.swap 2 3 r) :=
    funext fun m => funext fun i => funext fun j => funext fun a => funext fun b => V4t_VT i j a b
  rw [e]
  exact (hV.perm (Equiv.swap 2 3)).v4

end Vert

/-! ## The propagator -/

/-- The tree propagator on the joint labels of `ℤ⁴`. -/
def kC (K : Construction N ε) (CZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (u : FLab N → ℝ) : JLab N → JLab N → T3
  | (.inl e, α), (.inl e', α') => T3.mk fun n => tZJ K CZ u n (e, α) (e', α')
  | _, _ => 0

variable (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (H : HaarChart N) (O : LgOk N ρ)
  (hcc : ∀ m, ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide (Lc m)) (cc m (s • A m)) = gam K UT A m s)

include h H O hcc

/-- **The propagator is the tree propagator at the critical field.** -/
theorem CJt_fine (m : ℕ) (i j : FLabT (fS K Lc m) N) :
    CJt K W0 (cc m) (A m) (inlT K (Lc m) i) (inlT K (Lc m) j) = T3.mk fun n => CJ (tF K W0 UT) A m n i j := by
  have e0 : (T3.mk fun n => CJ (tF K W0 UT) A m n i j) = tT fun s : ℝ => tF K W0 UT m i j (s • A m) := rfl
  rw [e0]
  by_cases hi : ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1
  · have e1 : CJt K W0 (cc m) (A m) (inlT K (Lc m) i) (inlT K (Lc m) j) =
        tT fun s => (nM (eF K (Lc m)) (Phs K W0 (cc m (s • A m)) (s • A m)) 0)⁻¹ (⟨i.1, hi.1⟩, i.2) (⟨j.1, hi.2⟩, j.2) :=
      emb_in (jF_inj (K := K) (Lc := Lc m)) _ (⟨i.1, hi.1⟩, i.2) (⟨j.1, hi.2⟩, j.2)
    rw [e1]
    refine tT_congr ?_
    filter_upwards [base_ev H O (h.gam_smooth A m) (h.gam_zero H A m) (hcc m) 2, hcc m, h.gam_exp A m] with s hs hs' hg
    have hU : expField (extL K.b (K.fineSide (Lc m)) (cc m (s • A m))) = UT m (expField (s • A m)) := by rw [hs']; exact hg
    rw [nM_crit H O hs.1 hs.2.1 hs.2.2.1, hU, Matrix.inv_submatrix_equiv]
    have e2 : tF K W0 UT m i j (s • A m) = (critHessT K W0 (expField (s • A m)) (UT m (expField (s • A m))))⁻¹ ⟨i, hi.1⟩ ⟨j, hi.2⟩ := by
      unfold tF treeInvT; rw [dif_pos hi]; rfl
    exact e2.symm
  · have e1 : CJt K W0 (cc m) (A m) (inlT K (Lc m) i) (inlT K (Lc m) j) = 0 := by
      unfold CJt
      by_cases h1 : inTreeT K.b i.1
      · refine emb_l _ ?_ _
        rintro ⟨k, hk⟩
        exact k.1.2 (by rw [Sum.inl_injective (Prod.mk.inj hk).1]; exact h1)
      · refine emb_r _ _ ?_
        rintro ⟨k, hk⟩
        exact hi ⟨h1, by rw [← Sum.inl_injective (Prod.mk.inj hk).1]; exact k.1.2⟩
    rw [e1, ← tT_zero]
    refine congrArg tT (funext fun s => ?_)
    unfold tF treeInvT; rw [dif_neg hi]

omit h H O hcc in
theorem CJt_l {m : ℕ} (f : Link (Torus (Lc m))) (α : LieIdx N) (b : JT K (Lc m)) : CJt K W0 (cc m) (A m) (.inr f, α) b = 0 :=
  emb_l _ (by rintro ⟨k, hk⟩; exact Sum.inl_ne_inr (Prod.mk.inj hk).1) _

omit h H O hcc in
theorem CJt_r {m : ℕ} (f : Link (Torus (Lc m))) (α : LieIdx N) (a : JT K (Lc m)) : CJt K W0 (cc m) (A m) a (.inr f, α) = 0 :=
  emb_r _ _ (by rintro ⟨k, hk⟩; exact Sum.inl_ne_inr (Prod.mk.inj hk).1)

variable (hA : ∀ θ, 0 < θ → CLine h.hL θ A u)

include hA

/-- **The propagator along a sequence of tori.** -/
theorem CJt_ker : KerL (jSys K h.hL) (fun m => CJt K W0 (cc m) (A m)) (kC K CZ u) := by
  obtain ⟨a₀, ha₀, hac⟩ := exists_rate h.c10
  have hb : (0 : ℝ) < K.b := by exact_mod_cast Lib.Misc.K_b_pos K
  set a : ℝ := 2 * a₀ / (K.b + 2)
  have ha : 0 < a := by positivity
  have hac' : ∀ n ≤ 2, a * K.b + 2 * a ≤ c₁ n := fun n hn => by
    have e : a * K.b + 2 * a = 2 * a₀ := by simp only [a]; field_simp
    rw [e]; exact hac n hn
  refine ⟨⟨a / 2, half_pos ha, fun θ hθ => ?_⟩, fun p q => ?_⟩
  · set θ' := min (θ / 4) (a / 8)
    have hθ' : 0 < θ' := lt_min (by positivity) (by positivity)
    have t1 : 4 * θ' ≤ θ := by have := min_le_left (θ / 4) (a / 8); linarith
    have t2 : 4 * θ' ≤ a / 2 := by have := min_le_right (θ / 4) (a / 8); linarith
    obtain ⟨D, hD, h1⟩ := (h.CJ_both (hA θ' hθ') hθ' (by linarith) hac').1
    refine ⟨3 * D, by positivity, h1.mono fun m hm p q => ?_⟩
    obtain ⟨e | f, α⟩ := p
    swap
    · rw [CJt_l, n3_zero]; positivity
    obtain ⟨e' | f, α'⟩ := q
    swap
    · rw [CJt_r, n3_zero]; positivity
    have e1 := CJt_fine h H O hcc m (e, α) (e', α')
    refine (le_of_eq (congrArg n3 e1)).trans ?_
    rw [mul_assoc]
    refine n3_mk_le fun n => (hm n (Nat.lt_succ_iff.1 n.2) _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD)
    have p1 := (fSys N h.hLf).nT_nonneg m (e, α)
    have p2 := dT_nonneg (fSys N h.hLf) (fSys N h.hLf) m (e, α) (e', α')
    have q1 := mul_le_mul_of_nonneg_right t1 p1
    have q2 := mul_le_mul_of_nonneg_right t2 p2
    show 4 * θ' * ((fSys N h.hLf).nT m (e, α) + dT (fSys N h.hLf) (fSys N h.hLf) m (e, α) (e', α')) -
        a * dT (fSys N h.hLf) (fSys N h.hLf) m (e, α) (e', α') ≤
      θ * (fSys N h.hLf).nT m (e, α) - a / 2 * dT (fSys N h.hLf) (fSys N h.hLf) m (e, α) (e', α')
    linarith
  · obtain ⟨e | f, α⟩ := p
    swap
    · simp only [jSys_pr_inr, CJt_l]; exact tendsto_const_nhds
    obtain ⟨e' | f, α'⟩ := q
    swap
    · simp only [jSys_pr_inr, CJt_r]; exact tendsto_const_nhds
    have h2 := (h.CJ_both (hA (a / 2) (half_pos ha)) (half_pos ha) (by linarith) hac').2
    refine (tends_mk fun n hn => h2 n hn (e, α) (e', α')).congr fun m => ?_
    exact (CJt_fine h H O hcc m _ _).symm

end YMFlow.M3.Proofs.Retained
