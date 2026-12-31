module

public import YMFlow.M3.Proofs.FieldEnergyS.LineT
public import YMFlow.M3.Proofs.FieldEnergyS.CellV
public import YMFlow.Lib.Critical.RY6

/-!
# l.fieldenergy, Part B: the vertices and the lines are smooth functions of the coarse field (B:67)

On one torus, at `U_* = U_*(exp(B))`, `V = exp(B)`: the vertices (`vB`, `CSeq.vB_smooth`), the lines (`CSeq.lF_smooth`) and
the actions over a set of points (`CSeq.onB_smooth`) are twice differentiable in `B` at `B = 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

open YMFlow.Lib.Taylor (XB)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ}

/-! ## Functions of the fine field composed with a smooth map -/

section Comp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Lc Lf : ℕ+} {c : ℝ} {Cj : ℕ → ℝ} {d : ℕ}

/-- The vertices of an action. -/
theorem onX_smooth (W : LocalTerms N c Cj) (χ : Pt (Torus Lf) → Prop) {γ : E → Field (Torus Lf) (Lie N)}
    (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) (is : Fin d → FLabT Lf N) :
    ContDiffAt ℝ 2 (fun B => dirDeriv (fun A => YMFlow.Lib.Critical.onX W χ (expMul A (expField (γ B)))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) 0 := by
  obtain ⟨δ, C, hδ, hC, hW, hJ⟩ := YMFlow.Lib.Critical.act_consts (N := N) (c := c) (Cj := Cj) d
  have h3 := (YMFlow.Lib.Critical.onX_vertex hδ hC (hW W) hJ χ (γ := fun _ => 0) contDiffAt_const rfl is (le_refl 2)).1
  exact ContDiffAt.comp (g := fun B : Field (Torus Lf) (Lie N) =>
    dirDeriv (fun A => YMFlow.Lib.Critical.onX W χ (expMul A (expField B))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) (0 : E) (by rw [h0]; exact h3) hγ

/-- The coarse part of `Φ`. -/
theorem rhoF_smooth {ε : ℝ} {K : Construction N ε} (H : HaarChart N) (hL : (Lf : ℕ) = K.b * Lc)
    {γ : E → Field (Torus Lf) (Lie N)} {η : E → Field (Torus Lc) (Lie N)} (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0)
    (hη : ContDiffAt ℝ 2 η 0) (h0' : η 0 = 0) (is : Fin d → FLabT Lf N) :
    (∀ᶠ B in 𝓝 (0 : E), ContDiffAt ℝ d (fun t : Fin d → ℝ =>
      YMFlow.Lib.Critical.rhoF K (η B) (expMul (0 + ∑ r, t r • atLink (YMFlow.Lib.Critical.lk is r) (YMFlow.Lib.Critical.bs is r)) (expField (γ B)))) 0) ∧
    ContDiffAt ℝ 2 (fun B => dirDeriv (fun A => YMFlow.Lib.Critical.rhoF K (η B) (expMul A (expField (γ B)))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) 0 := by
  obtain ⟨δ, C, hδ, -, hR⟩ := YMFlow.Lib.Critical.rho_consts H K d
  set g : Link (Torus Lc) → E → Lie N × YMFlow.Lib.Critical.XL K := fun f s => (η s f, piX (coarsePt hL f.1) (XB K) (γ s))
  set φ : Link (Torus Lc) → Lie N × YMFlow.Lib.Critical.XL K → ℝ := fun f => YMFlow.Lib.Critical.phR K f.2 (YMFlow.Lib.Critical.bT (coarsePt hL f.1) (XB K) (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is))
  have hgs : ∀ f, ContDiffAt ℝ 2 (g f) 0 := fun f =>
    (contDiffAt_pi.1 hη f).prodMk ((piX (coarsePt hL f.1) (XB K)).contDiff.contDiffAt.comp (0 : E) hγ)
  have hg0 : ∀ f, g f 0 = 0 := fun f => by simp only [g, h0, h0', map_zero, Pi.zero_apply]; rfl
  have hφ : ∀ f, ContDiffAt ℝ 2 (φ f) 0 := fun f => ((hR f.2 0 (by simpa using hδ)).2 _ 2 le_rfl).1
  have hsm : ∀ᶠ s in 𝓝 (0 : E), ∀ f, ‖g f s‖ < δ := eventually_all.2 fun f => by
    have h1 := (hgs f).continuousAt.norm
    exact h1.eventually (gt_mem_nhds (show ‖g f 0‖ < δ by rw [hg0, norm_zero]; exact hδ))
  have h2 : ∀ᶠ s in 𝓝 (0 : E), ∀ f, ContDiffAt ℝ d (fun t : Fin d → ℝ => rho (expSU (η s f) *
      (K.qLocal (expMul (0 + ∑ r, t r • atLink (YMFlow.Lib.Critical.lk is r) (YMFlow.Lib.Critical.bs is r)) (expField (γ s))) f)⁻¹)) 0 ∧
      dirDeriv (fun A => rho (expSU (η s f) * (K.qLocal (expMul A (expField (γ s))) f)⁻¹)) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) = φ f (g f s) := by
    filter_upwards [hsm] with s hs f using YMFlow.Lib.Critical.rho_term_dir K hL (γ s) (η s f) f (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) (hR f.2 _ (hs f)).1
  refine ⟨h2.mono fun s hs => ContDiffAt.sum fun f _ => (hs f).1, ?_⟩
  refine (ContDiffAt.sum (f := fun f s => φ f (g f s)) (s := Finset.univ) fun f _ =>
    ContDiffAt.comp (g := φ f) (0 : E) (by rw [hg0]; exact hφ f) (hgs f)).congr_of_eventuallyEq ?_
  filter_upwards [h2] with s hs
  unfold dirDeriv YMFlow.Lib.Critical.rhoF
  rw [iteratedFDeriv_fun_sum_apply fun f _ => (hs f).1, _root_.sum_apply]
  exact Finset.sum_congr rfl fun f _ => (hs f).2

end Comp

/-! ## The critical field -/

variable {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj} {r r' : ℝ}
  {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- The vertices as functions of the coarse field. -/
def vB (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (G : GaugeCond N T TT) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)) (m : ℕ) (κ : VKind) {d : ℕ}
    (is : Fin d → FLabT (YMFlow.Lib.Critical.fS K Lc m) N) (B : Field (Torus (Lc m)) (Lie N)) : ℝ :=
  vertexT K W0 W1 W2 H (expField B) (UT m (expField B)) (G.tgT (YMFlow.Lib.Critical.fS K Lc m)) (G.onT (YMFlow.Lib.Critical.fS K Lc m)) κ is

variable (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂)
include h

/-- The actions over a set of points. -/
theorem CSeq.onB_smooth (H : HaarChart N) (W : LocalTerms N c₀ Cj) (m : ℕ) (χ : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)) → Prop) :
    ContDiffAt ℝ 2 (fun B => YMFlow.Lib.Critical.onX W χ (UT m (expField B))) 0 := by
  refine (onX_smooth W χ (h.gB_smooth m) (h.gB_zero H m) (Fin.elim0 : Fin 0 → FLabT (YMFlow.Lib.Critical.fS K Lc m) N)).congr_of_eventuallyEq ?_
  filter_upwards [h.gB_exp m] with B hB
  rw [hB, dirDeriv_zero_order, expMul_zero']

/-- The lines. -/
theorem CSeq.lF_smooth (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (H : HaarChart N) (m : ℕ) (i j : FLabT (YMFlow.Lib.Critical.fS K Lc m) N) :
    ContDiffAt ℝ 2 (lF K W0 UT G m i j) 0 := by
  have hP : ∀ i j, ContDiffAt ℝ 2 (fun B => PF K.b G (YMFlow.Lib.Critical.fS K Lc) m i j (YMFlow.Lib.Critical.gB K UT m B)) 0 := fun i j =>
    ContDiffAt.comp (g := PF K.b G (YMFlow.Lib.Critical.fS K Lc) m i j) (0 : Field (Torus (Lc m)) (Lie N))
      (by rw [h.gB_zero H]; exact g.PF_smooth m i j) (h.gB_smooth m)
  refine (ContDiffAt.sum (f := fun k B => ∑ l, PF K.b G (YMFlow.Lib.Critical.fS K Lc) m i k (YMFlow.Lib.Critical.gB K UT m B) * YMFlow.Lib.Critical.tF K W0 UT m k l B *
    PF K.b G (YMFlow.Lib.Critical.fS K Lc) m j l (YMFlow.Lib.Critical.gB K UT m B)) (s := Finset.univ) fun k _ => ContDiffAt.sum fun l _ =>
      ((hP i k).mul (h.tF_smooth m k l)).mul (hP j l)).congr_of_eventuallyEq ?_
  filter_upwards [h.gB_exp m] with B hB
  unfold lF lineT PF YMFlow.Lib.Critical.tF
  rw [hB]

/-- The vertices of `-log|det|`. -/
theorem CSeq.ldB_smooth (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (H : HaarChart N) (m : ℕ) {d : ℕ} (hd : 0 < d) (hd2 : d ≤ 2)
    (is : Fin d → FLabT (YMFlow.Lib.Critical.fS K Lc m) N) : ContDiffAt ℝ 2 (fun B => dirDeriv (negLogDetT (G.tgT (YMFlow.Lib.Critical.fS K Lc m))
      (G.onT (YMFlow.Lib.Critical.fS K Lc m)) K.b (expField (YMFlow.Lib.Critical.gB K UT m B))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) 0 := by
  have hQ : ∀ {n : ℕ} (e : Fin n → LieIdx N) i j,
      ContDiffAt ℝ 2 (fun B => QF K.b G (YMFlow.Lib.Critical.fS K Lc) e m i j (YMFlow.Lib.Critical.gB K UT m B)) 0 := fun e i j =>
    ContDiffAt.comp (g := QF K.b G (YMFlow.Lib.Critical.fS K Lc) e m i j) (0 : Field (Torus (Lc m)) (Lie N))
      (by rw [h.gB_zero H]; exact g.QF_smooth e m i j) (h.gB_smooth m)
  have hs : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ∀ q, absSU (hol (expField (YMFlow.Lib.Critical.gB K UT m B)) q) ≤ δ := by
    refine eventually_all.2 fun q => ?_
    have h4 : ContinuousAt (fun B => absSU (hol (expField (YMFlow.Lib.Critical.gB K UT m B)) q)) 0 :=
      (YMFlow.Lib.Taylor.continuous_absSU_hol q).continuousAt.comp (h.gB_smooth m).continuousAt
    have h5 : absSU (hol (expField (YMFlow.Lib.Critical.gB K UT m 0)) q) < δ := by
      have : expField (YMFlow.Lib.Critical.gB K UT m 0) = 1 := by
        rw [h.gB_zero H]; funext e; simp [expField, YMFlow.Lib.SUChart.expSU_zero']
      rw [this]
      have h6 : hol (1 : Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)) q = 1 := by simp [hol]
      rw [h6, YMFlow.Lib.Critical.absSU_one g.hN]
      exact g.δ0
    exact (h4.eventually (gt_mem_nhds h5)).mono fun s hs => le_of_lt hs
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · refine (ContDiffAt.sum (f := fun β B => QF K.b G (YMFlow.Lib.Critical.fS K Lc) ![(is 0).2] m ((is 0).1, β) ((is 0).1, β) (YMFlow.Lib.Critical.gB K UT m B))
      (s := Finset.univ) fun β _ => hQ _ _ _).neg.congr_of_eventuallyEq ?_
    filter_upwards [hs] with B hB using g.logdet_B_one m hB is
  · have h1 : ContDiffAt ℝ 2 (fun B => if (is 0).1 = (is 1).1 then
        ∑ β, QF K.b G (YMFlow.Lib.Critical.fS K Lc) ![(is 0).2, (is 1).2] m ((is 0).1, β) ((is 0).1, β) (YMFlow.Lib.Critical.gB K UT m B) else 0) 0 := by
      split_ifs
      · exact ContDiffAt.sum fun β _ => hQ _ _ _
      · exact contDiffAt_const
    refine (h1.neg.add (ContDiffAt.sum (f := fun β B => ∑ β', QF K.b G (YMFlow.Lib.Critical.fS K Lc) ![(is 0).2] m ((is 0).1, β) ((is 1).1, β')
      (YMFlow.Lib.Critical.gB K UT m B) * QF K.b G (YMFlow.Lib.Critical.fS K Lc) ![(is 1).2] m ((is 1).1, β') ((is 0).1, β) (YMFlow.Lib.Critical.gB K UT m B)) (s := Finset.univ)
      fun β _ => ContDiffAt.sum fun β' _ => (hQ _ _ _).mul (hQ _ _ _))).congr_of_eventuallyEq ?_
    filter_upwards [hs] with B hB using g.logdet_B_two m hB is

/-- The vertices of `Φ`. -/
theorem CSeq.phiB_smooth (H : HaarChart N) (m : ℕ) {d : ℕ} (is : Fin d → FLabT (YMFlow.Lib.Critical.fS K Lc m) N) :
    ContDiffAt ℝ 2 (fun B => dirDeriv (fun A => torusPhi K W0 (expMul A (expField (YMFlow.Lib.Critical.gB K UT m B))) (expField B)) 0
      (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) 0 := by
  obtain ⟨h1, h2⟩ := rhoF_smooth (E := Field (Torus (Lc m)) (Lie N)) H (YMFlow.Lib.Critical.fS_cp (K := K) (Lc := Lc) m) (h.gB_smooth m)
    (h.gB_zero H m) contDiffAt_id (by simp) is
  have h3 := onX_smooth W0.toLocalTerms (fun _ => True) (h.gB_smooth m) (h.gB_zero H m) is
  simp only [YMFlow.Lib.Critical.onX_true] at h3
  refine (h3.add h2).congr_of_eventuallyEq ?_
  filter_upwards [h1] with B hB
  have h5 := YMFlow.Lib.Critical.onTorus_slice W0.toLocalTerms (expField (YMFlow.Lib.Critical.gB K UT m B)) (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)
  unfold dirDeriv
  rw [← _root_.add_apply, ← fun_iteratedFDeriv_add_apply h5 hB]
  rfl

/-- **The vertices are smooth in the coarse field.** -/
theorem CSeq.vB_smooth (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (m : ℕ) {κ : VKind}
    {d : ℕ} (hd : 0 < d) (hld : κ = .logdet → d ≤ 2) (is : Fin d → FLabT (YMFlow.Lib.Critical.fS K Lc m) N) :
    ContDiffAt ℝ 2 (vB K W0 W1 W2 H G UT m κ is) 0 := by
  have hW : ∀ W : LocalAction N c₀ Cj, ContDiffAt ℝ 2 (fun B =>
      dirDeriv (fun A => W.onTorus (expMul A (UT m (expField B)))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) 0 := fun W => by
    have h3 := onX_smooth W.toLocalTerms (fun _ => True) (h.gB_smooth m) (h.gB_zero H m) is
    simp only [YMFlow.Lib.Critical.onX_true] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h.gB_exp m] with B hB
    rw [hB]
  have hc : ∀ x : ℝ, ContDiffAt ℝ 2 (fun _ : Field (Torus (Lc m)) (Lie N) => x) 0 := fun x => contDiffAt_const
  cases κ with
  | phi =>
    refine ((CSeq.phiB_smooth (h := h)) H m is).congr_of_eventuallyEq ?_
    filter_upwards [h.gB_exp m] with B hB
    rw [hB]; rfl
  | w1 => exact hW W1
  | w2 => exact hW W2
  | logh => exact hc (dirDeriv (fun A : Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (Lie N) => ∑ e, logUpsilonNeg H (A e)) 0
      (fun r => (is r).1) fun r => lieBasis N (is r).2)
  | logdet =>
    refine ((CSeq.ldB_smooth (h := h)) g H m hd (hld rfl) is).congr_of_eventuallyEq ?_
    filter_upwards [h.gB_exp m] with B hB
    rw [hB]; rfl

end YMFlow.M3.Proofs.FieldEnergyS
