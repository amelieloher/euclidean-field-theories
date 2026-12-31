module

public import YMFlow.M2.Proofs.FixedField.P3.TorOne
public import YMFlow.M2.Proofs.FixedField.S1.Gc
public import YMFlow.M2.Proofs.FixedField.S1.LSmoothA
public import YMFlow.M2.Proofs.FixedField.S1.Dir
public import YMFlow.M2.Proofs.FixedField.P1.TWard2
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Critical.XM3
import YMFlow.Lib.Taylor.Taylor26

/-!
# l.fixedfield (i), helper: the second derivative of `𝒲_h = W_h(U_*(e^·))` at `0` on a torus

Near `0`, `𝒲_h = (W_h ∘ exp) ∘ L` with `L(A) = log U_*(e^A)` (`U_*` takes values near `1`, `L(0) = 0`).
Since `D(W_h ∘ exp)(0) = 0`, `D²𝒲_h(0)[u,v] = D²(W_h ∘ exp)(0)[DL(0)u, DL(0)v]
= Σ_{g,g'} K_h^Λ(g,g') ⟨DL(0)u_g, DL(0)v_{g'}⟩` (`psi_hess_atLink`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- **Second-order chain rule** when the outer function has zero derivative. -/
theorem fderiv2_comp_of_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : F → ℝ} {Φ : E → F} {x : E} (hG : ContDiffAt ℝ 2 G (Φ x))
    (hΦ : ContDiffAt ℝ 2 Φ x) (hG0 : fderiv ℝ G (Φ x) = 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (G ∘ Φ)) x u v =
      fderiv ℝ (fderiv ℝ G) (Φ x) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) := by
  have hG' : ∀ᶠ z in 𝓝 (Φ x), ContDiffAt ℝ 2 G z := hG.eventually (by simp)
  have hΦ' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 Φ y := hΦ.eventually (by simp)
  have hev : fderiv ℝ (G ∘ Φ) =ᶠ[𝓝 x] fun y => (fderiv ℝ G (Φ y)).comp (fderiv ℝ Φ y) := by
    filter_upwards [hΦ.continuousAt.eventually hG', hΦ'] with y hy1 hy2
    exact fderiv_comp y (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num))
  rw [hev.fderiv_eq]
  have hc : HasFDerivAt (fun y => fderiv ℝ G (Φ y))
      ((fderiv ℝ (fderiv ℝ G) (Φ x)).comp (fderiv ℝ Φ x)) x := by
    have h1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (Φ x)) (Φ x) :=
      ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    exact h1.comp x (hΦ.differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasFDerivAt (fun y => fderiv ℝ Φ y) (fderiv ℝ (fderiv ℝ Φ) x) x :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(hc.clm_comp hd).fderiv]
  simp [hG0]

/-- `D²(W ∘ exp)(0)[x, y] = Σ_{e,e'} K^Λ(e,e') ⟨x_e, y_{e'}⟩`. -/
theorem psi_hess_field (Wt : LocalTerms N c Cj) (L : ℕ+) (x y : Field (Torus L) (Lie N)) :
    fderiv ℝ (fderiv ℝ (fun A : Field (Torus L) (Lie N) => Wt.onTorus (expField A))) 0 x y =
      ∑ e, ∑ e', perKern L L Wt.kernel e e' * inner ℝ (x e) (y e') := by
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ)
    (fun A : Field (Torus L) (Lie N) => Wt.onTorus (expField A)) 0 ![x, y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← h2]
  conv_lhs => rw [YMFlow.Lib.Misc.field_eq_sum_atLink x, YMFlow.Lib.Misc.field_eq_sum_atLink y]
  rw [YMFlow.Lib.OneStep.map_sum_two]
  simp only [YMFlow.Lib.OneStep.psi_hess_atLink]

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {r r' cH : ℝ}

theorem Lf_zero (hU1 : UT 1 = 1) : S1.Lf K UT 0 = 0 := by
  funext e
  simp only [S1.Lf, Lib.Taylor.expField_zero, hU1, Pi.one_apply, Pi.zero_apply, YMFlow.Lib.SUChart.logSU_one]

theorem Wc_eventuallyEq (hN : 0 < N) (hT : S1.CritT K (W 0) Lc r r' cH UT) (hr' : 0 < r')
    (hη : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V) (h : Fin (q + 1)) :
    S1.Wc K W UT h =ᶠ[𝓝 0] (fun B => (W h).onTorus (expField B)) ∘ S1.Lf K UT := by
  filter_upwards [S1.eventually_small (Lc := Lc) hN hr'] with A hA
  have hA' : ∀ f, absSU (expField A f) ≤ r' := by
    intro f; have := hA f; simpa [S1.Vs] using this
  simp only [S1.Wc, Function.comp_apply]
  congr 1
  funext e
  simp only [expField, S1.Lf]
  exact (hη _ (hT.half _ hA' e)).symm

theorem contDiffAt_Lf_two (hT : S1.CritT K (W 0) Lc r r' cH UT) : ContDiffAt ℝ 2 (S1.Lf K UT) 0 :=
  S1.contDiffAt_Lf K UT hT.smooth 2

/-- **`D²𝒲_h(0)[u,v] = Σ_{g,g'} K_h^Λ(g,g') ⟨DL(0)u_g, DL(0)v_{g'}⟩`.** -/
theorem hess_Wc (hN : 0 < N) (hT : S1.CritT K (W 0) Lc r r' cH UT) (hr' : 0 < r') (hU1 : UT 1 = 1)
    (hη : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V) (h : Fin (q + 1))
    (u v : Field (Torus Lc) (Lie N)) :
    fderiv ℝ (fderiv ℝ (S1.Wc K W UT h)) 0 u v =
      ∑ g, ∑ g', perKern (K.fineSide Lc) (K.fineSide Lc) (W h).kernel g g' *
        inner ℝ (fderiv ℝ (S1.Lf K UT) 0 u g) (fderiv ℝ (S1.Lf K UT) 0 v g') := by
  rw [(Wc_eventuallyEq hN hT hr' hη h).fderiv.fderiv_eq]
  have hL0 := Lf_zero (K := K) hU1
  have hG : ContDiffAt ℝ 2 (fun B : Field (Torus (K.fineSide Lc)) (Lie N) => (W h).onTorus (expField B))
      (S1.Lf K UT 0) := by
    rw [hL0]; exact YMFlow.Lib.OneStep.psi_contDiffAt_zero (W h).toLocalTerms _
  have hG0 : fderiv ℝ (fun B : Field (Torus (K.fineSide Lc)) (Lie N) => (W h).onTorus (expField B))
      (S1.Lf K UT 0) = 0 := by
    rw [hL0]; exact (YMFlow.Lib.OneStep.psi_hasFDerivAt_zero (W h).toLocalTerms _).fderiv
  rw [fderiv2_comp_of_zero hG (contDiffAt_Lf_two hT) hG0, hL0]
  exact psi_hess_field (W h).toLocalTerms _ _ _

/-- The torus coefficient `⟨u_α, DL(0)[Y at e]_g⟩`. -/
def tJ (K : Construction N ε) {Lc : ℕ+}
    (UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (g : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (e : Link (Torus Lc)) (Y : Lie N) : ℝ :=
  dirDeriv (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (UT V g))) 1) 0 ![e] ![Y]

theorem inner_fderiv_Lf (hT : S1.CritT K (W 0) Lc r r' cH UT) (g : Link (Torus (K.fineSide Lc)))
    (α : LieIdx N) (e : Link (Torus Lc)) (Y : Lie N) :
    inner ℝ (lieBasis N α) (fderiv ℝ (S1.Lf K UT) 0 (atLink e Y) g) = tJ K UT g α e Y := by
  obtain ⟨ev, hev⟩ : ∃ ev : Field (Torus (K.fineSide Lc)) (Lie N) →L[ℝ] ℝ,
      ∀ x, ev x = inner ℝ (lieBasis N α) (x g) :=
    ⟨(innerSL ℝ (lieBasis N α)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus (K.fineSide Lc)) => Lie N) g),
      fun x => rfl⟩
  have hc : coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (UT V g))) 1 = ev ∘ S1.Lf K UT := by
    rw [YMFlow.Lib.Critical.coarseChart_one]; funext A; simp only [Function.comp_apply, hev]; rfl
  have hL : HasFDerivAt (S1.Lf K UT) (fderiv ℝ (S1.Lf K UT) 0) 0 :=
    ((contDiffAt_Lf_two hT).differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasFDerivAt (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (UT V g))) 1)
      (ev.comp (fderiv ℝ (S1.Lf K UT) 0)) 0 := by
    rw [hc]; exact ev.hasFDerivAt.comp 0 hL
  have hC1 : ContDiffAt ℝ 1 (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (UT V g))) 1) 0 := by
    rw [hc]; exact ev.contDiff.contDiffAt.comp 0 ((contDiffAt_Lf_two hT).of_le (by norm_num))
  unfold tJ
  rw [S1.dirDeriv_eq_iter hC1, iteratedFDeriv_one_apply, hd.fderiv, ContinuousLinearMap.comp_apply, hev]
  rfl

/-- **The torus second derivative of `𝒲_h` along two links**, in the coefficients `tJ`. -/
theorem hess_Wc_links (hN : 0 < N) (hT : S1.CritT K (W 0) Lc r r' cH UT) (hr' : 0 < r') (hU1 : UT 1 = 1)
    (hη : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V) (h : Fin (q + 1))
    (e₁ e₂ : Link (Torus Lc)) (Y₁ Y₂ : Lie N) :
    fderiv ℝ (fderiv ℝ (S1.Wc K W UT h)) 0 (atLink e₁ Y₁) (atLink e₂ Y₂) =
      ∑ g, ∑ g', perKern (K.fineSide Lc) (K.fineSide Lc) (W h).kernel g g' *
        ∑ α, tJ K UT g α e₁ Y₁ * tJ K UT g' α e₂ Y₂ := by
  rw [hess_Wc hN hT hr' hU1 hη h]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  congr 1
  rw [← (lieBasis N).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_comm, inner_fderiv_Lf hT, inner_fderiv_Lf hT]

end YMFlow.M2.Proofs.FixedField.P3
