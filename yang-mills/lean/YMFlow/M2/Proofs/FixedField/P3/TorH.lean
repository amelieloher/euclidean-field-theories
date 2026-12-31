module

public import YMFlow.M2.Proofs.FixedField.P3.TorL
public import YMFlow.M2.Proofs.FixedField.P3.TorW
public import YMFlow.Lib.Critical.XM3

/-!
# l.fixedfield (i), helper: `½ Σ_σ D²𝓗(0)[u_σ] = D²𝒲_1(0)[u,v] - ½ Σ_s D²(log 𝒞)_{ss}(0)[u,v]`

From `Hc_eventuallyEq` (`P3.TorL`), the smoothness of `𝒲_1 = (W_1 ∘ exp) ∘ L` (`P3.TorW`) and of the entries
of `log 𝒞` (x.critcoeff `BoundT`), and the symmetry of the second derivative.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Equiv

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem fderiv2_sub_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (a : ℝ) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - a * g y)) x u v =
      fderiv ℝ (fderiv ℝ f) x u v - a * fderiv ℝ (fderiv ℝ g) x u v := by
  have hev : fderiv ℝ (fun y => f y - a * g y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y - a • fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy1 hy2
    have d1 : DifferentiableAt ℝ f y := hy1.differentiableAt (by norm_num)
    have d2 : DifferentiableAt ℝ g y := hy2.differentiableAt (by norm_num)
    rw [fderiv_fun_sub d1 (d2.const_mul a), fderiv_const_mul d2]
  rw [hev.fderiv_eq]
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => fderiv ℝ f y - a • fderiv ℝ g y)
      (fderiv ℝ (fderiv ℝ f) x - a • fderiv ℝ (fderiv ℝ g) x) x := h1.sub (h2.const_smul a)
  rw [h3.fderiv]
  simp

theorem half_sum_perm_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 F x) (v : Fin 2 → E) :
    1 / 2 * ∑ σ : Perm (Fin 2), iteratedFDeriv ℝ 2 F x (fun i => v (σ i)) = fderiv ℝ (fderiv ℝ F) x (v 0) (v 1) := by
  have hu : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [hu, Finset.sum_pair (by decide), iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Perm.coe_one, id_eq, swap_apply_left, swap_apply_right]
  rw [(hF.isSymmSndFDerivAt (by simp)) (v 1) (v 0)]
  ring

theorem filter_one_eq {q : ℕ} (hq : 1 ≤ q) :
    Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1) = {⟨1, by omega⟩} := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h1 => Fin.ext h1, fun h1 => by rw [h1]⟩

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

theorem contDiffAt_Wc_two (hN : 0 < N) {r r' cH : ℝ}
    {UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hT : S1.CritT K (W 0) Lc r r' cH UT) (hr' : 0 < r') (hU1 : UT 1 = 1)
    (hη : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V) (h : Fin (q + 1)) :
    ContDiffAt ℝ 2 (S1.Wc K W UT h) 0 := by
  have hG : ContDiffAt ℝ 2 (fun B : Field (Torus (K.fineSide Lc)) (Lie N) => (W h).onTorus (expField B))
      (S1.Lf K UT 0) := by
    rw [Lf_zero hU1]; exact YMFlow.Lib.OneStep.psi_contDiffAt_zero (W h).toLocalTerms _
  exact (hG.comp (0 : Field (Torus Lc) (Lie N)) (contDiffAt_Lf_two hT)).congr_of_eventuallyEq
    (Wc_eventuallyEq hN hT hr' hη h)

/-- **The torus second derivative of `𝓗`.** -/
theorem hess_Hc (hN : 0 < N) (H : HaarChart N) {r₀ r'₀ cH₀ : ℝ}
    (hB₀ : CritField.Body K (W 0) r₀ r'₀) (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    {U₀ : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hT₀ : S1.CritT K (W 0) Lc r₀ r'₀ cH₀ U₀) (hq : 1 ≤ q) (hU1 : U₀ 1 = 1)
    (hη : ∀ V : SU N, absSU V ≤ r₀ / 2 → expSU (logSU V) = V)
    (hsm : ∀ s, ContDiffAt ℝ 2 (P1.entT K (W 0) U₀ s) 0) (v : Fin 2 → Field (Torus Lc) (Lie N)) :
    1 / 2 * ∑ σ : Perm (Fin 2), iteratedFDeriv ℝ 2 (S1.Hc K W U₀) 0 (fun i => v (σ i)) =
      fderiv ℝ (fderiv ℝ (S1.Wc K W U₀ ⟨1, by omega⟩)) 0 (v 0) (v 1) -
        1 / 2 * ∑ s, fderiv ℝ (fderiv ℝ (P1.entT K (W 0) U₀ s)) 0 (v 0) (v 1) := by
  have hE := Hc_eventuallyEq (W := W) hN H hB₀ hr₀ hr'₀ hcrit hT₀
  rw [filter_one_eq hq] at hE
  simp only [Finset.sum_singleton] at hE
  have hE' : S1.Hc K W U₀ =ᶠ[𝓝 0] fun A => S1.Wc K W U₀ ⟨1, by omega⟩ A -
      1 / 2 * ∑ s, P1.entT K (W 0) U₀ s A := by
    refine hE.mono fun A hA => ?_
    rw [hA]
    simp only [P1.entT, YMFlow.Lib.Critical.coarseChart_one]
  have hW := contDiffAt_Wc_two (W := W) hN hT₀ hr'₀ hU1 hη ⟨1, by omega⟩
  have hS : ContDiffAt ℝ 2 (fun A => ∑ s, P1.entT K (W 0) U₀ s A) 0 := ContDiffAt.sum fun s _ => hsm s
  have hC : ContDiffAt ℝ 2 (S1.Hc K W U₀) 0 :=
    (hW.sub (contDiffAt_const.mul hS)).congr_of_eventuallyEq hE'
  rw [half_sum_perm_two hC, hE'.fderiv.fderiv_eq, fderiv2_sub_mul hW hS, P1.fderiv2_sum _ fun s _ => hsm s]
  simp only [FunLike.coe_sum, Finset.sum_apply]

end YMFlow.M2.Proofs.FixedField.P3
