module

public import YMFlow.M2.Proofs.FixedField.S4.Nest

/-!
# l.fixedfield, helper: derivatives of a mixed second derivative

For `Ψ` of `n + 2` real variables, `C^{n+2}` at `0`, the `n`-th derivative at `0` (unit directions) of
`t ↦ ∂_{b₁}∂_{b₂} Ψ(t, b₁, b₂)|_{b = 0}` is the `(n+2)`-th derivative of `Ψ` at `0` (unit directions), the two
`b`-directions last (`iter_mixed`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.Taylor (iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S4

variable {n : ℕ}

/-- `t ↦ (t, 0, 0)`. -/
def jn (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  ContinuousLinearMap.pi fun i => if h : (i : ℕ) < n then ContinuousLinearMap.proj (⟨i, h⟩ : Fin n) else 0

/-- `b ↦ b₁ e_n + b₂ e_{n+1}`. -/
def bL (n : ℕ) : ℝ × ℝ →L[ℝ] (Fin (n + 2) → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single (Fin.castSucc (Fin.last n)) (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single (Fin.last (n + 1)) (1 : ℝ))

theorem jn_single (i : Fin n) : jn n (Pi.single i 1) = Pi.single (Fin.castSucc (Fin.castSucc i)) 1 := by
  ext j
  simp only [jn, ContinuousLinearMap.pi_apply]
  split_ifs with h
  · simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc]
  · have hj : j ≠ Fin.castSucc (Fin.castSucc i) := by
      intro hj
      subst hj
      simp at h
    simp [hj]

theorem bL_one_zero : bL n (1, 0) = Pi.single (Fin.castSucc (Fin.last n)) 1 := by
  simp [bL]

theorem bL_zero_one : bL n (0, 1) = Pi.single (Fin.last (n + 1)) 1 := by
  simp [bL]

/-- `∂_t^n D²Ψ(jn t)[e_n, e_{n+1}] = D^{n+2}Ψ` at `0`. -/
theorem iter_mixed' (Ψ : (Fin (n + 2) → ℝ) → ℝ) (hΨ : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) Ψ 0) :
    iteratedFDeriv ℝ n ((fun σ => fderiv ℝ (fderiv ℝ Ψ) σ (Pi.single (Fin.castSucc (Fin.last n)) 1)
      (Pi.single (Fin.last (n + 1)) 1)) ∘ jn n) 0 (fun i => Pi.single i 1) =
      iteratedFDeriv ℝ (n + 2) Ψ 0 (fun i => Pi.single i 1) := by
  set e₁ : Fin (n + 2) → ℝ := Pi.single (Fin.castSucc (Fin.last n)) 1 with he₁
  set e₂ : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) 1 with he₂
  have hdd : ContDiffAt ℝ n (fderiv ℝ (fderiv ℝ Ψ)) 0 := by
    have h1 : ContDiffAt ℝ (n + 1 : ℕ) (fderiv ℝ Ψ) 0 := hΨ.fderiv_right (m := (n + 1 : ℕ)) (by norm_cast)
    exact h1.fderiv_right (m := n) (by norm_cast)
  set L : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ e₂).comp (ContinuousLinearMap.apply ℝ ((Fin (n + 2) → ℝ) →L[ℝ] ℝ) e₁) with hL
  have hΦ : (fun σ => fderiv ℝ (fderiv ℝ Ψ) σ e₁ e₂) = L ∘ fderiv ℝ (fderiv ℝ Ψ) := by
    funext σ
    rfl
  have hΦs : ContDiffAt ℝ n (fun σ => fderiv ℝ (fderiv ℝ Ψ) σ e₁ e₂) (jn n 0) := by
    rw [hΦ, map_zero]
    exact L.contDiff.contDiffAt.comp _ hdd
  rw [iteratedFDeriv_comp_clm_at (jn n) hΦs le_rfl, map_zero, hΦ, L.iteratedFDeriv_comp_left hdd le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, jn_single,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hL,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.apply_apply]
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
  rfl

/-- **`∂_t^n ∂_{b₁}∂_{b₂} Ψ = D^{n+2}Ψ`** at `0`. -/
theorem iter_mixed (Ψ : (Fin (n + 2) → ℝ) → ℝ) (hΨ : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) Ψ 0) :
    iteratedFDeriv ℝ n (fun t => fderiv ℝ (fun b => fderiv ℝ (fun b => Ψ (jn n t + bL n b)) b (0, 1)) 0 (1, 0)) 0
      (fun i => Pi.single i 1) = iteratedFDeriv ℝ (n + 2) Ψ 0 (fun i => Pi.single i 1) := by
  set e₁ : Fin (n + 2) → ℝ := Pi.single (Fin.castSucc (Fin.last n)) 1 with he₁
  set e₂ : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) 1 with he₂
  obtain ⟨s, hs, hso, h0s⟩ := eventually_nhds_iff.1 (hΨ.eventually (fun h => ENat.coe_ne_top (n + 2) (WithTop.coe_injective h)))
  have key : ∀ t, jn n t ∈ s →
      fderiv ℝ (fun b => fderiv ℝ (fun b => Ψ (jn n t + bL n b)) b (0, 1)) 0 (1, 0) =
        fderiv ℝ (fderiv ℝ Ψ) (jn n t) e₁ e₂ := by
    intro t ht
    have hopen : IsOpen {b : ℝ × ℝ | jn n t + bL n b ∈ s} :=
      hso.preimage (continuous_const.add (bL n).continuous)
    have hb0 : (0 : ℝ × ℝ) ∈ {b : ℝ × ℝ | jn n t + bL n b ∈ s} := by simpa using ht
    have hev : (fun b => fderiv ℝ (fun b => Ψ (jn n t + bL n b)) b (0, 1)) =ᶠ[𝓝 0]
        fun b => fderiv ℝ Ψ (jn n t + bL n b) e₂ := by
      filter_upwards [hopen.mem_nhds hb0] with b hb
      have hd : DifferentiableAt ℝ Ψ (jn n t + bL n b) :=
        (hs _ hb).differentiableAt (by simp)
      have hl : HasFDerivAt (fun b : ℝ × ℝ => jn n t + bL n b) (bL n) b := (bL n).hasFDerivAt.const_add _
      have hcomp : HasFDerivAt (fun b => Ψ (jn n t + bL n b)) ((fderiv ℝ Ψ (jn n t + bL n b)).comp (bL n)) b :=
        hd.hasFDerivAt.comp b hl
      rw [hcomp.fderiv,
        ContinuousLinearMap.comp_apply, bL_zero_one]
    rw [hev.fderiv_eq]
    have hd2 : DifferentiableAt ℝ (fderiv ℝ Ψ) (jn n t) :=
      ((hs _ ht).fderiv_right (m := 1) (by exact_mod_cast (by omega : 1 + 1 ≤ n + 2))).differentiableAt
        (by norm_num)
    have hl : HasFDerivAt (fun b : ℝ × ℝ => jn n t + bL n b) (bL n) 0 := (bL n).hasFDerivAt.const_add _
    have h1 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (jn n t)) (jn n t + bL n 0) := by
      rw [map_zero, add_zero]
      exact hd2.hasFDerivAt
    have hc : HasFDerivAt (fun b => fderiv ℝ Ψ (jn n t + bL n b))
        ((fderiv ℝ (fderiv ℝ Ψ) (jn n t)).comp (bL n)) (0 : ℝ × ℝ) := h1.comp (0 : ℝ × ℝ) hl
    have hc2 : HasFDerivAt (fun b => fderiv ℝ Ψ (jn n t + bL n b) e₂)
        ((fderiv ℝ Ψ (jn n t + bL n 0)).comp (0 : ℝ × ℝ →L[ℝ] (Fin (n + 2) → ℝ)) +
          ((fderiv ℝ (fderiv ℝ Ψ) (jn n t)).comp (bL n)).flip e₂) (0 : ℝ × ℝ) :=
      hc.clm_apply (hasFDerivAt_const e₂ 0)
    rw [hc2.fderiv]
    simp [bL_one_zero, he₁]
  have hjt : ∀ᶠ t in 𝓝 (0 : Fin n → ℝ), jn n t ∈ s := by
    have h := (jn n).continuous.tendsto 0
    rw [map_zero] at h
    exact h.eventually (hso.mem_nhds h0s)
  have hEv : (fun t => fderiv ℝ (fun b => fderiv ℝ (fun b => Ψ (jn n t + bL n b)) b (0, 1)) 0 (1, 0)) =ᶠ[𝓝 0]
      (fun σ => fderiv ℝ (fderiv ℝ Ψ) σ e₁ e₂) ∘ jn n := by
    filter_upwards [hjt] with t ht
    exact key t ht
  rw [(hEv.iteratedFDeriv ℝ n).eq_of_nhds]
  exact iter_mixed' Ψ hΨ

end YMFlow.M2.Proofs.FixedField.S4
