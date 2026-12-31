module

public import YMFlow.M2.Proofs.FixedField.S3.Phi2

/-!
# l.fixedfield, helper: `Φ_Ba = -⟨u, Q'⟩` and `Φ_BB = ⟨u,u'⟩` at `(Ũ^{(t)}, U^{(t)})`

For small `t`, `Q_f(Ũ^{(t)}) = U^{(t)}_f` (l.image). So `ρ(e^{su}V_f Q_f(τ)⁻¹) = ρ(e^{ℓ(τ)}e^{-su}) = rhoM(e^{ℓ(τ)}, e^{su})` with
`ℓ(τ) = log(Q_f(τ)V_f⁻¹)`, `ℓ(0) = 0`, `ℓ'(0) = Q'_f(Y at e)`; `rhoM` is real bilinear, so the mixed derivative is
`-N⁻¹ Re Σ ℓ'(0)_{ak} conj(u_{ak}) = -⟨ℓ'(0), u⟩` (`ΦBa_mag`). And `ρ(e^{su+s'u'})` has second derivative `⟨u,u'⟩` (`ΦBB_mag`).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter Set

open YMFlow.Lib.Misc (rho_inv)
open YMFlow.Lib.SUChart (Mat hasStrictFDerivAt_exp_mat iota logSU_one mat_zero)
open YMFlow.Lib.Taylor (Gq Lq XB aT contDiffAt_Lq contDiff_phiE curveρ eventually_expSU_logSU exists_lgk
  iteratedFDeriv_phiE_two magField_eq_expMul magTilde_eq phiE qDerivAt_eq q_near q_one q_tilde_near q_translate rB
  rB_smul rhoM rv tendsto_Mq tendsto_curveρ)

namespace YMFlow.M2.Proofs.FixedField.S3

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- `M ↦ Re Σ M_{ak} conj(w_{ak})`. -/
def pairRe (w : Mat N) : Mat N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (∑ a, ∑ k, M a k * starRingEnd ℂ (w a k)).re
      map_add' := fun M M' => by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re]
      map_smul' := fun r M => by
        simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← Complex.re_ofReal_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.real_smul, mul_assoc] }

/-- `w ↦ Re Σ M_{ak} conj(w_{ak})`. -/
def pairRe' (M : Mat N) : Mat N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (∑ a, ∑ k, M a k * starRingEnd ℂ (w a k)).re
      map_add' := fun w w' => by
        simp only [Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib, Complex.add_re]
      map_smul' := fun r w => by
        simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← Complex.re_ofReal_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
        ring }

/-- **The mixed derivative of the bilinear `rhoM`.** -/
theorem nested_rhoM {A B : ℝ → Mat N} {A' B' : Mat N} (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    deriv (fun s => deriv (fun τ => rhoM (A τ) (B s)) 0) 0 = -(pairRe' A' B' / N) := by
  have h1 : ∀ s, deriv (fun τ => rhoM (A τ) (B s)) 0 = -(pairRe' A' (B s) / N) := fun s => by
    have h := (((pairRe (B s)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA).div_const (N : ℝ)).const_sub 1
    exact h.deriv
  simp only [h1]
  exact (((pairRe' A').hasFDerivAt.comp_hasDerivAt (0 : ℝ) hB).div_const (N : ℝ)).neg.deriv

/-- `Re Σ X_{ak} conj(Y_{ak}) = N⟨X,Y⟩` on the Lie algebra. -/
theorem pairRe'_lie (X Y : Lie N) : pairRe' X.mat Y.mat = N * inner ℝ X Y := by
  have hY : star Y.mat = -Y.mat := (Y : ↥(lieSub N)).2.1
  have h1 : (∑ a, ∑ k, X.mat a k * starRingEnd ℂ (Y.mat a k)) = (X.mat * star Y.mat).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def]
  have h2 : inner ℝ X Y = -((X.mat * Y.mat).trace).re / N := rfl
  show (∑ a, ∑ k, X.mat a k * starRingEnd ℂ (Y.mat a k)).re = _
  rw [h1, hY, h2, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [Matrix.trace]
  · field_simp

theorem hasDerivAt_exp_mat_comp {g : ℝ → Lie N} {g' : Lie N} (hg : HasDerivAt g g' 0) (h0 : g 0 = 0) :
    HasDerivAt (fun τ => ((expSU (g τ) : SU N) : Mat N)) g'.mat 0 := by
  have hm : HasDerivAt (fun τ => (g τ).mat) g'.mat 0 := (iota N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  have he : HasFDerivAt (NormedSpace.exp : Mat N → Mat N)
      ((ContinuousLinearEquiv.refl ℝ (Mat N) : Mat N ≃L[ℝ] Mat N) : Mat N →L[ℝ] Mat N) (g 0).mat := by
    rw [h0, mat_zero]; exact hasStrictFDerivAt_exp_mat.hasFDerivAt
  exact he.comp_hasDerivAt (0 : ℝ) hm

/-- `exp(Lq) = Q exp(-tA)` near `0`. -/
theorem expLq_near (K : Construction N ε) (i : Dir) (A : Lie N) (hq1 : K.q i 1 = 1) :
    ∀ᶠ y in 𝓝 (0 : ℝ × ((XB K → Lie N) × (XB K → Lie N))),
      expSU (Lq K i A y) = K.q i (Gq K y.2) * (expSU (y.1 • A))⁻¹ := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) 1
  have ht : Tendsto (fun x : ℝ × ((XB K → Lie N) × (XB K → Lie N)) =>
      ((K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹ : SU N) : Mat N)) (𝓝 0) (𝓝 1) :=
    (tendsto_Mq K i A hL hLc hq1).congr' ((q_near K i A hL).mono fun x h => h.symm)
  filter_upwards [ht.eventually eventually_expSU_logSU] with x hx
  have h := hx (K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹).2
  rw [Subtype.coe_eta] at h
  exact h

/-- **`Φ_Ba = -⟨u, Q'_f(Y at e)⟩`** at `(Ũ^{(t)}, U^{(t)})`, `t` near `0`. -/
theorem ΦBa_mag (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    (f e : Link ℤ) (u Y : Lie N) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ΦBa K f u e Y (magTilde K.b X t) (magField X t) =
      -inner ℝ u (qDerivAt K (magTilde K.b X t) (magField X t) f e Y) := by
  set A := magA1 X f
  set z := coarseZ K.b f.1
  set w := rB (XB K) z (aT K.b X)
  set β := rv (XB K) z e Y
  have hq1 := q_one K hI X hX f.2
  obtain ⟨t₁, ht₁, hq⟩ := q_tilde_near K hI X hX
  have hE := (expLq_near K f.2 A hq1).eventually_nhds
  have hL1 := (contDiffAt_Lq K f.2 A hq1 1).eventually (by simp)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < t₁ := by
    have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually (gt_mem_nhds ht₁)
  have hc := tendsto_curveρ K X f
  filter_upwards [hc.eventually hE, hc.eventually hL1, hsmall] with t hE' hL' ht
  set γ : ℝ → ℝ × ((XB K → Lie N) × (XB K → Lie N)) := fun τ => (t, (τ • β, t • w)) with hγ
  have hγ0 : γ 0 = curveρ K X f t := by simp only [hγ, curveρ, zero_smul]; rfl
  have hγd : HasDerivAt γ ((0 : ℝ), (β, (0 : XB K → Lie N))) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((?_ : HasDerivAt (fun τ : ℝ => τ • β) β 0).prodMk (hasDerivAt_const _ _))
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const β
  have hγc : Tendsto γ (𝓝 0) (𝓝 (curveρ K X f t)) := by
    rw [← hγ0]; exact hγd.continuousAt.tendsto
  have hτ := hγc.eventually hE'
  -- the value at `τ = 0`
  have hV : magField X t f = expSU (t • A) := magField_eq_expMul X t f
  have hQ : ∀ τ : ℝ, K.q f.2 (translate z (expMul (τ • atLink e Y) (magTilde K.b X t))) = K.q f.2 (Gq K (γ τ).2) := by
    intro τ
    rw [magTilde_eq, q_translate, rB_smul, rB_smul]
    rfl
  have hl0 : Lq K f.2 A (γ 0) = 0 := by
    unfold Lq
    have e1 := hQ 0
    rw [zero_smul, expMul_zero_field, hq t ht f, hV] at e1
    rw [← e1]
    show logSU (expSU (t • A) * (expSU (t • A))⁻¹) = 0
    rw [mul_inv_cancel, logSU_one]
  -- `hBa` near `τ = 0`
  set Af : ℝ → Mat N := fun τ => ((expSU (Lq K f.2 A (γ τ)) : SU N) : Mat N) with hAf
  set Bf : ℝ → Mat N := fun s => ((expSU (s • u) : SU N) : Mat N) with hBf
  have hfun : ∀ s, (fun τ => hBa K f u e Y (magTilde K.b X t) (magField X t) s τ) =ᶠ[𝓝 0]
      fun τ => rhoM (Af τ) (Bf s) := by
    intro s
    filter_upwards [hτ] with τ hτ'
    unfold hBa
    rw [← rho_inv, mul_inv_rev, mul_inv_rev, inv_inv, hQ τ, hV, ← mul_assoc]
    have : (γ τ).1 = t := rfl
    rw [this] at hτ'
    rw [← hτ', rho_mul_inv_rhoM]
  unfold ΦBa
  rw [show (fun s => deriv (fun τ => hBa K f u e Y (magTilde K.b X t) (magField X t) s τ) 0) =
      fun s => deriv (fun τ => rhoM (Af τ) (Bf s)) 0 from
    funext fun s => (hfun s).deriv_eq]
  have hD : DifferentiableAt ℝ (Lq K f.2 A) (γ 0) := by
    rw [hγ0]; exact hL'.differentiableAt (by norm_num)
  have hℓ : HasDerivAt (fun τ => Lq K f.2 A (γ τ)) (fderiv ℝ (Lq K f.2 A) (γ 0) ((0 : ℝ), (β, (0 : XB K → Lie N)))) 0 :=
    hD.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd
  have hA : HasDerivAt Af _ 0 := hasDerivAt_exp_mat_comp hℓ hl0
  have hB : HasDerivAt Bf u.mat 0 := by
    have hl : HasDerivAt (fun s : ℝ => s • u) u 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact hasDerivAt_exp_mat_comp hl (zero_smul ℝ u)
  rw [nested_rhoM hA hB, pairRe'_lie]
  have hγ0' : γ 0 = (t, ((0 : XB K → Lie N), t • w)) := by simp only [hγ, zero_smul]
  have hqd := qDerivAt_eq K X t f e Y (by rw [← hγ0']; exact hD)
  rw [hqd, ← hγ0']
  by_cases hN : (N : ℝ) = 0
  · have h0 : ∀ Z W : Lie N, inner ℝ Z W = 0 := fun Z W => by
      show -((Z.mat * W.mat).trace).re / (N : ℝ) = 0
      rw [hN, div_zero]
    rw [h0, h0]; simp
  · rw [mul_div_cancel_left₀ _ hN, real_inner_comm]

/-- **`Φ_BB = ⟨u,u'⟩`** at `(Ũ^{(t)}, U^{(t)})`, `t` near `0`. -/
theorem ΦBB_mag (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, |t| < t₁ → ∀ (f : Link ℤ) (u u' : Lie N),
      ΦBB K f u u' (magTilde K.b X t) (magField X t) = inner ℝ u u' := by
  obtain ⟨t₁, ht₁, hq⟩ := q_tilde_near K hI X hX
  refine ⟨t₁, ht₁, fun t ht f u u' => ?_⟩
  have h1 : ∀ s s', hBB K f u u' (magTilde K.b X t) (magField X t) s s' = phiE (s • u + s' • u') := by
    intro s s'
    unfold hBB phiE
    rw [hq t ht f, mul_assoc, mul_inv_cancel, mul_one]
  unfold ΦBB
  simp only [h1]
  have hc2 : ContDiff ℝ 2 (phiE : Lie N → ℝ) := contDiff_phiE
  have hd : ∀ v : Lie N, DifferentiableAt ℝ (phiE : Lie N → ℝ) v := fun v =>
    hc2.differentiable (by norm_num) v
  have h2 : ∀ s : ℝ, deriv (fun s' : ℝ => (phiE : Lie N → ℝ) (s • u + s' • u')) 0 =
      fderiv ℝ (phiE : Lie N → ℝ) (s • u) u' := by
    intro s
    have hl : HasDerivAt (fun s' : ℝ => s • u + s' • u') u' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u').const_add (s • u)
    have := (hd (s • u + (0 : ℝ) • u')).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [zero_smul, add_zero] at this
    exact this.deriv
  simp only [h2]
  have hF : DifferentiableAt ℝ (fderiv ℝ (phiE : Lie N → ℝ)) ((0 : ℝ) • u) := by
    have := (hc2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    exact this _
  have hl : HasDerivAt (fun s : ℝ => s • u) u 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hg := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (phiE : Lie N → ℝ)) (f := fun s : ℝ => s • u) (0 : ℝ)
    hF.hasFDerivAt hl
  have h3 := (ContinuousLinearMap.apply ℝ ℝ u').hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  have h5 : deriv (fun s : ℝ => fderiv ℝ (phiE : Lie N → ℝ) (s • u) u') 0 =
      fderiv ℝ (fderiv ℝ (phiE : Lie N → ℝ)) ((0 : ℝ) • u) u u' := h3.deriv
  rw [h5, zero_smul]
  have h4 := iteratedFDeriv_phiE_two u u'
  rw [iteratedFDeriv_two_apply] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
  exact h4

end YMFlow.M2.Proofs.FixedField.S3
