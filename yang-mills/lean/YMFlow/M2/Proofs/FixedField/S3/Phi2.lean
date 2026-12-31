module

public import YMFlow.M2.Proofs.FixedField.S3.Phi

/-!
# l.fixedfield, helper: `Φ_Ba`, `Φ_BB` are `C^∞` in logarithmic coordinates at the flat field

For `U = exp(a)`, `V = exp(w)` (fields on finite sets of links `S`, `S'`, `f ∈ S'`), near `a = w = 0` the mixed derivatives
are `nest2` of the charts `HBa`, `HBB` at the linear image `ℓ(a,w) = (w_f, a` translated to the box of `f)`.
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter Set

open YMFlow.Lib.SUChart (Mat expSU_zero')
open YMFlow.Lib.Taylor (XB exists_lgk muL rB rB_smul rB_zero rv)

namespace YMFlow.M2.Proofs.FixedField.S3

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The coordinates read by `Φ_{·}(f)`: `(w_f, a translated to the box of f)`. -/
def ellF (K : Construction N ε) (f : Link ℤ) (S S' : Finset (Link ℤ)) :
    (S → Lie N) × (S' → Lie N) →L[ℝ] Lie N × (XB K → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (extendZero S' x.2 f, rB (XB K) (coarseZ K.b f.1) (extendZero S x.1))
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · show extendZero S' (x.2 + y.2) f = extendZero S' x.2 f + extendZero S' y.2 f
          simp only [extendZero, Pi.add_apply]; split_ifs <;> simp
        · funext l
          show extendZero S (x.1 + y.1) _ = extendZero S x.1 _ + extendZero S y.1 _
          simp only [extendZero, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r x => by
        refine Prod.ext ?_ ?_
        · show extendZero S' (r • x.2) f = r • extendZero S' x.2 f
          simp only [extendZero, Pi.smul_apply]; split_ifs <;> simp
        · funext l
          show extendZero S (r • x.1) _ = r • extendZero S x.1 _
          simp only [extendZero, Pi.smul_apply]; split_ifs <;> simp }

theorem ellF_apply (K : Construction N ε) (f : Link ℤ) (S S' : Finset (Link ℤ)) (x : (S → Lie N) × (S' → Lie N)) :
    ellF K f S S' x = (extendZero S' x.2 f, rB (XB K) (coarseZ K.b f.1) (extendZero S x.1)) := rfl

theorem expMul_zero_field (U : Field ℤ (SU N)) : expMul (0 : Field ℤ (Lie N)) U = U := by
  funext l; simp [expMul, expSU_zero']

theorem expMul_one_at (B : Field ℤ (Lie N)) (f : Link ℤ) :
    ((expMul B 1 f : SU N) : Mat N) = NormedSpace.exp (B f).mat := by
  simp only [expMul, Pi.one_apply, mul_one]; rfl

theorem eventually_small (K : Construction N ε) (f : Link ℤ) (S S' : Finset (Link ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 (0 : (S → Lie N) × (S' → Lie N)), ‖(ellF K f S S' x).2‖ < δ := by
  have h : Tendsto (fun x => ‖(ellF K f S S' x).2‖) (𝓝 (0 : (S → Lie N) × (S' → Lie N))) (𝓝 0) := by
    have := ((continuous_snd.comp (ellF K f S S').continuous).norm).tendsto (0 : (S → Lie N) × (S' → Lie N))
    simpa using this
  exact h.eventually (gt_mem_nhds hδ)

theorem hBa_eq_HBa (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N) (L : Mat N → Lie N)
    (B C : Field ℤ (Lie N)) (s τ : ℝ)
    (hq : (fun a k => ((K.q f.2 (translate (coarseZ K.b f.1) (expMul (τ • atLink e Y) (expMul B 1))) : SU N) : Mat N) a k) =
      chartSU (K.q f.2) (XB K) 1 (muL L (XB K) (τ • rv (XB K) (coarseZ K.b f.1) e Y, rB (XB K) (coarseZ K.b f.1) B))) :
    hBa K f u e Y (expMul B 1) (expMul C 1) s τ =
      HBa K f.2 u L (rv (XB K) (coarseZ K.b f.1) e Y) (s, τ, (C f, rB (XB K) (coarseZ K.b f.1) B)) := by
  unfold hBa HBa Hch
  rw [rho_mul_inv_rhoM, hq]
  congr 1
  show ((expSU _ : SU N) : Mat N) * ((expMul C 1 f : SU N) : Mat N) = _
  rw [expMul_one_at]
  rfl

theorem hBB_eq_HBB (K : Construction N ε) (f : Link ℤ) (u u' : Lie N) (L : Mat N → Lie N)
    (B C : Field ℤ (Lie N)) (s s' : ℝ)
    (hq : (fun a k => ((K.q f.2 (translate (coarseZ K.b f.1) (expMul B 1)) : SU N) : Mat N) a k) =
      chartSU (K.q f.2) (XB K) 1 (muL L (XB K) (0, rB (XB K) (coarseZ K.b f.1) B))) :
    hBB K f u u' (expMul B 1) (expMul C 1) s s' =
      HBB K f.2 u u' L (s, s', (C f, rB (XB K) (coarseZ K.b f.1) B)) := by
  unfold hBB HBB Hch
  rw [rho_mul_inv_rhoM, hq]
  congr 1
  show ((expSU _ : SU N) : Mat N) * ((expMul C 1 f : SU N) : Mat N) = _
  rw [expMul_one_at]
  rfl

/-- **`Φ_Ba` is `C^∞` in logarithmic coordinates.** -/
theorem contDiffAt_ΦBa (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N)
    (S S' : Finset (Link ℤ)) (k : ℕ) :
    ContDiffAt ℝ k (fun x : (S → Lie N) × (S' → Lie N) =>
      ΦBa K f u e Y (expMul (extendZero S x.1) 1) (expMul (extendZero S' x.2) 1)) 0 := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) (k + 2)
  obtain ⟨δ, hδ, hq⟩ := q_chart K hL
  set z := coarseZ K.b f.1
  set β := rv (XB K) z e Y
  set H := HBa K f.2 u L β
  have hH : ContDiffAt ℝ (k + 2) H ((0 : ℝ), (0 : ℝ), (0 : Lie N × (XB K → Lie N))) := by
    exact_mod_cast contDiffAt_HBa K f.2 u hL hLc β
  have hH2 : ContDiffAt ℝ 2 H ((0 : ℝ), (0 : ℝ), (0 : Lie N × (XB K → Lie N))) :=
    hH.of_le (by exact_mod_cast Nat.le_add_left 2 k)
  have hev := eventually_nest hH2
  have hℓ : Tendsto (ellF K f S S') (𝓝 0) (𝓝 0) := by
    have := (ellF K f S S').continuous.tendsto 0
    rwa [map_zero] at this
  have heq : (fun x : (S → Lie N) × (S' → Lie N) =>
      ΦBa K f u e Y (expMul (extendZero S x.1) 1) (expMul (extendZero S' x.2) 1)) =ᶠ[𝓝 0]
      fun x => nest2 H (ellF K f S S' x) := by
    filter_upwards [eventually_small K f S S' hδ, hℓ.eventually hev] with x hx hx2
    rw [← nested_eq hx2]
    unfold ΦBa
    congr 1
    funext s
    apply Filter.EventuallyEq.deriv_eq
    have hτ : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖τ • β‖ < δ := by
      have : Tendsto (fun τ : ℝ => ‖τ • β‖) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_id.smul continuous_const).norm.tendsto (0 : ℝ) :
          Tendsto (fun τ : ℝ => ‖τ • β‖) (𝓝 0) (𝓝 ‖(0 : ℝ) • β‖))
      exact this.eventually (gt_mem_nhds hδ)
    filter_upwards [hτ] with τ hτ'
    have hb : rB (XB K) z (τ • atLink e Y) = τ • β := rB_smul _ _ _ _
    rw [ellF_apply] at hx
    have h1 := hq f.2 z (τ • atLink e Y) (extendZero S x.1) (by rw [hb]; exact hτ') hx
    rw [hb] at h1
    rw [hBa_eq_HBa K f u e Y L _ _ s τ h1, ellF_apply]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hn : ContDiffAt ℝ k (nest2 H) (ellF K f S S' 0) := by
    rw [map_zero]; exact contDiffAt_nest2 hH
  exact hn.comp 0 (ellF K f S S').contDiff.contDiffAt

/-- **`Φ_BB` is `C^∞` in logarithmic coordinates.** -/
theorem contDiffAt_ΦBB (K : Construction N ε) (f : Link ℤ) (u u' : Lie N)
    (S S' : Finset (Link ℤ)) (k : ℕ) :
    ContDiffAt ℝ k (fun x : (S → Lie N) × (S' → Lie N) =>
      ΦBB K f u u' (expMul (extendZero S x.1) 1) (expMul (extendZero S' x.2) 1)) 0 := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) (k + 2)
  obtain ⟨δ, hδ, hq⟩ := q_chart K hL
  set z := coarseZ K.b f.1
  set H := HBB K f.2 u u' L
  have hH : ContDiffAt ℝ (k + 2) H ((0 : ℝ), (0 : ℝ), (0 : Lie N × (XB K → Lie N))) := by
    exact_mod_cast contDiffAt_HBB K f.2 u u' hL hLc
  have hH2 : ContDiffAt ℝ 2 H ((0 : ℝ), (0 : ℝ), (0 : Lie N × (XB K → Lie N))) :=
    hH.of_le (by exact_mod_cast Nat.le_add_left 2 k)
  have hev := eventually_nest hH2
  have hℓ : Tendsto (ellF K f S S') (𝓝 0) (𝓝 0) := by
    have := (ellF K f S S').continuous.tendsto 0
    rwa [map_zero] at this
  have heq : (fun x : (S → Lie N) × (S' → Lie N) =>
      ΦBB K f u u' (expMul (extendZero S x.1) 1) (expMul (extendZero S' x.2) 1)) =ᶠ[𝓝 0]
      fun x => nest2 H (ellF K f S S' x) := by
    filter_upwards [eventually_small K f S S' hδ, hℓ.eventually hev] with x hx hx2
    rw [← nested_eq hx2]
    unfold ΦBB
    congr 1
    funext s
    congr 1
    funext s'
    have h0 : ‖rB (XB K) z (0 : Field ℤ (Lie N))‖ < δ := by rw [rB_zero, norm_zero]; exact hδ
    rw [ellF_apply] at hx
    have h1 := hq f.2 z 0 (extendZero S x.1) h0 hx
    rw [expMul_zero_field, rB_zero] at h1
    rw [hBB_eq_HBB K f u u' L _ _ s s' h1, ellF_apply]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hn : ContDiffAt ℝ k (nest2 H) (ellF K f S S' 0) := by
    rw [map_zero]; exact contDiffAt_nest2 hH
  exact hn.comp 0 (ellF K f S S').contDiff.contDiffAt

end YMFlow.M2.Proofs.FixedField.S3
