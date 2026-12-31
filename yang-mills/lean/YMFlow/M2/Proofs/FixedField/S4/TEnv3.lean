module

public import YMFlow.M2.Proofs.FixedField.S4.TEnv2
public import YMFlow.M2.Proofs.FixedField.S4.Loc
public import YMFlow.M2.Proofs.FixedField.S4.Swap

/-!
# l.fixedfield, helper: the second derivatives of `Qe` at `0` as `Φ_BB`, `Φ_Ba`

Near `0`, `Qe(z, b) = Φ(exp(ι z) U₀, exp(bF b) V)` (`Qe_torus`). Only the `ρ`-term at the coarse link `g` depends on
`b₁`; at `g = projLink f̃` it is `ρ(e^{b₁u} V_f̃ Q_f̃(per U)⁻¹)` read on `ℤ⁴` (`qLocal_proj`), and the field
`exp(τ Y_e)U₀` is read in the box of `f̃` as `exp(τ Y_ẽ)·per U₀` with `ẽ` the lift of `e` in the box (`qLocal_shift`).
Hence `D²Qe(0)[(0,e₁),(0,e₂)] = [f̃ = f̃'] Φ_BB` (`mixed_BB`) and `D²Qe(0)[(bᵢ,0),(0,w)] = Φ_Ba` (`mixed_Ba`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.SUChart (expSU_zero')
open YMFlow.Lib.Taylor (torusPhi_eq_Fphi)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1 S3

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

theorem expMul_zero' {R : Type} (U : Field R (SU N)) : expMul (0 : Field R (Lie N)) U = U := by
  funext e; simp [expMul, expSU_zero']

/-- Splitting off the `ρ`-term at one coarse link. -/
theorem torusPhi_split (K : Construction N ε) (W0 : LocalAction N c Cj) (U : Field (Torus (K.fineSide Lc)) (SU N))
    (V : Field (Torus Lc) (SU N)) (F : Field (Torus Lc) (Lie N)) (gk : Link (Torus Lc)) (hF : ∀ f, f ≠ gk → F f = 0) :
    torusPhi K W0 U (expMul F V) = (W0.onTorus U + ∑ f ∈ Finset.univ.erase gk, rho (V f * (K.qLocal U f)⁻¹)) +
      rho (expSU (F gk) * V gk * (K.qLocal U gk)⁻¹) := by
  unfold torusPhi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ gk)]
  have h : ∑ f ∈ Finset.univ.erase gk, rho (expMul F V f * (K.qLocal U f)⁻¹) =
      ∑ f ∈ Finset.univ.erase gk, rho (V f * (K.qLocal U f)⁻¹) := by
    refine Finset.sum_congr rfl fun f hf => ?_
    have h1 : expMul F V f = V f := by
      simp [expMul, hF f (Finset.ne_of_mem_erase hf), expSU_zero']
    rw [h1]
  rw [h]
  simp only [expMul]
  ring

variable {g g' : Link (Torus Lc)} {u u' : Lie N}

/-- For `g ≠ g'` the two coarse directions do not interact. -/
theorem torusPhi_bF_split (K : Construction N ε) (W0 : LocalAction N c Cj) (hgg : g ≠ g')
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (V : Field (Torus Lc) (SU N)) (s s' : ℝ) :
    torusPhi K W0 U (expMul (bF g g' u u' (s, s')) V) =
      torusPhi K W0 U (expMul (bF g g' u u' (s, 0)) V) + torusPhi K W0 U (expMul (bF g g' u u' (0, s')) V) -
        torusPhi K W0 U (expMul (bF g g' u u' (0, 0)) V) := by
  unfold torusPhi
  have hT : ∀ f, rho (expMul (bF g g' u u' (s, s')) V f * (K.qLocal U f)⁻¹) =
      rho (expMul (bF g g' u u' (s, 0)) V f * (K.qLocal U f)⁻¹) +
        rho (expMul (bF g g' u u' (0, s')) V f * (K.qLocal U f)⁻¹) -
          rho (expMul (bF g g' u u' (0, 0)) V f * (K.qLocal U f)⁻¹) := by
    intro f
    by_cases h1 : f = g
    · have hfg : f ≠ g' := fun h => hgg (h1 ▸ h)
      have e1 : bF g g' u u' (s, s') f = bF g g' u u' (s, 0) f := by
        simp [bF, atLink, hfg]
      have e2 : bF g g' u u' (0, s') f = bF g g' u u' (0, 0) f := by
        simp [bF, atLink, hfg]
      simp only [expMul, e1, e2]
      ring
    · have e1 : bF g g' u u' (s, s') f = bF g g' u u' (0, s') f := by
        simp [bF, atLink, h1]
      have e2 : bF g g' u u' (s, 0) f = bF g g' u u' (0, 0) f := by
        simp [bF, atLink, h1]
      simp only [expMul, e1, e2]
      ring
  rw [Finset.sum_congr rfl fun f _ => hT f, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- The torus field `exp(τ Y_e) U₀` read in the box of `f̃`. -/
theorem qLocal_shift (K : Construction N ε) (U₀ : Field (Torus (K.fineSide Lc)) (SU N)) (f : Link ℤ)
    (e : Link (Torus (K.fineSide Lc))) (e' : Link ℤ) (Y : Lie N)
    (he : ∀ l ∈ boxF K f, projLink (K.fineSide Lc) l = e ↔ l = e') (τ : ℝ) :
    K.qLocal (expMul (τ • atLink e Y) U₀) (projLink Lc f) =
      K.q f.2 (translate (coarseZ K.b f.1) (expMul (τ • atLink e' Y) (periodic (K.fineSide Lc) U₀))) := by
  rw [qLocal_proj K (Lf := K.fineSide Lc) rfl]
  apply q_box
  intro l hl
  show expSU ((τ • atLink e Y) (projLink _ l)) * U₀ (projLink _ l) =
    expSU ((τ • atLink e' Y) l) * U₀ (projLink _ l)
  congr 2
  simp only [Pi.smul_apply, atLink, Pi.single_apply, he l hl]

variable {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ} {B : Field (Torus Lc) (Lie N)}

namespace GoodB

variable (hg : GoodB K W Ustar H δ C r r' cH g g' u u' B)
include hg

theorem Qe_torus : ∀ᶠ p in 𝓝 (0 : FE K Lc × (ℝ × ℝ)), Qe K W Ustar g g' u u' B p =
    torusPhi K (W 0) (expMul (iotaF K Lc p.1) (Ustar (expField B))) (expMul (bF g g' u u' p.2) (expField B)) := by
  obtain ⟨hBe, hBn, -⟩ := hg.lf hg.hB.1 hg.hB.2
  have hC := hg.hR.one_le_C
  have hr := hg.hr
  have h1 : ∀ᶠ p in 𝓝 (0 : FE K Lc × (ℝ × ℝ)), ‖iotaF K Lc p.1‖ < r := by
    have hc : Continuous (fun p : FE K Lc × (ℝ × ℝ) => ‖iotaF K Lc p.1‖) := by fun_prop
    have := hc.tendsto 0
    simp only [Prod.fst_zero, map_zero, norm_zero] at this
    exact this.eventually (gt_mem_nhds hr)
  have h2 : ∀ᶠ p in 𝓝 (0 : FE K Lc × (ℝ × ℝ)), ‖βc g g' u u' B p.2‖ ≤ r' ∧ ‖βc g g' u u' B p.2‖ ≤ δ ∧
      expField (βc g g' u u' B p.2) = expMul (bF g g' u u' p.2) (expField B) :=
    (continuous_snd.tendsto (0 : FE K Lc × (ℝ × ℝ))).eventually hg.ev
  filter_upwards [h1, h2] with p hp ⟨_, _, h3⟩
  unfold Qe
  rw [← torusPhi_eq_Fphi, h3]
  congr 1
  funext e
  have hq : ‖((iotaF K Lc p.1, Lf K Ustar B) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ :=
    norm_pair_le (by nlinarith [hg.hrδ]) (by nlinarith [hg.hrδ])
  show expSU (Bch (iotaF K Lc p.1, Lf K Ustar B) e) = expSU (iotaF K Lc p.1 e) * Ustar (expField B) e
  rw [hg.hR.bch_mul _ hq e, hBe e]

theorem Qe_C2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Lm : E →L[ℝ] FE K Lc × (ℝ × ℝ)) :
    ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 2 (Qe K W Ustar g g' u u' B ∘ Lm) x := by
  have hev := (hg.Qe_smooth.of_le (by norm_num) : ContDiffAt ℝ 2 (Qe K W Ustar g g' u u' B) 0).eventually
    (by simp)
  have hc : Tendsto Lm (𝓝 0) (𝓝 0) := by
    have := Lm.continuous.tendsto 0
    rwa [map_zero] at this
  filter_upwards [hc.eventually hev] with x hx
  exact hx.comp x Lm.contDiff.contDiffAt

/-- **The coarse-coarse second derivative** is `[f̃ = f̃'] Φ_BB` at the periodic fields. -/
theorem mixed_BB (f f' : Link ℤ) (hgf : g = projLink Lc f) (hgf' : g' = projLink Lc f')
    (hinj : g = g' → f = f') :
    fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0 (0, (1, 0)) (0, (0, 1)) =
      if f = f' then ΦBB K f u u' (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B))
      else 0 := by
  set Lm := ContinuousLinearMap.inr ℝ (FE K Lc) (ℝ × ℝ) with hLmdef
  have hLm : ∀ x : ℝ × ℝ, Lm x = (0, x) := fun x => rfl
  have h1 := fd2_comp_clm Lm (x := 0) (by rw [map_zero]; exact hg.Qe_smooth.of_le (by norm_num))
    ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  rw [map_zero, hLm, hLm] at h1
  rw [← h1, ← nested_fd2 (hg.Qe_C2 Lm)]
  have hQ : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), (Qe K W Ustar g g' u u' B ∘ Lm) x =
      torusPhi K (W 0) (Ustar (expField B)) (expMul (bF g g' u u' x) (expField B)) := by
    have hc : Tendsto Lm (𝓝 0) (𝓝 0) := by
      have := Lm.continuous.tendsto 0
      rwa [map_zero] at this
    filter_upwards [hc.eventually hg.Qe_torus] with x hx
    rw [Function.comp_apply, hx, hLm]
    simp only [map_zero, expMul_zero']
  by_cases hgg : g = g'
  · have hff := hinj hgg
    rw [if_pos hff]
    subst hff
    have hH : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), (Qe K W Ustar g g' u u' B ∘ Lm) x =
        (fun _ : ℝ => (W 0).onTorus (Ustar (expField B)) + ∑ e ∈ Finset.univ.erase g,
          rho (expField B e * (K.qLocal (Ustar (expField B)) e)⁻¹)) x.1 +
          (fun x : ℝ × ℝ => hBB K f u u' (periodic (K.fineSide Lc) (Ustar (expField B)))
            (periodic Lc (expField B)) x.1 x.2) x := by
      filter_upwards [hQ] with x hx
      rw [hx, torusPhi_split K (W 0) (Ustar (expField B)) (expField B) (bF g g' u u' x) g fun e he => by
        simp [bF, atLink, he, ← hgg]]
      congr 1
      have hb : bF g g' u u' x g = x.1 • u + x.2 • u' := by simp [bF, atLink, ← hgg]
      rw [hb, hgf, qLocal_proj K (Lf := K.fineSide Lc) rfl]
      rfl
    rw [nested_drop (fun _ : ℝ => (W 0).onTorus (Ustar (expField B)) + ∑ e ∈ Finset.univ.erase g,
          rho (expField B e * (K.qLocal (Ustar (expField B)) e)⁻¹))
        (fun x : ℝ × ℝ => hBB K f u u' (periodic (K.fineSide Lc) (Ustar (expField B)))
            (periodic Lc (expField B)) x.1 x.2) hH]
    rfl
  · have hff : f ≠ f' := fun h => hgg (by rw [hgf, hgf', h])
    rw [if_neg hff]
    refine nested_outer
      (fun s => torusPhi K (W 0) (Ustar (expField B)) (expMul (bF g g' u u' (s, 0)) (expField B)) -
        torusPhi K (W 0) (Ustar (expField B)) (expMul (bF g g' u u' (0, 0)) (expField B)))
      (fun s' => torusPhi K (W 0) (Ustar (expField B)) (expMul (bF g g' u u' (0, s')) (expField B))) ?_
    filter_upwards [hQ] with x hx
    rw [hx]
    obtain ⟨s, s'⟩ := x
    dsimp only
    rw [torusPhi_bF_split K (W 0) hgg _ _ s s']
    ring

/-- **The fine-coarse second derivative** is `Φ_Ba` at the periodic fields, `ẽ` the lift in the box of `f̃`. -/
theorem mixed_Ba (w : ℝ × ℝ) (gk : Link (Torus Lc)) (uk : Lie N)
    (hw : ∀ s : ℝ, bF g g' u u' (s • w) = s • atLink gk uk) (f : Link ℤ) (hgk : gk = projLink Lc f)
    (i : FreeT K.b (K.fineSide Lc) × LieIdx N) (e' : Link ℤ)
    (he : ∀ l ∈ boxF K f, projLink (K.fineSide Lc) l = i.1.1 ↔ l = e')
    (hsw : deriv (fun τ => deriv (fun s => hBa K f uk e' (lieBasis N i.2)
      (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) s τ) 0) 0 =
      ΦBa K f uk e' (lieBasis N i.2) (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B))) :
    fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0 (bsF K Lc i, 0) (0, w) =
      ΦBa K f uk e' (lieBasis N i.2) (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) := by
  set Lm : ℝ × ℝ →L[ℝ] FE K Lc × (ℝ × ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (bsF K Lc i)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) with hLmdef
  have hLm : ∀ x : ℝ × ℝ, Lm x = (x.1 • bsF K Lc i, x.2 • w) := fun x => rfl
  have h1 := fd2_comp_clm Lm (x := 0) (by rw [map_zero]; exact hg.Qe_smooth.of_le (by norm_num))
    ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  rw [map_zero, hLm, hLm] at h1
  simp only [one_smul, zero_smul] at h1
  rw [← h1, ← nested_fd2 (hg.Qe_C2 Lm), ← hsw]
  refine nested_drop (fun τ => (W 0).onTorus (expMul (τ • atLink i.1.1 (lieBasis N i.2)) (Ustar (expField B))) +
      ∑ e ∈ Finset.univ.erase gk, rho (expField B e *
        (K.qLocal (expMul (τ • atLink i.1.1 (lieBasis N i.2)) (Ustar (expField B))) e)⁻¹))
    (fun x => hBa K f uk e' (lieBasis N i.2) (periodic (K.fineSide Lc) (Ustar (expField B)))
      (periodic Lc (expField B)) x.2 x.1) ?_
  have hc : Tendsto Lm (𝓝 0) (𝓝 0) := by
    have := Lm.continuous.tendsto 0
    rwa [map_zero] at this
  filter_upwards [hc.eventually hg.Qe_torus] with x hx
  rw [Function.comp_apply, hx, hLm]
  dsimp only
  have hι : iotaF K Lc (x.1 • bsF K Lc i) = x.1 • atLink i.1.1 (lieBasis N i.2) := by
    rw [map_smul, iotaF_bsF]
  rw [hι, hw x.2, torusPhi_split K (W 0) _ (expField B) (x.2 • atLink gk uk) gk fun e he' => by
    simp [atLink, he']]
  congr 1
  have hb : (x.2 • atLink gk uk) gk = x.2 • uk := by simp [atLink]
  rw [hb, hgk, qLocal_shift K (Ustar (expField B)) f i.1.1 e' (lieBasis N i.2) he x.1]
  rfl

end GoodB

end YMFlow.M2.Proofs.FixedField.S4
