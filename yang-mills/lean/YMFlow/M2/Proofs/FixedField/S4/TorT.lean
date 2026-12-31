module

public import YMFlow.M2.Proofs.FixedField.S4.Swap
public import YMFlow.M2.Proofs.FixedField.S4.TEnv4
public import YMFlow.M2.Proofs.FixedField.S4.Good

/-!
# l.fixedfield, helper: the torus Schur complement near `B = 0`

`SwapOK K f u ρ`: both orders of the mixed derivative `Φ_Ba(f,u;e,u_α)` agree at every pair of fields whose box
links and coarse link `f` have logarithms of norm `< ρ`. Some `ρ > 0` works (`swap_near`, from `ΦBa_swap` and the
locality of `hBa`, `ΦBa`); it does not depend on the torus. On a torus with `Rad`, `CritT` at a radius `r < ρ` and
`3C²r ≤ δ`, for every `B` near `0` the mixed derivative of `b ↦ 𝒢(bch(bF b, B))` is
`Tz(per U_*(e^B), per e^B, xT B)` (`tor_env`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.SUChart (absSU_expSU_le)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1 S2 S3

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `hBa` reads `U` on the box of `f` and `V` at `f`. -/
theorem hBa_local (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N)
    (U U' V V' : Field ℤ (SU N)) (hU : ∀ l ∈ boxF K f, U l = U' l) (hV : V f = V' f) :
    hBa K f u e Y U V = hBa K f u e Y U' V' := by
  funext s τ
  unfold hBa
  rw [hV, q_box K f _ (expMul (τ • atLink e Y) U') fun l hl => by simp only [expMul, hU l hl]]

/-- Both orders of the mixed derivative agree at fields with small logarithms on the box of `f` and at `f`. -/
def SwapOK (K : Construction N ε) (f : Link ℤ) (u : Lie N) (ρ : ℝ) : Prop :=
  ∀ U V : Field ℤ (SU N), (∀ l ∈ boxF K f, ∃ A : Lie N, ‖A‖ < ρ ∧ expSU A = U l) →
    (∃ A : Lie N, ‖A‖ < ρ ∧ expSU A = V f) →
    ∀ e₀ ∈ boxF K f, ∀ α : LieIdx N,
      deriv (fun τ => deriv (fun s => hBa K f u e₀ (lieBasis N α) U V s τ) 0) 0 = ΦBa K f u e₀ (lieBasis N α) U V

theorem swap_near (K : Construction N ε) (f : Link ℤ) (u : Lie N) : ∃ ρ > 0, SwapOK K f u ρ := by
  classical
  set S := boxF K f
  set S' : Finset (Link ℤ) := {f}
  have hall : ∀ᶠ x in 𝓝 (0 : (S → Lie N) × (S' → Lie N)), ∀ e₀ : S, ∀ α : LieIdx N,
      deriv (fun τ => deriv (fun s => hBa K f u e₀ (lieBasis N α) (expMul (extendZero S x.1) 1)
        (expMul (extendZero S' x.2) 1) s τ) 0) 0 =
        ΦBa K f u e₀ (lieBasis N α) (expMul (extendZero S x.1) 1) (expMul (extendZero S' x.2) 1) := by
    rw [eventually_all]
    intro e₀
    rw [eventually_all]
    intro α
    exact ΦBa_swap K f u e₀ (lieBasis N α) S S'
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨ρ, hρ, fun U V hU hV e₀ he₀ α => ?_⟩
  choose A hA using hU
  obtain ⟨Bf, hBf, hBfe⟩ := hV
  set x : (S → Lie N) × (S' → Lie N) := (fun l => A l.1 l.2, fun _ => Bf) with hx
  have hxd : dist x 0 < ρ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨(pi_norm_lt_iff hρ).2 fun l => (hA l.1 l.2).1, (pi_norm_lt_iff hρ).2 fun _ => hBf⟩
  have h := hball hxd ⟨e₀, he₀⟩ α
  have hU' : ∀ l ∈ boxF K f, expMul (extendZero S x.1) 1 l = U l := fun l hl => by
    simp only [expMul, extendZero, hx, S, dif_pos hl, Pi.one_apply, mul_one]
    exact (hA l hl).2
  have hV' : expMul (extendZero S' x.2) 1 f = V f := by
    simp only [expMul, extendZero, hx, S', Finset.mem_singleton, dif_pos, Pi.one_apply, mul_one]
    exact hBfe
  rw [hBa_local K f u e₀ _ _ U _ V hU' hV', ΦBa_local K f u e₀ _ _ U _ V hU' hV'] at h
  exact h

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {H : HaarChart N}
  {δ C r r' cH ρ : ℝ}

/-- The torus fields at `e^B` have small logarithms on every box and at every coarse link. -/
theorem swap_tor (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hr : 0 < r)
    (hrδ2 : 3 * C ^ 2 * r ≤ δ) (hrρ : r < ρ) {B : Field (Torus Lc) (Lie N)} (hB : ‖B‖ ≤ r') (hBρ : ‖B‖ < ρ)
    {f : Link ℤ} {u : Lie N} (hS : SwapOK K f u ρ) :
    ∀ e₀ ∈ boxF K f, ∀ α : LieIdx N,
      deriv (fun τ => deriv (fun s => hBa K f u e₀ (lieBasis N α)
        (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) s τ) 0) 0 =
        ΦBa K f u e₀ (lieBasis N α) (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) := by
  have hC := hR.one_le_C
  have hV : ∀ g, absSU (expField B g) ≤ r' := fun g =>
    (absSU_expSU_le hN _).trans ((norm_le_pi_norm B g).trans hB)
  refine hS _ _ (fun l _ => ?_) ⟨B (projLink Lc f), (norm_le_pi_norm B _).trans_lt hBρ, rfl⟩
  have hh := hT.half _ hV (projLink (K.fineSide Lc) l)
  have hC2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
  have hrδ : r / 2 ≤ δ := by nlinarith
  have hlog := hR.log _ (hh.trans hrδ)
  refine ⟨logSU (Ustar (expField B) (projLink (K.fineSide Lc) l)), ?_, hlog.1⟩
  have h0 : 0 ≤ absSU (Ustar (expField B) (projLink (K.fineSide Lc) l)) := Real.sqrt_nonneg _
  calc _ ≤ Real.pi / 2 * absSU (Ustar (expField B) (projLink (K.fineSide Lc) l)) := hlog.2
    _ ≤ Real.pi / 2 * (r / 2) := by gcongr
    _ ≤ r := by nlinarith [Real.pi_le_four]
    _ < ρ := hrρ

/-- **The torus Schur complement near `B = 0`.** -/
theorem tor_env (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hr : 0 < r)
    (hr' : 0 < r') (hcH : 0 < cH) (hrδ2 : 3 * C ^ 2 * r ≤ δ) (hrρ : r < ρ)
    {y y' : Pt ℤ} {a a' : CellIdx 1 N} (FI : FreeIx K.b N)
    (hS1 : SwapOK K (y, a.2.1) (lieBasis N a.2.2) ρ) (hS2 : SwapOK K (y', a'.2.1) (lieBasis N a'.2.2) ρ)
    (hL : 2 * DK K < ((K.fineSide Lc : ℕ+) : ℤ)) (hyy : ∀ j, |y j - y' j| < ((Lc : ℕ+) : ℤ)) :
    ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)),
      fderiv ℝ (fun b => fderiv ℝ (fun b => Gc K W Ustar (βc (projLink Lc (y, a.2.1)) (projLink Lc (y', a'.2.1))
        (lieBasis N a.2.2) (lieBasis N a'.2.2) B b)) b (0, 1)) 0 (1, 0) =
        Tz K y y' a a' (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B))
          (xT K W Ustar FI y y' B) := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hBρ : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), ‖B‖ < ρ := by
    have h := (continuous_norm (E := Field (Torus Lc) (Lie N))).tendsto 0
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds hρ)
  filter_upwards [good_eventually hN hR hT hr hr' hcH hrδ2 (projLink Lc (y, a.2.1)) (projLink Lc (y', a'.2.1))
    (lieBasis N a.2.2) (lieBasis N a'.2.2), hBρ] with B hg hb
  exact env_Tz FI hg hL hyy (swap_tor hN hR hT hr hrδ2 hrρ hg.hB.1 hb hS1)
    (swap_tor hN hR hT hr hrδ2 hrρ hg.hB.1 hb hS2)

end YMFlow.M2.Proofs.FixedField.S4
